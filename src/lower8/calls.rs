use super::*;
use crate::module::HostFn;

#[derive(Clone, Copy)]
enum IndirectTargetKind {
    Direct(u32),
    Host(HostFn),
}

pub(super) struct CallIndirectInst<'a> {
    pub(super) type_index: u32,
    pub(super) table_index: u32,
    pub(super) index: IrNode,
    pub(super) args: &'a [IrNode],
    pub(super) live_after: &'a [IrNode],
    pub(super) live_locals_after: &'a [u32],
    pub(super) result_ref: IrNode,
}

pub(super) fn flatten_local_prefix(
    values: &[ValueWords],
    word_count: usize,
) -> anyhow::Result<Vec<Word>> {
    let out: Vec<Word> = values
        .iter()
        .flat_map(|v| std::iter::once(v.lo).chain(v.hi))
        .take(word_count)
        .collect();
    anyhow::ensure!(
        out.len() == word_count,
        "callee local prefix has {} machine word(s), expected {}",
        out.len(),
        word_count
    );
    Ok(out)
}

pub(super) fn flatten_arg_values(b: &FuncBuilder, args: &[IrNode]) -> Vec<Word> {
    args.iter()
        .flat_map(|&a| {
            let v = b.get_value(a);
            std::iter::once(v.lo).chain(v.hi)
        })
        .collect()
}

pub(super) fn build_callee_setup(
    allocs: &[FuncAlloc],
    callee_id: u32,
    arg_count: usize,
    op_name: &str,
) -> anyhow::Result<(Pc, Vec<Word>)> {
    let callee_alloc = allocs
        .get(callee_id as usize)
        .with_context(|| format!("{op_name} references missing function {callee_id}"))?;
    let callee_arg_vregs = flatten_local_prefix(&callee_alloc.local_vregs, arg_count)?;
    Ok((Pc::new(callee_id as u16), callee_arg_vregs))
}

pub(super) fn emit_call_with_cs(
    b: &mut FuncBuilder,
    callee_entry: Pc,
    args: Vec<Word>,
    callee_arg_vregs: Vec<Word>,
    live_locals: &[u32],
    spill_words: &[Word],
) {
    let cont = b.alloc_block();
    b.emit_cs_save(cont, live_locals, spill_words);
    b.finish(Terminator8::CallSetup {
        callee_entry: CallTarget::Pc(callee_entry),
        cont,
        args,
        callee_arg_vregs,
    });
    b.switch_to(cont);
    b.emit_cs_restore(live_locals, spill_words);
}

pub(super) struct IndirectSpec<'a> {
    pub(super) type_index: u32,
    pub(super) table_index: u32,
    pub(super) index: IrNode,
    pub(super) args: &'a [IrNode],
}

pub(super) fn finish_call_result(
    b: &mut FuncBuilder,
    sig: Option<&crate::module::FuncType>,
    iref: IrNode,
) {
    if let Some(result_ty) = sig.and_then(|s| s.results().first()).copied() {
        let dst = b.alloc_value(result_ty);
        b.copy_ret_to_value(dst);
        b.set_value(iref, dst);
    }
}

fn finish_indirect_case(b: &mut FuncBuilder, join_pc: Option<Pc>) {
    if let Some(join_pc) = join_pc {
        b.finish(Terminator8::Goto(join_pc));
    } else {
        emit_non_main_return_sequence(b, None);
    }
}

fn emit_indirect_target_case(
    b: &mut FuncBuilder,
    kind: IndirectTargetKind,
    arg_words: &[Word],
    allocs: &[FuncAlloc],
    op_name: &str,
    call_ctx: Option<(&[u32], &[Word], Pc)>,
) -> anyhow::Result<()> {
    let join_pc = call_ctx.map(|(_, _, pc)| pc);
    match kind {
        IndirectTargetKind::Direct(callee_id) => {
            let (callee_entry, callee_arg_vregs) =
                build_callee_setup(allocs, callee_id, arg_words.len(), op_name)?;
            if let Some((live_locals, spill_words, join_pc)) = call_ctx {
                emit_call_with_cs(
                    b,
                    callee_entry,
                    arg_words.to_vec(),
                    callee_arg_vregs,
                    live_locals,
                    spill_words,
                );
                b.finish(Terminator8::Goto(join_pc));
            } else {
                b.finish(Terminator8::CallSetup {
                    callee_entry: CallTarget::Pc(callee_entry),
                    cont: callee_entry,
                    args: arg_words.to_vec(),
                    callee_arg_vregs,
                });
            }
        }
        IndirectTargetKind::Host(HostFn::Putchar) => {
            let arg = arg_words
                .first()
                .with_context(|| format!("{op_name} putchar call missing argument"))?;
            // TODO(i64): putchar/getchar bridge currently reads/writes only the low byte lane.
            b.emit(Inst8::no_dst(Inst8Kind::Putchar(arg.b0)));
            b.set_ret_from_byte(arg.b0);
            finish_indirect_case(b, join_pc);
        }
        IndirectTargetKind::Host(getchar @ (HostFn::Getchar | HostFn::TryGetchar)) => {
            let word = b.emit_getchar(getchar == HostFn::Getchar);
            b.set_ret_from_word(word);
            finish_indirect_case(b, join_pc);
        }
        IndirectTargetKind::Host(HostFn::Rand) => {
            let bytes: [Val8; 4] = std::array::from_fn(|lane| {
                let byte = b.alloc_reg();
                b.emit(Inst8::with_dst(
                    byte,
                    Inst8Kind::RandomByte { lane: lane as u8 },
                ));
                byte
            });
            let dst = b.alloc_word();
            for (dst_lane, src) in dst.bytes().into_iter().zip(bytes) {
                b.emit(Inst8::with_dst(dst_lane, Inst8Kind::Copy(src)));
            }
            b.set_ret_from_word(dst);
            finish_indirect_case(b, join_pc);
        }
        IndirectTargetKind::Host(HostFn::RomRead) => {
            let arg = arg_words
                .first()
                .with_context(|| format!("{op_name} rom_read call missing argument"))?;
            let idx = arg.lo24();
            let dst = b.alloc_word();
            for (lane, d) in dst.bytes().into_iter().enumerate() {
                b.emit(Inst8::with_dst(
                    d,
                    Inst8Kind::RomReadByte {
                        idx,
                        lane: lane as u8,
                    },
                ));
            }
            b.set_ret_from_word(dst);
            finish_indirect_case(b, join_pc);
        }
    }
    Ok(())
}

pub(super) fn emit_non_main_return_sequence(b: &mut FuncBuilder, val: Option<ValueWords>) {
    // Pop RA from the call stack before returning.
    // The caller pushed RA as the last slot of its frame.
    // CsFree(1) backs up cs_sp by one slot, then CsLoadPc(0)
    // reads the RA for the jump.
    b.emit(Inst8::no_dst(Inst8Kind::CsFree(1)));
    b.emit(Inst8::no_dst(Inst8Kind::CsLoadPc { offset: 0 }));
    b.finish(Terminator8::Return { val });
}

pub(super) fn lower_tail_call(
    b: &mut FuncBuilder,
    func: u32,
    args: &[IrNode],
    allocs: &[FuncAlloc],
) -> anyhow::Result<Terminator8> {
    let arg_words = flatten_arg_values(b, args);
    let (callee_entry, callee_arg_vregs) =
        build_callee_setup(allocs, func, arg_words.len(), "tail_call")?;
    Ok(Terminator8::CallSetup {
        callee_entry: CallTarget::Pc(callee_entry),
        cont: callee_entry,
        args: arg_words,
        callee_arg_vregs,
    })
}

pub(super) fn lower_call_indirect_inst(
    b: &mut FuncBuilder,
    ctx: &Lower8Context<'_>,
    inst: CallIndirectInst<'_>,
) -> anyhow::Result<()> {
    lower_indirect_common(
        b,
        ctx.module,
        ctx.allocs,
        IndirectSpec {
            type_index: inst.type_index,
            table_index: inst.table_index,
            index: inst.index,
            args: inst.args,
        },
        "call_indirect",
        Some((inst.live_after, inst.live_locals_after, inst.result_ref)),
    )
}

pub(super) fn lower_tail_call_indirect(
    b: &mut FuncBuilder,
    module: &IrModule,
    spec: IndirectSpec<'_>,
    allocs: &[FuncAlloc],
) -> anyhow::Result<()> {
    lower_indirect_common(b, module, allocs, spec, "tail_call_indirect", None)
}

fn lower_indirect_common(
    b: &mut FuncBuilder,
    module: &IrModule,
    allocs: &[FuncAlloc],
    spec: IndirectSpec<'_>,
    op_name: &str,
    call_site: Option<(&[IrNode], &[u32], IrNode)>,
) -> anyhow::Result<()> {
    let arg_words = flatten_arg_values(b, spec.args);
    let index_word = b.get_word(spec.index);
    let spill_words = call_site
        .map(|(live_after, _, _)| {
            analysis::collect_spill_words(live_after, &b.inst_map, &b.local_vregs)
        })
        .unwrap_or_default();

    let trap_pc = b.alloc_block();
    let dispatch_pc = b.alloc_block();
    let join_pc = call_site.map(|_| b.alloc_block());
    let case_blocks = build_indirect_dispatch(
        b,
        module,
        &spec,
        arg_words.len(),
        index_word,
        (trap_pc, dispatch_pc),
        op_name,
    )?;

    let call_ctx = call_site
        .zip(join_pc)
        .map(|((_, locals, _), j)| (locals, spill_words.as_slice(), j));
    for (case_pc, kind) in case_blocks {
        b.switch_to(case_pc);
        emit_indirect_target_case(b, kind, &arg_words, allocs, op_name, call_ctx)?;
    }

    if let (Some(j), Some((_, _, result_ref))) = (join_pc, call_site) {
        b.switch_to(j);
        finish_call_result(b, module.type_at(spec.type_index), result_ref);
    }

    Ok(())
}

fn build_indirect_dispatch(
    b: &mut FuncBuilder,
    module: &IrModule,
    spec: &IndirectSpec<'_>,
    arg_count: usize,
    index_word: Word,
    (trap_pc, dispatch_pc): (Pc, Pc),
    op_name: &str,
) -> anyhow::Result<Vec<(Pc, IndirectTargetKind)>> {
    let IndirectSpec {
        type_index,
        table_index,
        ..
    } = *spec;
    let table = module.table_at(table_index).with_context(|| {
        format!("{op_name} references table {table_index} which does not exist")
    })?;
    anyhow::ensure!(
        table.entries().len() <= 256,
        "{op_name} table {table_index} has {} entries; max supported is 256",
        table.entries().len()
    );
    let expected_sig = module
        .type_at(type_index)
        .with_context(|| format!("{op_name} references type {type_index} which does not exist"))?;
    let expected_word_count: usize = expected_sig
        .params()
        .iter()
        .map(|ty| match ty {
            wasmparser::ValType::I64 => 2,
            _ => 1,
        })
        .sum();
    anyhow::ensure!(
        expected_word_count == arg_count,
        "{op_name} type {type_index} expects {expected_word_count} arg word(s), got {arg_count}",
    );

    // TODO(i64): indirect dispatch currently consumes only the low byte of the index word.
    // Switch indexes only use one byte; trap if high bytes are non-zero.
    let hi_nonzero = [index_word.b1, index_word.b2, index_word.b3].map(|byte| {
        let r = b.alloc_reg();
        b.emit(Inst8::with_dst(r, Inst8Kind::Ne(byte, Val8::imm(0))));
        r
    });
    let any_hi_nonzero = emit_bool_chain(b, &hi_nonzero, Inst8Kind::BoolOr);
    b.finish(Terminator8::Branch {
        cond: any_hi_nonzero,
        if_true: trap_pc,
        if_false: dispatch_pc,
    });

    b.switch_to(trap_pc);
    b.finish(Terminator8::Trap(TrapCode::Unreachable));

    b.switch_to(dispatch_pc);
    let mut switch_targets = Vec::with_capacity(table.entries().len());
    let mut case_blocks = Vec::new();
    for entry in table.entries() {
        let Some(kind) = entry.and_then(|fid| resolve_indirect_target(module, fid, type_index))
        else {
            switch_targets.push(trap_pc);
            continue;
        };
        let case_pc = b.alloc_block();
        switch_targets.push(case_pc);
        case_blocks.push((case_pc, kind));
    }
    b.finish(Terminator8::Switch {
        index: index_word.b0,
        targets: switch_targets,
        default: trap_pc,
    });

    Ok(case_blocks)
}

fn resolve_indirect_target(
    module: &IrModule,
    func_index: u32,
    type_index: u32,
) -> Option<IndirectTargetKind> {
    let expected = module.type_at(type_index)?;
    let actual = module.func_type_at(func_index)?;
    if actual.params() != expected.params() || actual.results() != expected.results() {
        return None;
    }

    if let Some(host_fn) = module.host_fn(func_index) {
        return Some(IndirectTargetKind::Host(host_fn));
    }
    module
        .body_at(func_index)
        .map(|_| IndirectTargetKind::Direct(func_index))
}
