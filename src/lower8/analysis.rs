use super::*;
use std::collections::HashSet;

pub(super) fn inst_uses(inst: &Inst) -> Vec<IrNode> {
    match inst {
        // TODO(i64): liveness model keys off an i32-only IR opcode set today.
        Inst::I32Const(_)
        | Inst::I64Const(_)
        | Inst::LocalGet(_)
        | Inst::GlobalGet(_)
        | Inst::MemorySize
        | Inst::TableSize(_)
        | Inst::Getchar { .. }
        | Inst::Random
        | Inst::Drop
        | Inst::ExcSet { .. }
        | Inst::ExcClear
        | Inst::ExcFlagGet
        | Inst::ExcTagGet
        | Inst::ExcPayloadGet => Vec::new(),
        Inst::LocalSet(_, value_ref)
        | Inst::LocalTee(_, value_ref)
        | Inst::GlobalSet(_, value_ref)
        | Inst::Unary { val: value_ref, .. }
        | Inst::Putchar(value_ref)
        | Inst::RomRead(value_ref)
        | Inst::Load {
            addr: value_ref, ..
        }
        | Inst::ExcPayloadSet(value_ref) => vec![*value_ref],
        Inst::Binary { lhs, rhs, .. }
        | Inst::Compare { lhs, rhs, .. }
        | Inst::Store {
            addr: lhs,
            val: rhs,
            ..
        } => {
            vec![*lhs, *rhs]
        }
        Inst::Select {
            cond,
            if_true,
            if_false,
            ..
        } => vec![*cond, *if_true, *if_false],
        Inst::Call { args, .. } => args.clone(),
        Inst::CallIndirect { index, args, .. } => {
            let mut out = vec![*index];
            out.extend_from_slice(args);
            out
        }
    }
}

pub(super) fn term_uses(term: &Terminator) -> Vec<IrNode> {
    match term {
        Terminator::Goto(_) | Terminator::Unreachable | Terminator::UncaughtExit => Vec::new(),
        Terminator::Branch { cond, .. } | Terminator::Switch { index: cond, .. } => vec![*cond],
        Terminator::TailCall { args, .. } => args.clone(),
        Terminator::TailCallIndirect { index, args, .. } => {
            let mut out = vec![*index];
            out.extend_from_slice(args);
            out
        }
        Terminator::Return(value_ref) => value_ref.iter().copied().collect(),
    }
}

pub(super) fn collect_spill_words(
    live_after: &[IrNode],
    inst_map: &HashMap<IrNode, ValueWords>,
    local_vregs: &[ValueWords],
) -> Vec<Word> {
    let mut seen = HashSet::new();
    let mut out = Vec::new();
    for iref in live_after {
        let Some(value) = inst_map.get(iref).copied() else {
            continue;
        };
        if local_vregs.contains(&value) {
            continue;
        }
        for w in std::iter::once(value.lo).chain(value.hi) {
            if seen.insert(w) {
                out.push(w);
            }
        }
    }
    out
}

fn backward_liveness<T: Copy + Eq + std::hash::Hash + Ord>(
    body: &crate::module::IrFuncBody,
    init_block: impl Fn(usize, &BasicBlock) -> (HashSet<T>, HashSet<T>),
    init_live: impl Fn(&BasicBlock, &mut HashSet<T>),
    step_inst: impl Fn(usize, usize, &Inst, &mut HashSet<T>),
) -> Vec<Vec<Vec<T>>> {
    let blocks = body.blocks();
    let block_idx_by_id: HashMap<_, _> =
        blocks.iter().enumerate().map(|(i, b)| (b.id, i)).collect();
    let (block_uses, block_kills): (Vec<_>, Vec<_>) = blocks
        .iter()
        .enumerate()
        .map(|(i, blk)| init_block(i, blk))
        .unzip();

    let mut live_in: Vec<HashSet<T>> = vec![HashSet::new(); blocks.len()];
    let mut live_out: Vec<HashSet<T>> = vec![HashSet::new(); blocks.len()];
    loop {
        let mut changed = false;
        for (block_idx, ir_block) in blocks.iter().enumerate().rev() {
            let mut out_new: HashSet<T> = HashSet::new();
            for succ in ir_block.successors() {
                if let Some(&succ_idx) = block_idx_by_id.get(&succ) {
                    out_new.extend(live_in[succ_idx].iter().copied());
                }
            }
            let mut in_new = block_uses[block_idx].clone();
            in_new.extend(
                out_new
                    .iter()
                    .filter(|item| !block_kills[block_idx].contains(item))
                    .copied(),
            );
            if out_new != live_out[block_idx] {
                live_out[block_idx] = out_new;
                changed = true;
            }
            if in_new != live_in[block_idx] {
                live_in[block_idx] = in_new;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }

    blocks
        .iter()
        .enumerate()
        .map(|(block_idx, ir_block)| {
            let mut live = live_out[block_idx].clone();
            init_live(ir_block, &mut live);
            let mut per_inst = vec![Vec::new(); ir_block.insts.len()];
            for i in (0..ir_block.insts.len()).rev() {
                let mut here: Vec<T> = live.iter().copied().collect();
                here.sort_unstable();
                per_inst[i] = here;
                step_inst(block_idx, i, &ir_block.insts[i], &mut live);
            }
            per_inst
        })
        .collect()
}

pub(super) fn compute_local_live_after_by_block(
    body: &crate::module::IrFuncBody,
) -> Vec<Vec<Vec<u32>>> {
    backward_liveness(
        body,
        |_, ir_block| {
            let (mut uses, mut killed) = (HashSet::new(), HashSet::new());
            for inst in &ir_block.insts {
                match inst {
                    Inst::LocalGet(l) if !killed.contains(l) => {
                        uses.insert(*l);
                    }
                    Inst::LocalSet(l, _) | Inst::LocalTee(l, _) => {
                        killed.insert(*l);
                    }
                    _ => {}
                }
            }
            (uses, killed)
        },
        |_, _| {},
        |_, _, inst, live| match inst {
            Inst::LocalGet(l) => {
                live.insert(*l);
            }
            Inst::LocalSet(l, _) | Inst::LocalTee(l, _) => {
                live.remove(l);
            }
            _ => {}
        },
    )
}

pub(super) fn compute_live_after_by_block(
    body: &crate::module::IrFuncBody,
) -> Vec<Vec<Vec<IrNode>>> {
    backward_liveness(
        body,
        |block_idx, ir_block| {
            let ref_base = BasicBlock::ref_base(body.blocks(), block_idx);
            let (mut uses, mut defs) = (HashSet::new(), HashSet::new());
            for (i, inst) in ir_block.insts.iter().enumerate() {
                uses.extend(inst_uses(inst).into_iter().filter(|u| !defs.contains(u)));
                defs.insert(ref_base + i);
            }
            uses.extend(
                term_uses(&ir_block.terminator)
                    .into_iter()
                    .filter(|u| !defs.contains(u)),
            );
            (uses, defs)
        },
        |ir_block, live| live.extend(term_uses(&ir_block.terminator)),
        |block_idx, i, inst, live| {
            live.remove(&(BasicBlock::ref_base(body.blocks(), block_idx) + i));
            live.extend(inst_uses(inst));
        },
    )
}
