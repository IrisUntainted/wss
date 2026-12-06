use super::*;
use crate::ir8::Addr;

pub(super) fn mem_access_width_bytes(size: u8, op_name: &str) -> anyhow::Result<u16> {
    match size {
        8 => Ok(1),
        16 => Ok(2),
        32 => Ok(4),
        64 => Ok(8),
        _ => anyhow::bail!(
            "{} memory width {} is unsupported (expected 8/16/32/64 bits)",
            op_name,
            size
        ),
    }
}

pub(super) fn lower_mem_base(offset: u32, access_bytes: u16, op_name: &str) -> anyhow::Result<u32> {
    let max_base = crate::constants::MAX_ADDRESSABLE_MEMORY_BYTES - u32::from(access_bytes);
    anyhow::ensure!(
        offset <= max_base,
        "{} offset {:#x} exceeds addressable memory space for {}-byte access (max {:#x})",
        op_name,
        offset,
        access_bytes,
        max_base
    );
    Ok(offset)
}

pub(super) fn lower_load_fill_byte(b: &mut FuncBuilder, sign_src: Val8, signed: bool) -> Val8 {
    if signed {
        let sign_bit = Val8::imm(0x80);
        let is_neg = b.alloc_reg();
        b.emit(Inst8::with_dst(is_neg, Inst8Kind::GeU(sign_src, sign_bit)));
        let zero = Val8::imm(0);
        let fill = b.alloc_reg();
        b.emit(Inst8::with_dst(fill, Inst8Kind::Sub(zero, is_neg)));
        fill
    } else {
        Val8::imm(0)
    }
}

pub(super) fn lower_inst(
    b: &mut FuncBuilder,
    ctx: &Lower8Context<'_>,
    inst: &Inst,
    iref: IrNode,
    live_after: &[IrNode],
    live_locals_after: &[u32],
) -> anyhow::Result<()> {
    if lower_locals_globals_inst(b, ctx, inst, iref)? {
        return Ok(());
    }
    if lower_numeric_inst(b, ctx, inst, iref)? {
        return Ok(());
    }
    if lower_memory_inst(b, ctx, inst, iref)? {
        return Ok(());
    }
    if lower_call_io_inst(b, ctx, inst, iref, live_after, live_locals_after)? {
        return Ok(());
    }
    match inst {
        Inst::Drop => {}
        Inst::ExcSet { tag_index } => {
            b.emit_word_sink(Word::from_u32_imm(*tag_index), |lane, val| {
                Inst8Kind::ExcTagSet { lane, val }
            });
            b.emit(Inst8::no_dst(Inst8Kind::ExcFlagSet { val: Val8::imm(1) }));
        }
        Inst::ExcClear => {
            b.emit(Inst8::no_dst(Inst8Kind::ExcFlagSet { val: Val8::imm(0) }));
        }
        Inst::ExcFlagGet => {
            let flag = b.alloc_reg();
            b.emit(Inst8::with_dst(flag, Inst8Kind::ExcFlagGet));
            b.set_word(iref, Word::narrow(flag));
        }
        Inst::ExcTagGet => {
            let dst = b.emit_word_lanes(|lane| Inst8Kind::ExcTagGet { lane });
            b.set_word(iref, dst);
        }
        Inst::ExcPayloadSet(val_ref) => {
            let word = b.get_word(*val_ref);
            b.emit_word_sink(word, |lane, val| Inst8Kind::ExcPayloadSet { lane, val });
        }
        Inst::ExcPayloadGet => {
            let dst = b.emit_word_lanes(|lane| Inst8Kind::ExcPayloadGet { lane });
            b.set_word(iref, dst);
        }
        _ => anyhow::bail!("ice: unhandled lowering op {inst:?}"),
    };
    Ok(())
}

fn lower_locals_globals_inst(
    b: &mut FuncBuilder,
    ctx: &Lower8Context<'_>,
    inst: &Inst,
    iref: IrNode,
) -> anyhow::Result<bool> {
    match inst {
        Inst::I32Const(v) => {
            b.set_word(iref, Word::from_u32_imm(*v as u32));
        }
        Inst::I64Const(v) => {
            b.set_value(iref, ValueWords::from_i64_imm(*v));
        }
        Inst::LocalGet(local_index) => {
            let value = b.local_get(*local_index);
            b.set_value(iref, value);
        }
        Inst::LocalSet(local_index, val_ref) => {
            let val = b.get_value(*val_ref);
            b.local_set(*local_index, val);
        }
        Inst::LocalTee(local_index, val_ref) => {
            let val = b.get_value(*val_ref);
            b.local_set(*local_index, val);
            let snap = b.alloc_value(val.val_type());
            b.copy_value(snap, val);
            b.set_value(iref, snap);
        }
        Inst::GlobalGet(global_index) => {
            let slots = ctx
                .global_words
                .get(*global_index as usize)
                .ok_or_else(|| anyhow::anyhow!("global {} does not exist", global_index))?;
            let lo = b.load_global_word(slots[0]);
            let value = if slots.len() == 2 {
                ValueWords::two(lo, b.load_global_word(slots[1]))
            } else {
                ValueWords::one(lo)
            };
            b.set_value(iref, value);
        }
        Inst::GlobalSet(global_index, val_ref) => {
            let slots = ctx
                .global_words
                .get(*global_index as usize)
                .ok_or_else(|| anyhow::anyhow!("global {} does not exist", global_index))?;
            let value = b.get_value(*val_ref);
            b.store_global_word(slots[0], value.lo);
            if let Some(hi_slot) = slots.get(1) {
                let hi = value.hi.context("missing high word for i64 global.set")?;
                b.store_global_word(*hi_slot, hi);
            }
        }
        Inst::MemorySize => {
            let pages = ctx.module.num_pages() as u32;
            b.set_word(iref, Word::from_u32_imm(pages));
        }
        Inst::TableSize(table_index) => {
            let table = ctx.module.table_at(*table_index).ok_or_else(|| {
                anyhow::anyhow!(
                    "table.size references table {} which does not exist",
                    table_index
                )
            })?;
            // TODO(i64): table.size result is forced to i32 range.
            let entries = u32::try_from(table.entries().len()).map_err(|_| {
                anyhow::anyhow!(
                    "table.size table {} has {} entries which do not fit i32",
                    table_index,
                    table.entries().len()
                )
            })?;
            b.set_word(iref, Word::from_u32_imm(entries));
        }
        _ => return Ok(false),
    }
    Ok(true)
}

fn lower_numeric_inst(
    b: &mut FuncBuilder,
    ctx: &Lower8Context<'_>,
    inst: &Inst,
    iref: IrNode,
) -> anyhow::Result<bool> {
    match inst {
        Inst::Unary { op, ty, val } => {
            if *ty == wasmparser::ValType::I32 {
                let operand = b.get_word(*val);
                match *op {
                    UnOp::ExtendI32S => {
                        let out = lower_extend_i32_to_i64(b, operand, true);
                        b.set_value(iref, out);
                    }
                    UnOp::ExtendI32U => {
                        let out = lower_extend_i32_to_i64(b, operand, false);
                        b.set_value(iref, out);
                    }
                    _ => {
                        let dst = lower_unary(b, *op, operand)?;
                        b.set_word(iref, dst);
                    }
                }
            } else {
                let value = b.get_value(*val);
                let out = match *op {
                    UnOp::Eqz => ValueWords::one(lower_eqz64(b, value)),
                    UnOp::WrapI64 => ValueWords::one(value.lo),
                    UnOp::Extend8S => lower_sign_extend64_from_byte(b, value, 0),
                    UnOp::Extend16S => lower_sign_extend64_from_byte(b, value, 1),
                    UnOp::Extend32S => {
                        let lo = value.lo;
                        lower_extend_i32_to_i64(b, lo, true)
                    }
                    UnOp::Clz => {
                        anyhow::bail!("i64.clz lower8 support is not implemented yet");
                    }
                    UnOp::Ctz => {
                        anyhow::bail!("i64.ctz lower8 support is not implemented yet");
                    }
                    UnOp::Popcnt => {
                        anyhow::bail!("i64.popcnt lower8 support is not implemented yet");
                    }
                    UnOp::ExtendI32S | UnOp::ExtendI32U => {
                        unreachable!("extend_i32 ops carry ty=I32 and are handled above")
                    }
                };
                b.set_value(iref, out);
            }
        }
        Inst::Binary { op, ty, lhs, rhs } => {
            if *ty == wasmparser::ValType::I32 {
                let lhs_word = b.get_word(*lhs);
                let rhs_word = b.get_word(*rhs);
                let dst = match *op {
                    BinOp::DivU | BinOp::RemU | BinOp::DivS | BinOp::RemS => {
                        let (signed, is_rem) = match *op {
                            BinOp::DivU => (false, false),
                            BinOp::RemU => (false, true),
                            BinOp::DivS => (true, false),
                            _ => (true, true),
                        };
                        if let Some(v) = rhs_word
                            .imm_prefix(3)
                            .and_then(|d| lower_divrem_const(b, signed, is_rem, lhs_word, d))
                        {
                            v
                        } else if ctx.js_coprocessor {
                            let builtin = match *op {
                                BinOp::DivU => BuiltinId::DivU32,
                                BinOp::RemU => BuiltinId::RemU32,
                                BinOp::DivS => BuiltinId::DivS32,
                                _ => BuiltinId::RemS32,
                            };
                            lower_builtin_call(b, builtin, vec![lhs_word, rhs_word])
                        } else {
                            lower_divrem_var(b, *op, lhs_word, rhs_word)
                        }
                    }
                    _ => lower_binary(b, *op, lhs_word, rhs_word)?,
                };
                b.set_word(iref, dst);
            } else {
                let lhs_value = b.get_value(*lhs);
                let rhs_value = b.get_value(*rhs);
                let out = match *op {
                    BinOp::Add => lower_add64(b, lhs_value, rhs_value),
                    BinOp::Sub => lower_sub64(b, lhs_value, rhs_value),
                    BinOp::And => lower_value_bytewise_op(b, lhs_value, rhs_value, Inst8Kind::And8),
                    BinOp::Or => lower_value_bytewise_op(b, lhs_value, rhs_value, Inst8Kind::Or8),
                    BinOp::Xor => lower_value_bytewise_op(b, lhs_value, rhs_value, Inst8Kind::Xor8),
                    _ => anyhow::bail!("i64 {:?} lower8 support is not implemented yet", op),
                };
                b.set_value(iref, out);
            }
        }
        Inst::Compare { op, ty, lhs, rhs } => {
            if *ty == wasmparser::ValType::I32 {
                let lhs_word = b.get_word(*lhs);
                let rhs_word = b.get_word(*rhs);
                let dst = lower_compare(b, *op, lhs_word, rhs_word)?;
                b.set_word(iref, dst);
            } else {
                let lhs_value = b.get_value(*lhs);
                let rhs_value = b.get_value(*rhs);
                let bit = match *op {
                    RelOp::Eq => lower_eq64_bit(b, lhs_value, rhs_value),
                    RelOp::Ne => {
                        let eq = lower_eq64_bit(b, lhs_value, rhs_value);
                        bool_not(b, eq)
                    }
                    RelOp::LtU => lower_ltu64_bit(b, lhs_value, rhs_value),
                    RelOp::LeU => {
                        let gt = lower_ltu64_bit(b, rhs_value, lhs_value);
                        bool_not(b, gt)
                    }
                    RelOp::GtU => lower_ltu64_bit(b, rhs_value, lhs_value),
                    RelOp::GeU => {
                        let lt = lower_ltu64_bit(b, lhs_value, rhs_value);
                        bool_not(b, lt)
                    }
                    _ => anyhow::bail!("signed i64 compare lower8 support is not implemented yet"),
                };
                let word = bool_to_word(b, bit);
                b.set_word(iref, word);
            }
        }
        Inst::Select {
            ty,
            cond,
            if_true,
            if_false,
        } => {
            let cv = b.get_word(*cond);
            let cond_bit = bool32(b, cv);
            if *ty == wasmparser::ValType::I32 {
                let tv = b.get_word(*if_true);
                let fv = b.get_word(*if_false);
                let dst = select_word(b, cond_bit, tv, fv);
                b.set_word(iref, dst);
            } else {
                let tv = b.get_value(*if_true);
                let fv = b.get_value(*if_false);
                let value = select_value(b, cond_bit, tv, fv);
                b.set_value(iref, value);
            }
        }
        _ => return Ok(false),
    }
    Ok(true)
}

fn load_mem_bytes(b: &mut FuncBuilder, base: u32, addr: Addr, n: usize) -> Vec<Val8> {
    let regs: Vec<Val8> = (0..n).map(|_| b.alloc_reg()).collect();
    for (i, &dst) in regs.iter().enumerate() {
        b.emit(Inst8::with_dst(
            dst,
            Inst8Kind::LoadMem {
                base: base + (i as u32 & !1),
                addr,
                lane: (i & 1) as u8,
            },
        ));
    }
    regs
}

fn load_mem_word(b: &mut FuncBuilder, base: u32, addr: Addr) -> Word {
    let r = load_mem_bytes(b, base, addr, 4);
    Word::new(r[0], r[1], r[2], r[3])
}

fn lower_memory_inst(
    b: &mut FuncBuilder,
    ctx: &Lower8Context<'_>,
    inst: &Inst,
    iref: IrNode,
) -> anyhow::Result<bool> {
    let to_addr = |w: Word| {
        if ctx.memory_end > 65536 {
            w.lo24()
        } else {
            w.lo16()
        }
    };
    match inst {
        Inst::Load {
            ty,
            size,
            signed,
            offset,
            addr,
        } => {
            let width = mem_access_width_bytes(*size, "load")?;
            let base = lower_mem_base(*offset, width, "load")?;
            let a = to_addr(b.get_word(*addr));
            let is_i64 = *ty == wasmparser::ValType::I64;
            let value = match (is_i64, width) {
                (true, 8) => {
                    let lo = load_mem_word(b, base, a);
                    ValueWords::two(lo, load_mem_word(b, base + 4, a))
                }
                (_, 4) => {
                    let lo = load_mem_word(b, base, a);
                    if is_i64 {
                        let fill = lower_load_fill_byte(b, lo.b3, *signed);
                        ValueWords::two(lo, Word::with_fill(fill, fill))
                    } else {
                        ValueWords::one(lo)
                    }
                }
                (_, 1 | 2) => {
                    let r = load_mem_bytes(b, base, a, usize::from(width));
                    let fill = lower_load_fill_byte(b, r[usize::from(width) - 1], *signed);
                    let lo = if width == 1 {
                        Word::with_fill(r[0], fill)
                    } else {
                        Word::new(r[0], r[1], fill, fill)
                    };
                    if is_i64 {
                        ValueWords::two(lo, Word::with_fill(fill, fill))
                    } else {
                        ValueWords::one(lo)
                    }
                }
                _ => unreachable!("unsupported load width {}", width),
            };
            b.set_value(iref, value);
        }
        Inst::Store {
            ty,
            size,
            offset,
            addr,
            val,
        } => {
            let width = mem_access_width_bytes(*size, "store")?;
            let base = lower_mem_base(*offset, width, "store")?;
            let a = to_addr(b.get_word(*addr));
            let val_value = b.get_value(*val);
            let mut bytes = val_value.lo.bytes().to_vec();
            if *ty == wasmparser::ValType::I64 && width >= 8 {
                let hi = val_value.hi.context("missing high word for i64 store")?;
                bytes.extend(hi.bytes());
            }
            for (i, &val) in bytes.iter().take(usize::from(width)).enumerate() {
                b.emit(Inst8::no_dst(Inst8Kind::StoreMem {
                    base: base + (i as u32 & !1),
                    addr: a,
                    lane: (i & 1) as u8,
                    val,
                }));
            }
        }
        _ => return Ok(false),
    }
    Ok(true)
}

fn lower_call_io_inst(
    b: &mut FuncBuilder,
    ctx: &Lower8Context<'_>,
    inst: &Inst,
    iref: IrNode,
    live_after: &[IrNode],
    live_locals_after: &[u32],
) -> anyhow::Result<bool> {
    match inst {
        Inst::Putchar(val_ref) => {
            let val = b.get_word(*val_ref);
            b.emit(Inst8::no_dst(Inst8Kind::Putchar(val.b0)));
            b.set_word(iref, Word::narrow(val.b0));
        }
        Inst::Getchar { blocking } => {
            let word = b.emit_getchar(*blocking);
            b.set_word(iref, word);
        }
        Inst::Random => {
            let dst = b.emit_word_lanes(|lane| Inst8Kind::RandomByte { lane });
            b.set_word(iref, dst);
        }
        Inst::RomRead(idx_ref) => {
            let idx = b.get_word(*idx_ref).lo24();
            let dst = b.emit_word_lanes(|lane| Inst8Kind::RomReadByte { idx, lane });
            b.set_word(iref, dst);
        }
        Inst::Call {
            func: callee_id,
            args,
        } => {
            let arg_words = calls::flatten_arg_values(b, args);
            let (callee_entry, callee_arg_vregs) =
                calls::build_callee_setup(ctx.allocs, *callee_id, arg_words.len(), "Call")?;
            let spill_words =
                analysis::collect_spill_words(live_after, &b.inst_map, &b.local_vregs);
            calls::emit_call_with_cs(
                b,
                callee_entry,
                arg_words,
                callee_arg_vregs,
                live_locals_after,
                &spill_words,
            );
            calls::finish_call_result(b, ctx.module.func_type_at(*callee_id), iref);
        }
        Inst::CallIndirect {
            type_index,
            table_index,
            index,
            args,
        } => {
            calls::lower_call_indirect_inst(
                b,
                ctx,
                calls::CallIndirectInst {
                    type_index: *type_index,
                    table_index: *table_index,
                    index: *index,
                    args,
                    live_after,
                    live_locals_after,
                    result_ref: iref,
                },
            )?;
        }
        _ => return Ok(false),
    }
    Ok(true)
}
