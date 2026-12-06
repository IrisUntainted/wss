use std::collections::HashMap;

use anyhow::Context;

use crate::ast::{BinOp, RelOp, UnOp};
use crate::constants::MAX_ADDRESSABLE_MEMORY_BYTES;
use crate::ir::{BasicBlock, BlockId, Inst, IrNode, Terminator};
use crate::ir8::{
    BasicBlock8, BoolNary8, BuiltinId, CallTarget, Cmp32Op, Inst8, Inst8Kind, Ir8Program,
    Pc, Terminator8, TrapCode, VREG_START, Val8, ValueWords, Word,
};
use crate::module::{ConstInit, IrFuncBody, IrModule};

mod analysis;
mod builder;
mod calls;
mod ops;

use analysis::{compute_live_after_by_block, compute_local_live_after_by_block};
use builder::{FuncAlloc, FuncBuilder, prealloc_locals};
use ops::lower_load_fill_byte;

#[derive(Debug, Clone, Copy, Default)]
pub struct Lower8Config {
    pub js_coprocessor: bool,
}

fn build_memory_layout(
    module: &IrModule,
    runtime_memory_limit_bytes: u32,
    stack_pointer: Option<u32>,
) -> anyhow::Result<(u32, Vec<u8>)> {
    let initial_memory_bytes = (module.num_pages() as usize) * 65536;
    anyhow::ensure!(
        initial_memory_bytes <= MAX_ADDRESSABLE_MEMORY_BYTES as usize,
        "linear memory too large for 16-bit addressing ({} bytes)",
        initial_memory_bytes
    );
    let mut init_bytes = vec![0u8; initial_memory_bytes];
    for (off, bytes) in module.preloaded_data() {
        let end = off + bytes.len();
        anyhow::ensure!(end <= initial_memory_bytes, "data segment out of bounds");
        init_bytes[*off..end].copy_from_slice(bytes);
    }
    let runtime_memory_end = if runtime_memory_limit_bytes == 0 {
        stack_pointer
            .context("runtime memory limit is 0, but global 0 (stack pointer) is missing")?
    } else {
        runtime_memory_limit_bytes
    };
    anyhow::ensure!(
        runtime_memory_limit_bytes <= MAX_ADDRESSABLE_MEMORY_BYTES,
        "runtime memory limit {} exceeds 16-bit address space limit {}",
        runtime_memory_limit_bytes,
        MAX_ADDRESSABLE_MEMORY_BYTES
    );
    if let Some(sp) = stack_pointer
        && sp > runtime_memory_end
    {
        eprintln!(
            "warning: global 0 stack pointer ({}) exceeds runtime memory limit ({} bytes)",
            sp, runtime_memory_end
        );
    }
    Ok((runtime_memory_end, init_bytes))
}

fn build_global_init(module: &IrModule) -> anyhow::Result<(Vec<Vec<u32>>, Vec<u32>)> {
    let mut map = Vec::with_capacity(module.globals().len());
    let mut out = Vec::new();
    for (i, g) in module.globals().iter().enumerate() {
        let base = out.len() as u32;
        match (g.content_type(), g.init()) {
            (wasmparser::ValType::I32, ConstInit::I32(v)) => {
                map.push(vec![base]);
                out.push(v as u32);
            }
            (wasmparser::ValType::I64, ConstInit::I64(v)) => {
                map.push(vec![base, base + 1]);
                out.push(v as u64 as u32);
                out.push(((v as u64) >> 32) as u32);
            }
            (ty, init) => {
                anyhow::bail!(
                    "global {} type/init mismatch in lower8: {:?} initialized with {:?}",
                    i,
                    ty,
                    init
                );
            }
        }
    }
    Ok((map, out))
}

struct Lower8Context<'a> {
    module: &'a IrModule,
    allocs: &'a [FuncAlloc],
    global_words: &'a [Vec<u32>],
    js_coprocessor: bool,
    memory_end: u32,
}

fn lower_word_lane32_op(
    b: &mut FuncBuilder,
    lhs: Word,
    rhs: Word,
    make_kind: impl Fn(Word, Word, u8) -> Inst8Kind,
) -> Word {
    b.emit_word_lanes(|lane| make_kind(lhs, rhs, lane))
}

fn lower_word_bytewise_op(
    b: &mut FuncBuilder,
    lhs: Word,
    rhs: Word,
    make_kind: impl Fn(Val8, Val8) -> Inst8Kind,
) -> Word {
    let dst = b.alloc_word();
    for (dst_lane, (lhs_lane, rhs_lane)) in dst
        .bytes()
        .into_iter()
        .zip(lhs.bytes().into_iter().zip(rhs.bytes()))
    {
        b.emit(Inst8::with_dst(dst_lane, make_kind(lhs_lane, rhs_lane)));
    }
    dst
}

fn lower_value_bytewise_op(
    b: &mut FuncBuilder,
    lhs: ValueWords,
    rhs: ValueWords,
    make_kind: impl Fn(Val8, Val8) -> Inst8Kind + Copy,
) -> ValueWords {
    let lo = lower_word_bytewise_op(b, lhs.lo, rhs.lo, make_kind);
    let hi = lower_word_bytewise_op(
        b,
        lhs.hi.expect("i64 lhs must have hi"),
        rhs.hi.expect("i64 rhs must have hi"),
        make_kind,
    );
    ValueWords::two(lo, hi)
}

fn lower_add32(b: &mut FuncBuilder, lhs: Word, rhs: Word) -> Word {
    lower_word_lane32_op(b, lhs, rhs, |lhs, rhs, lane| Inst8Kind::Add32Byte {
        lhs,
        rhs,
        lane,
    })
}

fn lower_sub32(b: &mut FuncBuilder, lhs: Word, rhs: Word) -> Word {
    lower_word_lane32_op(b, lhs, rhs, |lhs, rhs, lane| Inst8Kind::Sub32Byte {
        lhs,
        rhs,
        lane,
    })
}

fn lower_sub32_with_borrow(b: &mut FuncBuilder, lhs: Word, rhs: Word) -> (Word, Val8) {
    let dst = lower_sub32(b, lhs, rhs);
    let borrow = b.alloc_reg();
    b.emit(Inst8::with_dst(borrow, Inst8Kind::Sub32Borrow { lhs, rhs }));
    (dst, borrow)
}

fn select_word(b: &mut FuncBuilder, cond: Val8, if_true: Word, if_false: Word) -> Word {
    lower_word_bytewise_op(b, if_true, if_false, |t, f| Inst8Kind::Sel(cond, t, f))
}

fn select_value(
    b: &mut FuncBuilder,
    cond: Val8,
    if_true: ValueWords,
    if_false: ValueWords,
) -> ValueWords {
    let lo = select_word(b, cond, if_true.lo, if_false.lo);
    match (if_true.hi, if_false.hi) {
        (Some(true_hi), Some(false_hi)) => {
            ValueWords::two(lo, select_word(b, cond, true_hi, false_hi))
        }
        (None, None) => ValueWords::one(lo),
        _ => unreachable!("mismatched value widths in select_value"),
    }
}

fn emit_bool_chain(
    b: &mut FuncBuilder,
    vals: &[Val8],
    make_kind: impl Fn(BoolNary8) -> Inst8Kind,
) -> Val8 {
    let dst = b.alloc_reg();
    let op = BoolNary8::from_vals(vals).expect("bool op inputs should fit IR8 nary limit");
    b.emit(Inst8::with_dst(dst, make_kind(op)));
    dst
}

/// Byte-sized operands are narrowed to a byte compare by instsimplify.
fn cmp32_bit(b: &mut FuncBuilder, op: Cmp32Op, lhs: Word, rhs: Word, signed: bool) -> Val8 {
    let dst = b.alloc_reg();
    b.emit(Inst8::with_dst(
        dst,
        Inst8Kind::Cmp32 {
            op,
            lhs,
            rhs,
            signed,
        },
    ));
    dst
}

fn lower_eq32_bit(b: &mut FuncBuilder, lhs: Word, rhs: Word) -> Val8 {
    cmp32_bit(b, Cmp32Op::Eq, lhs, rhs, false)
}

fn lower_ltu32_bit(b: &mut FuncBuilder, lhs: Word, rhs: Word) -> Val8 {
    cmp32_bit(b, Cmp32Op::Lt, lhs, rhs, false)
}

fn negate_word(b: &mut FuncBuilder, w: Word) -> Word {
    let zero = Word::from_u32_imm(0);
    lower_sub32(b, zero, w)
}

fn lower_eq64_bit(b: &mut FuncBuilder, lhs: ValueWords, rhs: ValueWords) -> Val8 {
    let lo_eq = lower_eq32_bit(b, lhs.lo, rhs.lo);
    let hi_eq = lower_eq32_bit(
        b,
        lhs.hi.expect("i64 lhs must have hi"),
        rhs.hi.expect("i64 rhs must have hi"),
    );
    emit_bool_chain(b, &[lo_eq, hi_eq], Inst8Kind::BoolAnd)
}

fn lower_ltu64_bit(b: &mut FuncBuilder, lhs: ValueWords, rhs: ValueWords) -> Val8 {
    let lhs_hi = lhs.hi.expect("i64 lhs must have hi");
    let rhs_hi = rhs.hi.expect("i64 rhs must have hi");
    let hi_lt = lower_ltu32_bit(b, lhs_hi, rhs_hi);
    let hi_eq = lower_eq32_bit(b, lhs_hi, rhs_hi);
    let lo_lt = lower_ltu32_bit(b, lhs.lo, rhs.lo);
    let hi_eq_and_lo_lt = emit_bool_chain(b, &[hi_eq, lo_lt], Inst8Kind::BoolAnd);
    emit_bool_chain(b, &[hi_lt, hi_eq_and_lo_lt], Inst8Kind::BoolOr)
}

fn lower_add64(b: &mut FuncBuilder, lhs: ValueWords, rhs: ValueWords) -> ValueWords {
    let lo = lower_add32(b, lhs.lo, rhs.lo);
    let carry = lower_ltu32_bit(b, lo, lhs.lo);
    let hi_sum = lower_add32(
        b,
        lhs.hi.expect("i64 lhs must have hi"),
        rhs.hi.expect("i64 rhs must have hi"),
    );
    let hi = lower_add32(b, hi_sum, Word::narrow(carry));
    ValueWords::two(lo, hi)
}

fn lower_sub64_with_borrow(
    b: &mut FuncBuilder,
    lhs: ValueWords,
    rhs: ValueWords,
) -> (ValueWords, Val8) {
    let (lo, borrow0) = lower_sub32_with_borrow(b, lhs.lo, rhs.lo);
    let (hi_tmp, borrow1a) = lower_sub32_with_borrow(
        b,
        lhs.hi.expect("i64 lhs must have hi"),
        rhs.hi.expect("i64 rhs must have hi"),
    );
    let (hi, borrow1b) = lower_sub32_with_borrow(b, hi_tmp, Word::narrow(borrow0));
    let borrow = emit_bool_chain(b, &[borrow1a, borrow1b], Inst8Kind::BoolOr);
    (ValueWords::two(lo, hi), borrow)
}

fn lower_sub64(b: &mut FuncBuilder, lhs: ValueWords, rhs: ValueWords) -> ValueWords {
    lower_sub64_with_borrow(b, lhs, rhs).0
}

fn lower_eqz64(b: &mut FuncBuilder, value: ValueWords) -> Word {
    let zero = ValueWords::two(Word::from_u32_imm(0), Word::from_u32_imm(0));
    let bit = lower_eq64_bit(b, value, zero);
    bool_to_word(b, bit)
}

fn lower_extend_i32_to_i64(b: &mut FuncBuilder, value: Word, signed: bool) -> ValueWords {
    if signed {
        let fill = lower_load_fill_byte(b, value.bytes()[3], true);
        ValueWords::two(value, Word::with_fill(fill, fill))
    } else {
        ValueWords::two(value, Word::from_u32_imm(0))
    }
}

/// Sign-extends the low `check_byte + 1` bytes of an i64 to all 64 bits.
fn lower_sign_extend64_from_byte(
    b: &mut FuncBuilder,
    value: ValueWords,
    check_byte: usize,
) -> ValueWords {
    let lo_bytes = value.lo.bytes();
    let fill = lower_load_fill_byte(b, lo_bytes[check_byte], true);
    let lo = Word::new(
        lo_bytes[0],
        if check_byte < 1 { fill } else { lo_bytes[1] },
        if check_byte < 2 { fill } else { lo_bytes[2] },
        if check_byte < 3 { fill } else { lo_bytes[3] },
    );
    ValueWords::two(lo, Word::with_fill(fill, fill))
}

fn emit_zero_check_trap(b: &mut FuncBuilder, denom: Word) {
    let denom_zero = lower_eq32_bit(b, denom, Word::from_u32_imm(0));
    let trap_pc = b.alloc_block();
    let cont_pc = b.alloc_block();
    b.finish(Terminator8::Branch {
        cond: denom_zero,
        if_true: trap_pc,
        if_false: cont_pc,
    });
    b.switch_to(trap_pc);
    b.finish(Terminator8::Trap(TrapCode::DivisionByZero));
    b.switch_to(cont_pc);
}

/// A variable-divisor `div`/`rem`: the zero check, then one
/// [`Inst8Kind::DivRem32Byte`] per result lane.
fn lower_divrem_var(b: &mut FuncBuilder, op: BinOp, numer: Word, denom: Word) -> Word {
    let (signed, rem) = match op {
        BinOp::DivU => (false, false),
        BinOp::RemU => (false, true),
        BinOp::DivS => (true, false),
        BinOp::RemS => (true, true),
        _ => unreachable!("expected div/rem op, got {op:?}"),
    };
    emit_zero_check_trap(b, denom);
    // An unsigned remainder is below the divisor: lanes above the
    // divisor's highest possibly-nonzero byte are zero.
    let rem_lanes = denom
        .bytes()
        .iter()
        .rposition(|v| v.imm_value() != Some(0))
        .map_or(0, |i| i + 1);
    b.emit_word_lanes(|lane| {
        if rem && !signed && usize::from(lane) >= rem_lanes {
            Inst8Kind::Copy(Val8::imm(0))
        } else {
            Inst8Kind::DivRem32Byte {
                lhs: numer,
                rhs: denom,
                signed,
                rem,
                lane,
            }
        }
    })
}

fn shift_byte_const(b: &mut FuncBuilder, src: Val8, shift: u8, left: bool) -> Val8 {
    debug_assert!(shift <= 7);
    if shift == 0 {
        return src;
    }
    if let Some(imm) = src.imm_value() {
        return Val8::imm(if left {
            imm.wrapping_shl(u32::from(shift))
        } else {
            imm >> shift
        });
    }

    let dst = b.alloc_reg();
    let kind = if left {
        Inst8Kind::MulLo(src, Val8::imm(1u8 << shift))
    } else {
        Inst8Kind::MulHi(src, Val8::imm(1u8 << (8 - shift)))
    };
    b.emit(Inst8::with_dst(dst, kind));
    dst
}

fn or_bytes_const_fold(b: &mut FuncBuilder, lhs: Val8, rhs: Val8) -> Val8 {
    if let (Some(l), Some(r)) = (lhs.imm_value(), rhs.imm_value()) {
        return Val8::imm(l | r);
    }
    if let Val8::Imm(0) = lhs {
        return rhs;
    }
    if let Val8::Imm(0) = rhs {
        return lhs;
    }

    let dst = b.alloc_reg();
    b.emit(Inst8::with_dst(dst, Inst8Kind::Or8(lhs, rhs)));
    dst
}

fn lower_const_shift_u32(
    b: &mut FuncBuilder,
    lhs: Word,
    shift: u8,
    high_fill: Option<Val8>,
) -> Word {
    debug_assert!(shift <= 31);
    if shift == 0 {
        return lhs;
    }

    let src = lhs.bytes();
    let dst = b.alloc_word();
    let byte_shift = usize::from(shift / 8);
    let bit_shift = shift % 8;
    let is_left = high_fill.is_none();
    for (lane, dst_lane) in dst.bytes().into_iter().enumerate() {
        let get_src = |delta: usize| match high_fill {
            None => lane
                .checked_sub(byte_shift + delta)
                .map_or(Val8::imm(0), |idx| src[idx]),
            Some(fill) => src.get(lane + byte_shift + delta).copied().unwrap_or(fill),
        };
        let low_src = get_src(0);
        let out = if bit_shift == 0 {
            low_src
        } else {
            let shifted = shift_byte_const(b, low_src, bit_shift, is_left);
            let carry = shift_byte_const(b, get_src(1), 8 - bit_shift, !is_left);
            or_bytes_const_fold(b, shifted, carry)
        };
        b.emit(Inst8::with_dst(dst_lane, Inst8Kind::Copy(out)));
    }
    dst
}

fn lower_rotate_const_u32(b: &mut FuncBuilder, lhs: Word, rhs_const: u32, left: bool) -> Word {
    let shift = (rhs_const & 31) as u8;
    if shift == 0 {
        return lhs;
    }
    let (a, c) = if left {
        (
            lower_const_shift_u32(b, lhs, shift, None),
            lower_const_shift_u32(b, lhs, 32 - shift, Some(Val8::imm(0))),
        )
    } else {
        (
            lower_const_shift_u32(b, lhs, shift, Some(Val8::imm(0))),
            lower_const_shift_u32(b, lhs, 32 - shift, None),
        )
    };
    lower_word_bytewise_op(b, a, c, Inst8Kind::Or8)
}

fn lower_const_shift_or_rotate(b: &mut FuncBuilder, op: BinOp, lhs: Word, rhs_const: u32) -> Word {
    let shift = (rhs_const & 31) as u8;
    match op {
        BinOp::Shl => lower_const_shift_u32(b, lhs, shift, None),
        BinOp::ShrU => lower_const_shift_u32(b, lhs, shift, Some(Val8::imm(0))),
        BinOp::ShrS => {
            if shift == 0 {
                return lhs;
            }
            let high_fill = lower_load_fill_byte(b, lhs.b3, true);
            lower_const_shift_u32(b, lhs, shift, Some(high_fill))
        }
        BinOp::Rotl => lower_rotate_const_u32(b, lhs, rhs_const, true),
        BinOp::Rotr => lower_rotate_const_u32(b, lhs, rhs_const, false),
        _ => unreachable!("expected shift/rotate op, got {op:?}"),
    }
}

fn lower_divrem_const(
    b: &mut FuncBuilder,
    signed: bool,
    is_rem: bool,
    numer: Word,
    denom_u32: u32,
) -> Option<Word> {
    if denom_u32 == 0 {
        // Let runtime-trapping path handle divide-by-zero semantics.
        return None;
    }
    if denom_u32 == 1 {
        return Some(if is_rem { Word::from_u32_imm(0) } else { numer });
    }
    if signed && denom_u32 as i32 == -1 {
        return Some(if is_rem {
            Word::from_u32_imm(0)
        } else {
            negate_word(b, numer)
        });
    }
    if !signed && denom_u32.is_power_of_two() {
        return Some(if is_rem {
            let mask = Word::from_u32_imm(denom_u32 - 1);
            lower_word_bytewise_op(b, numer, mask, Inst8Kind::And8)
        } else {
            lower_const_shift_u32(
                b,
                numer,
                denom_u32.trailing_zeros() as u8,
                Some(Val8::imm(0)),
            )
        });
    }
    Some(lower_divrem_const_bytes(
        b, numer, denom_u32, signed, is_rem,
    ))
}

/// One [`Inst8Kind::DivRem32ConstByte`] per result lane, with lanes above
/// [`crate::ir8::divrem32_const_max`] folded to zero.
fn lower_divrem_const_bytes(
    b: &mut FuncBuilder,
    numer: Word,
    denom: u32,
    signed: bool,
    rem: bool,
) -> Word {
    let max_unsigned = crate::ir8::divrem32_const_max(denom, signed, rem);
    b.emit_word_lanes(|lane| {
        if max_unsigned >> (8 * lane) == 0 {
            Inst8Kind::Copy(Val8::imm(0))
        } else {
            Inst8Kind::DivRem32ConstByte {
                lhs: numer,
                denom,
                signed,
                rem,
                lane,
            }
        }
    })
}

/// Sign-extend from `check_byte` (0 for i8, 1 for i16): copies bytes 0..=check_byte,
/// fills the rest with the sign bit.
fn lower_sign_extend(b: &mut FuncBuilder, operand: Word, check_byte: usize) -> Word {
    let dst = b.alloc_word();
    let op_bytes = operand.bytes();
    let fill = lower_load_fill_byte(b, op_bytes[check_byte], true);
    for (i, dst_lane) in dst.bytes().into_iter().enumerate() {
        let src = if i <= check_byte { op_bytes[i] } else { fill };
        b.emit(Inst8::with_dst(dst_lane, Inst8Kind::Copy(src)));
    }
    dst
}

fn lower_builtin_call(b: &mut FuncBuilder, builtin: BuiltinId, args: Vec<Word>) -> Word {
    let callee_arg_vregs: Vec<Word> = args.iter().map(|_| b.alloc_word()).collect();
    let cont = b.alloc_block();
    b.finish(Terminator8::CallSetup {
        callee_entry: CallTarget::Builtin(builtin),
        cont,
        args,
        callee_arg_vregs,
    });
    b.switch_to(cont);
    let dst = b.alloc_word();
    b.copy_ret_to_word(dst);
    dst
}

fn lower_binary(b: &mut FuncBuilder, op: BinOp, lhs: Word, rhs: Word) -> anyhow::Result<Word> {
    Ok(match op {
        BinOp::Add => lower_add32(b, lhs, rhs),
        BinOp::Sub => lower_sub32(b, lhs, rhs),
        BinOp::And => lower_word_bytewise_op(b, lhs, rhs, Inst8Kind::And8),
        BinOp::Or => lower_word_bytewise_op(b, lhs, rhs, Inst8Kind::Or8),
        BinOp::Xor => lower_word_bytewise_op(b, lhs, rhs, Inst8Kind::Xor8),
        BinOp::Mul => lower_mul32(b, lhs, rhs),
        BinOp::DivU | BinOp::RemU | BinOp::DivS | BinOp::RemS => lower_divrem_var(b, op, lhs, rhs),
        BinOp::Shl | BinOp::ShrU | BinOp::ShrS | BinOp::Rotl | BinOp::Rotr => {
            if let Some(rhs_const) = rhs.imm_prefix(3) {
                lower_const_shift_or_rotate(b, op, lhs, rhs_const)
            } else {
                let builtin = match op {
                    BinOp::Shl => BuiltinId::Shl32,
                    BinOp::ShrU => BuiltinId::ShrU32,
                    BinOp::ShrS => BuiltinId::ShrS32,
                    BinOp::Rotl => BuiltinId::Rotl32,
                    BinOp::Rotr => BuiltinId::Rotr32,
                    _ => unreachable!("expected shift/rotate op, got {op:?}"),
                };
                lower_builtin_call(b, builtin, vec![lhs, rhs])
            }
        }
    })
}

fn lower_mul32(b: &mut FuncBuilder, lhs: Word, rhs: Word) -> Word {
    lower_word_lane32_op(b, lhs, rhs, |lhs, rhs, lane| Inst8Kind::Mul32Byte {
        lhs,
        rhs,
        lane,
    })
}

fn bool32(b: &mut FuncBuilder, val: Word) -> Val8 {
    cmp32_bit(b, Cmp32Op::Ne, val, Word::from_u32_imm(0), false)
}

fn bool_not(b: &mut FuncBuilder, bit: Val8) -> Val8 {
    let dst = b.alloc_reg();
    b.emit(Inst8::with_dst(dst, Inst8Kind::BoolNot(bit)));
    dst
}

fn bool_to_word(_b: &mut FuncBuilder, bit: Val8) -> Word {
    Word::narrow(bit)
}

fn lower_compare(b: &mut FuncBuilder, op: RelOp, lhs: Word, rhs: Word) -> anyhow::Result<Word> {
    // Every relation is one word comparison: `>` / `<=` swap the operands.
    let (cmp, l, r, signed) = match op {
        RelOp::Eq => (Cmp32Op::Eq, lhs, rhs, false),
        RelOp::Ne => (Cmp32Op::Ne, lhs, rhs, false),
        RelOp::LtU => (Cmp32Op::Lt, lhs, rhs, false),
        RelOp::GtU => (Cmp32Op::Lt, rhs, lhs, false),
        RelOp::LeU => (Cmp32Op::Ge, rhs, lhs, false),
        RelOp::GeU => (Cmp32Op::Ge, lhs, rhs, false),
        RelOp::LtS => (Cmp32Op::Lt, lhs, rhs, true),
        RelOp::GtS => (Cmp32Op::Lt, rhs, lhs, true),
        RelOp::LeS => (Cmp32Op::Ge, rhs, lhs, true),
        RelOp::GeS => (Cmp32Op::Ge, lhs, rhs, true),
    };
    let bit = cmp32_bit(b, cmp, l, r, signed);
    Ok(bool_to_word(b, bit))
}

fn lower_unary(b: &mut FuncBuilder, op: UnOp, operand: Word) -> anyhow::Result<Word> {
    Ok(match op {
        UnOp::Eqz => {
            // eqz(a) = (a == 0)
            let bit = lower_eq32_bit(b, operand, Word::from_u32_imm(0));
            bool_to_word(b, bit)
        }
        UnOp::Extend8S => lower_sign_extend(b, operand, 0),
        UnOp::Extend16S => lower_sign_extend(b, operand, 1),
        UnOp::Clz => lower_builtin_call(b, BuiltinId::Clz32, vec![operand]),
        UnOp::Ctz => lower_builtin_call(b, BuiltinId::Ctz32, vec![operand]),
        UnOp::Popcnt => lower_builtin_call(b, BuiltinId::Popcnt32, vec![operand]),
        UnOp::Extend32S | UnOp::WrapI64 | UnOp::ExtendI32S | UnOp::ExtendI32U => {
            unreachable!("i64 unary ops are handled before lower_unary dispatch");
        }
    })
}

fn lower_terminator(
    b: &mut FuncBuilder,
    module: &IrModule,
    term: &Terminator,
    allocs: &[FuncAlloc],
) -> anyhow::Result<()> {
    match term {
        Terminator::Goto(target) => {
            b.finish(Terminator8::Goto(b.pc_of(*target)));
        }
        Terminator::Branch {
            cond,
            if_true,
            if_false,
        } => {
            let cv = b.get_word(*cond);
            let cond_bit = bool32(b, cv);
            b.finish(Terminator8::Branch {
                cond: cond_bit,
                if_true: b.pc_of(*if_true),
                if_false: b.pc_of(*if_false),
            });
        }
        Terminator::Switch {
            index,
            targets,
            default,
        } => {
            let iv = b.get_word(*index);
            b.finish(Terminator8::Switch {
                index: iv.b0,
                targets: targets.iter().map(|t| b.pc_of(*t)).collect(),
                default: b.pc_of(*default),
            });
        }
        Terminator::TailCall { func, args } => {
            if b.is_entry {
                anyhow::bail!("entry function '_start' must not contain tail_call terminators");
            }
            let t8 = calls::lower_tail_call(b, *func, args, allocs)?;
            b.finish(t8);
        }
        Terminator::TailCallIndirect {
            type_index,
            table_index,
            index,
            args,
        } => {
            if b.is_entry {
                anyhow::bail!(
                    "entry function '_start' must not contain tail_call_indirect terminators"
                );
            }
            calls::lower_tail_call_indirect(
                b,
                module,
                calls::IndirectSpec {
                    type_index: *type_index,
                    table_index: *table_index,
                    index: *index,
                    args,
                },
                allocs,
            )?;
        }
        Terminator::Return(val_ref) => {
            let val = val_ref.map(|r| b.get_value(r));
            if b.is_entry {
                b.finish(Terminator8::Exit { val });
            } else {
                calls::emit_non_main_return_sequence(b, val);
            }
        }
        Terminator::Unreachable => {
            b.finish(Terminator8::Trap(TrapCode::Unreachable));
        }
        Terminator::UncaughtExit => {
            if b.is_entry {
                b.finish(Terminator8::Trap(TrapCode::UncaughtException));
            } else {
                calls::emit_non_main_return_sequence(b, None);
            }
        }
    };
    Ok(())
}

#[cfg(test)]
pub fn lower8_module(module: &IrModule, memory_bytes_cap: u32) -> anyhow::Result<Ir8Program> {
    lower8_module_with_config(module, memory_bytes_cap, Lower8Config::default())
}

pub fn lower8_module_with_config(
    module: &IrModule,
    memory_bytes_cap: u32,
    config: Lower8Config,
) -> anyhow::Result<Ir8Program> {
    let total_func_slots = module.bodies().len();
    let max_func_slots = usize::from(u16::MAX) + 1;
    anyhow::ensure!(
        total_func_slots <= max_func_slots,
        "module needs {} function PC slot(s), but only {} fit in the u16 PC space",
        total_func_slots,
        max_func_slots,
    );

    let entry_func_id = module.entry_export().context("no '_start' export")? as usize;
    let (global_words, global_init) = build_global_init(module)?;
    let stack_pointer = global_init.first().copied();
    let (memory_end, init_bytes) = build_memory_layout(module, memory_bytes_cap, stack_pointer)?;
    let (allocs, mut vreg_counter) = prealloc_locals(module);

    let mut func_blocks: Vec<Vec<BasicBlock8>> = Vec::with_capacity(module.bodies().len() + 4);
    let mut func_entries: Vec<Pc> = Vec::with_capacity(module.bodies().len() + 4);
    let mut func_num_locals: Vec<u32> = Vec::with_capacity(module.bodies().len() + 4);
    let lower_ctx = Lower8Context {
        module,
        allocs: &allocs,
        global_words: &global_words,
        js_coprocessor: config.js_coprocessor,
        memory_end,
    };

    let mut next_blk_pc = total_func_slots as u32;
    for (func_id, body) in module.bodies().iter().enumerate() {
        let is_entry = func_id == entry_func_id;
        let local_vregs = allocs[func_id].local_vregs.clone();

        let (blocks, entry_pc, num_locals, new_counter, new_blk_pc) = lower_function(
            &lower_ctx,
            body.as_ref(),
            func_id as u32,
            is_entry,
            local_vregs,
            vreg_counter,
            next_blk_pc,
        )?;

        vreg_counter = new_counter;
        next_blk_pc = new_blk_pc;
        func_blocks.push(blocks);
        func_entries.push(entry_pc);
        func_num_locals.push(num_locals);
    }

    Ok(Ir8Program {
        entry_func: entry_func_id as u32,
        num_vregs: vreg_counter,
        func_blocks,
        func_entries,
        func_num_locals,
        cycles: Vec::new(),
        memory_end,
        init_bytes,
        global_init,
    })
}

fn lower_function(
    ctx: &Lower8Context<'_>,
    body: Option<&IrFuncBody>,
    func_id: u32,
    is_entry: bool,
    local_vregs: Vec<ValueWords>,
    vreg_start: u16,
    next_blk_pc: u32,
) -> anyhow::Result<(Vec<BasicBlock8>, Pc, u32, u16, u32)> {
    let body = match body {
        Some(b) => b,
        None => {
            return Ok((Vec::new(), Pc::new(0), 0, vreg_start, next_blk_pc));
        }
    };

    let num_locals = local_vregs
        .iter()
        .map(|value| u32::from(value.word_count()))
        .sum();
    let mut b = FuncBuilder::new(func_id, is_entry, vreg_start, local_vregs, next_blk_pc);

    let live_after_by_block = compute_live_after_by_block(body);
    let local_live_after_by_block = compute_local_live_after_by_block(body);

    for ir_block in body.blocks() {
        let pc = b.alloc_block();
        b.block_pc_map.insert(ir_block.id, pc);
    }

    for (block_idx, ir_block) in body.blocks().iter().enumerate() {
        let blk_pc = b.block_pc_map[&ir_block.id];
        b.switch_to(blk_pc);

        let ref_base = BasicBlock::ref_base(body.blocks(), block_idx);
        for (i, inst) in ir_block.insts.iter().enumerate() {
            ops::lower_inst(
                &mut b,
                ctx,
                inst,
                ref_base + i,
                &live_after_by_block[block_idx][i],
                &local_live_after_by_block[block_idx][i],
            )?;
        }

        lower_terminator(&mut b, ctx.module, &ir_block.terminator, ctx.allocs)?;
    }

    let vreg_end = b.vreg_counter;
    let blk_pc_end = b.next_blk_pc;
    Ok((
        b.blocks,
        Pc::new(func_id as u16),
        num_locals,
        vreg_end,
        blk_pc_end,
    ))
}

#[cfg(test)]
mod tests {
    use super::*;
    use wasmparser::{RefType, ValType};

    const fn bid(value: usize) -> BlockId {
        BlockId(value)
    }

    const fn r(value: usize) -> IrNode {
        IrNode(value)
    }

    fn mk_sig(params: &[ValType], results: &[ValType]) -> crate::module::FuncType {
        crate::module::FuncType::new(params.into(), results.into())
    }

    fn mk_body(locals: Vec<ValType>, blk: BasicBlock) -> Option<crate::module::IrFuncBody> {
        Some(crate::module::IrFuncBody::new(locals, bid(0), vec![blk]))
    }

    fn bb(insts: Vec<Inst>, terminator: Terminator) -> BasicBlock {
        BasicBlock {
            id: bid(0),
            insts,
            terminator,
        }
    }

    fn ret(idx: usize) -> Terminator {
        Terminator::Return(Some(r(idx)))
    }

    fn bin(op: BinOp, lhs: usize, rhs: usize) -> Inst {
        Inst::Binary {
            op,
            ty: ValType::I32,
            lhs: r(lhs),
            rhs: r(rhs),
        }
    }

    fn ld(size: u8, signed: bool, offset: u32, addr: usize) -> Inst {
        Inst::Load {
            ty: ValType::I32,
            size,
            signed,
            offset,
            addr: r(addr),
        }
    }

    fn st(size: u8, offset: u32, addr: usize, val: usize) -> Inst {
        Inst::Store {
            ty: ValType::I32,
            size,
            offset,
            addr: r(addr),
            val: r(val),
        }
    }

    fn cind(type_index: u32, table_index: u32, index: usize, args: &[usize]) -> Inst {
        Inst::CallIndirect {
            type_index,
            table_index,
            index: r(index),
            args: args.iter().copied().map(r).collect(),
        }
    }

    fn tcind(type_index: u32, table_index: u32, index: usize, args: &[usize]) -> Terminator {
        Terminator::TailCallIndirect {
            type_index,
            table_index,
            index: r(index),
            args: args.iter().copied().map(r).collect(),
        }
    }

    fn set_ir_functions(
        module: &mut IrModule,
        funcs: Vec<(crate::module::FuncType, Option<crate::module::IrFuncBody>)>,
    ) {
        *module.functions_mut() = funcs.iter().map(|(sig, _)| sig.clone()).collect();
        *module.bodies_mut() = funcs.into_iter().map(|(_, body)| body).collect();
    }

    fn mk_module_with(f: impl FnOnce(&mut IrModule)) -> IrModule {
        let mut module = IrModule::new(crate::module::ModuleInfo::default(), vec![]);
        module.set_num_pages(1);
        f(&mut module);
        module
    }

    fn mk_single_main_module(main_block: BasicBlock) -> IrModule {
        mk_module_with(|m| {
            m.set_entry_export(Some(0));
            set_ir_functions(
                m,
                vec![(mk_sig(&[], &[ValType::I32]), mk_body(vec![], main_block))],
            );
        })
    }

    fn mk_indirect_module(
        types: Vec<crate::module::FuncType>,
        table: Option<Vec<Option<u32>>>,
        entry: u32,
        funcs: Vec<(crate::module::FuncType, Option<crate::module::IrFuncBody>)>,
    ) -> IrModule {
        mk_module_with(|m| {
            m.set_entry_export(Some(entry));
            *m.types_mut() = types;
            if let Some(entries) = table {
                *m.tables_mut() = vec![crate::module::TableInfo::new(RefType::FUNCREF, entries)];
            }
            set_ir_functions(m, funcs);
        })
    }

    fn mk_trivial_main_block() -> BasicBlock {
        bb(vec![Inst::I32Const(0)], ret(0))
    }

    fn lower_ok(module: &IrModule) -> Ir8Program {
        lower8_module(module, 65536).expect("lower8_module should succeed")
    }

    fn find_main_return_word(blocks: &[BasicBlock8]) -> Word {
        blocks
            .iter()
            .find_map(|bb| match bb.terminator {
                Terminator8::Exit { val: Some(v) } => Some(v.lo),
                _ => None,
            })
            .expect("expected main function exit value")
    }

    fn find_inst_def_kind(blocks: &[BasicBlock8], reg: Val8) -> &Inst8Kind {
        blocks
            .iter()
            .flat_map(|bb| bb.insts.iter())
            .find_map(|inst| (inst.dst == Some(reg)).then_some(&inst.kind))
            .unwrap_or_else(|| panic!("missing definition for v{}", reg.expect_vreg()))
    }

    fn count_builtin_calls(blocks: &[BasicBlock8], builtin: BuiltinId) -> usize {
        blocks
            .iter()
            .filter(|bb| {
                matches!(
                    bb.terminator,
                    Terminator8::CallSetup {
                        callee_entry: CallTarget::Builtin(id),
                        ..
                    } if id == builtin
                )
            })
            .count()
    }

    fn collect_mem_ops(blocks: &[BasicBlock8], is_store: bool) -> Vec<(u32, u8)> {
        blocks
            .iter()
            .flat_map(|bb| bb.insts.iter())
            .filter_map(|inst| match (is_store, inst.kind) {
                (false, Inst8Kind::LoadMem { base, lane, .. }) => Some((base, lane)),
                (true, Inst8Kind::StoreMem { base, lane, .. }) => Some((base, lane)),
                _ => None,
            })
            .collect()
    }

    fn assert_lower8_error_contains(module: &IrModule, memory_bytes_cap: u32, expected: &str) {
        let err = lower8_module(module, memory_bytes_cap)
            .err()
            .expect("expected lower8_module to fail");
        let msg = format!("{err:#}");
        assert!(
            msg.contains(expected),
            "expected error containing {expected:?}, got: {msg}"
        );
    }

    fn assert_sign_fill_from_ge80(blocks: &[BasicBlock8], fill: Val8, expected_src: Val8) {
        assert!(
            !fill.is_imm(),
            "sign-fill should be a computed vreg, got {fill:?}"
        );
        let is_neg = match find_inst_def_kind(blocks, fill) {
            Inst8Kind::Sub(zero, is_neg) if zero.imm_value() == Some(0) => *is_neg,
            other => panic!(
                "expected sign fill to come from subtracting a boolean from zero, got {other:?}"
            ),
        };
        assert!(
            matches!(find_inst_def_kind(blocks, is_neg), Inst8Kind::GeU(src, thresh) if *src == expected_src && thresh.imm_value() == Some(0x80)),
            "expected sign fill to test the high bit with >= 0x80"
        );
    }

    fn assert_no_cs_ops(blocks: &[BasicBlock8], msg: &str) {
        assert!(
            blocks
                .iter()
                .flat_map(|bb| bb.insts.iter())
                .all(|inst| !matches!(
                    inst.kind,
                    Inst8Kind::CsStore { .. }
                        | Inst8Kind::CsLoad { .. }
                        | Inst8Kind::CsStorePc { .. }
                        | Inst8Kind::CsLoadPc { .. }
                        | Inst8Kind::CsAlloc(_)
                        | Inst8Kind::CsFree(_)
                )),
            "{msg}"
        );
    }

    #[test]
    fn lower8_supports_more_than_66_functions_with_dense_pcs() {
        let sig = mk_sig(&[], &[ValType::I32]);
        let b = mk_body(vec![], mk_trivial_main_block());
        let module = mk_module_with(|m| {
            m.set_entry_export(Some(0));
            set_ir_functions(m, (0..100).map(|_| (sig.clone(), b.clone())).collect());
        });
        let mut program = lower8_module(&module, 65536).expect("100 functions should lower");
        assert_eq!(program.func_entries.len(), 100);
        crate::schedule::schedule(&mut program).expect("100 functions should schedule");
        assert!(program.cycles.len() >= 100);
        assert!(
            program
                .cycles
                .iter()
                .enumerate()
                .all(|(i, c)| c.pc.index() == i as u16)
        );
        assert_eq!(program.func_entries[0], Pc::new(0));
        assert!(program.func_entries[99].index() < program.cycles.len() as u16);
    }

    #[test]
    fn lower8_memory_end_uses_explicit_memory_cap() {
        let mut module = mk_single_main_module(mk_trivial_main_block());
        module.globals_mut().push(crate::module::GlobalInfo::new(
            ValType::I32,
            crate::module::ConstInit::I32(4096),
        ));
        let program = lower8_module(&module, 2048).expect("lower8_module should succeed");
        assert_eq!(program.memory_end, 2048);
    }

    #[test]
    fn lower8_memory_end_uses_global0_when_memory_cap_is_zero() {
        let mut module = mk_single_main_module(mk_trivial_main_block());
        module.globals_mut().push(crate::module::GlobalInfo::new(
            ValType::I32,
            crate::module::ConstInit::I32(4096),
        ));
        let program = lower8_module(&module, 0).expect("lower8_module should succeed");
        assert_eq!(program.memory_end, 4096);
    }

    #[test]
    fn lower8_zero_memory_cap_requires_global0_stack_pointer() {
        let module = mk_single_main_module(mk_trivial_main_block());
        assert_lower8_error_contains(
            &module,
            0,
            "runtime memory limit is 0, but global 0 (stack pointer) is missing",
        );
    }

    #[test]
    fn lower8_reject_memory_cap_above_address_space_limit() {
        let module = mk_single_main_module(mk_trivial_main_block());
        assert_lower8_error_contains(
            &module,
            crate::constants::MAX_ADDRESSABLE_MEMORY_BYTES + 1,
            &format!(
                "runtime memory limit {} exceeds",
                crate::constants::MAX_ADDRESSABLE_MEMORY_BYTES + 1
            ),
        );
    }

    #[test]
    fn lower8_reject_memory_larger_than_addressing_limit() {
        let mut module = mk_single_main_module(mk_trivial_main_block());
        module.set_num_pages(
            u64::from(crate::constants::MAX_ADDRESSABLE_MEMORY_BYTES / 65536) + 1,
        );
        assert_lower8_error_contains(
            &module,
            crate::constants::MAX_ADDRESSABLE_MEMORY_BYTES,
            "linear memory too large",
        );
    }

    #[test]
    fn lower8_reject_out_of_bounds_data_segment() {
        let mut module = mk_single_main_module(mk_trivial_main_block());
        module.preloaded_data_mut().push((65535, vec![0xaa, 0xbb]));
        assert_lower8_error_contains(&module, 65536, "data segment out of bounds");
    }

    #[test]
    fn lower8_reject_non_i32_global_type() {
        let mut module = mk_single_main_module(mk_trivial_main_block());
        module.globals_mut().push(crate::module::GlobalInfo::new(
            ValType::I64,
            crate::module::ConstInit::I32(0),
        ));
        assert_lower8_error_contains(&module, 65536, "global 0 type/init mismatch");
    }

    #[test]
    fn lower8_reject_out_of_range_word_mem_offset() {
        let module = mk_single_main_module(bb(
            vec![Inst::I32Const(0), ld(32, false, 0x1234_5678, 0)],
            ret(1),
        ));
        assert_lower8_error_contains(
            &module,
            65536,
            "load offset 0x12345678 exceeds addressable memory space",
        );
    }

    #[test]
    fn lower8_reject_out_of_range_halfword_mem_offset() {
        let module = mk_single_main_module(bb(
            vec![
                Inst::I32Const(0),
                Inst::I32Const(0),
                st(
                    16,
                    crate::constants::MAX_ADDRESSABLE_MEMORY_BYTES - 1,
                    0,
                    1,
                ),
            ],
            ret(0),
        ));
        assert_lower8_error_contains(
            &module,
            crate::constants::MAX_ADDRESSABLE_MEMORY_BYTES,
            "exceeds addressable memory space for 2-byte access",
        );
    }

    #[test]
    fn lower8_reject_legacy_one_byte_load_width_alias() {
        let module = mk_single_main_module(bb(vec![Inst::I32Const(0), ld(1, false, 0, 0)], ret(1)));
        assert_lower8_error_contains(
            &module,
            65536,
            "load memory width 1 is unsupported (expected 8/16/32/64 bits)",
        );
    }

    #[test]
    fn lower8_reject_legacy_four_byte_store_width_alias() {
        let module = mk_single_main_module(bb(
            vec![Inst::I32Const(0), Inst::I32Const(0), st(4, 0, 0, 1)],
            ret(0),
        ));
        assert_lower8_error_contains(
            &module,
            65536,
            "store memory width 4 is unsupported (expected 8/16/32/64 bits)",
        );
    }

    #[test]
    fn lower8_variable_divrem_lowers_inline_with_trap_path() {
        let module = mk_single_main_module(bb(
            vec![
                Inst::I32Const(100),
                Inst::Getchar { blocking: true },
                bin(BinOp::DivU, 0, 1),
                bin(BinOp::RemU, 0, 1),
                bin(BinOp::DivS, 0, 1),
                bin(BinOp::RemS, 0, 1),
                bin(BinOp::Add, 2, 3),
                bin(BinOp::Add, 4, 5),
                bin(BinOp::Add, 6, 7),
            ],
            ret(8),
        ));

        let program = lower_ok(&module);
        assert_eq!(program.func_blocks.len(), 1, "no helper functions");
        let main_blocks = &program.func_blocks[0];
        assert!(
            !main_blocks
                .iter()
                .any(|b| matches!(b.terminator, Terminator8::CallSetup { .. })),
            "variable div/rem lowers inline"
        );
        let traps = main_blocks
            .iter()
            .filter(|b| matches!(b.terminator, Terminator8::Trap(TrapCode::DivisionByZero)))
            .count();
        assert_eq!(traps, 4, "each div/rem keeps its divide-by-zero trap");
        let lanes = |want_signed: bool, want_rem: bool| -> Vec<u8> {
            main_blocks
                .iter()
                .flat_map(|b| &b.insts)
                .filter_map(|inst| match inst.kind {
                    Inst8Kind::DivRem32Byte {
                        signed, rem, lane, ..
                    } if signed == want_signed && rem == want_rem => Some(lane),
                    _ => None,
                })
                .collect()
        };
        assert_eq!(lanes(false, false), [0, 1, 2, 3]);
        assert_eq!(lanes(true, false), [0, 1, 2, 3]);
        assert_eq!(lanes(true, true), [0, 1, 2, 3]);
        assert_eq!(lanes(false, true), [0]);
    }

    #[test]
    fn lower8_variable_divrem_uses_js_coprocessor_builtins_when_enabled() {
        let module = mk_single_main_module(bb(
            vec![
                Inst::Getchar { blocking: true },
                Inst::Getchar { blocking: true },
                bin(BinOp::DivU, 0, 1),
                bin(BinOp::RemU, 0, 1),
            ],
            ret(3),
        ));

        let program = lower8_module_with_config(
            &module,
            65536,
            Lower8Config {
                js_coprocessor: true,
            },
        )
        .expect("lower8_module_with_config should succeed");
        assert_eq!(
            program.func_blocks.len(),
            1,
            "js coprocessor mode should not append div/rem helper functions"
        );
        let main_blocks = &program.func_blocks[0];
        assert_eq!(count_builtin_calls(main_blocks, BuiltinId::DivU32), 1);
        assert_eq!(count_builtin_calls(main_blocks, BuiltinId::RemU32), 1);
    }

    #[test]
    fn lower8_const_nontrivial_divrem_lowers_inline() {
        let module = mk_single_main_module(bb(
            vec![
                Inst::Getchar { blocking: true },
                Inst::I32Const(10),
                bin(BinOp::DivU, 0, 1),
                bin(BinOp::RemS, 0, 1),
                bin(BinOp::Add, 2, 3),
            ],
            ret(4),
        ));

        for js_coprocessor in [false, true] {
            let program =
                lower8_module_with_config(&module, 65536, Lower8Config { js_coprocessor })
                    .expect("lower8_module_with_config should succeed");
            let main_blocks = &program.func_blocks[0];
            assert!(
                !main_blocks
                    .iter()
                    .any(|b| matches!(b.terminator, Terminator8::CallSetup { .. })),
                "constant div/rem should not call a helper or builtin"
            );
            assert!(
                program.func_blocks[1..].iter().all(|b| b.is_empty()),
                "no div/rem helper should be emitted"
            );
            let kinds: Vec<_> = main_blocks
                .iter()
                .flat_map(|b| &b.insts)
                .filter_map(|inst| match inst.kind {
                    Inst8Kind::DivRem32ConstByte {
                        denom,
                        signed,
                        rem,
                        lane,
                        ..
                    } => Some((denom, signed, rem, lane)),
                    _ => None,
                })
                .collect();
            for lane in 0..4 {
                assert!(kinds.contains(&(10, false, false, lane)));
                assert!(kinds.contains(&(10, true, true, lane)));
            }
        }
    }

    #[test]
    fn lower8_const_divrem_folds_known_zero_lanes() {
        let module = mk_single_main_module(bb(
            vec![
                Inst::Getchar { blocking: true },
                Inst::I32Const(0x0100_0001),
                bin(BinOp::DivU, 0, 1),
            ],
            ret(2),
        ));
        let program = lower_ok(&module);
        let lanes: Vec<u8> = program.func_blocks[0]
            .iter()
            .flat_map(|b| &b.insts)
            .filter_map(|inst| match inst.kind {
                Inst8Kind::DivRem32ConstByte { lane, .. } => Some(lane),
                _ => None,
            })
            .collect();
        assert_eq!(lanes, vec![0]);
    }

    #[test]
    fn divrem32_const_byte_matches_wasm_semantics() {
        use crate::ir8::divrem32_const_byte;
        let check = |a: u32, d: u32| {
            let lanes = |signed, rem| {
                u32::from_le_bytes(std::array::from_fn(|l| {
                    divrem32_const_byte(a, d, signed, rem, l as u8)
                }))
            };
            assert_eq!(lanes(false, false), a / d);
            assert_eq!(lanes(false, true), a % d);
            assert_eq!(lanes(true, false), ((a as i32) / (d as i32)) as u32);
            assert_eq!(lanes(true, true), ((a as i32) % (d as i32)) as u32);
        };
        for a in [0, 1, 9, 10, 255, 256, 0x7fff_ffff, 0x8000_0000, u32::MAX] {
            for d in [3, 7, 10, 624, 0xffff_fff6, 0x8000_0000] {
                check(a, d);
            }
        }
    }

    fn shift_rotate_insts(second: Inst) -> BasicBlock {
        bb(
            vec![
                Inst::Getchar { blocking: true },
                second,
                bin(BinOp::Shl, 0, 1),
                bin(BinOp::ShrU, 0, 1),
                bin(BinOp::ShrS, 0, 1),
                bin(BinOp::Rotl, 0, 1),
                bin(BinOp::Rotr, 0, 1),
            ],
            ret(6),
        )
    }

    const SHIFT_BUILTINS: [BuiltinId; 5] = [
        BuiltinId::Shl32,
        BuiltinId::ShrU32,
        BuiltinId::ShrS32,
        BuiltinId::Rotl32,
        BuiltinId::Rotr32,
    ];

    #[test]
    fn lower8_const_shift_rotate_inlines_without_builtin_calls() {
        let program = lower_ok(&mk_single_main_module(shift_rotate_insts(Inst::I32Const(
            5,
        ))));
        for builtin in SHIFT_BUILTINS {
            assert_eq!(
                count_builtin_calls(&program.func_blocks[0], builtin),
                0,
                "constant shifts/rotates should not call {}",
                builtin.name()
            );
        }
    }

    #[test]
    fn lower8_variable_shift_rotate_still_calls_builtins() {
        let program = lower_ok(&mk_single_main_module(shift_rotate_insts(Inst::Getchar {
            blocking: true,
        })));
        for builtin in SHIFT_BUILTINS {
            assert_eq!(count_builtin_calls(&program.func_blocks[0], builtin), 1);
        }
    }

    #[test]
    fn lower8_pow2_divu_constant_uses_inline_shift_path() {
        let module = mk_single_main_module(bb(
            vec![
                Inst::Getchar { blocking: true },
                Inst::I32Const(8),
                bin(BinOp::DivU, 0, 1),
            ],
            ret(2),
        ));
        let program = lower_ok(&module);
        assert!(
            !program.func_blocks[0]
                .iter()
                .any(|b| matches!(b.terminator, Terminator8::CallSetup { .. })),
            "div_u by a power-of-two constant should inline without call_setup"
        );
    }

    #[test]
    fn lower8_load8_s_sign_extends_to_word() {
        let program = lower_ok(&mk_single_main_module(bb(
            vec![Inst::I32Const(0), ld(8, true, 5, 0)],
            ret(1),
        )));
        let blocks = &program.func_blocks[0];
        let ret = find_main_return_word(blocks);
        assert_eq!(
            collect_mem_ops(blocks, false),
            vec![(5, 0)],
            "load8_s should load only one byte"
        );
        assert_eq!(ret.b1, ret.b2, "sign-fill lanes should share the same byte");
        assert_eq!(ret.b1, ret.b3);
        assert_sign_fill_from_ge80(blocks, ret.b1, ret.b0);
    }

    #[test]
    fn lower8_load16_s_sign_extends_to_word() {
        let program = lower_ok(&mk_single_main_module(bb(
            vec![Inst::I32Const(0), ld(16, true, 6, 0)],
            ret(1),
        )));
        let blocks = &program.func_blocks[0];
        let ret = find_main_return_word(blocks);
        assert_eq!(
            collect_mem_ops(blocks, false),
            vec![(6, 0), (6, 1)],
            "load16_s should load exactly two bytes"
        );
        assert_eq!(ret.b2, ret.b3, "sign-fill lanes should share the same byte");
        assert_sign_fill_from_ge80(blocks, ret.b2, ret.b1);
    }

    #[test]
    fn lower8_load16_u_zero_extends_to_word() {
        let program = lower_ok(&mk_single_main_module(bb(
            vec![Inst::I32Const(0), ld(16, false, 6, 0)],
            ret(1),
        )));
        let blocks = &program.func_blocks[0];
        let ret = find_main_return_word(blocks);
        assert_eq!(
            collect_mem_ops(blocks, false),
            vec![(6, 0), (6, 1)],
            "load16_u should load two bytes"
        );
        assert_eq!(ret.b2, Val8::imm(0), "load16_u b2 should be immediate zero");
        assert_eq!(ret.b3, Val8::imm(0), "load16_u b3 should be immediate zero");
    }

    #[test]
    fn lower8_store16_writes_two_bytes() {
        let program = lower_ok(&mk_single_main_module(bb(
            vec![
                Inst::I32Const(0),
                Inst::I32Const(0x1122_3344),
                st(16, 9, 0, 1),
            ],
            ret(0),
        )));
        let mut stores = collect_mem_ops(&program.func_blocks[0], true);
        stores.sort_unstable();
        assert_eq!(stores, vec![(9, 0), (9, 1)]);
    }

    #[test]
    fn lower8_table_size_returns_table_entry_count() {
        let mut module = mk_single_main_module(bb(vec![Inst::TableSize(0)], ret(0)));
        module.tables_mut().push(crate::module::TableInfo::new(
            RefType::FUNCREF,
            vec![None, None, Some(0)],
        ));
        let program = lower_ok(&module);
        assert_eq!(
            find_main_return_word(&program.func_blocks[0]),
            Word::from_u32_imm(3),
            "table.size should lower to the table's entry count"
        );
    }

    #[test]
    fn lower8_table_size_rejects_missing_table() {
        let module = mk_single_main_module(bb(vec![Inst::TableSize(1)], ret(0)));
        assert_lower8_error_contains(
            &module,
            65536,
            "table.size references table 1 which does not exist",
        );
    }

    #[test]
    fn lower8_call_spills_live_non_local_address_word() {
        let fib_block = bb(
            vec![
                Inst::LocalGet(0),
                Inst::I32Const(4),
                bin(BinOp::Mul, 0, 1),
                Inst::I32Const(16),
                bin(BinOp::Add, 3, 2),
                Inst::I32Const(1),
                bin(BinOp::Sub, 0, 5),
                Inst::Call {
                    func: 0,
                    args: vec![r(6)],
                },
                Inst::I32Const(2),
                bin(BinOp::Sub, 0, 8),
                Inst::Call {
                    func: 0,
                    args: vec![r(9)],
                },
                bin(BinOp::Add, 7, 10),
                st(32, 0, 4, 11),
            ],
            ret(11),
        );
        let main_block = bb(
            vec![
                Inst::I32Const(8),
                Inst::Call {
                    func: 0,
                    args: vec![r(0)],
                },
            ],
            ret(1),
        );
        let module = mk_indirect_module(
            vec![],
            None,
            1,
            vec![
                (
                    mk_sig(&[ValType::I32], &[ValType::I32]),
                    mk_body(vec![ValType::I32], fib_block),
                ),
                (mk_sig(&[], &[ValType::I32]), mk_body(vec![], main_block)),
            ],
        );

        let program = lower_ok(&module);
        let fib_blocks = &program.func_blocks[0];
        let addr = fib_blocks
            .iter()
            .flat_map(|b| &b.insts)
            .find_map(|inst| match inst.kind {
                Inst8Kind::StoreMem { base: 0, addr, .. } => Some(addr),
                _ => None,
            })
            .expect("expected lowered memo store");

        let spill_base = 4u16;
        let (mut lo_spilled, mut hi_spilled, mut lo_restored, mut hi_restored) =
            (false, false, false, false);
        for inst in fib_blocks.iter().flat_map(|b| &b.insts) {
            match &inst.kind {
                Inst8Kind::CsStore { offset, val } if *offset >= spill_base => {
                    lo_spilled |= addr.lo.reg_index() == val.reg_index();
                    hi_spilled |= addr.hi.reg_index() == val.reg_index();
                }
                Inst8Kind::CsLoad { offset } if *offset >= spill_base => {
                    lo_restored |= addr.lo.reg_index() == inst.dst.unwrap().reg_index();
                    hi_restored |= addr.hi.reg_index() == inst.dst.unwrap().reg_index();
                }
                _ => {}
            }
        }
        assert!(
            lo_spilled,
            "memo address lo byte was not spilled around call"
        );
        assert!(
            hi_spilled,
            "memo address hi byte was not spilled around call"
        );
        assert!(
            lo_restored,
            "memo address lo byte was not restored after call"
        );
        assert!(
            hi_restored,
            "memo address hi byte was not restored after call"
        );
    }

    #[test]
    fn lower8_call_indirect_uses_dispatch_and_callstack_ra() {
        let callee_sig = mk_sig(&[ValType::I32], &[ValType::I32]);
        let module = mk_indirect_module(
            vec![callee_sig.clone()],
            Some(vec![Some(0)]),
            1,
            vec![
                (
                    callee_sig,
                    mk_body(vec![ValType::I32], bb(vec![Inst::LocalGet(0)], ret(0))),
                ),
                (
                    mk_sig(&[], &[ValType::I32]),
                    mk_body(
                        vec![],
                        bb(
                            vec![Inst::I32Const(7), Inst::I32Const(0), cind(0, 0, 1, &[0])],
                            ret(2),
                        ),
                    ),
                ),
            ],
        );

        let program = lower_ok(&module);
        let main_blocks = &program.func_blocks[1];
        assert!(
            main_blocks
                .iter()
                .any(|b| matches!(b.terminator, Terminator8::Switch { .. })),
            "expected indirect call dispatch switch in main"
        );
        assert!(
            main_blocks.iter().any(|b| matches!(b.terminator, Terminator8::CallSetup { callee_entry, .. } if callee_entry == CallTarget::Pc(Pc::new(0)))),
            "expected call_indirect to call function 0"
        );
        assert!(
            main_blocks
                .iter()
                .flat_map(|b| &b.insts)
                .any(|i| matches!(i.kind, Inst8Kind::CsStorePc { .. })),
            "expected call_indirect to spill RA onto the call stack"
        );
        assert!(
            main_blocks
                .iter()
                .any(|b| matches!(b.terminator, Terminator8::Trap(TrapCode::Unreachable))),
            "expected invalid indirect targets to trap"
        );
    }

    #[test]
    fn lower8_call_indirect_rejects_missing_table() {
        let sig = mk_sig(&[], &[ValType::I32]);
        let module = mk_indirect_module(
            vec![sig.clone()],
            None,
            0,
            vec![(
                sig,
                mk_body(
                    vec![],
                    bb(vec![Inst::I32Const(0), cind(0, 1, 0, &[])], ret(1)),
                ),
            )],
        );
        assert_lower8_error_contains(
            &module,
            65536,
            "call_indirect references table 1 which does not exist",
        );
    }

    #[test]
    fn lower8_call_indirect_rejects_signature_arg_mismatch() {
        let module = mk_indirect_module(
            vec![mk_sig(&[ValType::I32], &[ValType::I32])],
            Some(vec![None]),
            0,
            vec![(
                mk_sig(&[], &[ValType::I32]),
                mk_body(
                    vec![],
                    bb(vec![Inst::I32Const(0), cind(0, 0, 0, &[])], ret(1)),
                ),
            )],
        );
        assert_lower8_error_contains(
            &module,
            65536,
            "call_indirect type 0 expects 1 arg word(s), got 0",
        );
    }

    #[test]
    fn lower8_call_indirect_rejects_table_larger_than_256_entries() {
        let sig = mk_sig(&[], &[ValType::I32]);
        let module = mk_indirect_module(
            vec![sig.clone()],
            Some(vec![None; 257]),
            0,
            vec![(
                sig,
                mk_body(
                    vec![],
                    bb(vec![Inst::I32Const(0), cind(0, 0, 0, &[])], ret(1)),
                ),
            )],
        );
        assert_lower8_error_contains(
            &module,
            65536,
            "call_indirect table 0 has 257 entries; max supported is 256",
        );
    }

    #[test]
    fn lower8_tail_call_direct_skips_caller_callstack_traffic() {
        let module = mk_indirect_module(
            vec![],
            None,
            0,
            vec![
                (
                    mk_sig(&[ValType::I32], &[ValType::I32]),
                    mk_body(vec![ValType::I32], bb(vec![Inst::LocalGet(0)], ret(0))),
                ),
                (
                    mk_sig(&[], &[ValType::I32]),
                    mk_body(
                        vec![],
                        bb(
                            vec![Inst::I32Const(42)],
                            Terminator::TailCall {
                                func: 0,
                                args: vec![r(0)],
                            },
                        ),
                    ),
                ),
            ],
        );
        let program = lower_ok(&module);
        let caller_blocks = &program.func_blocks[1];
        assert!(caller_blocks.iter().any(|b| matches!(
            b.terminator,
            Terminator8::CallSetup { callee_entry, cont, .. }
                if callee_entry == CallTarget::Pc(Pc::new(0)) && cont == Pc::new(0)
        )));
        assert_no_cs_ops(
            caller_blocks,
            "tail-call direct should not emit caller callstack save/restore instructions",
        );
    }

    #[test]
    fn lower8_tail_call_indirect_direct_target_skips_caller_callstack_traffic() {
        let callee_sig = mk_sig(&[ValType::I32], &[ValType::I32]);
        let module = mk_indirect_module(
            vec![callee_sig.clone()],
            Some(vec![Some(0)]),
            0,
            vec![
                (
                    callee_sig,
                    mk_body(vec![ValType::I32], bb(vec![Inst::LocalGet(0)], ret(0))),
                ),
                (
                    mk_sig(&[], &[ValType::I32]),
                    mk_body(
                        vec![],
                        bb(
                            vec![Inst::I32Const(7), Inst::I32Const(0)],
                            tcind(0, 0, 1, &[0]),
                        ),
                    ),
                ),
            ],
        );
        let program = lower_ok(&module);
        let caller_blocks = &program.func_blocks[1];
        assert!(
            caller_blocks
                .iter()
                .any(|b| matches!(b.terminator, Terminator8::Switch { .. })),
            "expected indirect dispatch switch in caller"
        );
        assert!(caller_blocks.iter().any(|b| matches!(
            b.terminator,
            Terminator8::CallSetup { callee_entry, cont, .. }
                if callee_entry == CallTarget::Pc(Pc::new(0)) && cont == Pc::new(0)
        )));
        assert_no_cs_ops(
            caller_blocks,
            "tail-call indirect direct target should not emit caller callstack save/restore instructions",
        );
    }

    #[test]
    fn lower8_tail_call_rejects_missing_function() {
        let sig = mk_sig(&[], &[ValType::I32]);
        let module = mk_indirect_module(
            vec![],
            None,
            1,
            vec![
                (
                    sig.clone(),
                    mk_body(
                        vec![],
                        bb(
                            vec![],
                            Terminator::TailCall {
                                func: 99,
                                args: vec![],
                            },
                        ),
                    ),
                ),
                (sig, mk_body(vec![], mk_trivial_main_block())),
            ],
        );
        assert_lower8_error_contains(&module, 65536, "tail_call references missing function 99");
    }

    #[test]
    fn lower8_tail_call_indirect_rejects_signature_arg_mismatch() {
        let sig = mk_sig(&[], &[ValType::I32]);
        let module = mk_indirect_module(
            vec![mk_sig(&[ValType::I32], &[ValType::I32])],
            Some(vec![None]),
            1,
            vec![
                (
                    sig.clone(),
                    mk_body(vec![], bb(vec![Inst::I32Const(0)], tcind(0, 0, 0, &[]))),
                ),
                (sig, mk_body(vec![], mk_trivial_main_block())),
            ],
        );
        assert_lower8_error_contains(
            &module,
            65536,
            "tail_call_indirect type 0 expects 1 arg word(s), got 0",
        );
    }

    #[test]
    fn lower8_tail_call_indirect_rejects_table_larger_than_256_entries() {
        let sig = mk_sig(&[], &[ValType::I32]);
        let module = mk_indirect_module(
            vec![sig.clone()],
            Some(vec![None; 257]),
            1,
            vec![
                (
                    sig.clone(),
                    mk_body(vec![], bb(vec![Inst::I32Const(0)], tcind(0, 0, 0, &[]))),
                ),
                (sig, mk_body(vec![], mk_trivial_main_block())),
            ],
        );
        assert_lower8_error_contains(
            &module,
            65536,
            "tail_call_indirect table 0 has 257 entries; max supported is 256",
        );
    }

    #[test]
    fn lower8_tail_call_indirect_builtin_returns_through_caller_ra() {
        let putchar_sig = mk_sig(&[ValType::I32], &[ValType::I32]);
        let main_sig = mk_sig(&[], &[ValType::I32]);
        let mut module = mk_indirect_module(
            vec![putchar_sig.clone()],
            Some(vec![Some(0)]),
            2,
            vec![
                (putchar_sig, None),
                (
                    main_sig.clone(),
                    mk_body(
                        vec![],
                        bb(
                            vec![Inst::I32Const(b'X' as i32), Inst::I32Const(0)],
                            tcind(0, 0, 1, &[0]),
                        ),
                    ),
                ),
                (main_sig, mk_body(vec![], mk_trivial_main_block())),
            ],
        );
        module.set_num_imported_funcs(1);
        module.set_host_import(0, crate::module::HostFn::Putchar);

        let program = lower_ok(&module);
        let caller_blocks = &program.func_blocks[1];
        assert!(
            caller_blocks
                .iter()
                .flat_map(|b| &b.insts)
                .any(|i| matches!(i.kind, Inst8Kind::Putchar(_))),
            "expected builtin putchar path in tail_call_indirect"
        );
        assert!(
            caller_blocks
                .iter()
                .flat_map(|b| &b.insts)
                .any(|i| matches!(i.kind, Inst8Kind::CsFree(1))),
            "expected tail_call_indirect builtin path to pop caller RA"
        );
        assert!(
            caller_blocks
                .iter()
                .flat_map(|b| &b.insts)
                .any(|i| matches!(i.kind, Inst8Kind::CsLoadPc { offset: 0 })),
            "expected tail_call_indirect builtin path to reload caller RA"
        );
        assert!(
            caller_blocks
                .iter()
                .any(|b| matches!(b.terminator, Terminator8::Return { .. })),
            "expected builtin tail_call_indirect to return through caller RA"
        );
    }

    #[test]
    fn lower8_main_tail_call_terminator_is_rejected() {
        let module = mk_single_main_module(bb(
            vec![],
            Terminator::TailCall {
                func: 0,
                args: vec![],
            },
        ));
        assert_lower8_error_contains(
            &module,
            65536,
            "entry function '_start' must not contain tail_call terminators",
        );
    }

    #[test]
    fn lower8_main_tail_call_indirect_terminator_is_rejected() {
        let module = mk_single_main_module(bb(vec![Inst::I32Const(0)], tcind(0, 0, 0, &[])));
        assert_lower8_error_contains(
            &module,
            65536,
            "entry function '_start' must not contain tail_call_indirect terminators",
        );
    }

    #[test]
    fn lower8_reject_module_without_start_export() {
        let module = IrModule::new(crate::module::ModuleInfo::default(), vec![]);
        assert_lower8_error_contains(&module, 65536, "no '_start' export");
    }
}
