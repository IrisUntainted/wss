use super::bool::{BoolOp, make_bool_kind};
use super::facts::{RegFact, build_reg_facts, const_fact, imm_kind, is_bool_fact};
use super::*;
use crate::ir8::{BoolNary8, Cmp32Op};

pub(super) fn instsimplify(blocks: &mut [BasicBlock8]) -> bool {
    if blocks.is_empty() {
        return false;
    }
    let facts = build_reg_facts(blocks);
    let mut changed = false;
    for bb in blocks.iter_mut() {
        for inst in &mut bb.insts {
            let new_kind = simplify_kind(inst.kind, &facts);
            if new_kind != inst.kind {
                inst.kind = new_kind;
                changed = true;
            }
        }
        changed |= drop_self_copies(&mut bb.insts);
        let new_term = simplify_term(bb.terminator.clone(), &facts);
        if new_term != bb.terminator {
            bb.terminator = new_term;
            changed = true;
        }
    }
    changed
}

fn simplify_bool_nary(op: BoolOp, vals: &BoolNary8, facts: &HashMap<Val8, RegFact>) -> Inst8Kind {
    let mut kept = Vec::with_capacity(usize::from(vals.len));
    let mut seen = HashSet::new();
    for &val in vals.as_slice() {
        match (op, const_fact(facts, val)) {
            (BoolOp::And, Some(0)) => return imm_kind(0),
            (BoolOp::And, Some(_)) | (BoolOp::Or, Some(0)) => continue,
            (BoolOp::Or, Some(_)) => return imm_kind(1),
            (_, None) if seen.insert(val) => kept.push(val),
            _ => {}
        }
    }
    if kept.is_empty() {
        return imm_kind(u8::from(op == BoolOp::And));
    }
    make_bool_kind(op, &kept).expect("non-empty bool op inputs should fit IR8 nary limit")
}

fn canon_comm(l: Val8, r: Val8) -> (Val8, Val8) {
    if l.is_imm() && !r.is_imm() {
        (r, l)
    } else {
        (l, r)
    }
}

fn const_word_prefix(word: Word, lane: u8, facts: &HashMap<Val8, RegFact>) -> Option<u32> {
    let mut out = 0u32;
    for (idx, byte) in word
        .bytes()
        .into_iter()
        .enumerate()
        .take(usize::from(lane) + 1)
    {
        out |= u32::from(const_fact(facts, byte)?) << (idx * 8);
    }
    Some(out)
}

fn simplify_kind(kind: Inst8Kind, facts: &HashMap<Val8, RegFact>) -> Inst8Kind {
    let const_of = |r: Val8| const_fact(facts, r);
    let is_bool = |r: Val8| is_bool_fact(facts, r);
    let wp = |w: Word, lane: u8| const_word_prefix(w, lane, facts);

    let eq_ne = |l: Val8, r: Val8, is_eq: bool| {
        let (l, r) = canon_comm(l, r);
        if l == r {
            return imm_kind(u8::from(is_eq));
        }
        match (const_of(l), const_of(r)) {
            (Some(a), Some(b)) => imm_kind(u8::from((a == b) == is_eq)),
            (_, Some(v @ (0 | 1))) if is_bool(l) => {
                if (v == 1) == is_eq {
                    Inst8Kind::Copy(l)
                } else {
                    Inst8Kind::BoolNot(l)
                }
            }
            _ if is_eq => Inst8Kind::Eq(l, r),
            _ => Inst8Kind::Ne(l, r),
        }
    };

    let cmp_u8 = |l: Val8, r: Val8, is_lt: bool| {
        if l == r {
            return imm_kind(u8::from(!is_lt));
        }
        match (const_of(l), const_of(r)) {
            (Some(a), Some(b)) => imm_kind(u8::from((a < b) == is_lt)),
            (_, Some(0)) => imm_kind(u8::from(!is_lt)),
            (_, Some(1)) => {
                if is_lt {
                    Inst8Kind::Eq(l, Val8::imm(0))
                } else {
                    Inst8Kind::Ne(l, Val8::imm(0))
                }
            }
            (Some(0), _) => {
                if is_lt {
                    Inst8Kind::Ne(r, Val8::imm(0))
                } else {
                    Inst8Kind::Eq(r, Val8::imm(0))
                }
            }
            _ => kind,
        }
    };

    match kind {
        Inst8Kind::Mul32Byte { lhs, rhs, lane } => match (wp(lhs, lane), wp(rhs, lane)) {
            (Some(a), Some(b)) => imm_kind((a.wrapping_mul(b) >> (lane * 8)) as u8),
            (Some(0), _) | (_, Some(0)) => imm_kind(0),
            _ => kind,
        },
        Inst8Kind::DivRem32ConstByte {
            lhs,
            denom,
            signed,
            rem,
            lane,
        } => match wp(lhs, 3) {
            Some(a) => imm_kind(crate::ir8::divrem32_const_byte(a, denom, signed, rem, lane)),
            None => kind,
        },
        Inst8Kind::DivRem32Byte {
            lhs,
            rhs,
            signed,
            rem,
            lane,
        } => match (wp(lhs, 3), wp(rhs, 3)) {
            (Some(a), Some(d)) => {
                crate::ir8::divrem32_byte(a, d, signed, rem, lane).map_or(kind, imm_kind)
            }
            // `0 / d` and `0 % d` are zero (`d` is nonzero here).
            (Some(0), None) => imm_kind(0),
            _ => kind,
        },
        Inst8Kind::Add32Byte { lhs, rhs, lane } => match (wp(lhs, lane), wp(rhs, lane)) {
            (Some(a), Some(b)) => {
                imm_kind((((u64::from(a) + u64::from(b)) >> (lane * 8)) & 0xff) as u8)
            }
            _ => kind,
        },
        Inst8Kind::Sub32Byte { lhs, rhs, lane } => match (wp(lhs, lane), wp(rhs, lane)) {
            (Some(a), Some(b)) => {
                let modulus = 1i128 << (8 * (u32::from(lane) + 1));
                let diff = (i128::from(a) - i128::from(b)).rem_euclid(modulus);
                imm_kind(((diff >> (u32::from(lane) * 8)) & 0xff) as u8)
            }
            _ => kind,
        },
        Inst8Kind::Cmp32 {
            op,
            lhs,
            rhs,
            signed,
        } => {
            let narrow = |w: Word| [w.b1, w.b2, w.b3].iter().all(|v| const_of(*v) == Some(0));
            if narrow(lhs) && narrow(rhs) {
                match op {
                    Cmp32Op::Eq => Inst8Kind::Eq(lhs.b0, rhs.b0),
                    Cmp32Op::Ne => Inst8Kind::Ne(lhs.b0, rhs.b0),
                    Cmp32Op::Lt => Inst8Kind::LtU(lhs.b0, rhs.b0),
                    Cmp32Op::Ge => Inst8Kind::GeU(lhs.b0, rhs.b0),
                }
            } else if let (Some(a), Some(b)) = (wp(lhs, 3), wp(rhs, 3)) {
                let (a, b) = if signed {
                    ((a as i32) as i64, (b as i32) as i64)
                } else {
                    (a as i64, b as i64)
                };
                imm_kind(u8::from(match op {
                    Cmp32Op::Eq => a == b,
                    Cmp32Op::Ne => a != b,
                    Cmp32Op::Lt => a < b,
                    Cmp32Op::Ge => a >= b,
                }))
            } else {
                kind
            }
        }
        Inst8Kind::Sub32Borrow { lhs, rhs } => match (wp(lhs, 3), wp(rhs, 3)) {
            (Some(a), Some(b)) => imm_kind(u8::from(a < b)),
            _ => kind,
        },
        Inst8Kind::Sub(l, r) => match (const_of(l), const_of(r)) {
            (Some(a), Some(b)) => imm_kind(a.wrapping_sub(b)),
            _ => kind,
        },
        Inst8Kind::MulLo(l, r) => {
            let (l, r) = canon_comm(l, r);
            match (const_of(l), const_of(r)) {
                (Some(a), Some(b)) => imm_kind(((a as u16 * b as u16) & 0xff) as u8),
                _ => Inst8Kind::MulLo(l, r),
            }
        }
        Inst8Kind::MulHi(l, r) => {
            let (l, r) = canon_comm(l, r);
            match (const_of(l), const_of(r)) {
                (Some(a), Some(b)) => imm_kind(((a as u16 * b as u16) >> 8) as u8),
                _ => Inst8Kind::MulHi(l, r),
            }
        }
        Inst8Kind::And8(l, r) => {
            let (l, r) = canon_comm(l, r);
            match (const_of(l), const_of(r)) {
                (Some(a), Some(b)) => imm_kind(a & b),
                (_, Some(0)) => imm_kind(0),
                (_, Some(0xff)) => Inst8Kind::Copy(l),
                _ => Inst8Kind::And8(l, r),
            }
        }
        Inst8Kind::Or8(l, r) => {
            let (l, r) = canon_comm(l, r);
            match (const_of(l), const_of(r)) {
                (Some(a), Some(b)) => imm_kind(a | b),
                (_, Some(0)) => Inst8Kind::Copy(l),
                (_, Some(0xff)) => imm_kind(0xff),
                _ => Inst8Kind::Or8(l, r),
            }
        }
        Inst8Kind::Xor8(l, r) => {
            let (l, r) = canon_comm(l, r);
            match (const_of(l), const_of(r)) {
                (Some(a), Some(b)) => imm_kind(a ^ b),
                _ => Inst8Kind::Xor8(l, r),
            }
        }
        Inst8Kind::Eq(l, r) => eq_ne(l, r, true),
        Inst8Kind::Ne(l, r) => eq_ne(l, r, false),
        Inst8Kind::LtU(l, r) => cmp_u8(l, r, true),
        Inst8Kind::GeU(l, r) => cmp_u8(l, r, false),
        Inst8Kind::BoolAnd(op) => simplify_bool_nary(BoolOp::And, &op, facts),
        Inst8Kind::BoolOr(op) => simplify_bool_nary(BoolOp::Or, &op, facts),
        Inst8Kind::BoolNot(v) => const_of(v).map_or(kind, |c| imm_kind(u8::from(c == 0))),
        Inst8Kind::Sel(c, t, f) => match const_of(c) {
            Some(0) => Inst8Kind::Copy(f),
            Some(_) => Inst8Kind::Copy(t),
            None if t == f => Inst8Kind::Copy(t),
            None if is_bool(c) => match (const_of(t), const_of(f)) {
                (Some(1), Some(0)) => Inst8Kind::Copy(c),
                (Some(0), Some(1)) => Inst8Kind::BoolNot(c),
                _ => kind,
            },
            None => kind,
        },
        // Enable known true: degrade to an unconditional putchar.
        Inst8Kind::PutcharIf { val, enable } if const_of(enable).is_some_and(|c| c != 0) => {
            Inst8Kind::Putchar(val)
        }
        _ => kind,
    }
}

fn simplify_term(term: Terminator8, facts: &HashMap<Val8, RegFact>) -> Terminator8 {
    match term {
        Terminator8::Branch {
            cond,
            if_true,
            if_false,
        } => {
            if if_true == if_false {
                return Terminator8::Goto(if_true);
            }
            match const_fact(facts, cond) {
                Some(0) => Terminator8::Goto(if_false),
                Some(_) => Terminator8::Goto(if_true),
                None => Terminator8::Branch {
                    cond,
                    if_true,
                    if_false,
                },
            }
        }
        Terminator8::Switch {
            index,
            targets,
            default,
        } => match const_fact(facts, index) {
            Some(v) => Terminator8::Goto(targets.get(usize::from(v)).copied().unwrap_or(default)),
            None if targets.iter().all(|&pc| pc == default) => Terminator8::Goto(default),
            None => Terminator8::Switch {
                index,
                targets,
                default,
            },
        },
        _ => term,
    }
}
