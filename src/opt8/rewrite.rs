use super::*;

pub(super) fn rewrite_blocks_with_subst(blocks: &mut [BasicBlock8], subst: &HashMap<Val8, Val8>) {
    for bb in blocks.iter_mut() {
        for inst in &mut bb.insts {
            *inst = rewrite_inst(inst.clone(), subst);
        }
        rewrite_term(&mut bb.terminator, subst);
    }
}

pub(super) fn collect_def_counts(blocks: &[BasicBlock8]) -> HashMap<Val8, usize> {
    let mut counts = HashMap::new();
    for bb in blocks {
        for dst in bb
            .insts
            .iter()
            .filter_map(|i| i.dst)
            .chain(bb.terminator.defs())
        {
            *counts.entry(dst).or_insert(0) += 1;
        }
    }
    counts
}

pub(super) fn collect_use_counts(blocks: &[BasicBlock8]) -> HashMap<Val8, usize> {
    let mut counts = HashMap::new();
    for bb in blocks {
        for r in bb
            .insts
            .iter()
            .flat_map(|i| i.uses())
            .chain(bb.terminator.uses())
        {
            *counts.entry(r).or_insert(0) += 1;
        }
    }
    counts
}

pub(super) fn collect_regs_used_before_def(blocks: &[BasicBlock8]) -> HashSet<Val8> {
    let (mut seen_defs, mut used_before_def) = (HashSet::new(), HashSet::new());
    for bb in blocks {
        for inst in &bb.insts {
            for r in inst.uses() {
                if !r.is_imm() && !seen_defs.contains(&r) {
                    used_before_def.insert(r);
                }
            }
            if let Some(dst) = inst.dst
                && !dst.is_imm()
            {
                seen_defs.insert(dst);
            }
        }
        for r in bb.terminator.uses() {
            if !r.is_imm() && !seen_defs.contains(&r) {
                used_before_def.insert(r);
            }
        }
        for r in bb.terminator.defs() {
            if !r.is_imm() {
                seen_defs.insert(r);
            }
        }
    }
    used_before_def
}

pub(super) fn is_stable_source(reg: Val8, def_counts: &HashMap<Val8, usize>) -> bool {
    def_counts.get(&reg).copied().unwrap_or(0) <= 1
}

pub(super) fn resolve(subst: &HashMap<Val8, Val8>, mut r: Val8) -> Val8 {
    for _ in 0..=subst.len() {
        let Some(&next) = subst.get(&r) else { break };
        if next == r {
            break;
        }
        r = next;
    }
    r
}

pub(super) fn map_kind(kind: Inst8Kind, mut f: impl FnMut(Val8) -> Val8) -> Inst8Kind {
    use Inst8Kind::*;
    macro_rules! wd {
        ($w:expr) => {
            Word::new(f($w.b0), f($w.b1), f($w.b2), f($w.b3))
        };
    }
    macro_rules! ad {
        ($a:expr) => {
            Addr::new24(f($a.lo), f($a.hi), f($a.b2))
        };
    }
    match kind {
        Copy(v) => Copy(f(v)),
        BoolNot(v) => BoolNot(f(v)),
        Putchar(v) => Putchar(f(v)),
        PutcharIf { val, enable } => PutcharIf {
            val: f(val),
            enable: f(enable),
        },
        Sub(l, r) => Sub(f(l), f(r)),
        MulLo(l, r) => MulLo(f(l), f(r)),
        MulHi(l, r) => MulHi(f(l), f(r)),
        And8(l, r) => And8(f(l), f(r)),
        Or8(l, r) => Or8(f(l), f(r)),
        Xor8(l, r) => Xor8(f(l), f(r)),
        Eq(l, r) => Eq(f(l), f(r)),
        Ne(l, r) => Ne(f(l), f(r)),
        LtU(l, r) => LtU(f(l), f(r)),
        GeU(l, r) => GeU(f(l), f(r)),
        Sel(c, t, e) => Sel(f(c), f(t), f(e)),
        BoolAnd(op) => BoolAnd(op.map_vals(f)),
        BoolOr(op) => BoolOr(op.map_vals(f)),
        Add32Byte { lhs, rhs, lane } => Add32Byte {
            lhs: wd!(lhs),
            rhs: wd!(rhs),
            lane,
        },
        Sub32Byte { lhs, rhs, lane } => Sub32Byte {
            lhs: wd!(lhs),
            rhs: wd!(rhs),
            lane,
        },
        Mul32Byte { lhs, rhs, lane } => Mul32Byte {
            lhs: wd!(lhs),
            rhs: wd!(rhs),
            lane,
        },
        DivRem32ConstByte {
            lhs,
            denom,
            signed,
            rem,
            lane,
        } => DivRem32ConstByte {
            lhs: wd!(lhs),
            denom,
            signed,
            rem,
            lane,
        },
        DivRem32Byte {
            lhs,
            rhs,
            signed,
            rem,
            lane,
        } => DivRem32Byte {
            lhs: wd!(lhs),
            rhs: wd!(rhs),
            signed,
            rem,
            lane,
        },
        Sub32Borrow { lhs, rhs } => Sub32Borrow {
            lhs: wd!(lhs),
            rhs: wd!(rhs),
        },
        Cmp32 {
            op,
            lhs,
            rhs,
            signed,
        } => Cmp32 {
            op,
            lhs: wd!(lhs),
            rhs: wd!(rhs),
            signed,
        },
        GlobalSetByte {
            global_idx,
            lane,
            val,
        } => GlobalSetByte {
            global_idx,
            lane,
            val: f(val),
        },
        LoadMem { base, addr, lane } => LoadMem {
            base,
            addr: ad!(addr),
            lane,
        },
        StoreMem {
            base,
            addr,
            lane,
            val,
        } => StoreMem {
            base,
            addr: ad!(addr),
            lane,
            val: f(val),
        },
        MemInc32 { base, addr, delta } => MemInc32 {
            base,
            addr: ad!(addr),
            delta,
        },
        RomReadByte { idx, lane } => RomReadByte {
            idx: ad!(idx),
            lane,
        },
        CsStore { offset, val } => CsStore {
            offset,
            val: f(val),
        },
        ExcFlagSet { val } => ExcFlagSet { val: f(val) },
        ExcTagSet { lane, val } => ExcTagSet { lane, val: f(val) },
        ExcPayloadSet { lane, val } => ExcPayloadSet { lane, val: f(val) },
        GlobalGetByte { .. }
        | Getchar { .. }
        | RandomByte { .. }
        | CsLoad { .. }
        | CsStorePc { .. }
        | CsLoadPc { .. }
        | CsAlloc(_)
        | CsFree(_)
        | ExcFlagGet
        | ExcTagGet { .. }
        | ExcPayloadGet { .. } => kind,
    }
}

pub(super) fn rewrite_inst(mut inst: Inst8, subst: &HashMap<Val8, Val8>) -> Inst8 {
    inst.kind = map_kind(inst.kind, |v| resolve(subst, v));
    inst
}

pub(super) fn rewrite_term(term: &mut Terminator8, subst: &HashMap<Val8, Val8>) {
    let rw_word = |w: Word| {
        Word::new(
            resolve(subst, w.b0),
            resolve(subst, w.b1),
            resolve(subst, w.b2),
            resolve(subst, w.b3),
        )
    };
    match term {
        Terminator8::Goto(_) | Terminator8::Trap(_) => {}
        Terminator8::Branch { cond, .. } => *cond = resolve(subst, *cond),
        Terminator8::Switch { index, .. } => *index = resolve(subst, *index),
        Terminator8::Return { val } | Terminator8::Exit { val } => {
            if let Some(w) = val {
                w.lo = rw_word(w.lo);
                if let Some(hi) = &mut w.hi {
                    *hi = rw_word(*hi);
                }
            }
        }
        Terminator8::CallSetup { args, .. } => {
            for w in args.iter_mut() {
                *w = rw_word(*w);
            }
        }
    }
}

pub(super) fn has_side_effect(kind: &Inst8Kind) -> bool {
    matches!(
        kind,
        Inst8Kind::Putchar(_)
            | Inst8Kind::PutcharIf { .. }
            | Inst8Kind::Getchar { .. }
            | Inst8Kind::StoreMem { .. }
            | Inst8Kind::MemInc32 { .. }
            | Inst8Kind::GlobalSetByte { .. }
            | Inst8Kind::CsStore { .. }
            | Inst8Kind::CsStorePc { .. }
            | Inst8Kind::CsLoadPc { .. }
            | Inst8Kind::CsAlloc(_)
            | Inst8Kind::CsFree(_)
            | Inst8Kind::ExcFlagSet { .. }
            | Inst8Kind::ExcTagSet { .. }
            | Inst8Kind::ExcPayloadSet { .. }
    )
}
