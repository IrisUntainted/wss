use super::facts::{RegFact, build_reg_facts, const_fact, imm_kind, is_bool_fact};
use super::*;

pub(super) fn instcombine(prog: &mut Ir8Program) -> bool {
    let mut changed = false;
    for blocks in &mut prog.func_blocks {
        if blocks.is_empty() {
            continue;
        }
        let facts = build_reg_facts(blocks);
        let def_counts = collect_def_counts(blocks);
        let defs: HashMap<Val8, Inst8Kind> = blocks
            .iter()
            .flat_map(|bb| &bb.insts)
            .filter_map(|inst| {
                let dst = inst.dst?;
                (def_counts.get(&dst).copied() == Some(1)).then_some((dst, inst.kind))
            })
            .collect();

        for bb in blocks.iter_mut() {
            for inst in &mut bb.insts {
                let new_kind = combine_kind(inst.kind, &facts, &defs);
                if new_kind != inst.kind {
                    inst.kind = new_kind;
                    changed = true;
                }
            }
            if let Terminator8::Branch {
                cond,
                if_true,
                if_false,
            } = bb.terminator
                && let Some((base, flip)) = resolve_bool_view(cond, &facts, &defs)
                && (flip || base != cond)
            {
                bb.terminator = Terminator8::Branch {
                    cond: base,
                    if_true: if flip { if_false } else { if_true },
                    if_false: if flip { if_true } else { if_false },
                };
                changed = true;
            }
            changed |= drop_self_copies(&mut bb.insts);
        }
    }
    changed
}

fn combine_kind(
    kind: Inst8Kind,
    facts: &HashMap<Val8, RegFact>,
    defs: &HashMap<Val8, Inst8Kind>,
) -> Inst8Kind {
    let const_of = |r: Val8| const_fact(facts, r);
    let is_bool = |r: Val8| is_bool_fact(facts, r);

    match kind {
        Inst8Kind::Add32Byte { lhs, rhs, lane } => {
            if word_prefix_is_zero(rhs, lane, facts) {
                Inst8Kind::Copy(lhs.byte(lane))
            } else if word_prefix_is_zero(lhs, lane, facts) {
                Inst8Kind::Copy(rhs.byte(lane))
            } else {
                kind
            }
        }
        Inst8Kind::Sub32Byte { lhs, rhs, lane } => {
            if lhs == rhs {
                imm_kind(0)
            } else if word_prefix_is_zero(rhs, lane, facts) {
                Inst8Kind::Copy(lhs.byte(lane))
            } else {
                kind
            }
        }
        Inst8Kind::Sub32Borrow { lhs, rhs } if lhs == rhs || word_prefix_is_zero(rhs, 3, facts) => {
            imm_kind(0)
        }
        Inst8Kind::Sub(lhs, rhs) => match (const_of(lhs), const_of(rhs)) {
            (_, Some(0)) => Inst8Kind::Copy(lhs),
            _ if lhs == rhs => imm_kind(0),
            _ => kind,
        },
        Inst8Kind::MulLo(lhs, rhs) => match (const_of(lhs), const_of(rhs)) {
            (Some(0), _) | (_, Some(0)) => imm_kind(0),
            (Some(1), _) => Inst8Kind::Copy(rhs),
            (_, Some(1)) => Inst8Kind::Copy(lhs),
            _ => kind,
        },
        Inst8Kind::MulHi(lhs, rhs)
            if matches!(
                (const_of(lhs), const_of(rhs)),
                (Some(0 | 1), _) | (_, Some(0 | 1))
            ) =>
        {
            imm_kind(0)
        }
        Inst8Kind::And8(lhs, rhs) | Inst8Kind::Or8(lhs, rhs) if lhs == rhs => Inst8Kind::Copy(lhs),
        Inst8Kind::Xor8(lhs, rhs) => match (const_of(lhs), const_of(rhs)) {
            (Some(0), _) => Inst8Kind::Copy(rhs),
            (_, Some(0)) => Inst8Kind::Copy(lhs),
            (Some(1), _) if is_bool(rhs) => Inst8Kind::BoolNot(rhs),
            (_, Some(1)) if is_bool(lhs) => Inst8Kind::BoolNot(lhs),
            _ if lhs == rhs => imm_kind(0),
            _ => kind,
        },
        Inst8Kind::BoolNot(src) => match defs.get(&src).copied() {
            Some(Inst8Kind::BoolNot(inner)) => Inst8Kind::Copy(inner),
            Some(Inst8Kind::Eq(l, r)) => Inst8Kind::Ne(l, r),
            Some(Inst8Kind::Ne(l, r)) => Inst8Kind::Eq(l, r),
            Some(Inst8Kind::LtU(l, r)) => Inst8Kind::GeU(l, r),
            Some(Inst8Kind::GeU(l, r)) => Inst8Kind::LtU(l, r),
            _ => kind,
        },
        Inst8Kind::Sel(cond, if_true, if_false) if is_bool(cond) => {
            let (cond, t, f) = match resolve_bool_view(cond, facts, defs) {
                Some((base, true)) => (base, if_false, if_true),
                Some((base, false)) => (base, if_true, if_false),
                None => (cond, if_true, if_false),
            };
            if (cond == t && const_of(f) == Some(0)) || (cond == f && const_of(t) == Some(1)) {
                Inst8Kind::Copy(cond)
            } else if cond == f && const_of(t) == Some(0) {
                imm_kind(0)
            } else if cond == t && const_of(f) == Some(1) {
                imm_kind(1)
            } else {
                Inst8Kind::Sel(cond, t, f)
            }
        }
        _ => kind,
    }
}

fn resolve_bool_view(
    val: Val8,
    facts: &HashMap<Val8, RegFact>,
    defs: &HashMap<Val8, Inst8Kind>,
) -> Option<(Val8, bool)> {
    if !is_bool_fact(facts, val) {
        return None;
    }
    let (mut cur, mut inverted, mut seen) = (val, false, HashSet::new());
    while seen.insert(cur) {
        let Some(kind) = defs.get(&cur).copied() else {
            break;
        };
        match kind {
            Inst8Kind::Copy(src) if is_bool_fact(facts, src) => cur = src,
            Inst8Kind::BoolNot(src) if is_bool_fact(facts, src) => {
                cur = src;
                inverted = !inverted;
            }
            Inst8Kind::Ne(lhs, rhs) => {
                let Some((inner, flip)) = ne_bool_inner(lhs, rhs, facts) else {
                    break;
                };
                cur = inner;
                inverted ^= flip;
            }
            _ => break,
        }
    }
    Some((cur, inverted))
}

fn word_prefix_is_zero(word: Word, lane: u8, facts: &HashMap<Val8, RegFact>) -> bool {
    word.bytes()
        .into_iter()
        .take(usize::from(lane) + 1)
        .all(|b| const_fact(facts, b) == Some(0))
}

fn ne_bool_inner(lhs: Val8, rhs: Val8, facts: &HashMap<Val8, RegFact>) -> Option<(Val8, bool)> {
    for (a, b) in [(lhs, rhs), (rhs, lhs)] {
        if is_bool_fact(facts, a)
            && let Some(c @ (0 | 1)) = const_fact(facts, b)
        {
            return Some((a, c == 1));
        }
    }
    None
}
