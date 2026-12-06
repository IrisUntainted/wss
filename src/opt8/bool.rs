use super::*;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum BoolOp {
    And,
    Or,
}

fn bool_op_and_operands(kind: Inst8Kind) -> Option<(BoolOp, BoolNary8)> {
    match kind {
        Inst8Kind::BoolAnd(op) => Some((BoolOp::And, op)),
        Inst8Kind::BoolOr(op) => Some((BoolOp::Or, op)),
        _ => None,
    }
}

pub(super) fn make_bool_kind(op: BoolOp, vals: &[Val8]) -> Option<Inst8Kind> {
    match vals {
        [] => None,
        [val] => Some(Inst8Kind::Copy(*val)),
        _ => {
            let nary = BoolNary8::from_vals(vals)?;
            Some(match op {
                BoolOp::And => Inst8Kind::BoolAnd(nary),
                BoolOp::Or => Inst8Kind::BoolOr(nary),
            })
        }
    }
}

pub(super) fn combine_boolean_chains(prog: &mut Ir8Program) -> bool {
    prog.func_blocks
        .iter_mut()
        .fold(false, |c, blocks| c | combine_boolean_chains_func(blocks))
}

struct BoolCtx<'a> {
    op: BoolOp,
    root_dst: Val8,
    defs: &'a HashMap<Val8, Inst8Kind>,
    use_counts: &'a HashMap<Val8, usize>,
    seen: HashSet<Val8>,
    leaves: Vec<Val8>,
    consumed: Vec<Val8>,
}

impl BoolCtx<'_> {
    fn collect(&mut self, val: Val8) {
        if !self.seen.insert(val)
            || val == self.root_dst
            || self.use_counts.get(&val).copied().unwrap_or(0) != 1
        {
            self.leaves.push(val);
            return;
        }
        let Some(kind) = self.defs.get(&val).copied() else {
            self.leaves.push(val);
            return;
        };
        let Some((inner_op, ops)) = bool_op_and_operands(kind) else {
            self.leaves.push(val);
            return;
        };
        if inner_op != self.op {
            self.leaves.push(val);
            return;
        }
        self.consumed.push(val);
        for &v in ops.as_slice() {
            self.collect(v);
        }
    }
}

fn combine_boolean_chains_func(blocks: &mut [BasicBlock8]) -> bool {
    if blocks.is_empty() {
        return false;
    }
    let def_counts = collect_def_counts(blocks);
    let use_counts = collect_use_counts(blocks);
    let defs: HashMap<Val8, Inst8Kind> = blocks
        .iter()
        .flat_map(|bb| &bb.insts)
        .filter_map(|inst| {
            let dst = inst.dst?;
            (def_counts.get(&dst).copied() == Some(1) && bool_op_and_operands(inst.kind).is_some())
                .then_some((dst, inst.kind))
        })
        .collect();
    if defs.is_empty() {
        return false;
    }

    let mut changed = false;
    let mut drop_defs = HashSet::new();
    for bb in blocks.iter_mut() {
        for inst in &mut bb.insts {
            let Some(dst) = inst.dst else { continue };
            let old = inst.kind;
            let Some((op, root_ops)) = bool_op_and_operands(old) else {
                continue;
            };
            let mut ctx = BoolCtx {
                op,
                root_dst: dst,
                defs: &defs,
                use_counts: &use_counts,
                seen: HashSet::new(),
                leaves: Vec::new(),
                consumed: Vec::new(),
            };
            for &val in root_ops.as_slice() {
                ctx.collect(val);
            }
            let Some(new_kind) = make_bool_kind(op, &ctx.leaves) else {
                continue;
            };
            if new_kind != old {
                inst.kind = new_kind;
                drop_defs.extend(ctx.consumed);
                changed = true;
            }
        }
    }

    if !drop_defs.is_empty() {
        for bb in blocks.iter_mut() {
            let old_len = bb.insts.len();
            bb.insts
                .retain(|inst| inst.dst.is_none_or(|d| !drop_defs.contains(&d)));
            changed |= bb.insts.len() != old_len;
        }
    }
    changed
}
