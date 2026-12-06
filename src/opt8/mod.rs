mod bool;
mod facts;
mod initstore;
mod instcombine;
mod instsimplify;
mod meminc;
mod rewrite;

#[cfg(test)]
mod tests;

use bool::combine_boolean_chains;
use initstore::drop_initial_stores;
use instcombine::instcombine;
use instsimplify::instsimplify;
use meminc::fuse_mem_inc;
use rewrite::*;

use std::collections::hash_map::DefaultHasher;
use std::collections::{HashMap, HashSet};
use std::hash::{Hash, Hasher};

pub(super) fn drop_self_copies(insts: &mut Vec<Inst8>) -> bool {
    let old = insts.len();
    insts.retain(|i| !matches!(i.kind, Inst8Kind::Copy(s) if i.dst == Some(s)));
    insts.len() != old
}

pub(super) fn pc_index_map(blocks: &[BasicBlock8]) -> HashMap<Pc, usize> {
    blocks.iter().enumerate().map(|(i, b)| (b.id, i)).collect()
}

fn pred_counts(blocks: &[BasicBlock8], pc_to_idx: &HashMap<Pc, usize>) -> Vec<usize> {
    let mut counts = vec![0usize; blocks.len()];
    for bb in blocks {
        for succ in bb.terminator.successors() {
            if let Some(&to) = pc_to_idx.get(&succ) {
                counts[to] += 1;
            }
        }
    }
    counts
}

fn entry_pc(prog: &Ir8Program, func_id: usize) -> Option<Pc> {
    prog.func_entries
        .get(func_id)
        .copied()
        .or_else(|| prog.func_blocks[func_id].first().map(|b| b.id))
}

fn sweep_dead_copies(blocks: &mut [BasicBlock8]) -> bool {
    let use_counts = collect_use_counts(blocks);
    let mut changed = false;
    for bb in blocks.iter_mut() {
        let old = bb.insts.len();
        bb.insts.retain(|inst| {
            let Some(dst) = inst.dst else { return true };
            match inst.kind {
                Inst8Kind::Copy(src) if src == dst => false,
                Inst8Kind::Copy(_)
                    if dst.expect_vreg() >= VREG_START
                        && use_counts.get(&dst).copied().unwrap_or(0) == 0 =>
                {
                    false
                }
                _ => true,
            }
        });
        changed |= bb.insts.len() != old;
    }
    changed
}

fn filter_by_mask<T>(items: &mut Vec<T>, keep: &[bool]) {
    let mut i = 0;
    items.retain(|_| {
        let k = keep[i];
        i += 1;
        k
    });
}

use crate::ir8::{
    Addr, BasicBlock8, BoolNary8, Cmp32Op, Inst8, Inst8Kind, Ir8Program, Pc, Terminator8,
    VREG_START, Val8, Word,
};

const MAX_OPT_RUN_ITERS: usize = 128;
const MAX_COPY_ELIM_FUNC_ITERS: usize = 64;
const PREFERRED_COPY_DST_LIMIT: u16 = VREG_START + 4;

#[cfg(test)]
pub fn run(prog: &mut Ir8Program) {
    run_with_config(prog, false);
}

pub fn run_with_config(prog: &mut Ir8Program, js_memory: bool) {
    let mut seen_states: HashSet<u64> = HashSet::new();
    for _ in 0..MAX_OPT_RUN_ITERS {
        let state_sig = program_state_sig(prog);
        if !seen_states.insert(state_sig) {
            break;
        }
        let mut changed = false;
        changed |= local_copy_propagation(prog);
        changed |= copy_elim(prog);
        changed |= back_copy_coalesce(prog);
        changed |= multi_def_zero_fold(prog);
        changed |= instcombine(prog);
        changed |= combine_boolean_chains(prog);
        changed |= predicate_branch_putchar(prog);
        changed |= store_to_load_forwarding(prog);
        changed |= local_dead_mem_store_elim(prog);
        changed |= thread_empty_gotos(prog);
        changed |= dead_code_elim(prog);
        changed |= remove_unreachable_blocks(prog);
        changed |= coalesce_linear_blocks(prog);
        if !changed {
            break;
        }
    }
    unroll_printf_loop(prog);
    // After the fixpoint: its memory passes (forwarding, dead stores) only
    // model `LoadMem` / `StoreMem`, not the fused increment.
    if !js_memory {
        fuse_mem_inc(prog);
    }
    drop_initial_stores(prog);
}

fn back_copy_coalesce(prog: &mut Ir8Program) -> bool {
    let mut changed = false;
    for blocks in &mut prog.func_blocks {
        changed |= back_copy_coalesce_func(blocks);
    }
    changed
}

fn back_copy_coalesce_func(blocks: &mut [BasicBlock8]) -> bool {
    let def_counts = collect_def_counts(blocks);
    let use_counts = collect_use_counts(blocks);
    let used_before_def = collect_regs_used_before_def(blocks);

    let mut rewrites: Vec<(usize, usize, usize, Val8)> = Vec::new();
    let mut srcs_taken: HashSet<Val8> = HashSet::new();
    let mut dsts_taken: HashSet<Val8> = HashSet::new();

    for (bb_idx, bb) in blocks.iter().enumerate() {
        let mut local_def_idx: HashMap<Val8, usize> = HashMap::new();
        for (i, inst) in bb.insts.iter().enumerate() {
            if let Some(dst) = inst.dst {
                local_def_idx.entry(dst).or_insert(i);
            }
        }

        for (copy_idx, inst) in bb.insts.iter().enumerate() {
            let (Some(dst), Inst8Kind::Copy(src)) = (inst.dst, inst.kind) else {
                continue;
            };
            if dst.expect_vreg() < VREG_START {
                continue;
            }
            if src.is_imm() || dst == src {
                continue;
            }
            if def_counts.get(&dst).copied().unwrap_or(0) != 1 {
                continue;
            }
            if used_before_def.contains(&dst) {
                continue;
            }
            if use_counts.get(&src).copied().unwrap_or(0) != 1 {
                continue;
            }
            if def_counts.get(&src).copied().unwrap_or(0) != 1 {
                continue;
            }
            let Some(&def_idx) = local_def_idx.get(&src) else {
                continue;
            };
            if def_idx >= copy_idx {
                continue;
            }
            if srcs_taken.contains(&src)
                || dsts_taken.contains(&dst)
                || srcs_taken.contains(&dst)
                || dsts_taken.contains(&src)
            {
                continue;
            }
            srcs_taken.insert(src);
            dsts_taken.insert(dst);
            rewrites.push((bb_idx, def_idx, copy_idx, dst));
        }
    }

    if rewrites.is_empty() {
        return false;
    }

    // Apply in (block, copy_idx desc) order so remove() doesn't shift earlier indices.
    rewrites.sort_by(|a, b| a.0.cmp(&b.0).then_with(|| b.2.cmp(&a.2)));
    for (bb_idx, def_idx, copy_idx, dst) in rewrites {
        blocks[bb_idx].insts[def_idx].dst = Some(dst);
        blocks[bb_idx].insts.remove(copy_idx);
    }

    true
}

fn multi_def_zero_fold(prog: &mut Ir8Program) -> bool {
    let mut changed = false;
    for blocks in &mut prog.func_blocks {
        changed |= multi_def_zero_fold_func(blocks);
    }
    changed
}

fn multi_def_zero_fold_func(blocks: &mut [BasicBlock8]) -> bool {
    let used_before_def = collect_regs_used_before_def(blocks);

    let mut const_def: HashMap<Val8, u8> = HashMap::new();
    let mut conflicted: HashSet<Val8> = HashSet::new();

    let mut note_def = |dst: Val8, imm: Option<u8>, conflicted: &mut HashSet<Val8>| {
        if dst.is_imm() || dst.expect_vreg() < VREG_START || conflicted.contains(&dst) {
            return;
        }
        match imm {
            Some(v) => match const_def.get(&dst).copied() {
                Some(prev) if prev == v => {}
                Some(_) => {
                    conflicted.insert(dst);
                    const_def.remove(&dst);
                }
                None => {
                    const_def.insert(dst, v);
                }
            },
            None => {
                conflicted.insert(dst);
                const_def.remove(&dst);
            }
        }
    };

    for bb in blocks.iter() {
        for inst in &bb.insts {
            let Some(dst) = inst.dst else {
                continue;
            };
            let imm = match inst.kind {
                Inst8Kind::Copy(src) => src.imm_value(),
                _ => None,
            };
            note_def(dst, imm, &mut conflicted);
        }
        for r in bb.terminator.defs() {
            note_def(r, None, &mut conflicted);
        }
    }

    let subst: HashMap<Val8, Val8> = const_def
        .into_iter()
        .filter(|(dst, _)| !used_before_def.contains(dst))
        .map(|(dst, v)| (dst, Val8::imm(v)))
        .collect();

    if subst.is_empty() {
        return false;
    }

    rewrite_blocks_with_subst(blocks, &subst);
    sweep_dead_copies(blocks);
    true
}

fn copy_elim(prog: &mut Ir8Program) -> bool {
    let mut changed = false;
    for blocks in &mut prog.func_blocks {
        for _ in 0..MAX_COPY_ELIM_FUNC_ITERS {
            let func_changed = eliminate_global_copies(blocks) | instsimplify(blocks);
            if !func_changed {
                break;
            }
            changed = true;
        }
    }
    changed
}

fn program_state_sig(prog: &Ir8Program) -> u64 {
    let mut hasher = DefaultHasher::new();
    prog.func_blocks.hash(&mut hasher);
    hasher.finish()
}

fn run_block_pass(prog: &mut Ir8Program, pass: fn(&mut BasicBlock8) -> bool) -> bool {
    let mut changed = false;
    for blocks in &mut prog.func_blocks {
        for bb in blocks {
            changed |= pass(bb);
        }
    }
    changed
}

fn mem_byte_offset(base: u32, lane: u8) -> u32 {
    base + u32::from(lane)
}

fn addr_uses_reg(addr: Addr, reg: Val8) -> bool {
    reg == addr.lo || reg == addr.hi || reg == addr.b2
}

fn eliminate_global_copies(blocks: &mut [BasicBlock8]) -> bool {
    if blocks.is_empty() {
        return false;
    }

    let def_counts = collect_def_counts(blocks);
    let used_before_def = collect_regs_used_before_def(blocks);
    let mut subst: HashMap<Val8, Val8> = HashMap::new();

    for bb in blocks.iter() {
        for inst in &bb.insts {
            let (Some(dst), Inst8Kind::Copy(src)) = (inst.dst, inst.kind) else {
                continue;
            };
            if dst.expect_vreg() < VREG_START
                || def_counts.get(&dst).copied().unwrap_or(0) != 1
                || used_before_def.contains(&dst)
            {
                continue;
            }
            let canon = resolve(&subst, src);
            if canon == dst || used_before_def.contains(&canon) {
                continue;
            }
            if is_stable_source(canon, &def_counts) {
                if prefer_copy_dest(dst, canon) {
                    continue;
                }
                subst.insert(dst, canon);
            }
        }
    }

    let mut changed = false;
    if !subst.is_empty() {
        rewrite_blocks_with_subst(blocks, &subst);
        changed = true;
    }
    changed | sweep_dead_copies(blocks)
}

fn dead_code_elim(prog: &mut Ir8Program) -> bool {
    let mut changed = false;
    for blocks in &mut prog.func_blocks {
        changed |= dce_function(blocks);
    }
    changed
}

fn dce_function(blocks: &mut [BasicBlock8]) -> bool {
    let n = blocks.len();
    if n == 0 {
        return false;
    }

    let pc_to_idx = pc_index_map(blocks);
    let succ: Vec<Vec<usize>> = blocks
        .iter()
        .map(|block| {
            block
                .terminator
                .successors()
                .into_iter()
                .filter_map(|pc| pc_to_idx.get(&pc).copied())
                .collect()
        })
        .collect();

    let mut live_in: Vec<HashSet<Val8>> = vec![HashSet::new(); n];
    let mut live_out: Vec<HashSet<Val8>> = vec![HashSet::new(); n];

    let mut changed = true;
    while changed {
        changed = false;
        for i in (0..n).rev() {
            let mut out = HashSet::new();
            for &to in &succ[i] {
                out.extend(live_in[to].iter().copied());
            }

            let mut live = out.clone();
            live.extend(blocks[i].terminator.uses());
            for inst in blocks[i].insts.iter().rev() {
                if let Some(dst) = inst.dst {
                    live.remove(&dst);
                }
                live.extend(inst.uses());
            }

            if live_in[i] != live || live_out[i] != out {
                live_in[i] = live;
                live_out[i] = out;
                changed = true;
            }
        }
    }

    let mut any_removed = false;
    for (i, bb) in blocks.iter_mut().enumerate() {
        let mut live = live_out[i].clone();
        live.extend(bb.terminator.uses());

        let mut keep = vec![true; bb.insts.len()];
        for idx in (0..bb.insts.len()).rev() {
            let inst = &bb.insts[idx];
            let side = has_side_effect(&inst.kind);

            if let Some(dst) = inst.dst {
                if !live.contains(&dst) && !side {
                    keep[idx] = false;
                    continue;
                }
                live.remove(&dst);
            } else if !side {
                keep[idx] = false;
                continue;
            }

            live.extend(inst.uses());
        }

        if keep.iter().all(|&k| k) {
            continue;
        }

        any_removed = true;
        filter_by_mask(&mut bb.insts, &keep);
    }

    any_removed
}

fn remove_unreachable_blocks(prog: &mut Ir8Program) -> bool {
    let mut changed = false;

    for func_id in 0..prog.func_blocks.len() {
        let ep = entry_pc(prog, func_id);
        let blocks = &mut prog.func_blocks[func_id];
        if blocks.is_empty() {
            continue;
        }
        let pc_to_idx = pc_index_map(blocks);
        let Some(entry_idx) = ep.and_then(|pc| pc_to_idx.get(&pc).copied()) else {
            continue;
        };

        let mut visited = vec![false; blocks.len()];
        let mut stack = vec![entry_idx];
        while let Some(idx) = stack.pop() {
            if visited[idx] {
                continue;
            }
            visited[idx] = true;
            for succ_pc in blocks[idx].terminator.successors() {
                if let Some(&to) = pc_to_idx.get(&succ_pc)
                    && !visited[to]
                {
                    stack.push(to);
                }
            }
        }

        if visited.iter().all(|&v| v) {
            continue;
        }

        let old_len = blocks.len();
        filter_by_mask(blocks, &visited);
        changed |= blocks.len() != old_len;
    }

    changed
}

// If a conditional branch arm consists of exactly one `Putchar(v)` followed by
// a `Goto(join)` and the arm has no other predecessors, hoist the putchar into
// the predecessor as a `PutcharIf { val: v, enable: cond }` (or with a
// `BoolNot` of cond when the put arm is the `if_false` side). The arm becomes
// unreachable; `remove_unreachable_blocks` cleans it up. This unlocks
// putchar batching across the (now-collapsed) diamond.
fn predicate_branch_putchar(prog: &mut Ir8Program) -> bool {
    let mut changed = false;
    let mut next_vreg = prog.num_vregs.max(VREG_START);
    for blocks in &mut prog.func_blocks {
        while predicate_branch_putchar_once(blocks, &mut next_vreg) {
            changed = true;
        }
    }
    prog.num_vregs = next_vreg;
    changed
}

fn predicate_branch_putchar_once(blocks: &mut [BasicBlock8], next_vreg: &mut u16) -> bool {
    if blocks.len() < 2 {
        return false;
    }
    let pc_to_idx = pc_index_map(blocks);
    let term_pred_count = pred_counts(blocks, &pc_to_idx);
    let cs_store_pc_ref: HashSet<Pc> = blocks
        .iter()
        .flat_map(|bb| &bb.insts)
        .filter_map(|inst| match inst.kind {
            Inst8Kind::CsStorePc { val, .. } => Some(val),
            _ => None,
        })
        .collect();

    for i in 0..blocks.len() {
        let Terminator8::Branch {
            cond,
            if_true,
            if_false,
        } = blocks[i].terminator
        else {
            continue;
        };

        // Try both arms: (arm_pc, join_pc, negate_cond).
        let candidates = [(if_true, if_false, false), (if_false, if_true, true)];
        for (arm_pc, join_pc, negate) in candidates {
            let Some(&arm_idx) = pc_to_idx.get(&arm_pc) else {
                continue;
            };
            if arm_idx == i {
                continue;
            }
            if term_pred_count[arm_idx] != 1 || cs_store_pc_ref.contains(&arm_pc) {
                continue;
            }
            let arm = &blocks[arm_idx];
            let Terminator8::Goto(arm_target) = arm.terminator else {
                continue;
            };
            if arm_target != join_pc {
                continue;
            }
            if arm.insts.len() != 1 {
                continue;
            }
            let Inst8Kind::Putchar(val) = arm.insts[0].kind else {
                continue;
            };

            let enable = if negate {
                let new_reg = Val8::reg(*next_vreg);
                *next_vreg += 1;
                blocks[i]
                    .insts
                    .push(Inst8::with_dst(new_reg, Inst8Kind::BoolNot(cond)));
                new_reg
            } else {
                cond
            };
            blocks[i]
                .insts
                .push(Inst8::no_dst(Inst8Kind::PutcharIf { val, enable }));
            blocks[i].terminator = Terminator8::Goto(join_pc);
            return true;
        }
    }

    false
}

const MAX_UNROLLS_PER_FUNC: usize = 8;

fn unroll_printf_loop(prog: &mut Ir8Program) -> bool {
    let mut changed = false;
    let mut next_vreg = prog.num_vregs.max(VREG_START);
    for blocks in &mut prog.func_blocks {
        let mut count = 0;
        let mut pending: Vec<(usize, PrintLoopShape)> = Vec::new();
        for (i, bb) in blocks.iter().enumerate() {
            if count >= MAX_UNROLLS_PER_FUNC {
                break;
            }
            if let Some(shape) = analyze_print_loop(bb) {
                pending.push((i, shape));
                count += 1;
            }
        }
        for (idx, shape) in &pending {
            let base = next_vreg;
            let rewritten = rewrite_print_loop(&blocks[*idx], shape, &mut next_vreg);
            if next_vreg != base {
                blocks[*idx] = rewritten;
                changed = true;
            }
        }
    }
    if changed {
        prog.num_vregs = next_vreg;
    }
    changed
}

struct PrintLoopShape {
    load_idx: usize,
    load_base: u32,
    load_addr: Addr,
    load_dst: Val8,
    alias_dsts: Vec<Val8>,
    special_idxs: HashSet<usize>,
    putchar_entries: Vec<PutcharEntry>,
    first_putchar_idx: usize,
    dep_idxs: Vec<usize>,
    counter: Word,
    self_pc: Pc,
    exit_pc: Pc,
    branch_cond: Val8,
    carried_update_idx: Option<usize>,
    put_before_load: bool,
    bound_end: Option<Word>,
}

struct PutcharEntry {
    idx: usize,
    val: Val8,
    enable: Option<Val8>,
}

struct SlotVals {
    loaded: Val8,
    rename: HashMap<Val8, Val8>,
}

fn alloc_vreg(next_vreg: &mut u16) -> Val8 {
    let v = Val8::reg(*next_vreg);
    *next_vreg += 1;
    v
}

fn rename_val(v: Val8, rename: &HashMap<Val8, Val8>) -> Val8 {
    rename.get(&v).copied().unwrap_or(v)
}

fn analyze_print_loop(bb: &BasicBlock8) -> Option<PrintLoopShape> {
    let Terminator8::Branch {
        cond,
        if_true,
        if_false,
    } = bb.terminator
    else {
        return None;
    };
    if if_true != bb.id {
        return None;
    }

    let mut putchar_entries: Vec<PutcharEntry> = Vec::new();
    let mut load_info: Option<(usize, u32, Addr, Val8)> = None;
    let mut alias_load_idxs: Vec<usize> = Vec::new();
    let mut adds_plus1: Vec<(usize, u8, Word, Val8)> = Vec::new();

    for (idx, inst) in bb.insts.iter().enumerate() {
        match inst.kind {
            Inst8Kind::Putchar(v) => {
                putchar_entries.push(PutcharEntry {
                    idx,
                    val: v,
                    enable: None,
                });
            }
            Inst8Kind::PutcharIf { val, enable } => {
                putchar_entries.push(PutcharEntry {
                    idx,
                    val,
                    enable: Some(enable),
                });
            }
            Inst8Kind::Getchar { blocking: true } => return None,
            Inst8Kind::LoadMem {
                base,
                addr,
                lane: 0,
            } => {
                if let Some((_, lb, la, _)) = load_info {
                    if base == lb && addr == la {
                        alias_load_idxs.push(idx);
                    } else {
                        return None;
                    }
                } else {
                    load_info = Some((idx, base, addr, inst.dst?));
                }
            }
            Inst8Kind::LoadMem { .. } | Inst8Kind::StoreMem { .. } => return None,
            Inst8Kind::Add32Byte { lhs, rhs, lane } if rhs == Word::from_u32_imm(1) => {
                adds_plus1.push((idx, lane, lhs, inst.dst?));
            }
            _ => {
                if rewrite::has_side_effect(&inst.kind) {
                    return None;
                }
            }
        }
    }

    if putchar_entries.is_empty() {
        return None;
    }
    let (load_idx, load_base, load_addr, load_dst) = load_info?;

    // At least one putchar must print the loaded byte (directly, alias, or copy).
    let alias_dsts: Vec<Val8> = alias_load_idxs
        .iter()
        .filter_map(|&i| bb.insts[i].dst)
        .collect();
    let is_load_val = |v: Val8| -> bool {
        v == load_dst
            || alias_dsts.contains(&v)
            || bb.insts.iter().any(|inst| {
                let Inst8Kind::Copy(src) = inst.kind else {
                    return false;
                };
                (src == load_dst || alias_dsts.contains(&src)) && inst.dst == Some(v)
            })
    };
    let prints_loaded = putchar_entries.iter().any(|pe| is_load_val(pe.val));
    if !prints_loaded {
        return None;
    }

    if adds_plus1.len() != 4 {
        return None;
    }
    let counter = adds_plus1[0].2;
    if !adds_plus1.iter().all(|(_, _, lhs, _)| *lhs == counter) {
        return None;
    }
    let mut counter_inc_idxs = [0usize; 4];
    let mut seen_lanes = [false; 4];
    for &(idx, lane, _, _) in &adds_plus1 {
        if lane > 3 || seen_lanes[lane as usize] {
            return None;
        }
        seen_lanes[lane as usize] = true;
        counter_inc_idxs[lane as usize] = idx;
    }

    // The load address must depend on the counter.
    let defs: HashMap<Val8, &Inst8> = bb
        .insts
        .iter()
        .filter_map(|inst| inst.dst.map(|d| (d, inst)))
        .collect();
    let counter_bytes = [counter.b0, counter.b1, counter.b2, counter.b3];
    let depends_on_counter = |v: Val8| -> bool {
        if counter_bytes.contains(&v) {
            return true;
        }
        if let Some(inst) = defs.get(&v) {
            inst.uses().iter().any(|u| counter_bytes.contains(u))
        } else {
            false
        }
    };
    if !depends_on_counter(load_addr.lo)
        && !depends_on_counter(load_addr.hi)
        && !depends_on_counter(load_addr.b2)
    {
        return None;
    }

    // Build set of "special" indices (load, aliases, putchars, counter incs).
    let mut special_idxs: HashSet<usize> = HashSet::new();
    special_idxs.insert(load_idx);
    for &ai in &alias_load_idxs {
        special_idxs.insert(ai);
    }
    for pe in &putchar_entries {
        special_idxs.insert(pe.idx);
    }
    for &ci in &counter_inc_idxs {
        special_idxs.insert(ci);
    }

    // Identify instructions that transitively depend on load_dst.
    let mut dep_set: HashSet<Val8> = HashSet::new();
    dep_set.insert(load_dst);
    for &ad in &alias_dsts {
        dep_set.insert(ad);
    }
    let mut dep_idxs: Vec<usize> = Vec::new();
    for (idx, inst) in bb.insts.iter().enumerate() {
        if special_idxs.contains(&idx) {
            continue;
        }
        if inst.uses().iter().any(|u| dep_set.contains(u)) {
            dep_idxs.push(idx);
            if let Some(dst) = inst.dst {
                dep_set.insert(dst);
            }
        }
    }

    // Detect bounded loop: branch condition from lt_u(counter, end).
    let bound_end = detect_bounded_loop(bb, cond, &counter_bytes);

    // Without a counter bound, the rewrite gates each slot on the preceding
    // loaded bytes being nonzero and leaves the loop once a slot loads zero.
    // That only matches the original loop when its exit is exactly a NUL test
    // on the loaded byte: any other exit (a separate countdown, a pointer
    // compare) would be evaluated once per four characters instead of once
    // per character.
    if bound_end.is_none() {
        let is_nul_test = bb.insts.iter().any(|inst| {
            inst.dst == Some(cond)
                && matches!(inst.kind, Inst8Kind::Ne(v, Val8::Imm(0)) if is_load_val(v))
        });
        if !is_nul_test {
            return None;
        }
    }

    let first_putchar_idx = putchar_entries.iter().map(|pe| pe.idx).min().unwrap();

    let mut carried_update_idx = None;
    if first_putchar_idx < load_idx {
        if bound_end.is_some() || putchar_entries.len() != 1 || putchar_entries[0].enable.is_some()
        {
            return None;
        }
        let update_idx = bb.insts.iter().position(|inst| {
            let Inst8Kind::Copy(src) = inst.kind else {
                return false;
            };
            src == load_dst && inst.dst == Some(putchar_entries[0].val)
        })?;
        if update_idx <= load_idx || update_idx >= counter_inc_idxs[0] {
            return None;
        }
        carried_update_idx = Some(update_idx);
    }

    Some(PrintLoopShape {
        load_idx,
        load_base,
        load_addr,
        load_dst,
        alias_dsts,
        special_idxs,
        putchar_entries,
        first_putchar_idx,
        dep_idxs,
        counter,
        self_pc: if_true,
        exit_pc: if_false,
        branch_cond: cond,
        carried_update_idx,
        put_before_load: first_putchar_idx < load_idx,
        bound_end,
    })
}

fn detect_bounded_loop(
    bb: &BasicBlock8,
    branch_cond: Val8,
    counter_bytes: &[Val8; 4],
) -> Option<Word> {
    let counter_set: HashSet<Val8> = counter_bytes.iter().copied().collect();

    // Collect the post-increment copies: counter_byte -> post_inc_val.
    let mut post_inc: HashMap<Val8, Val8> = HashMap::new();
    for inst in &bb.insts {
        if matches!(inst.kind, Inst8Kind::Copy(_))
            && let Some(dst) = inst.dst
            && counter_set.contains(&dst)
        {
            post_inc.insert(dst, dst);
        }
    }

    // Find lt_u instructions comparing a counter/post-inc byte against something.
    let all_counter: HashSet<Val8> = counter_set
        .iter()
        .chain(post_inc.values())
        .copied()
        .collect();
    let mut end_for_lane: [Option<Val8>; 4] = [None; 4];
    for inst in &bb.insts {
        if let Inst8Kind::LtU(a, b) = inst.kind {
            for (lane, cb) in counter_bytes.iter().enumerate() {
                if (a == *cb || post_inc.get(cb) == Some(&a)) && !all_counter.contains(&b) {
                    end_for_lane[lane] = Some(b);
                }
            }
        }
    }

    // A fused word compare `counter < end` gives the end word directly. A
    // signed compare only orders like the unsigned one when `end` is a
    // non-negative constant.
    let is_counter_word = |w: Word| {
        w.bytes()
            .iter()
            .zip(counter_bytes.iter())
            .all(|(v, cb)| *v == *cb || post_inc.get(cb) == Some(v))
    };
    let fused_end = bb.insts.iter().find_map(|inst| match inst.kind {
        Inst8Kind::Cmp32 {
            op: Cmp32Op::Lt,
            lhs,
            rhs,
            signed,
        } if is_counter_word(lhs) && (!signed || rhs.b3.imm_value().is_some_and(|v| v < 0x80)) => {
            Some(rhs)
        }
        _ => None,
    });
    if let Some(end) = fused_end {
        for (lane, v) in end.bytes().into_iter().enumerate() {
            end_for_lane[lane] = Some(v);
        }
    }

    // Need at least byte 0 to form an end word.
    let b0 = end_for_lane[0]?;
    let b1 = end_for_lane[1].unwrap_or(Val8::imm(0));
    let b2 = end_for_lane[2].unwrap_or(Val8::imm(0));
    let b3 = end_for_lane[3].unwrap_or(Val8::imm(0));

    // Verify the branch condition transitively depends on these lt_u results.
    let defs: HashMap<Val8, &Inst8> = bb
        .insts
        .iter()
        .filter_map(|i| i.dst.map(|d| (d, i)))
        .collect();
    let mut dep_on_ltu = false;
    let mut stack = vec![branch_cond];
    let mut visited: HashSet<Val8> = HashSet::new();
    while let Some(v) = stack.pop() {
        if !visited.insert(v) {
            continue;
        }
        if let Some(inst) = defs.get(&v) {
            let fused = matches!(inst.kind, Inst8Kind::Cmp32 { op: Cmp32Op::Lt, lhs, .. }
                if all_counter.contains(&lhs.b0));
            if fused || matches!(inst.kind, Inst8Kind::LtU(a, _) if all_counter.contains(&a)) {
                dep_on_ltu = true;
                break;
            }
            stack.extend(inst.uses());
        }
    }
    if !dep_on_ltu {
        return None;
    }

    Some(Word::new(b0, b1, b2, b3))
}

fn rewrite_print_loop(
    bb: &BasicBlock8,
    shape: &PrintLoopShape,
    next_vreg: &mut u16,
) -> BasicBlock8 {
    let [c2, c3, c4, n1, e2, e3, e4, combined] = std::array::from_fn(|_| alloc_vreg(next_vreg));
    let zero = Val8::imm(0);
    let four = Word::from_u32_imm(4);
    let mk_and = |dst: Val8, vals: &[Val8]| {
        Inst8::with_dst(dst, bool::make_bool_kind(bool::BoolOp::And, vals).unwrap())
    };

    let mut slot_vals: [SlotVals; 4] = [shape.load_dst, c2, c3, c4].map(|loaded| SlotVals {
        loaded,
        rename: HashMap::new(),
    });
    for &ad in &shape.alias_dsts {
        slot_vals[0].rename.insert(ad, shape.load_dst);
    }
    for sv in &mut slot_vals[1..] {
        sv.rename.insert(shape.load_dst, sv.loaded);
        for &ad in &shape.alias_dsts {
            sv.rename.insert(ad, sv.loaded);
        }
    }

    let mut slot_dep_insts: [Vec<Inst8>; 4] = std::array::from_fn(|_| Vec::new());
    for slot in 1..4 {
        for &dep_idx in &shape.dep_idxs {
            let inst = &bb.insts[dep_idx];
            let new_dst = alloc_vreg(next_vreg);
            let new_kind = map_kind(inst.kind, |v| rename_val(v, &slot_vals[slot].rename));
            slot_dep_insts[slot].push(Inst8::with_dst(new_dst, new_kind));
            if let Some(old_dst) = inst.dst {
                slot_vals[slot].rename.insert(old_dst, new_dst);
            }
        }
    }

    let mut new_insts = Vec::with_capacity(bb.insts.len() + 40);
    for (idx, inst) in bb.insts.iter().enumerate() {
        if idx == shape.load_idx {
            for (off, dst) in [shape.load_dst, c2, c3, c4].into_iter().enumerate() {
                new_insts.push(Inst8::with_dst(
                    dst,
                    Inst8Kind::LoadMem {
                        base: shape.load_base + off as u32,
                        addr: shape.load_addr,
                        lane: 0,
                    },
                ));
            }
            if let Some(end_word) = shape.bound_end {
                let [rem_lo, rem_hi] = [0u8, 1].map(|lane| {
                    let dst = alloc_vreg(next_vreg);
                    new_insts.push(Inst8::with_dst(
                        dst,
                        Inst8Kind::Sub32Byte {
                            lhs: end_word,
                            rhs: shape.counter,
                            lane,
                        },
                    ));
                    dst
                });
                let hi_nz = alloc_vreg(next_vreg);
                new_insts.push(Inst8::with_dst(hi_nz, Inst8Kind::Ne(rem_hi, zero)));
                for (alive_dst, k) in [(e2, 2u8), (e3, 3), (e4, 4)] {
                    let lt_k = alloc_vreg(next_vreg);
                    let ge_k = alloc_vreg(next_vreg);
                    new_insts.push(Inst8::with_dst(lt_k, Inst8Kind::LtU(rem_lo, Val8::imm(k))));
                    new_insts.push(Inst8::with_dst(ge_k, Inst8Kind::Eq(lt_k, zero)));
                    new_insts.push(Inst8::with_dst(
                        alive_dst,
                        Inst8Kind::BoolOr(BoolNary8::from_vals(&[hi_nz, ge_k]).unwrap()),
                    ));
                }
                new_insts.push(Inst8::with_dst(n1, Inst8Kind::Copy(Val8::imm(1))));
            } else {
                let [n2, n3, n4] = std::array::from_fn(|_| alloc_vreg(next_vreg));
                for (dst, src) in [(n1, shape.load_dst), (n2, c2), (n3, c3), (n4, c4)] {
                    new_insts.push(Inst8::with_dst(dst, Inst8Kind::Ne(src, zero)));
                }
                new_insts.push(mk_and(e2, &[n1, n2]));
                new_insts.push(mk_and(e3, &[n1, n2, n3]));
                new_insts.push(mk_and(e4, &[n1, n2, n3, n4]));
            }
            if shape.put_before_load {
                for (val, enable) in [(shape.load_dst, n1), (c2, e2), (c3, e3)] {
                    new_insts.push(Inst8::no_dst(Inst8Kind::PutcharIf { val, enable }));
                }
            }
            continue;
        }
        if shape.put_before_load && shape.carried_update_idx == Some(idx) {
            new_insts.push(Inst8::with_dst(
                shape.putchar_entries[0].val,
                Inst8Kind::Copy(c4),
            ));
            continue;
        }
        if idx == shape.first_putchar_idx {
            if shape.put_before_load {
                new_insts.push(Inst8::no_dst(Inst8Kind::Putchar(
                    shape.putchar_entries[0].val,
                )));
            } else {
                let alive = [n1, e2, e3, e4];
                for slot in 0..4usize {
                    if slot > 0 {
                        new_insts.extend(slot_dep_insts[slot].iter().cloned());
                    }
                    for pe in &shape.putchar_entries {
                        let val = rename_val(pe.val, &slot_vals[slot].rename);
                        let enable = if slot == 0 {
                            pe.enable
                        } else {
                            Some(match pe.enable {
                                Some(en) => {
                                    let renamed_en = rename_val(en, &slot_vals[slot].rename);
                                    let g = alloc_vreg(next_vreg);
                                    new_insts.push(mk_and(g, &[alive[slot], renamed_en]));
                                    g
                                }
                                None => alive[slot],
                            })
                        };
                        new_insts.push(Inst8::no_dst(match enable {
                            Some(enable) => Inst8Kind::PutcharIf { val, enable },
                            None => Inst8Kind::Putchar(val),
                        }));
                    }
                }
            }
            continue;
        }
        if shape.special_idxs.contains(&idx) {
            if let Inst8Kind::Add32Byte { lane, .. } = inst.kind {
                new_insts.push(Inst8::with_dst(
                    inst.dst.unwrap(),
                    Inst8Kind::Add32Byte {
                        lhs: shape.counter,
                        rhs: four,
                        lane,
                    },
                ));
            }
            continue;
        }
        new_insts.push(inst.clone());
    }

    let branch_cond_final = if shape.bound_end.is_some() {
        shape.branch_cond
    } else {
        new_insts.push(mk_and(combined, &[shape.branch_cond, e4]));
        combined
    };

    BasicBlock8 {
        id: bb.id,
        insts: new_insts,
        terminator: Terminator8::Branch {
            cond: branch_cond_final,
            if_true: shape.self_pc,
            if_false: shape.exit_pc,
        },
    }
}

fn coalesce_linear_blocks(prog: &mut Ir8Program) -> bool {
    let mut changed = false;

    for func_id in 0..prog.func_blocks.len() {
        let ep = entry_pc(prog, func_id);
        let blocks = &mut prog.func_blocks[func_id];
        if blocks.len() <= 1 {
            continue;
        }

        loop {
            let pc_to_idx = pc_index_map(blocks);
            let preds = pred_counts(blocks, &pc_to_idx);

            let mut merged = false;
            for i in 0..blocks.len() {
                let Terminator8::Goto(target_pc) = blocks[i].terminator else {
                    continue;
                };
                if Some(target_pc) == ep {
                    continue;
                }
                let Some(&j) = pc_to_idx.get(&target_pc) else {
                    continue;
                };
                if i == j || preds[j] != 1 {
                    continue;
                }

                let mut succ = blocks.remove(j);
                let pred_idx = if j < i { i - 1 } else { i };
                blocks[pred_idx].insts.append(&mut succ.insts);
                blocks[pred_idx].terminator = succ.terminator;

                changed = true;
                merged = true;
                break;
            }

            if !merged {
                break;
            }
        }
    }

    changed
}

fn store_to_load_forwarding(prog: &mut Ir8Program) -> bool {
    run_block_pass(prog, stlf_block)
}

fn stlf_block(bb: &mut BasicBlock8) -> bool {
    let mut changed = false;
    let mut tracked_addr: Option<Addr> = None;
    let mut forwarded: HashMap<u32, Val8> = HashMap::new();

    for inst in bb.insts.iter_mut() {
        match inst.kind {
            Inst8Kind::LoadMem { base, addr, lane } if tracked_addr == Some(addr) => {
                let offset = mem_byte_offset(base, lane);
                if let Some(&stored_val) = forwarded.get(&offset) {
                    inst.kind = Inst8Kind::Copy(stored_val);
                    changed = true;
                }
            }
            Inst8Kind::StoreMem {
                base,
                addr,
                lane,
                val,
            } => {
                let offset = mem_byte_offset(base, lane);
                if tracked_addr.is_some() && tracked_addr != Some(addr) {
                    forwarded.clear();
                }
                tracked_addr = Some(addr);
                forwarded.insert(offset, val);
            }
            _ => {}
        }

        if let Some(dst) = inst.dst
            && let Some(a) = tracked_addr
        {
            if addr_uses_reg(a, dst) {
                forwarded.clear();
                tracked_addr = None;
            } else {
                forwarded.retain(|_, val| *val != dst);
                if forwarded.is_empty() {
                    tracked_addr = None;
                }
            }
        }
    }

    changed
}

fn local_dead_mem_store_elim(prog: &mut Ir8Program) -> bool {
    run_block_pass(prog, local_dead_mem_store_elim_block)
}

fn local_dead_mem_store_elim_block(bb: &mut BasicBlock8) -> bool {
    if bb.insts.len() < 2 {
        return false;
    }

    let mut tracked_addr: Option<Addr> = None;
    let mut tracked_offsets: HashSet<u32> = HashSet::new();
    let mut keep = vec![true; bb.insts.len()];
    let mut changed = false;

    for i in (0..bb.insts.len()).rev() {
        let inst = &bb.insts[i];
        match inst.kind {
            Inst8Kind::StoreMem {
                base, addr, lane, ..
            } => {
                let offset = mem_byte_offset(base, lane);
                if tracked_addr == Some(addr) && tracked_offsets.contains(&offset) {
                    keep[i] = false;
                    changed = true;
                }
                if let Some(a) = tracked_addr
                    && a != addr
                {
                    tracked_offsets.clear();
                }
                tracked_addr = Some(addr);
                tracked_offsets.insert(offset);
            }
            Inst8Kind::LoadMem { base, addr, lane } => {
                if tracked_addr == Some(addr) {
                    let offset = mem_byte_offset(base, lane);
                    tracked_offsets.remove(&offset);
                    if tracked_offsets.is_empty() {
                        tracked_addr = None;
                    }
                } else if tracked_addr.is_some() {
                    tracked_offsets.clear();
                    tracked_addr = None;
                }
            }
            _ => {}
        }

        if let Some(dst) = inst.dst
            && let Some(a) = tracked_addr
            && addr_uses_reg(a, dst)
        {
            tracked_offsets.clear();
            tracked_addr = None;
        }
    }

    if !changed {
        return false;
    }

    filter_by_mask(&mut bb.insts, &keep);
    true
}

fn local_copy_propagation(prog: &mut Ir8Program) -> bool {
    run_block_pass(prog, local_copy_propagation_block)
}

fn local_copy_propagation_block(bb: &mut BasicBlock8) -> bool {
    let mut changed = false;
    let mut subst: HashMap<Val8, Val8> = HashMap::new();

    for inst in bb.insts.iter_mut() {
        let new = rewrite_inst(inst.clone(), &subst);
        changed |= new != *inst;
        *inst = new;

        if let Some(dst) = inst.dst {
            kill_aliases_for(&mut subst, dst);
        }

        let Some(dst) = inst.dst else {
            continue;
        };
        let Inst8Kind::Copy(src) = inst.kind else {
            continue;
        };
        if dst == src {
            continue;
        }

        if prefer_copy_dest(dst, src) {
            subst.insert(src, dst);
        } else {
            subst.insert(dst, src);
        }
        compress_subst(&mut subst);
    }

    let old_term = bb.terminator.clone();
    rewrite_term(&mut bb.terminator, &subst);
    changed |= bb.terminator != old_term;
    changed | drop_self_copies(&mut bb.insts)
}

fn prefer_copy_dest(dst: Val8, src: Val8) -> bool {
    if src.is_imm() {
        return false;
    }
    if dst.is_imm() {
        return true;
    }
    match (dst.reg_index(), src.reg_index()) {
        // Keep the bias narrow: we want to favor the first post-return
        // register group, not every numerically smaller temp, which tends
        // to preserve extra copies.
        (Some(dst_idx), Some(src_idx)) => dst_idx < PREFERRED_COPY_DST_LIMIT && dst_idx < src_idx,
        _ => false,
    }
}

fn kill_aliases_for(subst: &mut HashMap<Val8, Val8>, reg: Val8) {
    subst.remove(&reg);
    subst.retain(|k, v| *k != reg && *v != reg);
    compress_subst(subst);
}

fn compress_subst(subst: &mut HashMap<Val8, Val8>) {
    let updates: Vec<(Val8, Val8)> = subst
        .keys()
        .copied()
        .map(|k| (k, resolve(subst, k)))
        .collect();
    for (k, r) in updates {
        if r == k {
            subst.remove(&k);
        } else {
            subst.insert(k, r);
        }
    }
}

fn thread_empty_gotos(prog: &mut Ir8Program) -> bool {
    let mut changed = false;

    for (func_id, blocks) in prog.func_blocks.iter_mut().enumerate() {
        if blocks.is_empty() {
            continue;
        }
        let entry_pc = prog.func_entries.get(func_id).copied();
        changed |= thread_empty_gotos_func(blocks, entry_pc);
    }

    changed
}

fn thread_empty_gotos_func(blocks: &mut [BasicBlock8], entry_pc: Option<Pc>) -> bool {
    let mut goto_map: HashMap<Pc, Pc> = HashMap::new();
    for bb in blocks.iter() {
        let Terminator8::Goto(target) = bb.terminator else {
            continue;
        };
        if bb.insts.is_empty() && Some(bb.id) != entry_pc && bb.id != target {
            goto_map.insert(bb.id, target);
        }
    }
    if goto_map.is_empty() {
        return false;
    }

    let mut changed = false;
    let mut upd = |pc: &mut Pc| {
        let next = resolve_goto_target(*pc, &goto_map);
        if *pc != next {
            *pc = next;
            changed = true;
        }
    };
    for bb in blocks.iter_mut() {
        match &mut bb.terminator {
            Terminator8::Goto(target) => upd(target),
            Terminator8::Branch {
                if_true, if_false, ..
            } => {
                upd(if_true);
                upd(if_false);
            }
            Terminator8::Switch {
                targets, default, ..
            } => {
                targets.iter_mut().for_each(&mut upd);
                upd(default);
            }
            Terminator8::CallSetup {
                callee_entry, cont, ..
            } => {
                if let crate::ir8::CallTarget::Pc(pc) = callee_entry {
                    upd(pc);
                }
                upd(cont);
            }
            Terminator8::Return { .. } | Terminator8::Exit { .. } | Terminator8::Trap(_) => {}
        }
    }

    changed
}

fn resolve_goto_target(mut pc: Pc, goto_map: &HashMap<Pc, Pc>) -> Pc {
    let mut seen: HashSet<Pc> = HashSet::new();
    while let Some(&next) = goto_map.get(&pc) {
        if !seen.insert(pc) || next == pc {
            break;
        }
        pc = next;
    }
    pc
}
