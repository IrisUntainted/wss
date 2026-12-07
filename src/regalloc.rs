#![allow(dead_code)]
use std::collections::{BTreeSet, HashMap, HashSet};

use anyhow::{Context, bail};

use crate::ir8::{BasicBlock8, Inst8Kind, Ir8Program, Pc, Terminator8, VREG_START, Val8, Word};

type FuncId = usize;
#[allow(dead_code)]
type GroupId = u16;

#[derive(Clone, Debug, Default)]
struct LiveInfo {
    live_in: HashSet<Val8>,
    live_out: HashSet<Val8>,
}

#[derive(Clone, Copy, Debug, Default)]
struct Interval {
    start: u32,
    end: u32,
}

#[derive(Clone, Debug, Default)]
struct IntervalBuild {
    intervals: HashMap<Val8, Interval>,
    block_ranges: Vec<(u32, u32)>,
}

#[derive(Clone, Debug, Default)]
struct AllocationResult {
    group_to_phys: HashMap<GroupId, u16>,
    max_phys_group: u16,
}

#[derive(Clone, Debug)]
struct OwnerInfo {
    owner_by_vreg: HashMap<Val8, FuncId>,
}

impl OwnerInfo {
    fn owner_of(&self, reg: Val8) -> Option<FuncId> {
        self.owner_by_vreg.get(&reg).copied()
    }
}

pub fn regalloc(ir8: Ir8Program, max_phys_regs: u16) -> anyhow::Result<Ir8Program> {
    regalloc_with_config(ir8, max_phys_regs, false)
}

pub fn regalloc_with_config(
    ir8: Ir8Program,
    max_phys_regs: u16,
    fast_pc: bool,
) -> anyhow::Result<Ir8Program> {
    if max_phys_regs < VREG_START {
        bail!(
            "max physical register limit must be >= reserved register count ({}), got {}",
            VREG_START,
            max_phys_regs
        );
    }
    if fast_pc {
        // In fast-pc mode, intra-cycle ALU DAG chaining packs dependent ops in
        // source order via `--t*` temps, so pre-reordering by `schedule_block_ops`
        // only inflates live register pressure.
        return regalloc_with(ir8, max_phys_regs, false);
    }
    // Allocating in scheduled order raises register pressure (values are
    // computed earlier); past the limit, fall back to the original order.
    match regalloc_with(ir8.clone(), max_phys_regs, true) {
        Err(err) if err.is::<RegLimitExceeded>() => regalloc_with(ir8, max_phys_regs, false),
        res => res,
    }
}

#[derive(Debug)]
struct RegLimitExceeded {
    num_vregs: u16,
    max_phys_regs: u16,
    active_count: u16,
}

impl std::fmt::Display for RegLimitExceeded {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "physical register limit exceeded: {} > {} (active={}, reserved={})",
            self.num_vregs, self.max_phys_regs, self.active_count, VREG_START
        )
    }
}

impl std::error::Error for RegLimitExceeded {}

fn regalloc_with(
    mut ir8: Ir8Program,
    max_phys_regs: u16,
    scheduled_order: bool,
) -> anyhow::Result<Ir8Program> {
    if scheduled_order {
        for bb in ir8.func_blocks.iter_mut().flatten() {
            bb.insts = crate::schedule::schedule_block_ops(&bb.insts).concat();
        }
    }

    let owners = build_owner_info(&ir8)?;
    let referenced_vregs = collect_referenced_vregs(&ir8, &owners)?;
    let callee_arg_cliques = collect_callee_arg_cliques(&ir8, &owners);

    let mut allocations: Vec<HashMap<u16, u16>> = vec![HashMap::new(); ir8.func_blocks.len()];
    let mut per_func_max_phys: Vec<u16> = vec![0; ir8.func_blocks.len()];

    for (func_id, blocks) in ir8.func_blocks.iter().enumerate() {
        if blocks.is_empty() {
            continue;
        }

        let live_infos = liveness(blocks, func_id, &owners);
        let (vreg_to_phys, max_phys) = graph_color_vregs(
            blocks,
            &live_infos,
            func_id,
            &owners,
            &referenced_vregs[func_id],
            &callee_arg_cliques[func_id],
        );
        per_func_max_phys[func_id] = max_phys;
        allocations[func_id] = vreg_to_phys;
    }

    // Calls execute callee code on the same register file. To keep caller
    // values (including non-local temporaries) stable across calls, assign
    // each function a disjoint physical register bank.
    let mut func_reg_offsets = vec![0u16; ir8.func_blocks.len()];
    let mut next_reg_base = 0u16;
    for (func_id, max_reg) in per_func_max_phys.iter().copied().enumerate() {
        func_reg_offsets[func_id] = next_reg_base;
        next_reg_base = next_reg_base.saturating_add(max_reg);
    }

    rewrite_vregs_direct(&mut ir8, &owners, &allocations, &func_reg_offsets)?;
    dce_self_copies(&mut ir8);
    compact_physical_vregs(&mut ir8, max_phys_regs)?;
    ir8.cycles.clear();

    Ok(ir8)
}

fn collect_referenced_vregs(
    ir8: &Ir8Program,
    owners: &OwnerInfo,
) -> anyhow::Result<Vec<HashSet<u16>>> {
    let mut referenced = vec![HashSet::new(); ir8.func_blocks.len()];
    for blocks in &ir8.func_blocks {
        for_each_block_reg(blocks, |reg| {
            if let Some(owner) = owners.owner_of(reg) {
                referenced[owner].insert(reg.expect_vreg());
            }
            Ok(())
        })?;
    }
    Ok(referenced)
}

fn collect_callee_arg_cliques(ir8: &Ir8Program, owners: &OwnerInfo) -> Vec<Vec<Vec<u16>>> {
    let mut cliques = vec![Vec::new(); ir8.func_blocks.len()];
    for blocks in &ir8.func_blocks {
        for bb in blocks {
            if let Terminator8::CallSetup {
                callee_arg_vregs, ..
            } = &bb.terminator
            {
                let mut by_owner: HashMap<FuncId, Vec<u16>> = HashMap::new();
                for word in callee_arg_vregs {
                    for reg in word.bytes() {
                        if let Some(owner) = owners.owner_of(reg) {
                            by_owner.entry(owner).or_default().push(reg.expect_vreg());
                        }
                    }
                }
                for (owner, regs) in by_owner {
                    if regs.len() > 1 {
                        cliques[owner].push(regs);
                    }
                }
            }
        }
    }
    cliques
}

/// Exact CFG interference-graph coloring on individual 8-bit virtual registers.
///
/// Builds interference edges via backward liveness within each basic block
/// (two vregs interfere only if one is live at the definition of the other, or
/// both are live-in at function entry — never across disjoint `switch` arms),
/// then colors largest-degree-first with copy-coalescing preference.
fn graph_color_vregs(
    blocks: &[BasicBlock8],
    live_infos: &[LiveInfo],
    func_id: FuncId,
    owners: &OwnerInfo,
    referenced: &HashSet<u16>,
    callee_arg_cliques: &[Vec<u16>],
) -> (HashMap<u16, u16>, u16) {
    let mut all_vregs: Vec<u16> = referenced.iter().copied().collect();
    for info in live_infos {
        for &r in info.live_in.iter().chain(info.live_out.iter()) {
            if belongs_to_func(r, func_id, owners) {
                all_vregs.push(r.expect_vreg());
            }
        }
    }
    all_vregs.sort_unstable();
    all_vregs.dedup();
    let n = all_vregs.len();
    if n == 0 {
        return (HashMap::new(), 0);
    }

    let vreg_to_idx: HashMap<u16, usize> =
        all_vregs.iter().enumerate().map(|(i, &v)| (v, i)).collect();

    let mut adj: Vec<HashSet<usize>> = vec![HashSet::new(); n];
    let mut copy_partners: Vec<Vec<usize>> = vec![Vec::new(); n];

    let add_edge = |adj: &mut [HashSet<usize>], a: usize, b: usize| {
        if a != b {
            adj[a].insert(b);
            adj[b].insert(a);
        }
    };

    // Function-entry live-in values (e.g. parameters) mutually interfere.
    let entry_idxs: Vec<usize> = live_infos
        .first()
        .map(|entry_live| {
            entry_live
                .live_in
                .iter()
                .filter(|&&r| belongs_to_func(r, func_id, owners))
                .filter_map(|r| vreg_to_idx.get(&r.expect_vreg()).copied())
                .collect()
        })
        .unwrap_or_default();
    for i in 0..entry_idxs.len() {
        for j in (i + 1)..entry_idxs.len() {
            add_edge(&mut adj, entry_idxs[i], entry_idxs[j]);
        }
    }
    // Every `CallSetup.callee_arg_vregs` writes all parameter lanes in parallel,
    // so unused parameter lanes must not share a physical register with any
    // other parameter lane or entry live-in register.
    for clique in callee_arg_cliques {
        let idxs: Vec<usize> = clique
            .iter()
            .filter_map(|v| vreg_to_idx.get(v).copied())
            .collect();
        for i in 0..idxs.len() {
            for j in (i + 1)..idxs.len() {
                add_edge(&mut adj, idxs[i], idxs[j]);
            }
            for &e in &entry_idxs {
                add_edge(&mut adj, idxs[i], e);
            }
        }
    }

    for (blk_idx, block) in blocks.iter().enumerate() {
        let mut live: HashSet<usize> = live_infos[blk_idx]
            .live_out
            .iter()
            .filter(|&&r| belongs_to_func(r, func_id, owners))
            .filter_map(|r| vreg_to_idx.get(&r.expect_vreg()).copied())
            .collect();

        // Terminator defs interfere with live_out and with each other.
        let term_defs: Vec<usize> = block
            .terminator
            .defs()
            .into_iter()
            .filter(|&r| belongs_to_func(r, func_id, owners))
            .filter_map(|r| vreg_to_idx.get(&r.expect_vreg()).copied())
            .collect();
        for &d in &term_defs {
            for &l in &live {
                add_edge(&mut adj, d, l);
            }
        }
        for i in 0..term_defs.len() {
            for j in (i + 1)..term_defs.len() {
                add_edge(&mut adj, term_defs[i], term_defs[j]);
            }
        }
        for d in term_defs {
            live.remove(&d);
        }
        for u in block.terminator.uses() {
            if belongs_to_func(u, func_id, owners)
                && let Some(&ui) = vreg_to_idx.get(&u.expect_vreg())
            {
                live.insert(ui);
            }
        }

        // Backward walk over instructions.
        for inst in block.insts.iter().rev() {
            let copy_src = match inst.kind {
                Inst8Kind::Copy(src) if belongs_to_func(src, func_id, owners) => {
                    vreg_to_idx.get(&src.expect_vreg()).copied()
                }
                _ => None,
            };
            let inst_defs: Vec<usize> = inst
                .defs()
                .into_iter()
                .filter(|&r| belongs_to_func(r, func_id, owners))
                .filter_map(|r| vreg_to_idx.get(&r.expect_vreg()).copied())
                .collect();
            for &d in &inst_defs {
                if let Some(s) = copy_src
                    && d != s
                {
                    copy_partners[d].push(s);
                    copy_partners[s].push(d);
                }
                for &l in &live {
                    if Some(l) != copy_src {
                        add_edge(&mut adj, d, l);
                    }
                }
            }
            for d in inst_defs {
                live.remove(&d);
            }
            for u in inst.uses() {
                if belongs_to_func(u, func_id, owners)
                    && let Some(&ui) = vreg_to_idx.get(&u.expect_vreg())
                {
                    live.insert(ui);
                }
            }
        }
    }

    // Largest-degree-first greedy coloring with copy-coalescing preference.
    let mut order: Vec<usize> = (0..n).collect();
    order.sort_by(|&a, &b| adj[b].len().cmp(&adj[a].len()).then_with(|| a.cmp(&b)));

    let mut colors: Vec<Option<u16>> = vec![None; n];
    let mut max_color: u16 = 0;
    let mut neighbor_used: Vec<u32> = Vec::new();
    let mut stamp: u32 = 0;

    for u in order {
        stamp = stamp.wrapping_add(1);
        if stamp == 0 {
            neighbor_used.fill(0);
            stamp = 1;
        }
        for &v in &adj[u] {
            if let Some(c) = colors[v] {
                let ci = c as usize;
                if ci >= neighbor_used.len() {
                    neighbor_used.resize(ci + 1, 0);
                }
                neighbor_used[ci] = stamp;
            }
        }

        // Prefer a copy partner's color if free.
        let mut chosen = None;
        for &p in &copy_partners[u] {
            if let Some(c) = colors[p] {
                let ci = c as usize;
                if ci >= neighbor_used.len() || neighbor_used[ci] != stamp {
                    chosen = Some(c);
                    break;
                }
            }
        }

        let color = chosen.unwrap_or_else(|| {
            let mut c = 0u16;
            while (c as usize) < neighbor_used.len() && neighbor_used[c as usize] == stamp {
                c += 1;
            }
            c
        });

        colors[u] = Some(color);
        max_color = max_color.max(color + 1);
    }

    let mut vreg_to_phys = HashMap::with_capacity(n);
    for (i, &v) in all_vregs.iter().enumerate() {
        vreg_to_phys.insert(v, colors[i].unwrap());
    }
    (vreg_to_phys, max_color)
}

fn rewrite_vregs_direct(
    prog: &mut Ir8Program,
    owners: &OwnerInfo,
    allocations: &[HashMap<u16, u16>],
    func_reg_offsets: &[u16],
) -> anyhow::Result<()> {
    remap_program_vregs(prog, &mut |v| {
        let Val8::VReg(idx) = v else {
            return Ok(v);
        };
        if idx < VREG_START {
            return Ok(v);
        }
        let owner = *owners
            .owner_by_vreg
            .get(&v)
            .with_context(|| format!("virtual register v{} has no owning function", idx))?;
        let local_phys = *allocations[owner]
            .get(&idx)
            .with_context(|| format!("missing allocation for vreg {} in func {}", idx, owner))?;
        let phys = VREG_START
            .checked_add(func_reg_offsets[owner])
            .and_then(|base| base.checked_add(local_phys))
            .with_context(|| format!("physical register overflow mapping v{}", idx))?;
        Ok(Val8::VReg(phys))
    })
}

fn for_each_block_reg(
    blocks: &[BasicBlock8],
    mut f: impl FnMut(Val8) -> anyhow::Result<()>,
) -> anyhow::Result<()> {
    for bb in blocks {
        for inst in &bb.insts {
            for r in inst.defs().into_iter().chain(inst.uses()) {
                f(r)?;
            }
        }
        for r in bb.terminator.defs().into_iter().chain(bb.terminator.uses()) {
            f(r)?;
        }
    }
    Ok(())
}

fn rpo_for_blocks(blocks: &[BasicBlock8]) -> (Vec<Vec<usize>>, Vec<usize>) {
    let pc_to_idx: HashMap<Pc, usize> = blocks.iter().enumerate().map(|(i, b)| (b.id, i)).collect();
    let succ: Vec<Vec<usize>> = blocks
        .iter()
        .map(|b| {
            b.terminator
                .successors()
                .into_iter()
                .filter_map(|pc| pc_to_idx.get(&pc).copied())
                .collect()
        })
        .collect();
    let order = rpo_indices(&succ);
    (succ, order)
}

fn build_owner_info(ir8: &Ir8Program) -> anyhow::Result<OwnerInfo> {
    let mut owner_by_vreg: HashMap<Val8, FuncId> = HashMap::new();

    let mut local_cursor = VREG_START;
    for (func_id, &num_locals) in ir8.func_num_locals.iter().enumerate() {
        // TODO(i64): local vreg ownership currently allocates 4 registers per value word.
        let local_bytes = num_locals as u16 * 4;
        for i in 0..local_bytes {
            owner_by_vreg.insert(Val8::reg(local_cursor + i), func_id);
        }
        local_cursor = local_cursor.saturating_add(local_bytes);
    }
    let fresh_start = local_cursor;

    for (func_id, blocks) in ir8.func_blocks.iter().enumerate() {
        for_each_block_reg(blocks, |reg| {
            if reg.expect_vreg() >= fresh_start {
                assign_owner(&mut owner_by_vreg, reg, func_id)?;
            }
            Ok(())
        })?;
    }

    Ok(OwnerInfo { owner_by_vreg })
}

fn assign_owner(
    owner_by_vreg: &mut HashMap<Val8, FuncId>,
    reg: Val8,
    func_id: FuncId,
) -> anyhow::Result<()> {
    if let Some(prev) = owner_by_vreg.insert(reg, func_id)
        && prev != func_id
    {
        bail!(
            "vreg r{} is referenced by multiple functions ({} and {})",
            reg.expect_vreg(),
            prev,
            func_id
        );
    }
    Ok(())
}

fn collect_referenced_groups(
    ir8: &Ir8Program,
    owners: &OwnerInfo,
) -> anyhow::Result<Vec<HashSet<GroupId>>> {
    let mut referenced = vec![HashSet::new(); ir8.func_blocks.len()];

    for blocks in &ir8.func_blocks {
        for_each_block_reg(blocks, |reg| {
            if reg.expect_vreg() >= VREG_START {
                let func_id = owners
                    .owner_of(reg)
                    .with_context(|| format!("missing owner for vreg r{}", reg.expect_vreg()))?;
                referenced[func_id].insert(group_of(reg));
            }
            Ok(())
        })?;
    }

    Ok(referenced)
}

fn liveness(blocks: &[BasicBlock8], func_id: FuncId, owners: &OwnerInfo) -> Vec<LiveInfo> {
    let n = blocks.len();
    if n == 0 {
        return Vec::new();
    }
    let (succ, order) = rpo_for_blocks(blocks);

    let (uses, defs): (Vec<HashSet<Val8>>, Vec<HashSet<Val8>>) = blocks
        .iter()
        .map(|b| block_use_def(b, func_id, owners))
        .unzip();

    let mut live_in: Vec<HashSet<Val8>> = vec![HashSet::new(); n];
    let mut live_out: Vec<HashSet<Val8>> = vec![HashSet::new(); n];

    let mut changed = true;
    while changed {
        changed = false;
        for &i in order.iter().rev() {
            let mut new_out = HashSet::new();
            for &j in &succ[i] {
                new_out.extend(live_in[j].iter().copied());
            }

            let mut new_in = new_out.clone();
            new_in.retain(|v| !defs[i].contains(v));
            new_in.extend(uses[i].iter().copied());

            if new_out != live_out[i] || new_in != live_in[i] {
                changed = true;
                live_out[i] = new_out;
                live_in[i] = new_in;
            }
        }
    }

    (0..n)
        .map(|i| LiveInfo {
            live_in: std::mem::take(&mut live_in[i]),
            live_out: std::mem::take(&mut live_out[i]),
        })
        .collect()
}

fn block_use_def(
    block: &BasicBlock8,
    func_id: FuncId,
    owners: &OwnerInfo,
) -> (HashSet<Val8>, HashSet<Val8>) {
    let mut uses = HashSet::new();
    let mut defs = HashSet::new();

    let note_use = |reg: Val8, uses: &mut HashSet<Val8>, defs: &HashSet<Val8>| {
        if belongs_to_func(reg, func_id, owners) && !defs.contains(&reg) {
            uses.insert(reg);
        }
    };
    let note_def = |reg: Val8, defs: &mut HashSet<Val8>| {
        if belongs_to_func(reg, func_id, owners) {
            defs.insert(reg);
        }
    };

    for inst in &block.insts {
        for reg in inst.uses() {
            note_use(reg, &mut uses, &defs);
        }
        for reg in inst.defs() {
            note_def(reg, &mut defs);
        }
    }

    for reg in block.terminator.uses() {
        note_use(reg, &mut uses, &defs);
    }
    for reg in block.terminator.defs() {
        note_def(reg, &mut defs);
    }

    (uses, defs)
}

fn rpo_indices(succ: &[Vec<usize>]) -> Vec<usize> {
    fn dfs(node: usize, succ: &[Vec<usize>], vis: &mut [bool], post: &mut Vec<usize>) {
        if vis[node] {
            return;
        }
        vis[node] = true;
        for &next in &succ[node] {
            dfs(next, succ, vis, post);
        }
        post.push(node);
    }

    let n = succ.len();
    if n == 0 {
        return Vec::new();
    }

    let mut vis = vec![false; n];
    let mut post = Vec::with_capacity(n);

    dfs(0, succ, &mut vis, &mut post);
    for i in 0..n {
        if !vis[i] {
            dfs(i, succ, &mut vis, &mut post);
        }
    }

    post.reverse();
    post
}

fn build_intervals(
    blocks: &[BasicBlock8],
    live_infos: &[LiveInfo],
    func_id: FuncId,
    owners: &OwnerInfo,
) -> IntervalBuild {
    let (_, order) = rpo_for_blocks(blocks);

    let mut intervals: HashMap<Val8, Interval> = HashMap::new();
    let mut block_ranges = vec![(0u32, 0u32); blocks.len()];

    let touch_all =
        |regs: Vec<Val8>, intervals: &mut HashMap<Val8, Interval>, pos: u32, is_def: bool| {
            for reg in regs
                .into_iter()
                .filter(|&reg| belongs_to_func(reg, func_id, owners))
            {
                touch_interval(intervals, reg, pos, is_def);
            }
        };

    let mut pos: u32 = 0;
    for &idx in &order {
        let block = &blocks[idx];
        let start = pos;

        for inst in &block.insts {
            let p = pos;
            pos += 1;
            touch_all(inst.uses(), &mut intervals, p, false);
            touch_all(inst.defs(), &mut intervals, p, true);
        }

        let p = pos;
        pos += 1;
        touch_all(block.terminator.uses(), &mut intervals, p, false);
        touch_all(block.terminator.defs(), &mut intervals, p, true);

        block_ranges[idx] = (start, pos.saturating_sub(1));
    }

    for (i, live) in live_infos.iter().enumerate() {
        let (start, end) = block_ranges[i];

        for &reg in &live.live_in {
            let it = intervals
                .entry(reg)
                .or_insert(Interval { start, end: start });
            it.start = it.start.min(start);
            it.end = it.end.max(start);
        }

        for &reg in &live.live_out {
            let it = intervals.entry(reg).or_insert(Interval { start, end });
            it.start = it.start.min(start);
            it.end = it.end.max(end);
        }
    }

    IntervalBuild {
        intervals,
        block_ranges,
    }
}

fn touch_interval(intervals: &mut HashMap<Val8, Interval>, reg: Val8, pos: u32, is_def: bool) {
    let it = intervals.entry(reg).or_insert(Interval {
        start: pos,
        end: pos,
    });
    if is_def {
        it.start = it.start.min(pos);
    }
    it.end = it.end.max(pos);
}

fn group_intervals(intervals: &HashMap<Val8, Interval>) -> HashMap<GroupId, Interval> {
    let mut grouped = HashMap::new();

    for (&reg, &it) in intervals {
        let group = group_of(reg);
        let g = grouped.entry(group).or_insert(it);
        g.start = g.start.min(it.start);
        g.end = g.end.max(it.end);
    }

    grouped
}

fn linear_scan(
    group_intervals: HashMap<GroupId, Interval>,
    copy_partners: &HashMap<GroupId, Vec<GroupId>>,
) -> AllocationResult {
    if group_intervals.is_empty() {
        return AllocationResult::default();
    }

    let mut intervals: Vec<(GroupId, Interval)> = group_intervals.into_iter().collect();
    intervals.sort_by_key(|(group, it)| (it.start, it.end, *group));

    #[derive(Clone, Copy)]
    struct Active {
        group: GroupId,
        end: u32,
        phys_group: u16,
    }

    let mut active: Vec<Active> = Vec::new();
    let mut free_phys = FreePool::default();
    let mut next_phys: u16 = 1;

    let mut group_to_phys = HashMap::new();
    let mut max_phys_group = 0u16;

    for (group, it) in intervals {
        let mut i = 0;
        while i < active.len() {
            if active[i].end < it.start {
                free_phys.insert(active[i].phys_group, active[i].end);
                active.swap_remove(i);
            } else {
                i += 1;
            }
        }

        // Prefer a phys group that a copy partner already holds when that
        // phys is currently free; collapses cross-group rename copies into
        // self-copies that the post-rewrite DCE deletes.
        let biased = copy_partners.get(&group).and_then(|partners| {
            partners.iter().find_map(|p| {
                let phys = *group_to_phys.get(p)?;
                free_phys.contains(phys).then_some(phys)
            })
        });

        let phys_group = if let Some(p) = biased {
            free_phys.remove(p);
            p
        } else if let Some(p) = free_phys.pop_oldest() {
            p
        } else {
            let p = next_phys;
            next_phys = next_phys.saturating_add(1);
            p
        };

        max_phys_group = max_phys_group.max(phys_group);
        group_to_phys.insert(group, phys_group);
        active.push(Active {
            group,
            end: it.end,
            phys_group,
        });
        active.sort_by_key(|a| (a.end, a.group));
    }

    AllocationResult {
        group_to_phys,
        max_phys_group,
    }
}

/// Free physical groups, handed out least recently freed first: the group
/// freed last is the most likely to still be read in the cycle the new
/// value is written, a false dependency for the scheduler.
#[derive(Default)]
struct FreePool {
    freed_at: HashMap<u16, u32>,
    by_age: BTreeSet<(u32, u16)>,
}

impl FreePool {
    fn insert(&mut self, phys: u16, at: u32) {
        if let Some(old) = self.freed_at.insert(phys, at) {
            self.by_age.remove(&(old, phys));
        }
        self.by_age.insert((at, phys));
    }

    fn contains(&self, phys: u16) -> bool {
        self.freed_at.contains_key(&phys)
    }

    fn remove(&mut self, phys: u16) {
        if let Some(at) = self.freed_at.remove(&phys) {
            self.by_age.remove(&(at, phys));
        }
    }

    fn pop_oldest(&mut self) -> Option<u16> {
        let (_, phys) = self.by_age.pop_first()?;
        self.freed_at.remove(&phys);
        Some(phys)
    }
}

fn collect_copy_partners(
    blocks: &[BasicBlock8],
    func_id: FuncId,
    owners: &OwnerInfo,
) -> HashMap<GroupId, Vec<GroupId>> {
    let mut partners: HashMap<GroupId, Vec<GroupId>> = HashMap::new();
    let mut seen: HashMap<GroupId, HashSet<GroupId>> = HashMap::new();

    let mut record = |a: GroupId, b: GroupId| {
        if seen.entry(a).or_default().insert(b) {
            partners.entry(a).or_default().push(b);
        }
    };

    for bb in blocks {
        for inst in &bb.insts {
            let Some(dst) = inst.dst else {
                continue;
            };
            let Inst8Kind::Copy(src) = inst.kind else {
                continue;
            };
            if src.is_imm() {
                continue;
            }
            if !belongs_to_func(dst, func_id, owners) || !belongs_to_func(src, func_id, owners) {
                continue;
            }
            let d = dst.expect_vreg();
            let s = src.expect_vreg();
            if d < VREG_START || s < VREG_START {
                continue;
            }
            if d % 4 != s % 4 {
                continue;
            }
            let dg = d / 4;
            let sg = s / 4;
            if dg == sg {
                continue;
            }
            record(dg, sg);
            record(sg, dg);
        }
    }

    partners
}

// After regalloc rewrites virtual regs to physical, sweep self-copies
// (`phys = copy phys`) that the copy-bias coalescer collapsed.
fn dce_self_copies(prog: &mut Ir8Program) {
    for blocks in &mut prog.func_blocks {
        for bb in blocks.iter_mut() {
            bb.insts.retain(|inst| match inst.kind {
                Inst8Kind::Copy(src) => inst.dst != Some(src),
                _ => true,
            });
        }
    }
}

fn rewrite_vregs(
    prog: &mut Ir8Program,
    owners: &OwnerInfo,
    allocations: &[HashMap<GroupId, u16>],
    func_group_offsets: &[u16],
) -> anyhow::Result<()> {
    remap_program_vregs(prog, &mut |v| {
        map_vreg(v, owners, allocations, func_group_offsets)
    })
}

fn map_vreg(
    reg: Val8,
    owners: &OwnerInfo,
    allocations: &[HashMap<GroupId, u16>],
    func_group_offsets: &[u16],
) -> anyhow::Result<Val8> {
    if reg.is_imm() {
        return Ok(reg);
    }
    let reg_idx = reg.expect_vreg();
    if reg_idx < VREG_START {
        return Ok(reg);
    }

    let owner = owners
        .owner_of(reg)
        .with_context(|| format!("missing owner for vreg r{reg_idx}"))?;
    // TODO(i64): group/lane decomposition assumes 4 lanes per logical value.
    let group = reg_idx / 4;
    let lane = reg_idx % 4;

    let local_phys_group = allocations[owner]
        .get(&group)
        .copied()
        .with_context(|| format!("missing allocation for group {} (vreg r{})", group, reg_idx))?;
    let phys_group = func_group_offsets[owner].saturating_add(local_phys_group);

    Ok(Val8::reg(phys_group * 4 + lane))
}

fn map_word_vals(
    w: &mut Word,
    f: &mut impl FnMut(Val8) -> anyhow::Result<Val8>,
) -> anyhow::Result<()> {
    w.b0 = f(w.b0)?;
    w.b1 = f(w.b1)?;
    w.b2 = f(w.b2)?;
    w.b3 = f(w.b3)?;
    Ok(())
}

fn map_value_words(
    value: &mut crate::ir8::ValueWords,
    f: &mut impl FnMut(Val8) -> anyhow::Result<Val8>,
) -> anyhow::Result<()> {
    map_word_vals(&mut value.lo, f)?;
    if let Some(hi) = &mut value.hi {
        map_word_vals(hi, f)?;
    }
    Ok(())
}

fn map_word_vals_through_lane(
    w: &mut Word,
    lane: u8,
    f: &mut impl FnMut(Val8) -> anyhow::Result<Val8>,
) -> anyhow::Result<()> {
    for idx in 0..=lane {
        let slot = match idx {
            0 => &mut w.b0,
            1 => &mut w.b1,
            2 => &mut w.b2,
            3 => &mut w.b3,
            _ => unreachable!("word lane must be in 0..=3"),
        };
        *slot = f(*slot)?;
    }
    Ok(())
}

fn map_inst_kind_vals(
    kind: &mut Inst8Kind,
    f: &mut impl FnMut(Val8) -> anyhow::Result<Val8>,
) -> anyhow::Result<()> {
    match kind {
        Inst8Kind::Copy(s)
        | Inst8Kind::BoolNot(s)
        | Inst8Kind::Putchar(s)
        | Inst8Kind::GlobalSetByte { val: s, .. }
        | Inst8Kind::CsStore { val: s, .. }
        | Inst8Kind::ExcFlagSet { val: s }
        | Inst8Kind::ExcTagSet { val: s, .. }
        | Inst8Kind::ExcPayloadSet { val: s, .. } => *s = f(*s)?,
        Inst8Kind::PutcharIf { val: a, enable: b }
        | Inst8Kind::Sub(a, b)
        | Inst8Kind::MulLo(a, b)
        | Inst8Kind::MulHi(a, b)
        | Inst8Kind::And8(a, b)
        | Inst8Kind::Or8(a, b)
        | Inst8Kind::Xor8(a, b)
        | Inst8Kind::Eq(a, b)
        | Inst8Kind::Ne(a, b)
        | Inst8Kind::LtU(a, b)
        | Inst8Kind::GeU(a, b) => {
            *a = f(*a)?;
            *b = f(*b)?;
        }
        Inst8Kind::Sel(c, l, r) => {
            *l = f(*l)?;
            *r = f(*r)?;
            *c = f(*c)?;
        }
        Inst8Kind::Add32Byte { lhs, rhs, lane }
        | Inst8Kind::Sub32Byte { lhs, rhs, lane }
        | Inst8Kind::Mul32Byte { lhs, rhs, lane } => {
            map_word_vals_through_lane(lhs, *lane, f)?;
            map_word_vals_through_lane(rhs, *lane, f)?;
        }
        Inst8Kind::DivRem32ConstByte { lhs, .. } => map_word_vals(lhs, f)?,
        Inst8Kind::DivRem32Byte { lhs, rhs, .. }
        | Inst8Kind::Sub32Borrow { lhs, rhs }
        | Inst8Kind::Cmp32 { lhs, rhs, .. } => {
            map_word_vals(lhs, f)?;
            map_word_vals(rhs, f)?;
        }
        Inst8Kind::BoolAnd(op) | Inst8Kind::BoolOr(op) => *op = op.try_map_vals(&mut *f)?,
        Inst8Kind::LoadMem { addr, .. }
        | Inst8Kind::MemInc32 { addr, .. }
        | Inst8Kind::RomReadByte { idx: addr, .. } => {
            addr.lo = f(addr.lo)?;
            addr.hi = f(addr.hi)?;
            addr.b2 = f(addr.b2)?;
        }
        Inst8Kind::StoreMem { addr, val, .. } => {
            addr.lo = f(addr.lo)?;
            addr.hi = f(addr.hi)?;
            addr.b2 = f(addr.b2)?;
            *val = f(*val)?;
        }
        Inst8Kind::Getchar { .. }
        | Inst8Kind::RandomByte { .. }
        | Inst8Kind::CsStorePc { .. }
        | Inst8Kind::CsLoadPc { .. }
        | Inst8Kind::CsAlloc(_)
        | Inst8Kind::CsFree(_)
        | Inst8Kind::GlobalGetByte { .. }
        | Inst8Kind::CsLoad { .. }
        | Inst8Kind::ExcFlagGet
        | Inst8Kind::ExcTagGet { .. }
        | Inst8Kind::ExcPayloadGet { .. } => {}
    }
    Ok(())
}

fn map_terminator_vals(
    term: &mut Terminator8,
    f: &mut impl FnMut(Val8) -> anyhow::Result<Val8>,
) -> anyhow::Result<()> {
    match term {
        Terminator8::Goto(_) | Terminator8::Trap(_) => {}
        Terminator8::Branch { cond, .. } => {
            *cond = f(*cond)?;
        }
        Terminator8::Switch { index, .. } => {
            *index = f(*index)?;
        }
        Terminator8::CallSetup {
            args,
            callee_arg_vregs,
            ..
        } => {
            for w in args {
                map_word_vals(w, f)?;
            }
            for w in callee_arg_vregs {
                map_word_vals(w, f)?;
            }
        }
        Terminator8::Return { val } | Terminator8::Exit { val } => {
            if let Some(w) = val {
                map_value_words(w, f)?;
            }
        }
    }
    Ok(())
}

fn remap_program_vregs(
    prog: &mut Ir8Program,
    f: &mut impl FnMut(Val8) -> anyhow::Result<Val8>,
) -> anyhow::Result<()> {
    for blocks in &mut prog.func_blocks {
        for bb in blocks {
            for inst in &mut bb.insts {
                if let Some(dst) = inst.dst {
                    inst.dst = Some(f(dst)?);
                }
                map_inst_kind_vals(&mut inst.kind, f)?;
            }
            map_terminator_vals(&mut bb.terminator, f)?;
        }
    }
    Ok(())
}

fn belongs_to_func(reg: Val8, func_id: FuncId, owners: &OwnerInfo) -> bool {
    matches!(reg.reg_index(), Some(idx) if idx >= VREG_START)
        && owners.owner_of(reg) == Some(func_id)
}

fn group_of(reg: Val8) -> GroupId {
    // TODO(i64): register groups are currently packed as 4-byte words.
    reg.expect_vreg() / 4
}

fn compact_physical_vregs(prog: &mut Ir8Program, max_phys_regs: u16) -> anyhow::Result<()> {
    let mut active = BTreeSet::new();
    for blocks in &prog.func_blocks {
        for_each_block_reg(blocks, |r| {
            if r.expect_vreg() >= VREG_START {
                active.insert(r.expect_vreg());
            }
            Ok(())
        })?;
    }

    let active_count: u16 = active
        .len()
        .try_into()
        .context("too many active physical registers to index in u16")?;
    let num_vregs = VREG_START.saturating_add(active_count);
    if num_vregs > max_phys_regs {
        return Err(RegLimitExceeded {
            num_vregs,
            max_phys_regs,
            active_count,
        }
        .into());
    }

    if active.is_empty() {
        prog.num_vregs = VREG_START;
        return Ok(());
    }

    let mut dense_map = HashMap::new();
    for (i, reg) in active.into_iter().enumerate() {
        dense_map.insert(Val8::reg(reg), Val8::reg(VREG_START + i as u16));
    }

    remap_program_vregs(prog, &mut |v| remap_dense_reg(v, &dense_map))?;
    prog.num_vregs = num_vregs;
    Ok(())
}

fn remap_dense_reg(val: Val8, dense_map: &HashMap<Val8, Val8>) -> anyhow::Result<Val8> {
    let reg = match val {
        Val8::Imm(_) => return Ok(val),
        Val8::VReg(reg) => reg,
    };
    if reg < VREG_START {
        return Ok(val);
    }
    dense_map
        .get(&val)
        .copied()
        .with_context(|| format!("missing dense remap for physical vreg r{}", reg))
}

#[cfg(test)]
mod tests {
    use std::collections::{HashMap, HashSet};

    use super::regalloc;
    use crate::constants::DEFAULT_MAX_PHYS_REGS;
    use crate::ir8::{
        Addr, BasicBlock8, CallTarget, Inst8, Inst8Kind, Ir8Program, Pc, Terminator8, Val8,
        ValueWords, Word,
    };

    fn regs_in_func(blocks: &[BasicBlock8]) -> HashSet<Val8> {
        let mut out = HashSet::new();
        super::for_each_block_reg(blocks, |r| {
            out.insert(r);
            Ok(())
        })
        .unwrap();
        out
    }

    fn bb(id: u16, insts: Vec<Inst8>, terminator: Terminator8) -> BasicBlock8 {
        BasicBlock8 {
            id: Pc::new(id),
            insts,
            terminator,
        }
    }

    fn cp(dst: u16, src: Val8) -> Inst8 {
        Inst8::with_dst(Val8::reg(dst), Inst8Kind::Copy(src))
    }

    fn mk_prog(
        entry_func: u32,
        num_vregs: u16,
        func_blocks: Vec<Vec<BasicBlock8>>,
        func_num_locals: Vec<u32>,
        mem: usize,
    ) -> Ir8Program {
        let func_entries = func_blocks.iter().map(|b| b[0].id).collect();
        Ir8Program {
            entry_func,
            num_vregs,
            func_blocks,
            func_entries,
            func_num_locals,
            cycles: vec![],
            memory_end: mem as u32,
            init_bytes: vec![0; mem],
            global_init: vec![],
        }
    }

    #[test]
    fn regalloc_linear_scan_tie_breaks_by_group_id() {
        let mut grouped = HashMap::new();
        grouped.insert(20, super::Interval { start: 1, end: 10 });
        grouped.insert(10, super::Interval { start: 1, end: 10 });
        let alloc = super::linear_scan(grouped, &HashMap::new());
        assert_eq!(alloc.group_to_phys.get(&10), Some(&1));
        assert_eq!(alloc.group_to_phys.get(&20), Some(&2));
    }

    #[test]
    fn regalloc_separates_physical_banks_per_function() {
        let r = Val8::reg;
        let func0 = vec![bb(
            0,
            vec![
                cp(8, Val8::imm(1)),
                cp(9, Val8::imm(0)),
                cp(10, Val8::imm(0)),
                cp(11, Val8::imm(0)),
            ],
            Terminator8::Return {
                val: Some(ValueWords::one(Word::new(r(8), r(9), r(10), r(11)))),
            },
        )];
        let func1 = vec![
            bb(
                1000,
                vec![cp(12, Val8::imm(0)), cp(13, Val8::imm(0))],
                Terminator8::CallSetup {
                    callee_entry: CallTarget::Pc(Pc::new(0)),
                    cont: Pc::new(1001),
                    args: vec![],
                    callee_arg_vregs: vec![],
                },
            ),
            bb(
                1001,
                vec![Inst8::no_dst(Inst8Kind::StoreMem {
                    base: 12,
                    addr: Addr::new(r(12), r(13)),
                    lane: 0,
                    val: r(0),
                })],
                Terminator8::Exit { val: None },
            ),
        ];

        let out = regalloc(
            mk_prog(1, 16, vec![func0, func1], vec![0, 0], 64),
            DEFAULT_MAX_PHYS_REGS,
        )
        .expect("regalloc should succeed");

        let mut f0_regs = regs_in_func(&out.func_blocks[0]);
        let mut f1_regs = regs_in_func(&out.func_blocks[1]);
        f0_regs.retain(|r| r.expect_vreg() >= 8);
        f1_regs.retain(|r| r.expect_vreg() >= 8);

        let overlap: HashSet<Val8> = f0_regs.intersection(&f1_regs).copied().collect();
        assert!(
            overlap.is_empty(),
            "functions should not share physical regs: overlap={overlap:?}"
        );
    }

    #[test]
    fn regalloc_compacts_physical_vregs_to_dense_range() {
        let r = Val8::reg;
        let prog = mk_prog(
            0,
            28,
            vec![vec![
                bb(
                    0,
                    vec![
                        cp(8, Val8::imm(1)),
                        cp(9, Val8::imm(2)),
                        Inst8::with_dst(r(20), Inst8Kind::Sub(r(8), r(9))),
                    ],
                    Terminator8::Goto(Pc::new(1)),
                ),
                bb(
                    1,
                    vec![cp(21, r(20))],
                    Terminator8::Return {
                        val: Some(ValueWords::one(Word::new(r(21), r(0), r(1), r(2)))),
                    },
                ),
            ]],
            vec![0],
            0,
        );

        let out = regalloc(prog, DEFAULT_MAX_PHYS_REGS).expect("regalloc should succeed");
        let mut regs: Vec<u16> = out
            .func_blocks
            .iter()
            .flat_map(|b| regs_in_func(b))
            .map(|r| r.expect_vreg())
            .filter(|&idx| idx >= 8)
            .collect();
        regs.sort_unstable();
        regs.dedup();
        assert_eq!(regs, (8..out.num_vregs).collect::<Vec<u16>>());
    }

    #[test]
    fn regalloc_enforces_physical_register_limit_256() {
        let r = Val8::reg;
        let mut insts = Vec::new();
        let mut args = Vec::new();
        for g in 0..64u16 {
            let b = 8 + g * 4;
            for i in 0..4 {
                insts.push(cp(b + i, Val8::imm(i as u8 + 1)));
            }
            args.push(Word::new(r(b), r(b + 1), r(b + 2), r(b + 3)));
        }

        let prog = mk_prog(
            0,
            264,
            vec![vec![
                bb(
                    0,
                    insts,
                    Terminator8::CallSetup {
                        callee_entry: CallTarget::Pc(Pc::new(0)),
                        cont: Pc::new(1),
                        args,
                        callee_arg_vregs: vec![],
                    },
                ),
                bb(1, vec![], Terminator8::Exit { val: None }),
            ]],
            vec![0],
            0,
        );

        let err = regalloc(prog, DEFAULT_MAX_PHYS_REGS)
            .err()
            .expect("regalloc should fail when exceeding 256 registers");
        assert!(err.to_string().contains("physical register limit exceeded"));
    }

    #[test]
    fn regalloc_ignores_dead_high_lanes_in_projected_byte_ops() {
        let r = Val8::reg;
        let prog = mk_prog(
            0,
            16,
            vec![vec![bb(
                0,
                vec![
                    cp(4, Val8::imm(1)),
                    Inst8::with_dst(
                        r(5),
                        Inst8Kind::Add32Byte {
                            lhs: Word::new(r(4), r(12), r(13), r(14)),
                            rhs: Word::from_u32_imm(2),
                            lane: 0,
                        },
                    ),
                ],
                Terminator8::Exit {
                    val: Some(ValueWords::one(Word::narrow(r(5)))),
                },
            )]],
            vec![1],
            0,
        );

        regalloc(prog, DEFAULT_MAX_PHYS_REGS)
            .expect("regalloc should ignore dead projected-byte lanes");
    }
}
