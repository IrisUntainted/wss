use std::collections::HashMap;

use anyhow::{Context, bail};

use crate::constants::{
    SCHEDULE_MAX_COMPLEXITY_PER_CYCLE, SCHEDULE_MAX_OPS_PER_CYCLE, SCHEDULE_MAX_STORE_MEM_PER_CYCLE,
};
use crate::ir8::{Addr, CallTarget, Cycle, Inst8, Inst8Kind, Ir8Program, Pc, Terminator8};

#[derive(Clone)]
struct ScheduledBlock {
    old_pc: Pc,
    op_groups: Vec<Vec<Inst8>>,
    terminator: Terminator8,
    new_pcs: Vec<Pc>,
}

#[derive(Default)]
struct PendingCycle {
    ops: Vec<Inst8>,
    complexity: usize,
    mem_store_count: usize,
}

impl PendingCycle {
    fn can_append(
        &self,
        inst: &Inst8,
        profile: InstProfile,
        max_ops: usize,
        max_complexity: usize,
    ) -> bool {
        !self.ops.is_empty()
            && !profile.is_getchar
            && (!profile.is_store_mem || self.mem_store_count < SCHEDULE_MAX_STORE_MEM_PER_CYCLE)
            && (self.ops.len() < max_ops)
            && (self.complexity + profile.complexity <= max_complexity)
            && self
                .ops
                .iter()
                .all(|prev| can_share_cycle_after(prev, inst))
    }

    fn push(&mut self, inst: Inst8, profile: InstProfile) {
        self.mem_store_count += usize::from(profile.is_store_mem);
        self.complexity += profile.complexity;
        self.ops.push(inst);
    }

    fn take(&mut self) -> Vec<Inst8> {
        let ops = std::mem::take(&mut self.ops);
        *self = Self::default();
        ops
    }
}

#[derive(Clone, Copy)]
struct InstProfile {
    is_getchar: bool,
    is_store_mem: bool,
    complexity: usize,
}

impl InstProfile {
    fn from_inst(inst: &Inst8) -> Self {
        let kind = &inst.kind;
        Self {
            is_getchar: matches!(kind, Inst8Kind::Getchar { blocking: true }),
            is_store_mem: matches!(kind, Inst8Kind::StoreMem { .. }),
            complexity: inst_complexity(kind),
        }
    }
}

#[cfg(test)]
pub fn schedule(ir8: &mut Ir8Program) -> anyhow::Result<()> {
    schedule_with_config(ir8, false, false, false)
}

pub fn schedule_with_config(
    ir8: &mut Ir8Program,
    fast_pc: bool,
    js_memory: bool,
    js_coprocessor: bool,
) -> anyhow::Result<()> {
    let mut scheduled_funcs: Vec<Vec<ScheduledBlock>> = Vec::with_capacity(ir8.func_blocks.len());
    let mut first_pc_map: HashMap<Pc, Pc> = HashMap::new();

    let mut next_pc: u32 = 0;

    for (func_id, blocks) in ir8.func_blocks.iter().enumerate() {
        let mut scheduled_blocks = Vec::with_capacity(blocks.len());
        for block in blocks {
            let mut groups = if fast_pc {
                schedule_block_ops_fast_pc(
                    &block.insts,
                    &block.terminator,
                    js_memory,
                    js_coprocessor,
                )
            } else {
                schedule_block_ops_with_limits(
                    &block.insts,
                    SCHEDULE_MAX_OPS_PER_CYCLE,
                    SCHEDULE_MAX_COMPLEXITY_PER_CYCLE,
                )
            };
            if groups.is_empty() {
                groups.push(Vec::new());
            }
            scheduled_blocks.push(ScheduledBlock {
                old_pc: block.id,
                op_groups: groups,
                terminator: block.terminator.clone(),
                new_pcs: Vec::new(),
            });
        }

        for block in &mut scheduled_blocks {
            block.new_pcs = Vec::with_capacity(block.op_groups.len());
            for _ in 0..block.op_groups.len() {
                if next_pc > u32::from(u16::MAX) {
                    bail!(
                        "program exceeds u16 PC space while scheduling function {}",
                        func_id
                    );
                }
                let pc = Pc::new(next_pc as u16);
                next_pc += 1;
                block.new_pcs.push(pc);
            }
            first_pc_map.insert(block.old_pc, block.new_pcs[0]);
        }

        scheduled_funcs.push(scheduled_blocks);
    }

    let cycles: Vec<Cycle> = scheduled_funcs
        .iter()
        .flat_map(|scheduled_blocks| scheduled_blocks.iter())
        .flat_map(|block| {
            block
                .op_groups
                .iter()
                .enumerate()
                .map(|(i, ops)| -> anyhow::Result<Cycle> {
                    let term = if i + 1 < block.op_groups.len() {
                        Terminator8::Goto(block.new_pcs[i + 1])
                    } else {
                        rewrite_term_pcs(block.terminator.clone(), &first_pc_map)?
                    };
                    let ops = ops
                        .iter()
                        .cloned()
                        .map(|inst| rewrite_inst_pcs(inst, &first_pc_map))
                        .collect::<anyhow::Result<Vec<_>>>()?;

                    Ok(Cycle {
                        pc: block.new_pcs[i],
                        ops,
                        terminator: term,
                    })
                })
        })
        .collect::<anyhow::Result<Vec<_>>>()?;

    debug_assert!(cycles.is_sorted_by_key(|c| c.pc.index()));
    // Imported functions have no blocks, so their entries stay unmapped.
    for pc in &mut ir8.func_entries {
        if let Some(&new_pc) = first_pc_map.get(pc) {
            *pc = new_pc;
        }
    }
    ir8.cycles = cycles;
    Ok(())
}

/// Intra-cycle ALU DAG chaining scheduler for `--fast-pc` (`#pN`) mode.
///
/// Packs sequential pure-ALU / copy / cmp / select / store / rom-read chains
/// into the same cycle via intra-cycle CSS temps (`--t0..--tM`), breaking only
/// on:
/// - `LoadMem` in `js_memory` mode whose address depends on a same-cycle def
///   (Phase 2 `#lN` only sees latched `--_2*` registers)
/// - `StoreMem` / `LoadMem` / `Cs*` / `Global*` / `IO` effect conflicts
/// - Blocking `Getchar`
/// - Per-cycle caps (ops, complexity, temps, chain depth, store slots)
/// - Trailing JS-coprocessor `CallSetup` whose operands were defined in the
///   last cycle (appends a trailing empty cycle so Phase 2 sees latched args).
fn schedule_block_ops_fast_pc(
    insts: &[Inst8],
    terminator: &Terminator8,
    js_memory: bool,
    js_coprocessor: bool,
) -> Vec<Vec<Inst8>> {
    const MAX_FAST_OPS: usize = 96;
    const MAX_FAST_COMPLEXITY: usize = 192;
    const MAX_FAST_TEMPS: usize = 48;
    const MAX_CHAIN_DEPTH: usize = 12;

    let mut cycles: Vec<Vec<Inst8>> = Vec::new();
    let mut cur_ops: Vec<Inst8> = Vec::new();
    let mut cur_complexity: usize = 0;
    let mut cur_mem_stores: usize = 0;
    let mut cur_temps: usize = 0;
    let mut cur_defs: HashMap<u16, usize> = HashMap::new(); // vreg -> chain depth

    let flush = |cycles: &mut Vec<Vec<Inst8>>,
                 cur_ops: &mut Vec<Inst8>,
                 cur_complexity: &mut usize,
                 cur_mem_stores: &mut usize,
                 cur_temps: &mut usize,
                 cur_defs: &mut HashMap<u16, usize>| {
        if !cur_ops.is_empty() {
            cycles.push(std::mem::take(cur_ops));
            *cur_complexity = 0;
            *cur_mem_stores = 0;
            *cur_temps = 0;
            cur_defs.clear();
        }
    };

    for inst in insts {
        let profile = InstProfile::from_inst(inst);
        if profile.is_getchar {
            flush(
                &mut cycles,
                &mut cur_ops,
                &mut cur_complexity,
                &mut cur_mem_stores,
                &mut cur_temps,
                &mut cur_defs,
            );
            cycles.push(vec![inst.clone()]);
            continue;
        }

        let uses = inst.uses();
        let is_js_load = js_memory
            && matches!(
                inst.kind,
                Inst8Kind::LoadMem { .. } | Inst8Kind::RomReadByte { .. }
            );
        let input_depth = uses
            .iter()
            .filter_map(|v| cur_defs.get(&v.expect_vreg()).copied())
            .max()
            .unwrap_or(0);
        let new_depth = if inst.dst.is_some() {
            input_depth + 1
        } else {
            input_depth
        };

        let can_pack = !cur_ops.is_empty()
            && !(is_js_load && input_depth > 0)
            && (!profile.is_store_mem || cur_mem_stores < SCHEDULE_MAX_STORE_MEM_PER_CYCLE)
            && cur_ops.len() < MAX_FAST_OPS
            && cur_complexity + profile.complexity <= MAX_FAST_COMPLEXITY
            && cur_temps + usize::from(inst.dst.is_some()) <= MAX_FAST_TEMPS
            && new_depth <= MAX_CHAIN_DEPTH
            && cur_ops
                .iter()
                .all(|prev| !effect_conflict(&prev.kind, &inst.kind, false));

        if !can_pack {
            flush(
                &mut cycles,
                &mut cur_ops,
                &mut cur_complexity,
                &mut cur_mem_stores,
                &mut cur_temps,
                &mut cur_defs,
            );
        }

        let eff_depth = uses
            .iter()
            .filter_map(|v| cur_defs.get(&v.expect_vreg()).copied())
            .max()
            .unwrap_or(0);
        cur_ops.push(inst.clone());
        cur_complexity += profile.complexity;
        cur_mem_stores += usize::from(profile.is_store_mem);
        if let Some(dst) = inst.dst {
            cur_temps += 1;
            cur_defs.insert(dst.expect_vreg(), eff_depth + 1);
        }
    }

    // If the block terminates with a JS-coprocessor builtin whose inputs were
    // written in the current cycle, split into a trailing empty cycle so Phase 2
    // `#lN` reads latched `--_2*` registers instead of Phase-3 `--t*` temps.
    let needs_cop_split = js_coprocessor
        && matches!(
            terminator,
            Terminator8::CallSetup {
                callee_entry: CallTarget::Builtin(_),
                ..
            }
        )
        && terminator
            .uses()
            .iter()
            .any(|v| cur_defs.contains_key(&v.expect_vreg()));

    flush(
        &mut cycles,
        &mut cur_ops,
        &mut cur_complexity,
        &mut cur_mem_stores,
        &mut cur_temps,
        &mut cur_defs,
    );
    if needs_cop_split {
        cycles.push(Vec::new());
    }
    cycles
}

pub(crate) fn schedule_block_ops(insts: &[Inst8]) -> Vec<Vec<Inst8>> {
    schedule_block_ops_with_limits(
        insts,
        SCHEDULE_MAX_OPS_PER_CYCLE,
        SCHEDULE_MAX_COMPLEXITY_PER_CYCLE,
    )
}

fn schedule_block_ops_with_limits(
    insts: &[Inst8],
    max_ops: usize,
    max_complexity: usize,
) -> Vec<Vec<Inst8>> {
    if insts.is_empty() {
        return Vec::new();
    }
    let n = insts.len();
    let profiles: Vec<InstProfile> = insts.iter().map(InstProfile::from_inst).collect();

    let mut succs: Vec<Vec<usize>> = vec![Vec::new(); n];
    let mut indeg: Vec<usize> = vec![0; n];
    for i in 0..n {
        for j in (i + 1)..n {
            if must_order_before(&insts[i], &insts[j]) {
                succs[i].push(j);
                indeg[j] += 1;
            }
        }
    }

    let mut height: Vec<usize> = vec![1; n];
    for i in (0..n).rev() {
        let mut h = 1;
        for &s in &succs[i] {
            h = h.max(1 + height[s]);
        }
        height[i] = h;
    }

    let mut ready: Vec<usize> = (0..n).filter(|&i| indeg[i] == 0).collect();
    let mut cycles: Vec<Vec<Inst8>> = Vec::new();
    let mut current = PendingCycle::default();

    while !ready.is_empty() {
        let pick = if current.ops.is_empty() {
            ready
                .iter()
                .enumerate()
                .max_by_key(|&(_, &i)| (height[i], std::cmp::Reverse(i)))
                .map(|(idx, _)| idx)
        } else {
            ready
                .iter()
                .enumerate()
                .filter(|&(_, &i)| {
                    current.can_append(&insts[i], profiles[i], max_ops, max_complexity)
                })
                .max_by_key(|&(_, &i)| (height[i], std::cmp::Reverse(i)))
                .map(|(idx, _)| idx)
        };

        match pick {
            Some(idx) => {
                let i = ready.swap_remove(idx);
                if profiles[i].is_getchar {
                    debug_assert!(current.ops.is_empty());
                    cycles.push(vec![insts[i].clone()]);
                } else {
                    current.push(insts[i].clone(), profiles[i]);
                }
                for &s in &succs[i] {
                    indeg[s] -= 1;
                    if indeg[s] == 0 {
                        ready.push(s);
                    }
                }
            }
            None => {
                cycles.push(current.take());
            }
        }
    }

    if !current.ops.is_empty() {
        cycles.push(current.take());
    }

    cycles
}

fn inst_complexity(kind: &Inst8Kind) -> usize {
    match kind {
        Inst8Kind::MulLo(_, _) | Inst8Kind::MulHi(_, _) | Inst8Kind::Mul32Byte { .. } => 3,
        Inst8Kind::Cmp32 { .. } => 2,
        Inst8Kind::DivRem32ConstByte { .. } | Inst8Kind::DivRem32Byte { .. } => 3,
        Inst8Kind::LoadMem { .. } | Inst8Kind::StoreMem { .. } | Inst8Kind::RomReadByte { .. } => 3,
        Inst8Kind::MemInc32 { .. } => 6,
        Inst8Kind::GlobalGetByte { .. } | Inst8Kind::GlobalSetByte { .. } => 2,
        Inst8Kind::CsStore { .. }
        | Inst8Kind::CsLoad { .. }
        | Inst8Kind::CsStorePc { .. }
        | Inst8Kind::CsLoadPc { .. }
        | Inst8Kind::CsAlloc(_)
        | Inst8Kind::CsFree(_) => 2,
        Inst8Kind::Getchar { .. } | Inst8Kind::Putchar(_) | Inst8Kind::PutcharIf { .. } => 2,
        Inst8Kind::RandomByte { .. } => 1,
        Inst8Kind::ExcFlagSet { .. }
        | Inst8Kind::ExcFlagGet
        | Inst8Kind::ExcTagSet { .. }
        | Inst8Kind::ExcTagGet { .. }
        | Inst8Kind::ExcPayloadSet { .. }
        | Inst8Kind::ExcPayloadGet { .. } => 2,
        _ => 1,
    }
}

fn must_order_before(a: &Inst8, b: &Inst8) -> bool {
    register_order_dependent(a, b) || effect_conflict(&a.kind, &b.kind, true)
}

fn can_share_cycle_after(prev: &Inst8, next: &Inst8) -> bool {
    no_same_cycle_register_hazard(prev, next) && !effect_conflict(&prev.kind, &next.kind, false)
}

fn register_order_dependent(a: &Inst8, b: &Inst8) -> bool {
    let (uses_a, defs_a, uses_b, defs_b) = (a.uses(), a.defs(), b.uses(), b.defs());
    defs_a
        .iter()
        .any(|r| defs_b.contains(r) || uses_b.contains(r))
        || defs_b.iter().any(|r| uses_a.contains(r))
}

fn no_same_cycle_register_hazard(prev: &Inst8, next: &Inst8) -> bool {
    let (defs_prev, uses_next, defs_next) = (prev.defs(), next.uses(), next.defs());
    !defs_prev
        .iter()
        .any(|r| defs_next.contains(r) || uses_next.contains(r))
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum CsAccess {
    Read { slot: u16, lane_mask: u8 },
    Write { slot: u16, lane_mask: u8 },
    StackPtrAdjust,
}

impl CsAccess {
    fn slot_mask(self) -> (u16, u8) {
        match self {
            CsAccess::Read { slot, lane_mask } | CsAccess::Write { slot, lane_mask } => {
                (slot, lane_mask)
            }
            CsAccess::StackPtrAdjust => unreachable!(),
        }
    }
}

fn rw_conflict(
    l_write: bool,
    r_write: bool,
    reads_need_order: bool,
    same: impl FnOnce() -> bool,
) -> bool {
    (l_write || r_write) && (reads_need_order || l_write) && same()
}

fn effect_conflict(a: &Inst8Kind, b: &Inst8Kind, reads_need_order: bool) -> bool {
    if let (Some(lhs), Some(rhs)) = (cs_access(a), cs_access(b)) {
        return match (lhs, rhs) {
            (CsAccess::StackPtrAdjust, _) | (_, CsAccess::StackPtrAdjust) => true,
            (CsAccess::Read { .. }, CsAccess::Read { .. }) => false,
            _ => {
                let ((l_slot, l_mask), (r_slot, r_mask)) = (lhs.slot_mask(), rhs.slot_mask());
                l_slot == r_slot && (l_mask & r_mask) != 0
            }
        };
    }

    if is_io_op(a) && is_io_op(b) {
        let is_put =
            |k: &Inst8Kind| matches!(k, Inst8Kind::Putchar(_) | Inst8Kind::PutcharIf { .. });
        return reads_need_order || !(is_put(a) && is_put(b));
    }

    // An increment reads and writes four bytes: order it against every
    // other memory access (and keep it alone among them in its cycle).
    let is_inc = |k: &Inst8Kind| matches!(k, Inst8Kind::MemInc32 { .. });
    if (is_inc(a) && (is_inc(b) || mem_access(b).is_some()))
        || (is_inc(b) && mem_access(a).is_some())
    {
        return true;
    }

    if let (Some((lw, la, lo)), Some((rw, ra, ro))) = (mem_access(a), mem_access(b)) {
        // If both instructions use the same runtime address expression, we can
        // prove disjointness byte-by-byte and keep only true byte conflicts ordered.
        return rw_conflict(lw, rw, reads_need_order, || la != ra || lo == ro);
    }

    if let (Some((lw, lk)), Some((rw, rk))) = (global_access(a), global_access(b)) {
        return rw_conflict(lw, rw, reads_need_order, || lk == rk);
    }

    if let (Some((lw, lc)), Some((rw, rc))) = (eh_access(a), eh_access(b)) {
        return rw_conflict(lw, rw, reads_need_order, || lc == rc);
    }

    false
}

fn mem_access(kind: &Inst8Kind) -> Option<(bool, Addr, u32)> {
    match kind {
        Inst8Kind::LoadMem { base, addr, lane } => Some((false, *addr, (*base) + u32::from(*lane))),
        Inst8Kind::StoreMem {
            base, addr, lane, ..
        } => Some((true, *addr, (*base) + u32::from(*lane))),
        _ => None,
    }
}

fn global_access(kind: &Inst8Kind) -> Option<(bool, (u32, u8))> {
    match kind {
        Inst8Kind::GlobalGetByte { global_idx, lane } => Some((false, (*global_idx, *lane))),
        Inst8Kind::GlobalSetByte {
            global_idx, lane, ..
        } => Some((true, (*global_idx, *lane))),
        _ => None,
    }
}

fn cs_access(kind: &Inst8Kind) -> Option<CsAccess> {
    let byte_access = |offset: u16, is_write: bool| {
        let slot = offset / 2;
        let lane_mask = if offset.is_multiple_of(2) { 0b01 } else { 0b10 };
        if is_write {
            CsAccess::Write { slot, lane_mask }
        } else {
            CsAccess::Read { slot, lane_mask }
        }
    };

    Some(match kind {
        Inst8Kind::CsStore { offset, .. } => byte_access(*offset, true),
        Inst8Kind::CsLoad { offset } => byte_access(*offset, false),
        Inst8Kind::CsStorePc { offset, .. } => CsAccess::Write {
            slot: *offset,
            lane_mask: 0b11,
        },
        Inst8Kind::CsLoadPc { offset } => CsAccess::Read {
            slot: *offset,
            lane_mask: 0b11,
        },
        Inst8Kind::CsAlloc(_) | Inst8Kind::CsFree(_) => CsAccess::StackPtrAdjust,
        _ => return None,
    })
}

fn is_io_op(kind: &Inst8Kind) -> bool {
    matches!(
        kind,
        Inst8Kind::Getchar { .. } | Inst8Kind::Putchar(_) | Inst8Kind::PutcharIf { .. }
    )
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum EhChannel {
    Flag,
    Tag { lane: u8 },
    Payload { lane: u8 },
}

fn eh_access(kind: &Inst8Kind) -> Option<(bool, EhChannel)> {
    Some(match kind {
        Inst8Kind::ExcFlagGet => (false, EhChannel::Flag),
        Inst8Kind::ExcFlagSet { .. } => (true, EhChannel::Flag),
        Inst8Kind::ExcTagGet { lane } => (false, EhChannel::Tag { lane: *lane }),
        Inst8Kind::ExcTagSet { lane, .. } => (true, EhChannel::Tag { lane: *lane }),
        Inst8Kind::ExcPayloadGet { lane } => (false, EhChannel::Payload { lane: *lane }),
        Inst8Kind::ExcPayloadSet { lane, .. } => (true, EhChannel::Payload { lane: *lane }),
        _ => return None,
    })
}

pub(crate) fn rewrite_term_pcs(
    term: Terminator8,
    first_pc_map: &HashMap<Pc, Pc>,
) -> anyhow::Result<Terminator8> {
    Ok(match term {
        Terminator8::Goto(pc) => Terminator8::Goto(map_target_pc(pc, first_pc_map)?),
        Terminator8::Branch {
            cond,
            if_true,
            if_false,
        } => Terminator8::Branch {
            cond,
            if_true: map_target_pc(if_true, first_pc_map)?,
            if_false: map_target_pc(if_false, first_pc_map)?,
        },
        Terminator8::Switch {
            index,
            targets,
            default,
        } => Terminator8::Switch {
            index,
            targets: targets
                .into_iter()
                .map(|pc| map_target_pc(pc, first_pc_map))
                .collect::<anyhow::Result<Vec<_>>>()?,
            default: map_target_pc(default, first_pc_map)?,
        },
        Terminator8::CallSetup {
            callee_entry,
            cont,
            args,
            callee_arg_vregs,
        } => Terminator8::CallSetup {
            callee_entry: match callee_entry {
                CallTarget::Pc(pc) => CallTarget::Pc(map_target_pc(pc, first_pc_map)?),
                b => b,
            },
            cont: map_target_pc(cont, first_pc_map)?,
            args,
            callee_arg_vregs,
        },
        other => other,
    })
}

pub(crate) fn rewrite_inst_pcs(
    inst: Inst8,
    first_pc_map: &HashMap<Pc, Pc>,
) -> anyhow::Result<Inst8> {
    Ok(match inst.kind {
        Inst8Kind::CsStorePc { offset, val } => Inst8::no_dst(Inst8Kind::CsStorePc {
            offset,
            val: map_target_pc(val, first_pc_map)?,
        }),
        _ => inst,
    })
}

fn map_target_pc(pc: Pc, first_pc_map: &HashMap<Pc, Pc>) -> anyhow::Result<Pc> {
    first_pc_map
        .get(&pc)
        .copied()
        .with_context(|| format!("missing scheduled mapping for target pc {}", pc.index()))
}

#[cfg(test)]
mod tests {
    use super::{schedule, schedule_block_ops};
    use crate::ir8::{
        Addr, BasicBlock8, Inst8, Inst8Kind, Ir8Program, Pc, Terminator8, Val8, Word,
    };

    fn r(i: u16) -> Val8 {
        Val8::reg(i)
    }
    fn addr() -> Addr {
        Addr::new(r(10), r(11))
    }
    fn st(base: u32, addr: Addr, lane: u8, val: u16) -> Inst8 {
        Inst8::no_dst(Inst8Kind::StoreMem {
            base,
            addr,
            lane,
            val: r(val),
        })
    }
    fn ld(dst: u16, base: u32, addr: Addr, lane: u8) -> Inst8 {
        Inst8::with_dst(r(dst), Inst8Kind::LoadMem { base, addr, lane })
    }
    fn cs_st(offset: u16, val: u16) -> Inst8 {
        Inst8::no_dst(Inst8Kind::CsStore {
            offset,
            val: r(val),
        })
    }
    fn cs_ld(dst: u16, offset: u16) -> Inst8 {
        Inst8::with_dst(r(dst), Inst8Kind::CsLoad { offset })
    }
    fn cs_st_pc(offset: u16, pc: u16) -> Inst8 {
        Inst8::no_dst(Inst8Kind::CsStorePc {
            offset,
            val: Pc::new(pc),
        })
    }
    fn gset(lane: u8, val: u16) -> Inst8 {
        Inst8::no_dst(Inst8Kind::GlobalSetByte {
            global_idx: 0,
            lane,
            val: r(val),
        })
    }
    fn sub(dst: u16, a: u16, b: u16) -> Inst8 {
        Inst8::with_dst(r(dst), Inst8Kind::Sub(r(a), r(b)))
    }
    fn put(v: u16) -> Inst8 {
        Inst8::no_dst(Inst8Kind::Putchar(r(v)))
    }
    fn check_lens(insts: &[Inst8], expected: &[usize]) -> Vec<Vec<Inst8>> {
        let cycles = schedule_block_ops(insts);
        let lens: Vec<usize> = cycles.iter().map(Vec::len).collect();
        assert_eq!(lens, expected);
        cycles
    }

    #[test]
    fn schedule_allows_cs_stores_to_different_slots() {
        check_lens(&[cs_st(0, 10), cs_st(1, 11), cs_st_pc(2, 99)], &[3]);
    }

    #[test]
    fn schedule_allows_cs_loads_to_different_slots() {
        check_lens(
            &[cs_ld(20, 0), cs_ld(21, 1), cs_ld(22, 2), cs_ld(23, 3)],
            &[4],
        );
    }

    #[test]
    fn schedule_orders_cs_write_then_read_same_slot() {
        check_lens(&[cs_st(5, 10), cs_ld(11, 5)], &[1, 1]);
    }

    #[test]
    fn schedule_orders_cs_sp_adjustments_with_stack_accesses() {
        check_lens(
            &[
                Inst8::no_dst(Inst8Kind::CsFree(1)),
                Inst8::no_dst(Inst8Kind::CsLoadPc { offset: 0 }),
            ],
            &[1, 1],
        );
    }

    #[test]
    fn schedule_orders_cs_store_pc_then_cs_load_byte_same_slot() {
        // byte offset 2 maps to slot 1, low lane
        check_lens(&[cs_st_pc(1, 100), cs_ld(20, 2)], &[1, 1]);
    }

    #[test]
    fn schedule_orders_cs_store_byte_then_cs_load_pc_same_slot() {
        // byte offset 3 maps to slot 1, high lane
        check_lens(
            &[
                cs_st(3, 10),
                Inst8::no_dst(Inst8Kind::CsLoadPc { offset: 1 }),
            ],
            &[1, 1],
        );
    }

    #[test]
    fn schedule_allows_cs_store_pc_then_cs_load_byte_different_slot() {
        // byte offset 4 maps to slot 2, low lane
        check_lens(&[cs_st_pc(1, 100), cs_ld(20, 4)], &[2]);
    }

    #[test]
    fn schedule_allows_byte_disjoint_store_pattern() {
        let a = addr();
        check_lens(
            &[
                st(0, a, 0, 20),
                st(0, a, 1, 21),
                st(2, a, 0, 22),
                st(2, a, 1, 23),
            ],
            &[4],
        );
    }

    #[test]
    fn schedule_packs_read_before_register_clobber() {
        check_lens(
            &[
                sub(20, 10, 11),
                Inst8::with_dst(r(10), Inst8Kind::Copy(r(12))),
            ],
            &[2],
        );
    }

    #[test]
    fn schedule_splits_write_before_register_read() {
        check_lens(
            &[
                Inst8::with_dst(r(10), Inst8Kind::Copy(r(12))),
                sub(20, 10, 11),
            ],
            &[1, 1],
        );
    }

    #[test]
    fn schedule_packs_load_before_same_byte_store() {
        let a = addr();
        check_lens(&[ld(20, 0, a, 0), st(0, a, 0, 30)], &[2]);
    }

    #[test]
    fn schedule_packs_independent_compute_with_mem_stores() {
        let a = addr();
        check_lens(&[sub(20, 1, 2), st(0, a, 0, 30), st(0, a, 1, 31)], &[3]);
    }

    #[test]
    fn schedule_packs_more_than_sixteen_independent_mem_stores() {
        let a = addr();
        let insts: Vec<Inst8> = (0..17u16).map(|i| st(u32::from(i), a, 0, 20 + i)).collect();
        check_lens(&insts, &[17]);
    }

    #[test]
    fn schedule_splits_compute_from_mem_store_cycle() {
        let a = addr();
        let cycles = check_lens(
            &[
                sub(20, 1, 2),
                Inst8::with_dst(
                    r(21),
                    Inst8Kind::Add32Byte {
                        lhs: Word::new(r(3), r(4), r(5), r(6)),
                        rhs: Word::new(r(7), r(8), r(9), r(10)),
                        lane: 3,
                    },
                ),
                st(0, a, 0, 20),
                st(0, a, 1, 21),
            ],
            &[2, 2],
        );
        assert!(matches!(cycles[1][0].kind, Inst8Kind::StoreMem { .. }));
        assert!(matches!(cycles[1][1].kind, Inst8Kind::StoreMem { .. }));
    }

    #[test]
    fn schedule_packs_mem_stores_with_putchar_in_one_cycle() {
        let a = addr();
        check_lens(&[st(0, a, 0, 20), st(0, a, 1, 21), put(20)], &[3]);
    }

    #[test]
    fn schedule_packs_multiple_putchars_in_one_cycle() {
        let cycles = check_lens(&[put(20), put(21), put(22)], &[3]);
        // IR order preserved: r20, r21, r22.
        let order: Vec<u16> = cycles[0]
            .iter()
            .map(|op| match op.kind {
                Inst8Kind::Putchar(v) => v.expect_vreg(),
                _ => unreachable!(),
            })
            .collect();
        assert_eq!(order, vec![20, 21, 22]);
    }

    #[test]
    fn schedule_orders_store_store_same_byte() {
        let a = addr();
        check_lens(&[st(0, a, 0, 20), st(0, a, 0, 21)], &[1, 1]);
    }

    #[test]
    fn schedule_orders_store_load_for_unknown_alias() {
        check_lens(
            &[st(0, addr(), 0, 20), ld(30, 0, Addr::new(r(12), r(13)), 0)],
            &[1, 1],
        );
    }

    #[test]
    fn schedule_allows_disjoint_global_writes() {
        let cycles = check_lens(&[gset(0, 10), gset(1, 11), gset(2, 12), gset(3, 13)], &[4]);
        for (i, op) in cycles[0].iter().enumerate() {
            assert!(matches!(
                op.kind,
                Inst8Kind::GlobalSetByte { lane, .. } if lane == i as u8
            ));
        }
    }

    #[test]
    fn schedule_orders_global_writes_to_same_lane() {
        check_lens(&[gset(0, 10), gset(0, 11)], &[1, 1]);
    }

    #[test]
    fn schedule_packs_add32_byte_projections_into_one_cycle() {
        let lhs = Word::new(r(0), r(1), r(2), r(3));
        let rhs = Word::new(r(4), r(5), r(6), r(7));
        let insts: Vec<Inst8> = (0..4u8)
            .map(|lane| {
                Inst8::with_dst(
                    r(20 + u16::from(lane)),
                    Inst8Kind::Add32Byte { lhs, rhs, lane },
                )
            })
            .collect();
        check_lens(&insts, &[4]);
    }

    #[test]
    fn schedule_rewrites_cs_store_pc_target_after_split() {
        let mut prog = Ir8Program {
            entry_func: 0,
            num_vregs: 1,
            func_blocks: vec![vec![
                BasicBlock8 {
                    id: Pc::new(0),
                    insts: vec![cs_st_pc(0, 1), sub(8, 0, 1), put(8)],
                    terminator: Terminator8::Goto(Pc::new(1)),
                },
                BasicBlock8 {
                    id: Pc::new(1),
                    insts: vec![],
                    terminator: Terminator8::Exit { val: None },
                },
            ]],
            cycles: Vec::new(),
            func_entries: vec![Pc::new(0)],
            func_num_locals: vec![0],
            memory_end: 0,
            init_bytes: Vec::new(),
            global_init: Vec::new(),
        };

        schedule(&mut prog).expect("schedule should succeed");

        // After splitting the first block, old pc=1 remaps to new pc=2.
        let cs_store_val = prog.cycles[0]
            .ops
            .iter()
            .find_map(|op| match op.kind {
                Inst8Kind::CsStorePc { val, .. } => Some(val),
                _ => None,
            })
            .expect("expected CsStorePc in first cycle");
        assert_eq!(cs_store_val.index(), 2);
    }

    #[test]
    fn schedule_splits_load_from_dependent_putchar() {
        check_lens(&[ld(20, 0, addr(), 0), put(20)], &[1, 1]);
    }

    #[test]
    fn schedule_splits_add_from_dependent_store() {
        check_lens(&[sub(20, 1, 2), st(0, addr(), 0, 20)], &[1, 1]);
    }

    #[test]
    fn schedule_fast_pc_chains_alu_dag_and_breaks_on_js_load_dep() {
        let a = addr();
        let insts = vec![sub(1, 0, 1), sub(2, 1, 2), sub(3, 2, 3), st(0, a, 0, 3)];
        let cycles = super::schedule_block_ops_fast_pc(
            &insts,
            &Terminator8::Exit { val: None },
            true,
            false,
        );
        assert_eq!(
            cycles.len(),
            1,
            "4-op RAW ALU+store chain should pack into 1 cycle"
        );
        assert_eq!(cycles[0].len(), 4);

        let load_dep = vec![
            sub(10, 0, 1),
            ld(20, 0, Addr::new(r(10), r(11)), 0),
            sub(21, 20, 1),
        ];
        let cycles = super::schedule_block_ops_fast_pc(
            &load_dep,
            &Terminator8::Exit { val: None },
            true,
            false,
        );
        assert_eq!(
            cycles.len(),
            2,
            "js_memory load must break after address def, then chain ALU after load"
        );
        assert_eq!(cycles[0].len(), 1);
        assert_eq!(cycles[1].len(), 2);
    }
}
