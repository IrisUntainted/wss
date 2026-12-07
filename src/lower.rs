use std::collections::{HashMap, HashSet};

use anyhow::Context;
use wasmparser::ValType;

use crate::ast::{Node, RelOp};
use crate::ir::{BasicBlock, BlockId, Inst, IrNode, Terminator};
use crate::module::{AstModule, HostFn, IrFuncBody, IrModule};

pub fn lower_module(module: AstModule) -> anyhow::Result<IrModule> {
    let functions_ir = module
        .bodies()
        .iter()
        .enumerate()
        .map(|(func_index, body)| lower_function(&module, func_index as u32, body.as_ref()))
        .collect::<anyhow::Result<Vec<_>>>()?;
    Ok(IrModule::new(module.into_info(), functions_ir))
}

fn lower_function(
    module: &AstModule,
    func_index: u32,
    body: Option<&crate::module::AstFuncBody>,
) -> anyhow::Result<Option<IrFuncBody>> {
    let ir_body = if let Some(body) = body {
        let is_entry = module.entry_export() == Some(func_index);
        let uses_eh = module_uses_exceptions(module);
        let mut ctx = LowerCtx::new(module, is_entry, uses_eh);
        let uncaught_exit = if uses_eh {
            let uncaught = ctx.builder.alloc_block();
            ctx.builder.eh_stack.push(uncaught);
            Some(uncaught)
        } else {
            None
        };
        lower_block_nodes(body.insts(), &mut ctx)?;
        // Always close the current block. Ending instructions like Return,
        // Br, Throw, or the tail of a Try leave `curr_blk` switched to a
        // fresh block that may or may not be targeted. If it's dead the
        // pass below prunes it; if a Try's merge target is still current
        // and reachable, this gives it a valid terminator.
        ctx.builder.finish_block(Terminator::Return(None));
        if let Some(uncaught) = uncaught_exit {
            // Close the function-level uncaught-exit block. Control reaches
            // here when no handler matched. The lower8 layer translates
            // `UncaughtExit` based on `is_entry`: the entry function traps
            // with `TrapCode::UncaughtException`; all other functions return
            // to the caller with the current exception state still set so
            // the caller's post-call check re-propagates.
            let popped = ctx.builder.eh_stack.pop();
            debug_assert_eq!(popped, Some(uncaught));
            ctx.builder.switch_to_block(uncaught);
            ctx.builder.finish_block(Terminator::UncaughtExit);
        }
        let mut blocks = ctx.builder.blocks;
        let mut entry = BlockId(0);

        remove_empty_blocks(&mut blocks, &mut entry);
        renumber_blocks(&mut blocks, &mut entry);
        remove_dead_blocks(&mut blocks, &mut entry)?;
        renumber_blocks(&mut blocks, &mut entry);

        Some(IrFuncBody::new(body.locals().to_vec(), entry, blocks))
    } else {
        None
    };
    Ok(ir_body)
}

fn remap_block_target(target: &mut BlockId, remap: &HashMap<BlockId, BlockId>) {
    if let Some(&new_target) = remap.get(target) {
        *target = new_target;
    }
}

fn remap_terminator_block_targets(term: &mut Terminator, remap: &HashMap<BlockId, BlockId>) {
    match term {
        Terminator::Goto(t) => remap_block_target(t, remap),
        Terminator::Branch {
            if_true, if_false, ..
        } => {
            remap_block_target(if_true, remap);
            remap_block_target(if_false, remap);
        }
        Terminator::Switch {
            targets, default, ..
        } => {
            targets
                .iter_mut()
                .for_each(|t| remap_block_target(t, remap));
            remap_block_target(default, remap);
        }
        _ => {}
    }
}

fn remove_empty_blocks(blocks: &mut Vec<BasicBlock>, entry: &mut BlockId) {
    let mut redirects = HashMap::new();
    for block in blocks.iter() {
        if block.insts.is_empty()
            && let Terminator::Goto(target) = block.terminator
            && block.id != target
        {
            redirects.insert(block.id, target);
        }
    }

    if redirects.is_empty() {
        return;
    }

    let mut resolved = HashMap::new();
    for &id in redirects.keys() {
        let mut curr = id;
        let mut visited = HashSet::new();
        visited.insert(curr);
        while let Some(&next) = redirects.get(&curr) {
            if visited.contains(&next) {
                break;
            }
            visited.insert(next);
            curr = next;
        }
        resolved.insert(id, curr);
    }

    blocks
        .iter_mut()
        .for_each(|block| remap_terminator_block_targets(&mut block.terminator, &resolved));
    remap_block_target(entry, &resolved);

    blocks.retain(|b| {
        !(b.insts.is_empty() && matches!(b.terminator, Terminator::Goto(t) if t != b.id))
    });
}

fn renumber_blocks(blocks: &mut [BasicBlock], entry: &mut BlockId) {
    let old_to_new: HashMap<BlockId, BlockId> = blocks
        .iter()
        .enumerate()
        .map(|(i, b)| (b.id, BlockId(i)))
        .collect();
    let new_entry = *old_to_new.get(entry).unwrap_or(entry);
    for block in blocks.iter_mut() {
        block.id = *old_to_new.get(&block.id).unwrap_or(&block.id);
        remap_terminator_block_targets(&mut block.terminator, &old_to_new);
    }
    *entry = new_entry;
}

fn remove_dead_blocks(blocks: &mut Vec<BasicBlock>, entry: &mut BlockId) -> anyhow::Result<()> {
    let mut visited = HashSet::new();
    let mut stack = Vec::new();
    stack.push(*entry);
    while let Some(id) = stack.pop() {
        if visited.contains(&id) {
            continue;
        }
        visited.insert(id);
        let block = blocks.get(id.index()).with_context(|| {
            format!(
                "invalid block id {} during dead block elimination",
                id.index()
            )
        })?;
        stack.extend(block.successors());
    }

    let mut ref_remap = HashMap::new();
    let mut old_ref_base = IrNode(0);
    let mut new_ref_base = IrNode(0);
    for block in blocks.iter() {
        let inst_count = block.insts.len();
        if visited.contains(&block.id) {
            for i in 0..inst_count {
                ref_remap.insert(old_ref_base + i, new_ref_base + i);
            }
            new_ref_base += inst_count;
        }
        old_ref_base += inst_count;
    }

    blocks.retain(|b| visited.contains(&b.id));
    for block in blocks.iter_mut() {
        for inst in block.insts.iter_mut() {
            remap_inst_refs(inst, &ref_remap)?;
        }
        remap_terminator_refs(&mut block.terminator, &ref_remap)?;
    }
    Ok(())
}

fn remap_ref(r: &mut IrNode, remap: &HashMap<IrNode, IrNode>) -> anyhow::Result<()> {
    let old = *r;
    *r = *remap
        .get(&old)
        .with_context(|| format!("missing IrRef remap for {}", old))?;
    Ok(())
}

fn remap_refs<'a>(
    refs: impl IntoIterator<Item = &'a mut IrNode>,
    remap: &HashMap<IrNode, IrNode>,
) -> anyhow::Result<()> {
    refs.into_iter().try_for_each(|r| remap_ref(r, remap))
}

fn remap_inst_refs(inst: &mut Inst, remap: &HashMap<IrNode, IrNode>) -> anyhow::Result<()> {
    match inst {
        Inst::LocalSet(_, v)
        | Inst::LocalTee(_, v)
        | Inst::GlobalSet(_, v)
        | Inst::Unary { val: v, .. }
        | Inst::Putchar(v)
        | Inst::RomRead(v)
        | Inst::Load { addr: v, .. }
        | Inst::ExcPayloadSet(v) => remap_ref(v, remap)?,
        Inst::Binary { lhs: l, rhs: r, .. }
        | Inst::Compare { lhs: l, rhs: r, .. }
        | Inst::Store {
            addr: l, val: r, ..
        } => remap_refs([l, r], remap)?,
        Inst::Select {
            cond,
            if_true,
            if_false,
            ..
        } => remap_refs([cond, if_true, if_false], remap)?,
        Inst::Call { args, .. } => remap_refs(args.iter_mut(), remap)?,
        Inst::CallIndirect { index, args, .. } => {
            remap_ref(index, remap)?;
            remap_refs(args.iter_mut(), remap)?;
        }
        _ => {}
    }
    Ok(())
}

fn remap_terminator_refs(
    term: &mut Terminator,
    remap: &HashMap<IrNode, IrNode>,
) -> anyhow::Result<()> {
    match term {
        Terminator::Branch { cond, .. }
        | Terminator::Switch { index: cond, .. }
        | Terminator::Return(Some(cond)) => remap_ref(cond, remap)?,
        Terminator::TailCall { args, .. } => remap_refs(args.iter_mut(), remap)?,
        Terminator::TailCallIndirect { index, args, .. } => {
            remap_ref(index, remap)?;
            remap_refs(args.iter_mut(), remap)?;
        }
        _ => {}
    }
    Ok(())
}

struct LowerCtx<'a> {
    module: &'a AstModule,
    is_entry: bool,
    builder: IrBuilder,
    /// When `Some`, overrides the default `ref_map` entry for the current
    /// AST node (used when an arm emits extra instructions after its
    /// value-producing one, e.g. post-call exception checks).
    last_ref_override: Option<IrNode>,
    /// Whether this function is lowered in exception-handling mode. True
    /// iff the module declares any exception tags.
    uses_eh: bool,
}

impl<'a> LowerCtx<'a> {
    fn new(module: &'a AstModule, is_entry: bool, uses_eh: bool) -> Self {
        Self {
            module,
            is_entry,
            builder: IrBuilder::new(),
            last_ref_override: None,
            uses_eh,
        }
    }

    fn resolve_depth(&self, depth: u32) -> anyhow::Result<BlockId> {
        let idx = self
            .builder
            .label_stack
            .len()
            .checked_sub(1 + depth as usize)
            .ok_or_else(|| anyhow::anyhow!("br depth {} exceeds label stack depth", depth))?;
        Ok(self.builder.label_stack[idx])
    }
}

#[derive(Default)]
pub struct IrBuilder {
    pub blocks: Vec<BasicBlock>,
    pub curr_blk_id: BlockId,
    pub curr_blk_insts: Vec<Inst>,
    pub next_blk_id: BlockId,
    pub label_stack: Vec<BlockId>,
    pub next_ref: IrNode,
    /// Stack of exception handler dispatch blocks. The top is the target
    /// for `throw`, `rethrow`, and post-call exception checks active in the
    /// current scope. The bottom (if EH is active) is the function-level
    /// uncaught-exit block, which returns control to the caller with the
    /// current exception state still set so propagation continues.
    pub eh_stack: Vec<BlockId>,
    /// Tracks the tag captured by each enclosing catch body, innermost
    /// last. `Some(idx)` for typed catches; `None` for `catch_all`.
    pub catch_tag_stack: Vec<Option<u32>>,
}

impl IrBuilder {
    pub fn new() -> Self {
        Self {
            next_blk_id: BlockId(1),
            ..Default::default()
        }
    }

    pub fn alloc_block(&mut self) -> BlockId {
        let id = self.next_blk_id;
        self.next_blk_id = BlockId(self.next_blk_id.index() + 1);
        id
    }

    pub fn push(&mut self, inst: Inst) -> IrNode {
        let r = self.next_ref;
        self.curr_blk_insts.push(inst);
        self.next_ref += 1;
        r
    }

    pub fn finish_block(&mut self, terminator: Terminator) {
        self.blocks.push(BasicBlock {
            id: self.curr_blk_id,
            insts: std::mem::take(&mut self.curr_blk_insts),
            terminator,
        });
    }

    pub fn switch_to_block(&mut self, id: BlockId) {
        self.curr_blk_id = id;
    }

    pub fn finish_and_switch(&mut self, terminator: Terminator, next_id: BlockId) {
        self.finish_block(terminator);
        self.switch_to_block(next_id);
    }
}

fn lower_block_nodes(block: &[Node], ctx: &mut LowerCtx) -> anyhow::Result<()> {
    let mut ref_map: Vec<IrNode> = Vec::with_capacity(block.len());
    for node in block.iter() {
        ctx.last_ref_override = None;
        lower_node(node, ctx, &ref_map)?;
        let result_ref = ctx
            .last_ref_override
            .take()
            .unwrap_or_else(|| ctx.builder.next_ref.saturating_sub(1));
        ref_map.push(result_ref);
    }
    Ok(())
}

fn module_uses_exceptions(module: &AstModule) -> bool {
    module.info().tag_at(0).is_some()
}

fn map_ast_args(args: &[crate::ast::AstRef], ref_map: &[IrNode]) -> Vec<IrNode> {
    args.iter().map(|&a| ref_map[a.index()]).collect()
}

fn lower_scoped(ctx: &mut LowerCtx, label: BlockId, body: &[Node]) -> anyhow::Result<()> {
    ctx.builder.label_stack.push(label);
    lower_block_nodes(body, ctx)?;
    ctx.builder.label_stack.pop();
    Ok(())
}

fn goto_eh_handler(ctx: &mut LowerCtx, msg: &'static str) -> anyhow::Result<()> {
    let handler = ctx.builder.eh_stack.last().copied().context(msg)?;
    let after = ctx.builder.alloc_block();
    ctx.builder
        .finish_and_switch(Terminator::Goto(handler), after);
    Ok(())
}

fn lower_node(node: &Node, ctx: &mut LowerCtx, ref_map: &[IrNode]) -> anyhow::Result<()> {
    let r = |a: crate::ast::AstRef| ref_map[a.index()];
    match node {
        Node::I32Const(v) => {
            ctx.builder.push(Inst::I32Const(*v));
        }
        Node::I64Const(v) => {
            ctx.builder.push(Inst::I64Const(*v));
        }
        Node::LocalGet(l) => {
            ctx.builder.push(Inst::LocalGet(*l));
        }
        Node::LocalTee(l, v) => {
            ctx.builder.push(Inst::LocalTee(*l, r(*v)));
        }
        Node::GlobalGet(g) => {
            ctx.builder.push(Inst::GlobalGet(*g));
        }
        Node::MemorySize => {
            ctx.builder.push(Inst::MemorySize);
        }
        Node::TableSize(t) => {
            ctx.builder.push(Inst::TableSize(*t));
        }
        Node::Unary { op, ty, val } => {
            ctx.builder.push(Inst::Unary {
                op: *op,
                ty: *ty,
                val: r(*val),
            });
        }
        Node::Binary { op, ty, lhs, rhs } => {
            ctx.builder.push(Inst::Binary {
                op: *op,
                ty: *ty,
                lhs: r(*lhs),
                rhs: r(*rhs),
            });
        }
        Node::Compare { op, ty, lhs, rhs } => {
            ctx.builder.push(Inst::Compare {
                op: *op,
                ty: *ty,
                lhs: r(*lhs),
                rhs: r(*rhs),
            });
        }
        Node::Select {
            ty,
            cond,
            then_val,
            else_val,
        } => {
            ctx.builder.push(Inst::Select {
                ty: *ty,
                cond: r(*cond),
                if_true: r(*then_val),
                if_false: r(*else_val),
            });
        }
        Node::Load {
            ty,
            size,
            signed,
            offset,
            address,
        } => {
            ctx.builder.push(Inst::Load {
                ty: *ty,
                size: *size as u8,
                signed: *signed,
                offset: *offset as u32,
                addr: r(*address),
            });
        }
        Node::Call(func, args) => {
            let host_inst = ctx.module.host_fn(*func).map(|host_fn| match host_fn {
                HostFn::Putchar => Inst::Putchar(r(args[0])),
                HostFn::Getchar => Inst::Getchar { blocking: true },
                HostFn::TryGetchar => Inst::Getchar { blocking: false },
                HostFn::Rand => Inst::Random,
                HostFn::RomRead => Inst::RomRead(r(args[0])),
            });
            if let Some(inst) = host_inst {
                ctx.builder.push(inst);
            } else {
                let call_ref = ctx.builder.push(Inst::Call {
                    func: *func,
                    args: map_ast_args(args, ref_map),
                });
                emit_post_call_check(ctx, call_ref);
            }
        }
        Node::CallIndirect {
            type_index,
            table_index,
            index,
            args,
        } => {
            let call_ref = ctx.builder.push(Inst::CallIndirect {
                type_index: *type_index,
                table_index: *table_index,
                index: r(*index),
                args: map_ast_args(args, ref_map),
            });
            emit_post_call_check(ctx, call_ref);
        }
        Node::Drop(_) => {
            ctx.builder.push(Inst::Drop);
        }
        Node::LocalSet(l, v) => {
            ctx.builder.push(Inst::LocalSet(*l, r(*v)));
        }
        Node::GlobalSet(g, v) => {
            ctx.builder.push(Inst::GlobalSet(*g, r(*v)));
        }
        Node::Store {
            ty,
            size,
            offset,
            value,
            address,
        } => {
            ctx.builder.push(Inst::Store {
                ty: *ty,
                size: *size as u8,
                offset: *offset as u32,
                val: r(*value),
                addr: r(*address),
            });
        }
        Node::Return(val) => {
            let after = ctx.builder.alloc_block();
            let return_ref = val.map(r);
            let term =
                maybe_fuse_tail_call(ctx, return_ref)?.unwrap_or(Terminator::Return(return_ref));
            ctx.builder.finish_and_switch(term, after);
        }
        Node::Unreachable => {
            let after = ctx.builder.alloc_block();
            ctx.builder
                .finish_and_switch(Terminator::Unreachable, after);
        }
        Node::Block(body) => {
            let body_id = ctx.builder.alloc_block();
            let end_id = ctx.builder.alloc_block();
            ctx.builder
                .finish_and_switch(Terminator::Goto(body_id), body_id);
            lower_scoped(ctx, end_id, body)?;
            ctx.builder
                .finish_and_switch(Terminator::Goto(end_id), end_id);
        }
        Node::Loop(body) => {
            let loop_id = ctx.builder.alloc_block();
            let end_id = ctx.builder.alloc_block();
            ctx.builder
                .finish_and_switch(Terminator::Goto(loop_id), loop_id);
            lower_scoped(ctx, loop_id, body)?;
            let target = if ctx.builder.curr_blk_insts.is_empty() {
                end_id
            } else {
                loop_id
            };
            ctx.builder
                .finish_and_switch(Terminator::Goto(target), end_id);
        }
        Node::If {
            cond,
            then_body,
            else_body,
        } => {
            let then_id = ctx.builder.alloc_block();
            let else_id = ctx.builder.alloc_block();
            let end_id = ctx.builder.alloc_block();
            ctx.builder.finish_and_switch(
                Terminator::Branch {
                    cond: r(*cond),
                    if_true: then_id,
                    if_false: else_id,
                },
                then_id,
            );
            lower_scoped(ctx, end_id, then_body)?;
            ctx.builder
                .finish_and_switch(Terminator::Goto(end_id), else_id);
            lower_scoped(ctx, end_id, else_body)?;
            ctx.builder
                .finish_and_switch(Terminator::Goto(end_id), end_id);
        }
        Node::Br(depth) => {
            let target = ctx.resolve_depth(*depth)?;
            let after = ctx.builder.alloc_block();
            ctx.builder
                .finish_and_switch(Terminator::Goto(target), after);
        }
        Node::BrIf(depth, cond) => {
            let target = ctx.resolve_depth(*depth)?;
            let fallthrough = ctx.builder.alloc_block();
            ctx.builder.finish_and_switch(
                Terminator::Branch {
                    cond: r(*cond),
                    if_true: target,
                    if_false: fallthrough,
                },
                fallthrough,
            );
        }
        Node::BrTable(targets, default, index) => {
            let target_ids = targets
                .iter()
                .map(|d| ctx.resolve_depth(*d))
                .collect::<anyhow::Result<Vec<_>>>()?;
            let default_id = ctx.resolve_depth(*default)?;
            let after = ctx.builder.alloc_block();
            ctx.builder.finish_and_switch(
                Terminator::Switch {
                    index: r(*index),
                    targets: target_ids,
                    default: default_id,
                },
                after,
            );
        }
        Node::Try {
            body,
            catches,
            catch_all,
            delegate,
        } => lower_try(ctx, body, catches, catch_all.as_deref(), *delegate)?,
        Node::Throw { tag, arg } => {
            if let Some(arg_ref) = arg {
                ctx.builder.push(Inst::ExcPayloadSet(r(*arg_ref)));
            }
            ctx.builder.push(Inst::ExcSet { tag_index: *tag });
            goto_eh_handler(ctx, "throw outside exception handler scope")?;
        }
        Node::ExcPayloadGet => {
            ctx.builder.push(Inst::ExcPayloadGet);
        }
        Node::Rethrow(depth) => {
            if *depth != 0 {
                anyhow::bail!("rethrow with depth > 0 not supported (got depth {})", depth);
            }
            let tag_index = ctx
                .builder
                .catch_tag_stack
                .last()
                .copied()
                .context("rethrow outside exception handler scope")?
                .context("rethrow from catch_all is not supported (no static tag to re-raise)")?;
            ctx.builder.push(Inst::ExcSet { tag_index });
            goto_eh_handler(ctx, "rethrow outside exception handler scope")?;
        }
    }
    Ok(())
}

fn emit_post_call_check(ctx: &mut LowerCtx, call_ref: IrNode) {
    if !ctx.uses_eh {
        return;
    }
    let Some(handler) = ctx.builder.eh_stack.last().copied() else {
        return;
    };
    let flag = ctx.builder.push(Inst::ExcFlagGet);
    let continue_block = ctx.builder.alloc_block();
    ctx.builder.finish_and_switch(
        Terminator::Branch {
            cond: flag,
            if_true: handler,
            if_false: continue_block,
        },
        continue_block,
    );
    ctx.last_ref_override = Some(call_ref);
}

fn lower_catch_clause(
    ctx: &mut LowerCtx,
    block: BlockId,
    tag: Option<u32>,
    body: &[Node],
    merge_block: BlockId,
) -> anyhow::Result<()> {
    ctx.builder.switch_to_block(block);
    ctx.builder.push(Inst::ExcClear);
    ctx.builder.catch_tag_stack.push(tag);
    lower_scoped(ctx, merge_block, body)?;
    ctx.builder.catch_tag_stack.pop();
    ctx.builder
        .finish_and_switch(Terminator::Goto(merge_block), merge_block);
    Ok(())
}

fn lower_try(
    ctx: &mut LowerCtx,
    body: &[Node],
    catches: &[crate::ast::Catch],
    catch_all: Option<&[Node]>,
    delegate: Option<u32>,
) -> anyhow::Result<()> {
    if let Some(depth) = delegate {
        if depth != 0 {
            anyhow::bail!(
                "try ... delegate with depth > 0 not supported (got depth {})",
                depth
            );
        }
        let body_block = ctx.builder.alloc_block();
        let merge_block = ctx.builder.alloc_block();
        ctx.builder
            .finish_and_switch(Terminator::Goto(body_block), body_block);
        lower_scoped(ctx, merge_block, body)?;
        ctx.builder
            .finish_and_switch(Terminator::Goto(merge_block), merge_block);
        return Ok(());
    }

    let body_block = ctx.builder.alloc_block();
    let dispatch_block = ctx.builder.alloc_block();
    let merge_block = ctx.builder.alloc_block();
    let uncaught_forward_block = ctx.builder.alloc_block();
    let catch_blocks: Vec<BlockId> = (0..catches.len())
        .map(|_| ctx.builder.alloc_block())
        .collect();
    let catch_all_block = catch_all.map(|_| ctx.builder.alloc_block());

    ctx.builder
        .finish_and_switch(Terminator::Goto(body_block), body_block);
    ctx.builder.eh_stack.push(dispatch_block);
    lower_scoped(ctx, merge_block, body)?;
    let popped = ctx.builder.eh_stack.pop();
    debug_assert_eq!(popped, Some(dispatch_block));
    ctx.builder
        .finish_and_switch(Terminator::Goto(merge_block), dispatch_block);

    for (i, catch) in catches.iter().enumerate() {
        let tag = ctx.builder.push(Inst::ExcTagGet);
        let expected = ctx.builder.push(Inst::I32Const(catch.tag_index as i32));
        let cmp = ctx.builder.push(Inst::Compare {
            op: RelOp::Eq,
            ty: ValType::I32,
            lhs: tag,
            rhs: expected,
        });
        let next_check = ctx.builder.alloc_block();
        ctx.builder.finish_and_switch(
            Terminator::Branch {
                cond: cmp,
                if_true: catch_blocks[i],
                if_false: next_check,
            },
            next_check,
        );
    }
    let dispatch_tail = catch_all_block.unwrap_or(uncaught_forward_block);
    ctx.builder
        .finish_and_switch(Terminator::Goto(dispatch_tail), uncaught_forward_block);

    let outer_handler = ctx
        .builder
        .eh_stack
        .last()
        .copied()
        .context("try uncaught forward without outer handler")?;
    ctx.builder
        .finish_and_switch(Terminator::Goto(outer_handler), merge_block);

    for (i, catch) in catches.iter().enumerate() {
        lower_catch_clause(
            ctx,
            catch_blocks[i],
            Some(catch.tag_index),
            &catch.body,
            merge_block,
        )?;
    }
    if let (Some(catch_all_body), Some(catch_all_id)) = (catch_all, catch_all_block) {
        lower_catch_clause(ctx, catch_all_id, None, catch_all_body, merge_block)?;
    }
    Ok(())
}

fn should_fuse_tail(
    return_ref: Option<IrNode>,
    last_inst_ref: IrNode,
    sig: Option<&crate::module::FuncType>,
    err: impl FnOnce() -> String,
) -> anyhow::Result<bool> {
    match return_ref {
        Some(ret) => Ok(ret == last_inst_ref),
        None => Ok(sig.with_context(err)?.results().is_empty()),
    }
}

fn maybe_fuse_tail_call(
    ctx: &mut LowerCtx<'_>,
    return_ref: Option<IrNode>,
) -> anyhow::Result<Option<Terminator>> {
    if ctx.is_entry || ctx.builder.curr_blk_insts.is_empty() {
        return Ok(None);
    }
    let last_inst_ref = ctx.builder.next_ref.saturating_sub(1);
    let tail = match ctx.builder.curr_blk_insts.last() {
        Some(Inst::Call { func, args })
            if should_fuse_tail(
                return_ref,
                last_inst_ref,
                ctx.module.func_type_at(*func),
                || format!("tail-call fusion: function index {func} out of bounds"),
            )? =>
        {
            Some(Terminator::TailCall {
                func: *func,
                args: args.clone(),
            })
        }
        Some(Inst::CallIndirect {
            type_index,
            table_index,
            index,
            args,
        }) if should_fuse_tail(
            return_ref,
            last_inst_ref,
            ctx.module.type_at(*type_index),
            || format!("tail-call fusion: type index {type_index} out of bounds"),
        )? =>
        {
            Some(Terminator::TailCallIndirect {
                type_index: *type_index,
                table_index: *table_index,
                index: *index,
                args: args.clone(),
            })
        }
        _ => None,
    };
    if tail.is_some() {
        let _ = ctx.builder.curr_blk_insts.pop();
    }
    Ok(tail)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ast::{AstRef, BinOp, Catch, Node, RelOp};
    use crate::module::{AstFuncBody, AstModule, FuncType, ModuleInfo, TagInfo};
    use wasmparser::ValType;

    fn mk_sig(params: &[ValType], results: &[ValType]) -> FuncType {
        FuncType::new(
            params.to_vec().into_boxed_slice(),
            results.to_vec().into_boxed_slice(),
        )
    }

    fn fn_body(locals: Vec<ValType>, insts: Vec<Node>) -> Option<AstFuncBody> {
        Some(AstFuncBody::new(locals, insts))
    }

    fn mk_mod(
        entry_export: Option<u32>,
        types: Vec<FuncType>,
        funcs: Vec<(FuncType, Option<AstFuncBody>)>,
        tag: Option<u32>,
    ) -> AstModule {
        let mut info = ModuleInfo::default();
        info.set_entry_export(entry_export);
        *info.types_mut() = types;
        *info.functions_mut() = funcs.iter().map(|(s, _)| s.clone()).collect();
        if let Some(t) = tag {
            info.tags_mut().push(TagInfo::new(t));
        }
        AstModule::new(info, funcs.into_iter().map(|(_, b)| b).collect())
    }

    fn lower_ok(module: &AstModule, idx: u32) -> IrFuncBody {
        lower_function(module, idx, module.body_at(idx))
            .expect("lower")
            .expect("body")
    }

    fn try_node(body: Vec<Node>, catches: Vec<Catch>, delegate: Option<u32>) -> Node {
        Node::Try {
            body,
            catches,
            catch_all: None,
            delegate,
        }
    }

    #[test]
    fn lower_remove_dead_blocks_remaps_ir_refs() {
        let mut blocks = vec![
            BasicBlock {
                id: BlockId(0),
                insts: vec![Inst::I32Const(1)],
                terminator: Terminator::Goto(BlockId(2)),
            },
            BasicBlock {
                id: BlockId(1),
                insts: vec![Inst::I32Const(99)],
                terminator: Terminator::Goto(BlockId(2)),
            },
            BasicBlock {
                id: BlockId(2),
                insts: vec![
                    Inst::LocalGet(0),
                    Inst::Binary {
                        op: BinOp::Add,
                        ty: ValType::I32,
                        lhs: IrNode(0),
                        rhs: IrNode(2),
                    },
                ],
                terminator: Terminator::Return(Some(IrNode(3))),
            },
        ];
        let mut entry = BlockId(0);
        remove_dead_blocks(&mut blocks, &mut entry).expect("dead block elimination should succeed");

        assert_eq!(blocks.len(), 2);
        assert_eq!(blocks[0].id, BlockId(0));
        assert_eq!(blocks[1].id, BlockId(2));
        assert!(matches!(blocks[1].insts[0], Inst::LocalGet(0)));
        assert!(matches!(
            blocks[1].insts[1],
            Inst::Binary {
                op: BinOp::Add,
                ty: ValType::I32,
                lhs: IrNode(0),
                rhs: IrNode(1)
            }
        ));
        assert!(matches!(
            blocks[1].terminator,
            Terminator::Return(Some(IrNode(2)))
        ));
    }

    #[test]
    fn lower_non_main_call_return_fuses_to_tail_call() {
        let m = mk_mod(
            Some(0),
            vec![],
            vec![
                (mk_sig(&[ValType::I32], &[ValType::I32]), None),
                (
                    mk_sig(&[], &[ValType::I32]),
                    fn_body(
                        vec![],
                        vec![
                            Node::I32Const(7),
                            Node::Call(0, vec![AstRef::new(0)]),
                            Node::Return(Some(AstRef::new(1))),
                        ],
                    ),
                ),
            ],
            None,
        );
        let body = lower_ok(&m, 1);
        assert_eq!(body.blocks().len(), 1);
        let block = &body.blocks()[0];
        assert_eq!(
            block.insts.len(),
            1,
            "tail-call fusion should remove trailing call"
        );
        assert!(matches!(block.insts[0], Inst::I32Const(7)));
        assert!(matches!(
            &block.terminator,
            Terminator::TailCall { func: 0, args } if args.as_slice() == [IrNode(0)]
        ));
    }

    #[test]
    fn lower_non_main_call_indirect_return_fuses_to_tail_call_indirect() {
        let sig = mk_sig(&[ValType::I32], &[ValType::I32]);
        let m = mk_mod(
            Some(0),
            vec![sig.clone()],
            vec![
                (sig, None),
                (
                    mk_sig(&[], &[ValType::I32]),
                    fn_body(
                        vec![],
                        vec![
                            Node::I32Const(7),
                            Node::I32Const(0),
                            Node::CallIndirect {
                                type_index: 0,
                                table_index: 0,
                                index: AstRef::new(1),
                                args: vec![AstRef::new(0)],
                            },
                            Node::Return(Some(AstRef::new(2))),
                        ],
                    ),
                ),
            ],
            None,
        );
        let body = lower_ok(&m, 1);
        assert_eq!(body.blocks().len(), 1);
        let block = &body.blocks()[0];
        assert_eq!(
            block.insts.len(),
            2,
            "tail-call fusion should remove trailing call_indirect"
        );
        assert!(matches!(
            &block.terminator,
            Terminator::TailCallIndirect {
                type_index: 0,
                table_index: 0,
                index,
                args
            } if *index == IrNode(1) && args.as_slice() == [IrNode(0)]
        ));
    }

    #[test]
    fn lower_non_main_void_call_return_none_fuses_to_tail_call() {
        let m = mk_mod(
            Some(0),
            vec![],
            vec![
                (mk_sig(&[], &[]), None),
                (
                    mk_sig(&[], &[]),
                    fn_body(vec![], vec![Node::Call(0, vec![]), Node::Return(None)]),
                ),
            ],
            None,
        );
        let body = lower_ok(&m, 1);
        assert_eq!(body.blocks().len(), 1);
        let block = &body.blocks()[0];
        assert!(
            block.insts.is_empty(),
            "tail-call fusion should remove the void trailing call"
        );
        assert!(matches!(
            &block.terminator,
            Terminator::TailCall { func: 0, args } if args.is_empty()
        ));
    }

    #[test]
    fn lower_main_call_return_does_not_fuse_to_tail_call() {
        let m = mk_mod(
            Some(1),
            vec![],
            vec![
                (mk_sig(&[ValType::I32], &[ValType::I32]), None),
                (
                    mk_sig(&[], &[ValType::I32]),
                    fn_body(
                        vec![],
                        vec![
                            Node::I32Const(7),
                            Node::Call(0, vec![AstRef::new(0)]),
                            Node::Return(Some(AstRef::new(1))),
                        ],
                    ),
                ),
            ],
            None,
        );
        let body = lower_ok(&m, 1);
        assert_eq!(body.blocks().len(), 1);
        let block = &body.blocks()[0];
        assert_eq!(
            block.insts.len(),
            2,
            "main should keep normal call+return lowering"
        );
        assert!(matches!(block.insts[1], Inst::Call { func: 0, .. }));
        assert!(matches!(
            block.terminator,
            Terminator::Return(Some(IrNode(1)))
        ));
    }

    #[test]
    fn lower_binary_and_compare_use_imm_operands_for_i32_const_inputs() {
        let m = mk_mod(
            Some(0),
            vec![],
            vec![(
                mk_sig(&[ValType::I32], &[ValType::I32]),
                fn_body(
                    vec![ValType::I32],
                    vec![
                        Node::I32Const(10),
                        Node::LocalGet(0),
                        Node::Binary {
                            op: BinOp::DivU,
                            ty: ValType::I32,
                            lhs: AstRef::new(1),
                            rhs: AstRef::new(0),
                        },
                        Node::Compare {
                            op: RelOp::Eq,
                            ty: ValType::I32,
                            lhs: AstRef::new(2),
                            rhs: AstRef::new(0),
                        },
                        Node::Return(Some(AstRef::new(3))),
                    ],
                ),
            )],
            None,
        );
        let body = lower_ok(&m, 0);
        let block = &body.blocks()[0];
        assert!(matches!(
            block.insts[2],
            Inst::Binary {
                op: BinOp::DivU,
                ty: ValType::I32,
                lhs: IrNode(1),
                rhs: IrNode(0)
            }
        ));
        assert!(matches!(
            block.insts[3],
            Inst::Compare {
                op: RelOp::Eq,
                ty: ValType::I32,
                lhs: IrNode(2),
                rhs: IrNode(0)
            }
        ));
    }

    fn count_inst<F: Fn(&Inst) -> bool>(body: &IrFuncBody, pred: F) -> usize {
        body.blocks()
            .iter()
            .flat_map(|b| b.insts.iter())
            .filter(|i| pred(i))
            .count()
    }

    #[test]
    fn lower_try_catch_emits_dispatch_and_catch_bodies() {
        let sig = mk_sig(&[], &[]);
        let m = mk_mod(
            None,
            vec![sig.clone()],
            vec![(
                sig,
                fn_body(
                    vec![],
                    vec![try_node(
                        vec![Node::Throw { tag: 0, arg: None }],
                        vec![Catch {
                            tag_index: 0,
                            body: vec![],
                        }],
                        None,
                    )],
                ),
            )],
            Some(0),
        );
        let body = lower_ok(&m, 0);
        assert_eq!(
            count_inst(&body, |i| matches!(i, Inst::ExcSet { tag_index: 0 })),
            1
        );
        assert!(count_inst(&body, |i| matches!(i, Inst::ExcTagGet)) >= 1);
        assert_eq!(count_inst(&body, |i| matches!(i, Inst::ExcClear)), 1);
    }

    #[test]
    fn lower_call_inside_try_emits_post_call_exc_flag_check() {
        let sig = mk_sig(&[], &[]);
        let m = mk_mod(
            None,
            vec![sig.clone()],
            vec![
                (sig.clone(), None),
                (
                    sig,
                    fn_body(
                        vec![],
                        vec![try_node(
                            vec![Node::Call(0, vec![])],
                            vec![Catch {
                                tag_index: 0,
                                body: vec![],
                            }],
                            None,
                        )],
                    ),
                ),
            ],
            Some(0),
        );
        let body = lower_ok(&m, 1);
        assert!(count_inst(&body, |i| matches!(i, Inst::ExcFlagGet)) >= 1);
        let has_branch_on_flag = body.blocks().iter().any(|b| {
            matches!(&b.terminator, Terminator::Branch { .. })
                && b.insts.iter().any(|i| matches!(i, Inst::ExcFlagGet))
        });
        assert!(
            has_branch_on_flag,
            "expected a Branch terminator in a block containing ExcFlagGet"
        );
    }

    #[test]
    fn lower_module_without_tags_skips_eh_machinery() {
        let sig = mk_sig(&[], &[]);
        let m = mk_mod(
            None,
            vec![sig.clone()],
            vec![
                (sig.clone(), None),
                (sig, fn_body(vec![], vec![Node::Call(0, vec![])])),
            ],
            None,
        );
        let body = lower_ok(&m, 1);
        assert_eq!(count_inst(&body, |i| matches!(i, Inst::ExcFlagGet)), 0);
        assert_eq!(count_inst(&body, |i| matches!(i, Inst::ExcSet { .. })), 0);
        assert_eq!(count_inst(&body, |i| matches!(i, Inst::ExcClear)), 0);
    }

    #[test]
    fn lower_try_delegate_zero_is_transparent() {
        let sig = mk_sig(&[], &[]);
        let m = mk_mod(
            None,
            vec![sig.clone()],
            vec![(
                sig,
                fn_body(
                    vec![],
                    vec![try_node(
                        vec![Node::Throw { tag: 0, arg: None }],
                        vec![],
                        Some(0),
                    )],
                ),
            )],
            Some(0),
        );
        let body = lower_ok(&m, 0);
        assert_eq!(count_inst(&body, |i| matches!(i, Inst::ExcTagGet)), 0);
        assert_eq!(count_inst(&body, |i| matches!(i, Inst::ExcClear)), 0);
        assert_eq!(
            count_inst(&body, |i| matches!(i, Inst::ExcSet { tag_index: 0 })),
            1
        );
    }

    #[test]
    fn lower_rethrow_nonzero_depth_errors() {
        let sig = mk_sig(&[], &[]);
        let m = mk_mod(
            None,
            vec![sig.clone()],
            vec![(
                sig,
                fn_body(
                    vec![],
                    vec![try_node(
                        vec![],
                        vec![Catch {
                            tag_index: 0,
                            body: vec![Node::Rethrow(1)],
                        }],
                        None,
                    )],
                ),
            )],
            Some(0),
        );
        let err =
            lower_function(&m, 0, m.body_at(0)).expect_err("expected unsupported depth error");
        assert!(
            format!("{err}").contains("rethrow"),
            "error should mention rethrow: {err}"
        );
    }
}
