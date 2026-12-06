use anyhow::{Context, bail};
use wasmparser::ValType;

use crate::ast::{AstRef, Catch, Node, TypedAstRef};

#[derive(Debug)]
pub(super) enum BlockKind {
    Function,
    Block,
    Loop,
    If {
        cond_ref: AstRef,
    },
    Else {
        cond_ref: AstRef,
        then_insts: Vec<Node>,
    },
    Try,
    TryCatch {
        try_insts: Vec<Node>,
        prior_catches: Vec<Catch>,
        /// Set once `catch_all` has been seen. The currently parsing segment
        /// is the catch_all body while `current_tag` is `None`.
        catch_all_seen: bool,
        /// `Some(tag)` while parsing a specific catch body; `None` while
        /// parsing the catch_all body.
        current_tag: Option<u32>,
    },
}

pub(super) struct BlockFrame {
    pub(super) kind: BlockKind,
    pub(super) return_types: Vec<ValType>,
    pub(super) temp_locals: Vec<u32>,
    pub(super) insts: Vec<Node>,
    pub(super) unreachable: bool,
    pub(super) dummy_refs: Vec<TypedAstRef>,
    /// Locals holding the enclosing frame's operand stack, spilled on entry
    /// and pushed back onto it (as `local.get`s in the parent) after `end`.
    /// The block itself starts on an empty stack: wasm validation keeps it
    /// from touching values below its own frame.
    pub(super) saved_temps: Vec<u32>,
}

impl BlockFrame {
    pub(super) fn new(
        kind: BlockKind,
        return_types: Vec<ValType>,
        temp_locals: Vec<u32>,
        saved_temps: Vec<u32>,
    ) -> Self {
        Self {
            kind,
            return_types,
            temp_locals,
            insts: Vec::new(),
            unreachable: false,
            dummy_refs: Vec::new(),
            saved_temps,
        }
    }

    pub(super) fn emit(&mut self, inst: Node) -> AstRef {
        let r = AstRef::new(self.insts.len());
        self.insts.push(inst);
        r
    }

    /// Code after a branch, return, throw or `unreachable` is
    /// stack-polymorphic: whatever the frame left on its stack is discarded.
    /// Keeping it would leak refs into the next frame that materializes the
    /// stack, where they index the wrong instruction list.
    pub(super) fn set_unreachable(&mut self, ref_stack: &mut Vec<TypedAstRef>) {
        self.ensure_dummy(ValType::I32);
        self.unreachable = true;
        ref_stack.clear();
    }

    pub(super) fn ensure_dummy(&mut self, ty: ValType) -> TypedAstRef {
        if let Some(existing) = self.dummy_refs.iter().find(|existing| existing.ty == ty) {
            return *existing;
        }
        let value = match ty {
            ValType::I32 => self.emit(Node::I32Const(0)),
            ValType::I64 => self.emit(Node::I64Const(0)),
            _ => unreachable!("unsupported dummy type {:?}", ty),
        };
        let typed = TypedAstRef::new(value, ty);
        self.dummy_refs.push(typed);
        typed
    }

    pub(super) fn pop_ref(
        &mut self,
        ref_stack: &mut Vec<TypedAstRef>,
        expected_ty: ValType,
    ) -> anyhow::Result<TypedAstRef> {
        if self.unreachable {
            return Ok(self.ensure_dummy(expected_ty));
        }
        let typed = ref_stack.pop().context("stack underflow")?;
        if typed.ty != expected_ty {
            bail!(
                "type mismatch: expected {:?}, got {:?}",
                expected_ty,
                typed.ty
            );
        }
        Ok(typed)
    }

    pub(super) fn pop_ref_or_dummy(
        &mut self,
        ref_stack: &mut Vec<TypedAstRef>,
        expected_ty: ValType,
    ) -> anyhow::Result<TypedAstRef> {
        if self.unreachable || ref_stack.is_empty() {
            Ok(self.ensure_dummy(expected_ty))
        } else {
            self.pop_ref(ref_stack, expected_ty)
        }
    }

    pub(super) fn spill_temps(
        &mut self,
        ref_stack: &mut Vec<TypedAstRef>,
        locals: &[ValType],
        ctx: &str,
    ) -> anyhow::Result<()> {
        for i in (0..self.temp_locals.len()).rev() {
            let temp = self.temp_locals[i];
            let ty = locals
                .get(temp as usize)
                .copied()
                .with_context(|| format!("{ctx} temp local: local {temp} out of bounds"))?;
            let last_ref = self
                .pop_ref(ref_stack, ty)
                .with_context(|| format!("{ctx}: stack underflow"))?;
            self.emit(Node::LocalSet(temp, last_ref.value));
        }
        Ok(())
    }
}

pub(super) fn materialize_ref_stack(
    ref_stack: &mut Vec<TypedAstRef>,
    block_stack: &mut [BlockFrame],
    locals: &mut Vec<ValType>,
) -> anyhow::Result<Vec<u32>> {
    let refs = std::mem::take(ref_stack);
    let parent = current_frame_mut(block_stack)?;
    let mut temps = Vec::with_capacity(refs.len());
    for typed in refs {
        locals.push(typed.ty);
        let temp = (locals.len() - 1) as u32;
        temps.push(temp);
        parent.emit(Node::LocalSet(temp, typed.value));
    }
    Ok(temps)
}

pub(super) fn current_frame_mut(block_stack: &mut [BlockFrame]) -> anyhow::Result<&mut BlockFrame> {
    block_stack.last_mut().context("ice: block stack is empty")
}

pub(super) fn target_block_index(
    block_depth: usize,
    relative_depth: u32,
    op_name: &str,
) -> anyhow::Result<usize> {
    block_depth
        .checked_sub(1 + relative_depth as usize)
        .with_context(|| {
            format!(
                "{}: relative depth {} exceeds block depth",
                op_name, relative_depth
            )
        })
}

pub(super) fn pop_call_args(
    ref_stack: &mut Vec<TypedAstRef>,
    param_types: &[ValType],
    op_name: &str,
) -> anyhow::Result<Vec<AstRef>> {
    let arg_count = param_types.len();
    let stack_len = ref_stack.len();
    if stack_len < arg_count {
        bail!(
            "{}: stack has {} value(s) but function expects {} argument(s)",
            op_name,
            stack_len,
            arg_count
        );
    }
    let mut out = Vec::with_capacity(arg_count);
    for (typed, expected_ty) in ref_stack.drain(stack_len - arg_count..).zip(param_types) {
        if typed.ty != *expected_ty {
            bail!(
                "{}: argument type mismatch, expected {:?}, got {:?}",
                op_name,
                expected_ty,
                typed.ty
            );
        }
        out.push(typed.value);
    }
    Ok(out)
}
