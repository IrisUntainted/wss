use anyhow::{Context, bail};
use wasmparser::{BlockType, FunctionBody, Operator, Parser, Payload::*, ValType};

use crate::ast::{AstRef, BinOp, Catch, Node, RelOp, TypedAstRef, UnOp};
use crate::module::{AstFuncBody, AstModule, ModuleInfo};

mod frame;

use frame::{
    BlockFrame, BlockKind, current_frame_mut, materialize_ref_stack, pop_call_args,
    target_block_index,
};

pub fn parse_module(info: ModuleInfo, wasm_bytes: &[u8]) -> anyhow::Result<AstModule> {
    let mut module = AstModule::new(info, vec![]);
    let body_len = module.info().functions().len();
    *module.bodies_mut() = vec![None; body_len];
    let parser = Parser::new(0);
    let mut func_index = 0usize;

    for payload in parser.parse_all(wasm_bytes) {
        let payload = payload.context("WASM parse")?;
        if let CodeSectionEntry(body) = payload {
            let idx = module.num_imported_funcs() + func_index;
            let parsed = parse_function(&module, idx, body)?;
            module.set_body(idx as u32, Some(parsed))?;
            func_index += 1;
        }
    }

    Ok(module)
}

fn extend_locals_from_body(locals: &mut Vec<ValType>, body: &FunctionBody) -> anyhow::Result<()> {
    body.get_locals_reader()?.into_iter().try_for_each(|local| {
        let (count, val_type) = local?;
        locals.extend(std::iter::repeat_n(val_type, count as usize));
        Ok(())
    })
}

fn call_shape(
    sig: Option<&crate::module::FuncType>,
    err: impl FnOnce() -> String,
) -> anyhow::Result<(&[ValType], Option<ValType>)> {
    let sig = sig.with_context(err)?;
    Ok((sig.params(), sig.results().first().copied()))
}

fn tag_has_i32_payload(module: &AstModule, tag_index: u32) -> anyhow::Result<bool> {
    let tag = module
        .info()
        .tag_at(tag_index)
        .with_context(|| format!("throw/catch: tag index {tag_index} out of bounds"))?;
    let ty = module.type_at(tag.type_index()).with_context(|| {
        format!(
            "tag {tag_index} references missing type {}",
            tag.type_index()
        )
    })?;
    if !ty.results().is_empty() {
        bail!("tag {tag_index} must not produce results (exception tag results must be empty)");
    }
    match ty.params() {
        [] => Ok(false),
        [ValType::I32] => Ok(true),
        [other] => bail!(
            "tag {tag_index} has non-i32 payload {other:?}; only zero- or single-i32-payload exception tags are supported"
        ),
        params => bail!(
            "tag {tag_index} has {} payload value(s); only zero- or single-i32-payload exception tags are supported",
            params.len()
        ),
    }
}

fn emit_call(
    frame: &mut BlockFrame,
    ref_stack: &mut Vec<TypedAstRef>,
    call: Node,
    result_ty: Option<ValType>,
) {
    let value = frame.emit(call);
    if let Some(ty) = result_ty {
        ref_stack.push(TypedAstRef::new(value, ty));
    }
}

fn emit_return_call(
    frame: &mut BlockFrame,
    ref_stack: &mut Vec<TypedAstRef>,
    call: Node,
    has_result: bool,
) {
    let call_ref = frame.emit(call);
    frame.emit(Node::Return(has_result.then_some(call_ref)));
    frame.set_unreachable(ref_stack);
}

fn local_type(locals: &[ValType], local_index: u32, op_name: &str) -> anyhow::Result<ValType> {
    locals
        .get(local_index as usize)
        .copied()
        .with_context(|| format!("{}: local {} out of bounds", op_name, local_index))
}

fn global_type(module: &AstModule, global_index: u32, op_name: &str) -> anyhow::Result<ValType> {
    module
        .globals()
        .get(global_index as usize)
        .map(|global| global.content_type())
        .with_context(|| format!("{}: global {} out of bounds", op_name, global_index))
}

fn pop_typed_ref(
    frame: &mut BlockFrame,
    ref_stack: &mut Vec<TypedAstRef>,
    expected_ty: ValType,
    context: &str,
) -> anyhow::Result<AstRef> {
    Ok(frame
        .pop_ref(ref_stack, expected_ty)
        .with_context(|| context.to_string())?
        .value)
}

fn alloc_local(locals: &mut Vec<ValType>, ty: ValType) -> u32 {
    locals.push(ty);
    (locals.len() - 1) as u32
}

fn restore_temps(
    parent: &mut BlockFrame,
    ref_stack: &mut Vec<TypedAstRef>,
    locals: &[ValType],
    saved_temps: &[u32],
    temp_locals: &[u32],
    ctx: &str,
) -> anyhow::Result<()> {
    for &temp_index in saved_temps.iter().chain(temp_locals) {
        let ty = local_type(locals, temp_index, ctx)?;
        let r = parent.emit(Node::LocalGet(temp_index));
        ref_stack.push(TypedAstRef::new(r, ty));
    }
    Ok(())
}

fn pop_indirect_index(ref_stack: &mut Vec<TypedAstRef>, op_name: &str) -> anyhow::Result<AstRef> {
    let table_ref = ref_stack
        .pop()
        .with_context(|| format!("{op_name}: missing table index on stack"))?;
    if table_ref.ty != ValType::I32 {
        bail!("{op_name}: table index must be i32, got {:?}", table_ref.ty);
    }
    Ok(table_ref.value)
}

fn start_catch(
    block_stack: &mut Vec<BlockFrame>,
    ref_stack: &mut Vec<TypedAstRef>,
    locals: &[ValType],
    tag: Option<u32>,
) -> anyhow::Result<()> {
    let op = if tag.is_some() { "Catch" } else { "CatchAll" };
    let mut frame = block_stack
        .pop()
        .with_context(|| format!("{op} without matching Try"))?;
    frame.spill_temps(ref_stack, locals, op)?;
    ref_stack.clear();
    let (try_insts, prior_catches) = match frame.kind {
        BlockKind::Try => (frame.insts, Vec::new()),
        BlockKind::TryCatch {
            try_insts,
            mut prior_catches,
            catch_all_seen,
            current_tag,
        } => {
            if catch_all_seen {
                bail!(
                    "{}",
                    if tag.is_some() {
                        "Catch after catch_all is not allowed"
                    } else {
                        "Multiple catch_all clauses in the same try"
                    }
                );
            }
            let prev_tag = current_tag
                .with_context(|| format!("ice: TryCatch expected current_tag before {op}"))?;
            prior_catches.push(Catch {
                tag_index: prev_tag,
                body: frame.insts,
            });
            (try_insts, prior_catches)
        }
        _ => bail!("{op} without matching Try"),
    };
    block_stack.push(BlockFrame::new(
        BlockKind::TryCatch {
            try_insts,
            prior_catches,
            catch_all_seen: tag.is_none(),
            current_tag: tag,
        },
        frame.return_types,
        frame.temp_locals,
        frame.saved_temps,
    ));
    Ok(())
}

struct AstVec(Vec<Node>);

impl AstVec {
    fn emit(&mut self, node: Node) -> AstRef {
        let r = AstRef::new(self.0.len());
        self.0.push(node);
        r
    }

    fn bin(&mut self, op: BinOp, lhs: AstRef, rhs: AstRef) -> AstRef {
        self.emit(Node::Binary {
            op,
            ty: ValType::I32,
            lhs,
            rhs,
        })
    }

    fn load(&mut self, size: usize, address: AstRef) -> AstRef {
        self.emit(Node::Load {
            ty: ValType::I32,
            size,
            signed: false,
            offset: 0,
            address,
        })
    }

    fn store(&mut self, size: usize, value: AstRef, address: AstRef) {
        self.emit(Node::Store {
            ty: ValType::I32,
            size,
            offset: 0,
            value,
            address,
        });
    }

    fn exit_guard(&mut self, n_local: u32, word: bool) {
        let n = self.emit(Node::LocalGet(n_local));
        let cond = if word {
            let c = self.emit(Node::I32Const(4));
            self.emit(Node::Compare {
                op: RelOp::LtU,
                ty: ValType::I32,
                lhs: n,
                rhs: c,
            })
        } else {
            self.emit(Node::Unary {
                op: UnOp::Eqz,
                ty: ValType::I32,
                val: n,
            })
        };
        self.emit(Node::BrIf(1, cond));
    }

    fn step(&mut self, local: u32, op: BinOp, delta: i32) {
        let v = self.emit(Node::LocalGet(local));
        let d = self.emit(Node::I32Const(delta));
        let next = self.bin(op, v, d);
        self.emit(Node::LocalSet(local, next));
    }
}

fn build_memory_fill_loop(dst_local: u32, val_local: u32, n_local: u32, word: bool) -> Node {
    let mut b = AstVec(Vec::new());
    b.exit_guard(n_local, word);
    let d = b.emit(Node::LocalGet(dst_local));
    let v = b.emit(Node::LocalGet(val_local));
    b.store(if word { 32 } else { 8 }, v, d);
    let step = if word { 4 } else { 1 };
    b.step(dst_local, BinOp::Add, step);
    b.step(n_local, BinOp::Sub, step);
    b.emit(Node::Br(0));
    Node::Block(vec![Node::Loop(b.0)])
}

fn build_memory_copy_forward_loop(
    dst_local: u32,
    src_local: u32,
    n_local: u32,
    word: bool,
) -> Node {
    let mut b = AstVec(Vec::new());
    b.exit_guard(n_local, word);
    let (size, step) = if word { (32, 4) } else { (8, 1) };
    let s = b.emit(Node::LocalGet(src_local));
    let val = b.load(size, s);
    let d = b.emit(Node::LocalGet(dst_local));
    b.store(size, val, d);
    b.step(dst_local, BinOp::Add, step);
    b.step(src_local, BinOp::Add, step);
    b.step(n_local, BinOp::Sub, step);
    b.emit(Node::Br(0));
    Node::Block(vec![Node::Loop(b.0)])
}

fn build_memory_copy_byte_loop_backward(dst_local: u32, src_local: u32, n_local: u32) -> Node {
    let mut b = AstVec(Vec::new());
    b.exit_guard(n_local, false);
    b.step(n_local, BinOp::Sub, 1);
    let s = b.emit(Node::LocalGet(src_local));
    let ns = b.emit(Node::LocalGet(n_local));
    let src_addr = b.bin(BinOp::Add, s, ns);
    let byte = b.load(8, src_addr);
    let d = b.emit(Node::LocalGet(dst_local));
    let nd = b.emit(Node::LocalGet(n_local));
    let dst_addr = b.bin(BinOp::Add, d, nd);
    b.store(8, byte, dst_addr);
    b.emit(Node::Br(0));
    Node::Block(vec![Node::Loop(b.0)])
}

macro_rules! op_pair {
    ($op:expr, [$($i32:ident, $i64:ident => $val:expr),* $(,)?]) => {
        match $op {
            $(Operator::$i32 => Some((ValType::I32, $val)),
              Operator::$i64 => Some((ValType::I64, $val)),)*
            _ => None,
        }
    };
}

fn decode_binop(op: &Operator) -> Option<(ValType, BinOp)> {
    op_pair!(op, [
        I32Add, I64Add => BinOp::Add, I32Sub, I64Sub => BinOp::Sub,
        I32Mul, I64Mul => BinOp::Mul, I32DivS, I64DivS => BinOp::DivS,
        I32DivU, I64DivU => BinOp::DivU, I32RemS, I64RemS => BinOp::RemS,
        I32RemU, I64RemU => BinOp::RemU, I32And, I64And => BinOp::And,
        I32Or, I64Or => BinOp::Or, I32Xor, I64Xor => BinOp::Xor,
        I32Shl, I64Shl => BinOp::Shl, I32ShrS, I64ShrS => BinOp::ShrS,
        I32ShrU, I64ShrU => BinOp::ShrU, I32Rotl, I64Rotl => BinOp::Rotl,
        I32Rotr, I64Rotr => BinOp::Rotr,
    ])
}

fn decode_relop(op: &Operator) -> Option<(ValType, RelOp)> {
    op_pair!(op, [
        I32Eq, I64Eq => RelOp::Eq, I32Ne, I64Ne => RelOp::Ne,
        I32LtS, I64LtS => RelOp::LtS, I32LtU, I64LtU => RelOp::LtU,
        I32GtS, I64GtS => RelOp::GtS, I32GtU, I64GtU => RelOp::GtU,
        I32LeS, I64LeS => RelOp::LeS, I32LeU, I64LeU => RelOp::LeU,
        I32GeS, I64GeS => RelOp::GeS, I32GeU, I64GeU => RelOp::GeU,
    ])
}

fn decode_unop(op: &Operator) -> Option<(ValType, ValType, UnOp)> {
    use Operator::*;
    use ValType::{I32, I64};
    Some(match op {
        I32Clz => (I32, I32, UnOp::Clz),
        I32Ctz => (I32, I32, UnOp::Ctz),
        I32Popcnt => (I32, I32, UnOp::Popcnt),
        I32Eqz => (I32, I32, UnOp::Eqz),
        I32Extend8S => (I32, I32, UnOp::Extend8S),
        I32Extend16S => (I32, I32, UnOp::Extend16S),
        I64Clz => (I64, I64, UnOp::Clz),
        I64Ctz => (I64, I64, UnOp::Ctz),
        I64Popcnt => (I64, I64, UnOp::Popcnt),
        I64Eqz => (I64, I32, UnOp::Eqz),
        I64Extend8S => (I64, I64, UnOp::Extend8S),
        I64Extend16S => (I64, I64, UnOp::Extend16S),
        I64Extend32S => (I64, I64, UnOp::Extend32S),
        I32WrapI64 => (I64, I32, UnOp::WrapI64),
        I64ExtendI32S => (I32, I64, UnOp::ExtendI32S),
        I64ExtendI32U => (I32, I64, UnOp::ExtendI32U),
        _ => return None,
    })
}

fn decode_load(op: &Operator) -> Option<(ValType, usize, bool, usize)> {
    use Operator::*;
    use ValType::{I32, I64};
    let (ty, size, signed, m) = match op {
        I32Load { memarg } => (I32, 32, false, memarg),
        I32Load8S { memarg } => (I32, 8, true, memarg),
        I32Load8U { memarg } => (I32, 8, false, memarg),
        I32Load16S { memarg } => (I32, 16, true, memarg),
        I32Load16U { memarg } => (I32, 16, false, memarg),
        I64Load { memarg } => (I64, 64, false, memarg),
        I64Load8S { memarg } => (I64, 8, true, memarg),
        I64Load8U { memarg } => (I64, 8, false, memarg),
        I64Load16S { memarg } => (I64, 16, true, memarg),
        I64Load16U { memarg } => (I64, 16, false, memarg),
        I64Load32S { memarg } => (I64, 32, true, memarg),
        I64Load32U { memarg } => (I64, 32, false, memarg),
        _ => return None,
    };
    Some((ty, size, signed, m.offset as usize))
}

fn decode_store(op: &Operator) -> Option<(ValType, usize, usize)> {
    use Operator::*;
    use ValType::{I32, I64};
    let (ty, size, m) = match op {
        I32Store { memarg } => (I32, 32, memarg),
        I32Store8 { memarg } => (I32, 8, memarg),
        I32Store16 { memarg } => (I32, 16, memarg),
        I64Store { memarg } => (I64, 64, memarg),
        I64Store8 { memarg } => (I64, 8, memarg),
        I64Store16 { memarg } => (I64, 16, memarg),
        I64Store32 { memarg } => (I64, 32, memarg),
        _ => return None,
    };
    Some((ty, size, m.offset as usize))
}

fn parse_function(
    module: &AstModule,
    func_index: usize,
    body: FunctionBody,
) -> anyhow::Result<AstFuncBody> {
    let mut locals = Vec::new();
    let signature = module
        .func_type_at(func_index as u32)
        .with_context(|| format!("function index {} out of bounds", func_index))?;
    locals.extend(signature.params().iter().copied());
    extend_locals_from_body(&mut locals, &body)?;
    let mut ref_stack: Vec<TypedAstRef> = Vec::new();
    let mut block_stack = vec![BlockFrame::new(
        BlockKind::Function,
        signature.results().to_vec(),
        Vec::new(),
        Vec::new(),
    )];
    let mut ops_reader = body.get_operators_reader()?;

    while !ops_reader.eof() {
        let op = ops_reader.read()?;
        if let Some((ty, binop)) = decode_binop(&op) {
            let frame = current_frame_mut(&mut block_stack)?;
            let rhs = pop_typed_ref(frame, &mut ref_stack, ty, "empty stack?")?;
            let lhs = pop_typed_ref(frame, &mut ref_stack, ty, "empty stack?")?;
            let r = frame.emit(Node::Binary {
                op: binop,
                ty,
                lhs,
                rhs,
            });
            ref_stack.push(TypedAstRef::new(r, ty));
            continue;
        }
        if let Some((ty, result_ty, unop)) = decode_unop(&op) {
            let frame = current_frame_mut(&mut block_stack)?;
            let val = pop_typed_ref(frame, &mut ref_stack, ty, "empty stack?")?;
            let r = frame.emit(Node::Unary { op: unop, ty, val });
            ref_stack.push(TypedAstRef::new(r, result_ty));
            continue;
        }
        if let Some((ty, relop)) = decode_relop(&op) {
            let frame = current_frame_mut(&mut block_stack)?;
            let rhs = pop_typed_ref(frame, &mut ref_stack, ty, "empty stack?")?;
            let lhs = pop_typed_ref(frame, &mut ref_stack, ty, "empty stack?")?;
            let r = frame.emit(Node::Compare {
                op: relop,
                ty,
                lhs,
                rhs,
            });
            ref_stack.push(TypedAstRef::new(r, ValType::I32));
            continue;
        }
        if let Some((ty, size, signed, offset)) = decode_load(&op) {
            let frame = current_frame_mut(&mut block_stack)?;
            let address = pop_typed_ref(frame, &mut ref_stack, ValType::I32, "empty stack?")?;
            let r = frame.emit(Node::Load {
                ty,
                size,
                signed,
                offset,
                address,
            });
            ref_stack.push(TypedAstRef::new(r, ty));
            continue;
        }
        if let Some((ty, size, offset)) = decode_store(&op) {
            let frame = current_frame_mut(&mut block_stack)?;
            let value = pop_typed_ref(frame, &mut ref_stack, ty, "empty stack?")?;
            let address = pop_typed_ref(frame, &mut ref_stack, ValType::I32, "empty stack?")?;
            frame.emit(Node::Store {
                ty,
                size,
                offset,
                value,
                address,
            });
            continue;
        }
        match op {
            Operator::I32Const { value } => {
                let r = current_frame_mut(&mut block_stack)?.emit(Node::I32Const(value));
                ref_stack.push(TypedAstRef::new(r, ValType::I32));
            }
            Operator::I64Const { value } => {
                let r = current_frame_mut(&mut block_stack)?.emit(Node::I64Const(value));
                ref_stack.push(TypedAstRef::new(r, ValType::I64));
            }
            Operator::LocalGet { local_index } => {
                let ty = local_type(&locals, local_index, "LocalGet")?;
                let r = current_frame_mut(&mut block_stack)?.emit(Node::LocalGet(local_index));
                ref_stack.push(TypedAstRef::new(r, ty));
            }
            Operator::LocalSet { local_index } => {
                let ty = local_type(&locals, local_index, "LocalSet")?;
                let frame = current_frame_mut(&mut block_stack)?;
                let val = pop_typed_ref(frame, &mut ref_stack, ty, "empty stack?")?;
                frame.emit(Node::LocalSet(local_index, val));
            }
            Operator::LocalTee { local_index } => {
                let ty = local_type(&locals, local_index, "LocalTee")?;
                let frame = current_frame_mut(&mut block_stack)?;
                let val = pop_typed_ref(frame, &mut ref_stack, ty, "empty stack?")?;
                let r = frame.emit(Node::LocalTee(local_index, val));
                ref_stack.push(TypedAstRef::new(r, ty));
            }
            Operator::GlobalGet { global_index } => {
                let ty = global_type(module, global_index, "GlobalGet")?;
                let r = current_frame_mut(&mut block_stack)?.emit(Node::GlobalGet(global_index));
                ref_stack.push(TypedAstRef::new(r, ty));
            }
            Operator::GlobalSet { global_index } => {
                let ty = global_type(module, global_index, "GlobalSet")?;
                let frame = current_frame_mut(&mut block_stack)?;
                let val = pop_typed_ref(frame, &mut ref_stack, ty, "empty stack?")?;
                frame.emit(Node::GlobalSet(global_index, val));
            }
            Operator::MemorySize { .. } => {
                let r = current_frame_mut(&mut block_stack)?.emit(Node::MemorySize);
                ref_stack.push(TypedAstRef::new(r, ValType::I32));
            }
            Operator::MemoryFill { mem } => {
                if mem != 0 {
                    bail!("memory.fill: only memory 0 is supported");
                }
                let frame = current_frame_mut(&mut block_stack)?;
                let n_ref = pop_typed_ref(frame, &mut ref_stack, ValType::I32, "memory.fill n")?;
                let val_ref =
                    pop_typed_ref(frame, &mut ref_stack, ValType::I32, "memory.fill val")?;
                let dst_ref =
                    pop_typed_ref(frame, &mut ref_stack, ValType::I32, "memory.fill dst")?;

                let dst_local = alloc_local(&mut locals, ValType::I32);
                let val_local = alloc_local(&mut locals, ValType::I32);
                let n_local = alloc_local(&mut locals, ValType::I32);
                let val32_local = alloc_local(&mut locals, ValType::I32);

                let frame = current_frame_mut(&mut block_stack)?;
                frame.emit(Node::LocalSet(n_local, n_ref));
                frame.emit(Node::LocalSet(val_local, val_ref));
                frame.emit(Node::LocalSet(dst_local, dst_ref));

                // val32 = (val & 0xFF) * 0x01010101 — broadcast low byte across 4 lanes.
                let v = frame.emit(Node::LocalGet(val_local));
                let mask = frame.emit(Node::I32Const(0xFF));
                let masked = frame.emit(Node::Binary {
                    op: BinOp::And,
                    ty: ValType::I32,
                    lhs: v,
                    rhs: mask,
                });
                let broadcast = frame.emit(Node::I32Const(0x0101_0101));
                let v32 = frame.emit(Node::Binary {
                    op: BinOp::Mul,
                    ty: ValType::I32,
                    lhs: masked,
                    rhs: broadcast,
                });
                frame.emit(Node::LocalSet(val32_local, v32));

                frame.emit(build_memory_fill_loop(
                    dst_local,
                    val32_local,
                    n_local,
                    true,
                ));
                frame.emit(build_memory_fill_loop(dst_local, val_local, n_local, false));
            }
            Operator::MemoryCopy { dst_mem, src_mem } => {
                if dst_mem != 0 || src_mem != 0 {
                    bail!("memory.copy: only memory 0 is supported");
                }
                let frame = current_frame_mut(&mut block_stack)?;
                let n_ref = pop_typed_ref(frame, &mut ref_stack, ValType::I32, "memory.copy n")?;
                let src_ref =
                    pop_typed_ref(frame, &mut ref_stack, ValType::I32, "memory.copy src")?;
                let dst_ref =
                    pop_typed_ref(frame, &mut ref_stack, ValType::I32, "memory.copy dst")?;

                let dst_local = alloc_local(&mut locals, ValType::I32);
                let src_local = alloc_local(&mut locals, ValType::I32);
                let n_local = alloc_local(&mut locals, ValType::I32);

                let frame = current_frame_mut(&mut block_stack)?;
                frame.emit(Node::LocalSet(n_local, n_ref));
                frame.emit(Node::LocalSet(src_local, src_ref));
                frame.emit(Node::LocalSet(dst_local, dst_ref));

                // need_backward = (dst > src) && ((dst - src) < n)
                let d1 = frame.emit(Node::LocalGet(dst_local));
                let s1 = frame.emit(Node::LocalGet(src_local));
                let dst_gt_src = frame.emit(Node::Compare {
                    op: RelOp::GtU,
                    ty: ValType::I32,
                    lhs: d1,
                    rhs: s1,
                });
                let d2 = frame.emit(Node::LocalGet(dst_local));
                let s2 = frame.emit(Node::LocalGet(src_local));
                let diff = frame.emit(Node::Binary {
                    op: BinOp::Sub,
                    ty: ValType::I32,
                    lhs: d2,
                    rhs: s2,
                });
                let nv = frame.emit(Node::LocalGet(n_local));
                let diff_lt_n = frame.emit(Node::Compare {
                    op: RelOp::LtU,
                    ty: ValType::I32,
                    lhs: diff,
                    rhs: nv,
                });
                let need_backward = frame.emit(Node::Binary {
                    op: BinOp::And,
                    ty: ValType::I32,
                    lhs: dst_gt_src,
                    rhs: diff_lt_n,
                });

                frame.emit(Node::If {
                    cond: need_backward,
                    then_body: vec![build_memory_copy_byte_loop_backward(
                        dst_local, src_local, n_local,
                    )],
                    else_body: vec![
                        build_memory_copy_forward_loop(dst_local, src_local, n_local, true),
                        build_memory_copy_forward_loop(dst_local, src_local, n_local, false),
                    ],
                });
            }
            Operator::TableSize { table } => {
                let r = current_frame_mut(&mut block_stack)?.emit(Node::TableSize(table));
                ref_stack.push(TypedAstRef::new(r, ValType::I32));
            }
            Operator::Drop => {
                let frame = current_frame_mut(&mut block_stack)?;
                let val = ref_stack.pop().context("empty stack?")?;
                frame.emit(Node::Drop(val.value));
            }
            Operator::Select | Operator::TypedSelect { .. } => {
                let select_ty = match op {
                    Operator::TypedSelect { ty } => ty,
                    _ => ref_stack
                        .iter()
                        .rev()
                        .nth(1)
                        .map(|typed| typed.ty)
                        .unwrap_or(ValType::I32),
                };
                let frame = current_frame_mut(&mut block_stack)?;
                let cond = pop_typed_ref(frame, &mut ref_stack, ValType::I32, "empty stack?")?;
                let else_val = pop_typed_ref(frame, &mut ref_stack, select_ty, "empty stack?")?;
                let then_val = pop_typed_ref(frame, &mut ref_stack, select_ty, "empty stack?")?;
                let r = frame.emit(Node::Select {
                    ty: select_ty,
                    cond,
                    then_val,
                    else_val,
                });
                ref_stack.push(TypedAstRef::new(r, select_ty));
            }
            Operator::Block { blockty }
            | Operator::Loop { blockty }
            | Operator::If { blockty }
            | Operator::Try { blockty } => {
                let block_kind = match op {
                    Operator::Block { .. } => BlockKind::Block,
                    Operator::Loop { .. } => BlockKind::Loop,
                    Operator::If { .. } => {
                        let frame = current_frame_mut(&mut block_stack)?;
                        let cond_ref = pop_typed_ref(
                            frame,
                            &mut ref_stack,
                            ValType::I32,
                            "If: missing condition on stack",
                        )?;
                        BlockKind::If { cond_ref }
                    }
                    Operator::Try { .. } => BlockKind::Try,
                    _ => bail!("ice: unexpected block operator {:?}", op),
                };
                let return_type = match blockty {
                    BlockType::Empty => None,
                    BlockType::Type(v) => Some(v),
                    BlockType::FuncType(_) => bail!("Multi-Value block unsupported"),
                };
                let temp_locals = return_type
                    .map(|ty| vec![alloc_local(&mut locals, ty)])
                    .unwrap_or_default();
                let saved_temps =
                    materialize_ref_stack(&mut ref_stack, &mut block_stack, &mut locals)?;
                block_stack.push(BlockFrame::new(
                    block_kind,
                    return_type.into_iter().collect(),
                    temp_locals,
                    saved_temps,
                ));
            }
            Operator::Else => {
                let mut if_frame = block_stack.pop().context("Else without matching If")?;
                if_frame.spill_temps(&mut ref_stack, &locals, "if then-branch end")?;
                ref_stack.clear();

                let BlockKind::If { cond_ref } = if_frame.kind else {
                    bail!("Else without If");
                };
                block_stack.push(BlockFrame::new(
                    BlockKind::Else {
                        cond_ref,
                        then_insts: if_frame.insts,
                    },
                    if_frame.return_types,
                    if_frame.temp_locals,
                    if_frame.saved_temps,
                ));
            }
            Operator::End => {
                let mut frame = block_stack.pop().context("unexpected End")?;
                frame.spill_temps(&mut ref_stack, &locals, "block end")?;
                match frame.kind {
                    BlockKind::Function => {
                        let ret_ref = if let Some(&result_ty) = signature.results().first() {
                            Some(
                                frame
                                    .pop_ref(&mut ref_stack, result_ty)
                                    .with_context(
                                        || "Function End: popping return value (stack underflow)",
                                    )?
                                    .value,
                            )
                        } else {
                            None
                        };
                        frame.emit(Node::Return(ret_ref));
                        return Ok(AstFuncBody::new(locals, frame.insts));
                    }
                    kind => {
                        ref_stack.clear();
                        let temp_locals = frame.temp_locals;
                        let saved_temps = frame.saved_temps;
                        let result_inst = match kind {
                            BlockKind::Function => bail!("ice: unexpected nested function frame"),
                            BlockKind::Block => Node::Block(frame.insts),
                            BlockKind::Loop => Node::Loop(frame.insts),
                            BlockKind::If { cond_ref } => Node::If {
                                cond: cond_ref,
                                then_body: frame.insts,
                                else_body: Vec::new(),
                            },
                            BlockKind::Else {
                                cond_ref,
                                then_insts,
                            } => Node::If {
                                cond: cond_ref,
                                then_body: then_insts,
                                else_body: frame.insts,
                            },
                            BlockKind::Try => Node::Try {
                                body: frame.insts,
                                catches: Vec::new(),
                                catch_all: None,
                                delegate: None,
                            },
                            BlockKind::TryCatch {
                                try_insts,
                                mut prior_catches,
                                catch_all_seen,
                                current_tag,
                            } => {
                                let catch_all_insts = match current_tag {
                                    Some(tag_index) => {
                                        prior_catches.push(Catch {
                                            tag_index,
                                            body: frame.insts,
                                        });
                                        None
                                    }
                                    None => Some(frame.insts),
                                };
                                debug_assert_eq!(catch_all_seen, catch_all_insts.is_some());
                                let _ = catch_all_seen;
                                Node::Try {
                                    body: try_insts,
                                    catches: prior_catches,
                                    catch_all: catch_all_insts,
                                    delegate: None,
                                }
                            }
                        };
                        let parent = current_frame_mut(&mut block_stack)?;
                        parent.emit(result_inst);
                        restore_temps(
                            parent,
                            &mut ref_stack,
                            &locals,
                            &saved_temps,
                            &temp_locals,
                            "block temp local",
                        )?;
                    }
                }
            }
            Operator::Return => {
                let frame = current_frame_mut(&mut block_stack)?;
                let return_ref = if let Some(&result_ty) = signature.results().first() {
                    Some(
                        frame
                            .pop_ref(&mut ref_stack, result_ty)
                            .context("Return: popping return value (stack underflow)")?
                            .value,
                    )
                } else {
                    None
                };
                frame.set_unreachable(&mut ref_stack);
                frame.emit(Node::Return(return_ref));
            }
            Operator::Br { relative_depth } => {
                let target_index = target_block_index(block_stack.len(), relative_depth, "Br")?;
                let temp_locals = block_stack[target_index].temp_locals.clone();
                let current = current_frame_mut(&mut block_stack)?;
                for temp_index in temp_locals.into_iter().rev() {
                    let ty = local_type(&locals, temp_index, "Br target temp local")?;
                    let last_ref = current.pop_ref_or_dummy(&mut ref_stack, ty)?;
                    current.emit(Node::LocalSet(temp_index, last_ref.value));
                }
                current.set_unreachable(&mut ref_stack);
                current.emit(Node::Br(relative_depth));
            }
            Operator::BrIf { relative_depth } => {
                let target_index = target_block_index(block_stack.len(), relative_depth, "BrIf")?;
                let temp_locals = block_stack[target_index].temp_locals.clone();
                let return_types = block_stack[target_index].return_types.clone();
                let current = current_frame_mut(&mut block_stack)?;
                let condition = current
                    .pop_ref(&mut ref_stack, ValType::I32)
                    .context("BrIf: missing condition")?
                    .value;

                if temp_locals.is_empty() {
                    current.emit(Node::BrIf(relative_depth, condition));
                } else {
                    let mut values: Vec<AstRef> = return_types
                        .iter()
                        .copied()
                        .map(|ty| {
                            current
                                .pop_ref_or_dummy(&mut ref_stack, ty)
                                .map(|typed| typed.value)
                        })
                        .collect::<anyhow::Result<Vec<_>>>()?;
                    values.reverse();

                    let stash_indices: Vec<u32> = return_types
                        .iter()
                        .map(|&ty| alloc_local(&mut locals, ty))
                        .collect();

                    let current_block = current_frame_mut(&mut block_stack)?;
                    for (&stash_idx, &value) in stash_indices.iter().zip(&values) {
                        current_block.emit(Node::LocalSet(stash_idx, value));
                    }

                    let mut then_body = Vec::new();
                    for (&stash_idx, &temp_index) in stash_indices.iter().zip(&temp_locals) {
                        let get_ref = AstRef::new(then_body.len());
                        then_body.push(Node::LocalGet(stash_idx));
                        then_body.push(Node::LocalSet(temp_index, get_ref));
                    }
                    then_body.push(Node::Br(relative_depth + 1));

                    current_block.emit(Node::If {
                        cond: condition,
                        then_body,
                        else_body: Vec::new(),
                    });

                    for &stash_idx in &stash_indices {
                        let ty = local_type(&locals, stash_idx, "BrIf stash local")?;
                        let r =
                            current_frame_mut(&mut block_stack)?.emit(Node::LocalGet(stash_idx));
                        ref_stack.push(TypedAstRef::new(r, ty));
                    }
                }
            }
            Operator::BrTable { targets } => {
                let index_ref = current_frame_mut(&mut block_stack)?
                    .pop_ref(&mut ref_stack, ValType::I32)
                    .context("BrTable: missing index on stack")?
                    .value;
                let target_depths = targets
                    .targets()
                    .map(|t| t.context("BrTable: failed to read target"))
                    .collect::<anyhow::Result<Vec<_>>>()?;
                let default_depth = targets.default();
                let default_target_index = block_stack
                    .len()
                    .checked_sub(1 + default_depth as usize)
                    .with_context(|| {
                        format!(
                            "BrTable: default_depth {} exceeds block depth",
                            default_depth
                        )
                    })?;
                let default_return_types = block_stack[default_target_index].return_types.clone();
                let target_temp_locals: Vec<Vec<u32>> = target_depths
                    .iter()
                    .chain(std::iter::once(&default_depth))
                    .map(|&depth| {
                        let idx = target_block_index(block_stack.len(), depth, "BrTable")?;
                        Ok(block_stack[idx].temp_locals.clone())
                    })
                    .collect::<anyhow::Result<Vec<_>>>()?;

                let current = current_frame_mut(&mut block_stack)?;
                let mut values: Vec<AstRef> = default_return_types
                    .iter()
                    .copied()
                    .map(|ty| {
                        current
                            .pop_ref_or_dummy(&mut ref_stack, ty)
                            .map(|typed| typed.value)
                    })
                    .collect::<anyhow::Result<Vec<_>>>()?;
                values.reverse();

                for temp_locals in &target_temp_locals {
                    for (temp_index, &value) in temp_locals.iter().zip(&values) {
                        current.emit(Node::LocalSet(*temp_index, value));
                    }
                }

                current.emit(Node::BrTable(target_depths, default_depth, index_ref));
                current.set_unreachable(&mut ref_stack);
            }
            Operator::Unreachable => {
                let frame = current_frame_mut(&mut block_stack)?;
                frame.set_unreachable(&mut ref_stack);
                frame.emit(Node::Unreachable);
            }
            Operator::Nop => {}
            Operator::Call { function_index } | Operator::ReturnCall { function_index } => {
                let is_ret = matches!(op, Operator::ReturnCall { .. });
                let op_name = if is_ret { "ReturnCall" } else { "Call" };
                let (param_types, result_ty) =
                    call_shape(module.func_type_at(function_index), || {
                        format!("{op_name}: function index {function_index} out of bounds")
                    })?;
                let args = pop_call_args(&mut ref_stack, param_types, op_name)?;
                let frame = current_frame_mut(&mut block_stack)?;
                let node = Node::Call(function_index, args);
                if is_ret {
                    emit_return_call(frame, &mut ref_stack, node, result_ty.is_some());
                } else {
                    emit_call(frame, &mut ref_stack, node, result_ty);
                }
            }
            Operator::CallIndirect {
                type_index,
                table_index,
            }
            | Operator::ReturnCallIndirect {
                type_index,
                table_index,
            } => {
                let is_ret = matches!(op, Operator::ReturnCallIndirect { .. });
                let op_name = if is_ret {
                    "ReturnCallIndirect"
                } else {
                    "CallIndirect"
                };
                let (param_types, result_ty) = call_shape(module.type_at(type_index), || {
                    format!("{op_name}: type index {type_index} out of bounds")
                })?;
                let index = pop_indirect_index(&mut ref_stack, op_name)?;
                let args = pop_call_args(&mut ref_stack, param_types, op_name)?;
                let frame = current_frame_mut(&mut block_stack)?;
                let node = Node::CallIndirect {
                    type_index,
                    table_index,
                    index,
                    args,
                };
                if is_ret {
                    emit_return_call(frame, &mut ref_stack, node, result_ty.is_some());
                } else {
                    emit_call(frame, &mut ref_stack, node, result_ty);
                }
            }
            Operator::Catch { tag_index } => {
                start_catch(&mut block_stack, &mut ref_stack, &locals, Some(tag_index))?;
                if tag_has_i32_payload(module, tag_index)? {
                    let r = current_frame_mut(&mut block_stack)?.emit(Node::ExcPayloadGet);
                    ref_stack.push(TypedAstRef::new(r, ValType::I32));
                }
            }
            Operator::CatchAll => {
                start_catch(&mut block_stack, &mut ref_stack, &locals, None)?;
            }
            Operator::Delegate { relative_depth } => {
                let mut frame = block_stack.pop().context("Delegate without matching Try")?;
                frame.spill_temps(&mut ref_stack, &locals, "Delegate")?;
                ref_stack.clear();
                let BlockKind::Try = frame.kind else {
                    bail!("Delegate is only valid inside a try block (not after catch)");
                };
                let parent = current_frame_mut(&mut block_stack)?;
                parent.emit(Node::Try {
                    body: frame.insts,
                    catches: Vec::new(),
                    catch_all: None,
                    delegate: Some(relative_depth),
                });
                restore_temps(
                    parent,
                    &mut ref_stack,
                    &locals,
                    &frame.saved_temps,
                    &frame.temp_locals,
                    "Delegate temp local",
                )?;
            }
            Operator::Throw { tag_index } => {
                let arg = if tag_has_i32_payload(module, tag_index)? {
                    Some(
                        current_frame_mut(&mut block_stack)?
                            .pop_ref(&mut ref_stack, ValType::I32)?
                            .value,
                    )
                } else {
                    None
                };
                let frame = current_frame_mut(&mut block_stack)?;
                frame.set_unreachable(&mut ref_stack);
                frame.emit(Node::Throw {
                    tag: tag_index,
                    arg,
                });
            }
            Operator::Rethrow { relative_depth } => {
                let frame = current_frame_mut(&mut block_stack)?;
                frame.set_unreachable(&mut ref_stack);
                frame.emit(Node::Rethrow(relative_depth));
            }
            _ => bail!("Unsupported operator: {:?}", op),
        }
    }

    bail!("function body ended without End")
}

#[cfg(test)]
mod tests {
    use super::{
        build_memory_copy_byte_loop_backward, build_memory_copy_forward_loop,
        build_memory_fill_loop, tag_has_i32_payload,
    };
    use crate::ast::{BinOp, Node, RelOp, UnOp};
    use crate::module::{AstModule, FuncType, ModuleInfo, TagInfo};
    use wasmparser::ValType;

    fn module_with_tag(params: &[ValType], results: &[ValType]) -> AstModule {
        let mut info = ModuleInfo::default();
        info.types_mut().push(FuncType::new(
            params.to_vec().into_boxed_slice(),
            results.to_vec().into_boxed_slice(),
        ));
        info.tags_mut().push(TagInfo::new(0));
        AstModule::new(info, vec![])
    }

    #[test]
    fn tag_payload_helper_accepts_zero_or_single_i32_payload() {
        let no_payload = module_with_tag(&[], &[]);
        assert!(!tag_has_i32_payload(&no_payload, 0).expect("zero-payload tag should work"));

        let i32_payload = module_with_tag(&[ValType::I32], &[]);
        assert!(tag_has_i32_payload(&i32_payload, 0).expect("i32-payload tag should work"));
    }

    #[test]
    fn stack_values_do_not_leak_across_block_boundaries() {
        // (func (export "_start") (result i32)
        //   i32.const 7
        //   block i32.const 1 br 0 end  ;; 1 is discarded by the branch
        //   block end                   ;; 7 is carried across both blocks
        // )
        #[rustfmt::skip]
        let wasm: &[u8] = &[
            0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00,
            0x01, 0x05, 0x01, 0x60, 0x00, 0x01, 0x7f,
            0x03, 0x02, 0x01, 0x00,
            0x07, 0x0a, 0x01, 0x06, b'_', b's', b't', b'a', b'r', b't', 0x00, 0x00,
            0x0a, 0x10, 0x01, 0x0e, 0x00,
            0x41, 0x07,
            0x02, 0x40, 0x41, 0x01, 0x0c, 0x00, 0x0b,
            0x02, 0x40, 0x0b,
            0x0b,
        ];
        let info = crate::module::decode_module_info(wasm).expect("decode");
        crate::validate::validate(&info, wasm).expect("validate");
        let module = super::parse_module(info, wasm).expect("parse");
        let body = module.bodies()[0].as_ref().expect("body");
        let insts = body.insts();

        // Every ref names an earlier instruction of the same list.
        for (i, node) in insts.iter().enumerate() {
            let refs: Vec<usize> = match node {
                Node::LocalSet(_, r) => vec![r.index()],
                Node::Return(r) => r.iter().map(|r| r.index()).collect(),
                _ => vec![],
            };
            assert!(refs.iter().all(|&r| r < i), "{i}: {node:?} in {insts:#?}");
        }
        // The function returns the 7, read back after the last block.
        let Some(Node::Return(Some(ret))) = insts.last() else {
            panic!("expected a trailing return: {insts:#?}");
        };
        let Node::LocalGet(carried) = insts[ret.index()] else {
            panic!("return should read the carried temp: {insts:#?}");
        };
        let mut src = carried;
        loop {
            let set = insts
                .iter()
                .find_map(|n| match n {
                    Node::LocalSet(l, r) if *l == src => Some(&insts[r.index()]),
                    _ => None,
                })
                .expect("carried temp is set in the function body");
            match set {
                Node::I32Const(7) => break,
                Node::LocalGet(l) => src = *l,
                other => panic!("carried temp holds {other:?}: {insts:#?}"),
            }
        }
        crate::lower::lower_module(module).expect("lower");
    }

    fn assert_block_loop(node: Node) -> Vec<Node> {
        let body = match node {
            Node::Block(body) => body,
            other => panic!("expected Block at top level, got {other:?}"),
        };
        assert_eq!(body.len(), 1, "block must contain a single loop");
        match &body[0] {
            Node::Loop(body) => body.clone(),
            other => panic!("expected Loop inside block, got {other:?}"),
        }
    }

    #[test]
    fn memory_fill_word_loop_stores_val32_and_decs_by_four() {
        let (dst, val32, n) = (4u32, 7u32, 6u32);
        let b = assert_block_loop(build_memory_fill_loop(dst, val32, n, true));
        assert!(matches!(b[0], Node::LocalGet(l) if l == n));
        assert!(matches!(b[1], Node::I32Const(4)));
        assert!(matches!(
            b[2],
            Node::Compare {
                op: RelOp::LtU,
                ty: ValType::I32,
                ..
            }
        ));
        assert!(matches!(b[3], Node::BrIf(1, _)));
        assert!(matches!(b[4], Node::LocalGet(l) if l == dst));
        assert!(matches!(b[5], Node::LocalGet(l) if l == val32));
        assert!(matches!(
            b[6],
            Node::Store {
                ty: ValType::I32,
                size: 32,
                offset: 0,
                ..
            }
        ));
        assert!(matches!(b[10], Node::LocalSet(l, _) if l == dst));
        assert!(matches!(b[14], Node::LocalSet(l, _) if l == n));
        assert!(matches!(b[15], Node::Br(0)));
        assert_eq!(b.len(), 16);
    }

    #[test]
    fn memory_fill_byte_loop_stores_val_and_decs_by_one() {
        let (dst, val, n) = (4u32, 5u32, 6u32);
        let b = assert_block_loop(build_memory_fill_loop(dst, val, n, false));
        assert!(matches!(b[0], Node::LocalGet(l) if l == n));
        assert!(matches!(
            b[1],
            Node::Unary {
                op: UnOp::Eqz,
                ty: ValType::I32,
                ..
            }
        ));
        assert!(matches!(b[2], Node::BrIf(1, _)));
        assert!(matches!(b[3], Node::LocalGet(l) if l == dst));
        assert!(matches!(b[4], Node::LocalGet(l) if l == val));
        assert!(matches!(
            b[5],
            Node::Store {
                ty: ValType::I32,
                size: 8,
                offset: 0,
                ..
            }
        ));
        assert!(matches!(b[9], Node::LocalSet(l, _) if l == dst));
        assert!(matches!(b[13], Node::LocalSet(l, _) if l == n));
        assert!(matches!(b[14], Node::Br(0)));
        assert_eq!(b.len(), 15);
    }

    #[test]
    fn memory_copy_word_loop_reads_stores_and_advances_pair() {
        let (dst, src, n) = (1u32, 2u32, 3u32);
        let b = assert_block_loop(build_memory_copy_forward_loop(dst, src, n, true));
        assert!(matches!(b[0], Node::LocalGet(l) if l == n));
        assert!(matches!(b[1], Node::I32Const(4)));
        assert!(matches!(
            b[2],
            Node::Compare {
                op: RelOp::LtU,
                ty: ValType::I32,
                ..
            }
        ));
        assert!(matches!(b[3], Node::BrIf(1, _)));
        assert!(matches!(b[4], Node::LocalGet(l) if l == src));
        assert!(matches!(
            b[5],
            Node::Load {
                ty: ValType::I32,
                size: 32,
                signed: false,
                offset: 0,
                ..
            }
        ));
        assert!(matches!(b[6], Node::LocalGet(l) if l == dst));
        assert!(matches!(
            b[7],
            Node::Store {
                ty: ValType::I32,
                size: 32,
                offset: 0,
                ..
            }
        ));
        assert!(matches!(b[11], Node::LocalSet(l, _) if l == dst));
        assert!(matches!(b[15], Node::LocalSet(l, _) if l == src));
        assert!(matches!(b[19], Node::LocalSet(l, _) if l == n));
        assert!(matches!(b[20], Node::Br(0)));
        assert_eq!(b.len(), 21);
    }

    #[test]
    fn memory_copy_forward_byte_loop_walks_one_byte_at_a_time() {
        let (dst, src, n) = (1u32, 2u32, 3u32);
        let b = assert_block_loop(build_memory_copy_forward_loop(dst, src, n, false));
        assert!(matches!(b[0], Node::LocalGet(l) if l == n));
        assert!(matches!(
            b[1],
            Node::Unary {
                op: UnOp::Eqz,
                ty: ValType::I32,
                ..
            }
        ));
        assert!(matches!(b[2], Node::BrIf(1, _)));
        assert!(matches!(
            b[4],
            Node::Load {
                ty: ValType::I32,
                size: 8,
                signed: false,
                ..
            }
        ));
        assert!(matches!(
            b[6],
            Node::Store {
                ty: ValType::I32,
                size: 8,
                offset: 0,
                ..
            }
        ));
        assert!(matches!(b[10], Node::LocalSet(l, _) if l == dst));
        assert!(matches!(b[14], Node::LocalSet(l, _) if l == src));
        assert!(matches!(b[18], Node::LocalSet(l, _) if l == n));
        assert!(matches!(b[19], Node::Br(0)));
        assert_eq!(b.len(), 20);
    }

    #[test]
    fn memory_copy_backward_byte_loop_decrements_n_before_reading() {
        let (dst, src, n) = (1u32, 2u32, 3u32);
        let b = assert_block_loop(build_memory_copy_byte_loop_backward(dst, src, n));
        assert!(matches!(b[0], Node::LocalGet(l) if l == n));
        assert!(matches!(
            b[1],
            Node::Unary {
                op: UnOp::Eqz,
                ty: ValType::I32,
                ..
            }
        ));
        assert!(matches!(b[2], Node::BrIf(1, _)));
        assert!(matches!(b[3], Node::LocalGet(l) if l == n));
        assert!(matches!(b[4], Node::I32Const(1)));
        assert!(matches!(
            b[5],
            Node::Binary {
                op: BinOp::Sub,
                ty: ValType::I32,
                ..
            }
        ));
        assert!(matches!(b[6], Node::LocalSet(l, _) if l == n));
        assert!(matches!(
            b[10],
            Node::Load {
                ty: ValType::I32,
                size: 8,
                ..
            }
        ));
        assert!(matches!(
            b[14],
            Node::Store {
                ty: ValType::I32,
                size: 8,
                ..
            }
        ));
        assert!(matches!(b[15], Node::Br(0)));
        assert_eq!(b.len(), 16);
    }

    #[test]
    fn tag_payload_helper_rejects_unsupported_payload_shapes() {
        let non_i32 = module_with_tag(&[ValType::F32], &[]);
        let err = tag_has_i32_payload(&non_i32, 0).expect_err("non-i32 payload should fail");
        assert!(format!("{err:#}").contains("non-i32 payload"));

        let multi = module_with_tag(&[ValType::I32, ValType::I32], &[]);
        let err = tag_has_i32_payload(&multi, 0).expect_err("multi-payload tag should fail");
        assert!(format!("{err:#}").contains("payload value(s)"));
    }
}
