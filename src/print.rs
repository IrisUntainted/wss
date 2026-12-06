use std::fmt::Write;

use crate::ast::{AstRef, BinOp, Node, RelOp, UnOp};
use crate::ir::{BasicBlock, Inst, IrNode, Terminator};
use crate::ir8::{
    BoolNary8, BuiltinId, CallTarget, Inst8Kind, Ir8Program, Pc, Terminator8, TrapCode,
    Val8, Word,
};
use crate::module::{AstFuncBody, AstModule, ConstInit, HostFn, IrFuncBody, IrModule};

macro_rules! w {
    ($out:expr, $($arg:tt)*) => {{
        let _ = write!($out, $($arg)*);
    }};
}

macro_rules! wl {
    ($out:expr) => {{
        let _ = writeln!($out);
    }};
    ($out:expr, $($arg:tt)*) => {{
        let _ = writeln!($out, $($arg)*);
    }};
}

fn fmt_valtype(vt: &wasmparser::ValType) -> String {
    format!("{:?}", vt).to_lowercase()
}

fn fmt_sig(params: &[wasmparser::ValType], results: &[wasmparser::ValType]) -> String {
    let join =
        |tys: &[wasmparser::ValType]| tys.iter().map(fmt_valtype).collect::<Vec<_>>().join(", ");
    format!("({}) -> ({})", join(params), join(results))
}

fn fmt_const_init(init: ConstInit) -> String {
    match init {
        ConstInit::I32(v) => v.to_string(),
        ConstInit::I64(v) => v.to_string(),
    }
}

fn print_bodies<B>(
    out: &mut String,
    bodies: &[Option<B>],
    sig_at: impl Fn(u32) -> crate::module::FuncType,
    print_body: impl Fn(&mut String, &B, usize),
) {
    let mut first = true;
    for (idx, body) in bodies.iter().enumerate() {
        if let Some(body) = body {
            if !first {
                wl!(out);
            }
            first = false;
            let sig = sig_at(idx as u32);
            wl!(out, "fn {} {}", idx, fmt_sig(sig.params(), sig.results()));
            print_body(out, body, 1);
        }
    }
}

fn print_locals(out: &mut String, locals: &[wasmparser::ValType], pad: &str) {
    if !locals.is_empty() {
        w!(out, "{pad}locals:");
        for (i, t) in locals.iter().enumerate() {
            w!(out, " l{i}:{}", fmt_valtype(t));
        }
        wl!(out);
    }
}

pub fn print_module_ast(module: &AstModule) -> String {
    let mut out = String::new();
    for (idx, g) in module.globals().iter().enumerate() {
        wl!(
            out,
            "global {idx} {} = {}",
            fmt_valtype(&g.content_type()),
            fmt_const_init(g.init())
        );
    }
    if !module.globals().is_empty() {
        wl!(out);
    }
    print_bodies(
        &mut out,
        module.bodies(),
        |i| module.func_type_at(i).unwrap().clone(),
        print_func_body,
    );
    out
}

pub fn print_module_ir(module: &IrModule) -> String {
    let mut out = String::new();
    print_bodies(
        &mut out,
        module.bodies(),
        |i| module.func_type_at(i).unwrap().clone(),
        print_ir_func_body,
    );
    out
}

fn print_ir_func_body(out: &mut String, body: &IrFuncBody, indent: usize) {
    let pad = "  ".repeat(indent);
    print_locals(out, body.locals(), &pad);
    let mut ref_offset = IrNode(0);
    for bb in body.blocks() {
        print_ir_basic_block(out, bb, &pad, ref_offset, bb.id == body.entry());
        ref_offset += bb.insts.len();
    }
}

fn print_ir_basic_block(
    out: &mut String,
    bb: &BasicBlock,
    pad: &str,
    ref_offset: IrNode,
    is_entry: bool,
) {
    let suffix = if is_entry { " ; entry" } else { "" };
    wl!(out, "{pad}$B{}:{suffix}", bb.id.index());
    let inner_pad = format!("{pad}  ");
    for (i, inst) in bb.insts.iter().enumerate() {
        w!(out, "{inner_pad}");
        print_ir_inst(out, ref_offset + i, inst);
        wl!(out);
    }
    w!(out, "{inner_pad}");
    print_terminator(out, &bb.terminator);
    wl!(out);
}

fn ir_produces_value(inst: &Inst) -> bool {
    !matches!(
        inst,
        Inst::Drop
            | Inst::LocalSet(..)
            | Inst::GlobalSet(..)
            | Inst::Store { .. }
            | Inst::Putchar(_)
            | Inst::Getchar { .. }
            | Inst::Random
            | Inst::ExcSet { .. }
            | Inst::ExcClear
            | Inst::ExcPayloadSet(_)
    )
}

fn write_ir_operands(out: &mut String, args: &[IrNode]) {
    for a in args {
        w!(out, " %{a}");
    }
}

fn print_ir_inst(out: &mut String, r: IrNode, inst: &Inst) {
    if ir_produces_value(inst) {
        w!(out, "%{r} = ");
    }
    match inst {
        Inst::I32Const(n) => w!(out, "i32.const {n}"),
        Inst::I64Const(n) => w!(out, "i64.const {n}"),
        Inst::LocalGet(local) => w!(out, "local.get {local}"),
        Inst::LocalTee(local, v) => w!(out, "local.tee {local} %{v}"),
        Inst::GlobalGet(global) => w!(out, "global.get {global}"),
        Inst::MemorySize => w!(out, "memory.size"),
        Inst::TableSize(table) => w!(out, "table.size {table}"),
        Inst::Unary { op, ty, val } => w!(out, "{} {} %{val}", unop_name(op), fmt_valtype(ty)),
        Inst::Binary { op, ty, lhs, rhs } => {
            w!(out, "{} {} %{lhs} %{rhs}", binop_name(op), fmt_valtype(ty))
        }
        Inst::Compare { op, ty, lhs, rhs } => {
            w!(out, "{} {} %{lhs} %{rhs}", relop_name(op), fmt_valtype(ty))
        }
        Inst::Select {
            ty,
            cond,
            if_true,
            if_false,
        } => w!(
            out,
            "select {} %{cond} %{if_true} %{if_false}",
            fmt_valtype(ty)
        ),
        Inst::Load {
            ty,
            size,
            signed,
            offset,
            addr,
        } => {
            let sign = if *signed { "s" } else { "u" };
            w!(
                out,
                "load {}.{size}b{sign} offset={offset:#x} %{addr}",
                fmt_valtype(ty)
            );
        }
        Inst::Call { func, args } => {
            w!(out, "call {func}");
            write_ir_operands(out, args);
        }
        Inst::CallIndirect {
            type_index,
            table_index,
            index,
            args,
        } => {
            w!(
                out,
                "call_indirect type={type_index} table={table_index} %{index}"
            );
            write_ir_operands(out, args);
        }
        Inst::Putchar(v) => w!(out, "putchar %{v}"),
        Inst::RomRead(v) => w!(out, "rom_read %{v}"),
        Inst::Getchar { blocking } => w!(out, "{}", HostFn::getchar(*blocking).name()),
        Inst::Random => w!(out, "rand"),
        Inst::Drop => w!(out, "drop"),
        Inst::LocalSet(local, v) => w!(out, "local.set {local} %{v}"),
        Inst::GlobalSet(global, v) => w!(out, "global.set {global} %{v}"),
        Inst::Store {
            ty,
            size,
            offset,
            addr,
            val,
        } => w!(
            out,
            "store {}.{size}b offset={offset:#x} %{addr} %{val}",
            fmt_valtype(ty)
        ),
        Inst::ExcSet { tag_index } => w!(out, "exc.set tag={tag_index}"),
        Inst::ExcClear => w!(out, "exc.clear"),
        Inst::ExcFlagGet => w!(out, "exc.flag"),
        Inst::ExcTagGet => w!(out, "exc.tag"),
        Inst::ExcPayloadSet(v) => w!(out, "exc.payload.set %{v}"),
        Inst::ExcPayloadGet => w!(out, "exc.payload"),
    }
}

fn print_terminator(out: &mut String, term: &Terminator) {
    match term {
        Terminator::Goto(id) => w!(out, "goto $B{}", id.index()),
        Terminator::Branch {
            cond,
            if_true,
            if_false,
        } => w!(
            out,
            "branch %{cond} $B{} $B{}",
            if_true.index(),
            if_false.index()
        ),
        Terminator::Switch {
            index,
            targets,
            default,
        } => {
            w!(out, "switch %{index}");
            for (i, t) in targets.iter().enumerate() {
                w!(out, " {i}:$B{}", t.index());
            }
            w!(out, " default:$B{}", default.index());
        }
        Terminator::TailCall { func, args } => {
            w!(out, "tail_call {func}");
            write_ir_operands(out, args);
        }
        Terminator::TailCallIndirect {
            type_index,
            table_index,
            index,
            args,
        } => {
            w!(
                out,
                "tail_call_indirect type={type_index} table={table_index} %{index}"
            );
            write_ir_operands(out, args);
        }
        Terminator::Return(Some(r)) => w!(out, "return %{r}"),
        Terminator::Return(None) => w!(out, "return"),
        Terminator::Unreachable => w!(out, "unreachable"),
        Terminator::UncaughtExit => w!(out, "uncaught_exit"),
    }
}

fn print_func_body(out: &mut String, body: &AstFuncBody, indent: usize) {
    print_locals(out, body.locals(), &"  ".repeat(indent));
    print_insts(out, body.insts(), indent);
}

fn print_insts(out: &mut String, insts: &[Node], indent: usize) {
    let pad = "  ".repeat(indent);
    for (i, inst) in insts.iter().enumerate() {
        w!(out, "{pad}");
        print_inst(out, AstRef::new(i), inst, indent);
        wl!(out);
    }
}

fn print_inst(out: &mut String, idx: AstRef, inst: &Node, indent: usize) {
    let pad = || "  ".repeat(indent);
    match inst {
        Node::I32Const(n) => w!(out, "%{idx} = i32.const {n}"),
        Node::I64Const(n) => w!(out, "%{idx} = i64.const {n}"),
        Node::LocalGet(local) => w!(out, "%{idx} = local.get {local}"),
        Node::LocalTee(local, r) => w!(out, "%{idx} = local.tee {local} %{r}"),
        Node::GlobalGet(global) => w!(out, "%{idx} = global.get {global}"),
        Node::MemorySize => w!(out, "%{idx} = memory.size"),
        Node::TableSize(table) => w!(out, "%{idx} = table.size {table}"),
        Node::Unary { op, ty, val } => {
            w!(out, "%{idx} = {} {} %{val}", unop_name(op), fmt_valtype(ty))
        }
        Node::Binary { op, ty, lhs, rhs } => w!(
            out,
            "%{idx} = {} {} %{lhs} %{rhs}",
            binop_name(op),
            fmt_valtype(ty)
        ),
        Node::Compare { op, ty, lhs, rhs } => w!(
            out,
            "%{idx} = {} {} %{lhs} %{rhs}",
            relop_name(op),
            fmt_valtype(ty)
        ),
        Node::Select {
            ty,
            cond,
            then_val,
            else_val,
        } => w!(
            out,
            "%{idx} = select {} %{cond} %{then_val} %{else_val}",
            fmt_valtype(ty)
        ),
        Node::Load {
            ty,
            size,
            signed,
            offset,
            address,
        } => {
            let sign = if *signed { "s" } else { "u" };
            w!(
                out,
                "%{idx} = load {} {size}b{sign} offset={offset:#x} %{address}",
                fmt_valtype(ty)
            );
        }
        Node::Call(func, args) => {
            w!(out, "%{idx} = call {func}");
            for a in args {
                w!(out, " %{a}");
            }
        }
        Node::CallIndirect {
            type_index,
            table_index,
            index,
            args,
        } => {
            w!(
                out,
                "%{idx} = call_indirect type={type_index} table={table_index} %{index}"
            );
            for a in args {
                w!(out, " %{a}");
            }
        }
        Node::Drop(r) => w!(out, "drop %{r}"),
        Node::LocalSet(local, r) => w!(out, "local.set {local} %{r}"),
        Node::GlobalSet(global, r) => w!(out, "global.set {global} %{r}"),
        Node::Store {
            ty,
            size,
            offset,
            value,
            address,
        } => w!(
            out,
            "store {} {size}b offset={offset:#x} %{address} %{value}",
            fmt_valtype(ty)
        ),
        Node::Block(insts) => {
            wl!(out, "block");
            print_insts(out, insts, indent + 1);
            w!(out, "{}end block", pad());
        }
        Node::Loop(insts) => {
            wl!(out, "loop");
            print_insts(out, insts, indent + 1);
            w!(out, "{}end loop", pad());
        }
        Node::If {
            cond,
            then_body,
            else_body,
        } => {
            wl!(out, "if %{cond}");
            print_insts(out, then_body, indent + 1);
            if !else_body.is_empty() {
                wl!(out, "{}else", pad());
                print_insts(out, else_body, indent + 1);
            }
            w!(out, "{}end if", pad());
        }
        Node::Br(depth) => w!(out, "br {depth}"),
        Node::BrIf(depth, r) => w!(out, "br_if {depth} %{r}"),
        Node::BrTable(targets, default, r) => {
            w!(out, "br_table [{}] default={default} %{r}", targets.len())
        }
        Node::Return(Some(r)) => w!(out, "return %{r}"),
        Node::Return(None) => w!(out, "return"),
        Node::Unreachable => w!(out, "unreachable"),
        Node::Try {
            body,
            catches,
            catch_all,
            delegate,
        } => {
            wl!(out, "try");
            print_insts(out, body, indent + 1);
            if let Some(depth) = delegate {
                w!(out, "{}delegate {depth}", pad());
            } else {
                for catch in catches {
                    wl!(out, "{}catch {}", pad(), catch.tag_index);
                    print_insts(out, &catch.body, indent + 1);
                }
                if let Some(catch_all_body) = catch_all {
                    wl!(out, "{}catch_all", pad());
                    print_insts(out, catch_all_body, indent + 1);
                }
                w!(out, "{}end try", pad());
            }
        }
        Node::Throw { tag, arg } => match arg {
            Some(r) => w!(out, "throw {tag} ({r})"),
            None => w!(out, "throw {tag}"),
        },
        Node::Rethrow(depth) => w!(out, "rethrow {depth}"),
        Node::ExcPayloadGet => w!(out, "exc.payload"),
    }
}

fn binop_name(op: &BinOp) -> &'static str {
    match op {
        BinOp::Add => "add",
        BinOp::Sub => "sub",
        BinOp::Mul => "mul",
        BinOp::DivS => "div_s",
        BinOp::DivU => "div_u",
        BinOp::RemS => "rem_s",
        BinOp::RemU => "rem_u",
        BinOp::And => "and",
        BinOp::Or => "or",
        BinOp::Xor => "xor",
        BinOp::Shl => "shl",
        BinOp::ShrS => "shr_s",
        BinOp::ShrU => "shr_u",
        BinOp::Rotl => "rotl",
        BinOp::Rotr => "rotr",
    }
}

fn relop_name(op: &RelOp) -> &'static str {
    match op {
        RelOp::Eq => "eq",
        RelOp::Ne => "ne",
        RelOp::LtS => "lt_s",
        RelOp::LtU => "lt_u",
        RelOp::GtS => "gt_s",
        RelOp::GtU => "gt_u",
        RelOp::LeS => "le_s",
        RelOp::LeU => "le_u",
        RelOp::GeS => "ge_s",
        RelOp::GeU => "ge_u",
    }
}

fn unop_name(op: &UnOp) -> &'static str {
    match op {
        UnOp::Clz => "clz",
        UnOp::Ctz => "ctz",
        UnOp::Popcnt => "popcnt",
        UnOp::Eqz => "eqz",
        UnOp::Extend8S => "extend8_s",
        UnOp::Extend16S => "extend16_s",
        UnOp::Extend32S => "extend32_s",
        UnOp::WrapI64 => "wrap_i64",
        UnOp::ExtendI32S => "extend_i32_s",
        UnOp::ExtendI32U => "extend_i32_u",
    }
}

// ─── IR8 printer ─────────────────────────────────────────────────────────────

fn print_ir8_block(out: &mut String, label: u16, insts: &[crate::ir8::Inst8], term: &Terminator8) {
    wl!(out, "  $B{label}:");
    for inst in insts {
        w!(out, "    ");
        print_inst8(out, inst);
        wl!(out);
    }
    w!(out, "    ");
    print_term8(out, term);
    wl!(out);
}

pub fn print_ir8_program(prog: &Ir8Program) -> String {
    let mut out = String::new();
    wl!(out, "entry: fn {}", prog.entry_func);
    wl!(out, "num_vregs: {}", prog.num_vregs);
    for (func_id, blocks) in prog.func_blocks.iter().enumerate() {
        if blocks.is_empty() {
            continue;
        }
        wl!(
            out,
            "\nfn {func_id} [{} locals]",
            prog.func_num_locals[func_id]
        );
        for bb in blocks {
            print_ir8_block(&mut out, bb.id.index(), &bb.insts, &bb.terminator);
        }
    }
    out
}

pub fn print_program(prog: &Ir8Program) -> String {
    let mut out = String::new();
    let entry = prog
        .func_entries
        .get(prog.entry_func as usize)
        .copied()
        .unwrap_or_else(|| Pc::new(0));
    wl!(out, "entry: $B{}", entry.index());
    wl!(out, "num_regs: {}", prog.num_vregs);
    wl!(out, "cycles: {}", prog.cycles.len());
    for cycle in &prog.cycles {
        wl!(out);
        print_ir8_block(&mut out, cycle.pc.index(), &cycle.ops, &cycle.terminator);
    }
    out
}

fn fmt_val8(r: Val8) -> String {
    match r {
        Val8::VReg(v) => format!("%r{}", v),
        Val8::Imm(i) => format!("{:#04x}", i),
    }
}

fn fmt_word(w: Word) -> String {
    format!(
        "({}:{}:{}:{})",
        fmt_val8(w.b0),
        fmt_val8(w.b1),
        fmt_val8(w.b2),
        fmt_val8(w.b3)
    )
}

fn fmt_value_words(value: crate::ir8::ValueWords) -> String {
    match value.hi {
        Some(hi) => format!("{} {}", fmt_word(hi), fmt_word(value.lo)),
        None => fmt_word(value.lo),
    }
}

fn fmt_pc(pc: Pc) -> String {
    format!("$B{}", pc.index())
}

fn fmt_call_target(target: CallTarget) -> String {
    match target {
        CallTarget::Pc(pc) => fmt_pc(pc),
        CallTarget::Builtin(builtin) => fmt_builtin(builtin).to_string(),
    }
}

fn fmt_builtin(builtin: BuiltinId) -> &'static str {
    builtin.name()
}

fn fmt_bool_nary(op: &BoolNary8) -> String {
    op.as_slice()
        .iter()
        .map(|r| fmt_val8(*r))
        .collect::<Vec<_>>()
        .join(" ")
}

pub fn format_inst8(inst: &crate::ir8::Inst8) -> String {
    let mut out = String::new();
    print_inst8(&mut out, inst);
    out
}

pub fn format_term8(term: &Terminator8) -> String {
    let mut out = String::new();
    print_term8(&mut out, term);
    out
}

fn print_inst8(out: &mut String, inst: &crate::ir8::Inst8) {
    if let Some(dst) = inst.dst {
        w!(out, "{} = ", fmt_val8(dst));
    }
    match &inst.kind {
        Inst8Kind::Copy(s) => w!(out, "copy {}", fmt_val8(*s)),
        Inst8Kind::Add32Byte { lhs, rhs, lane }
        | Inst8Kind::Mul32Byte { lhs, rhs, lane }
        | Inst8Kind::Sub32Byte { lhs, rhs, lane } => {
            let op = match &inst.kind {
                Inst8Kind::Add32Byte { .. } => "add",
                Inst8Kind::Mul32Byte { .. } => "mul",
                _ => "sub",
            };
            w!(out, "{op}32.b{lane} {} {}", fmt_word(*lhs), fmt_word(*rhs));
        }
        Inst8Kind::DivRem32ConstByte {
            lhs,
            denom,
            signed,
            rem,
            lane,
        } => w!(
            out,
            "{}32{}.b{lane} {} {denom}",
            if *rem { "rem" } else { "div" },
            if *signed { "_s" } else { "_u" },
            fmt_word(*lhs)
        ),
        Inst8Kind::DivRem32Byte {
            lhs,
            rhs,
            signed,
            rem,
            lane,
        } => w!(
            out,
            "{}32{}.b{lane} {} {}",
            if *rem { "rem" } else { "div" },
            if *signed { "_s" } else { "_u" },
            fmt_word(*lhs),
            fmt_word(*rhs)
        ),
        Inst8Kind::Cmp32 {
            op,
            lhs,
            rhs,
            signed,
        } => {
            let name = match op {
                crate::ir8::Cmp32Op::Eq => "eq",
                crate::ir8::Cmp32Op::Ne => "ne",
                crate::ir8::Cmp32Op::Lt => "lt",
                crate::ir8::Cmp32Op::Ge => "ge",
            };
            w!(
                out,
                "cmp32.{name}{} {} {}",
                if *signed { "_s" } else { "_u" },
                fmt_word(*lhs),
                fmt_word(*rhs)
            );
        }
        Inst8Kind::Sub32Borrow { lhs, rhs } => {
            w!(out, "sub32.borrow {} {}", fmt_word(*lhs), fmt_word(*rhs))
        }
        Inst8Kind::Sub(l, r)
        | Inst8Kind::MulLo(l, r)
        | Inst8Kind::MulHi(l, r)
        | Inst8Kind::And8(l, r)
        | Inst8Kind::Or8(l, r)
        | Inst8Kind::Xor8(l, r)
        | Inst8Kind::Eq(l, r)
        | Inst8Kind::Ne(l, r)
        | Inst8Kind::LtU(l, r)
        | Inst8Kind::GeU(l, r) => {
            let op = match &inst.kind {
                Inst8Kind::Sub(..) => "sub",
                Inst8Kind::MulLo(..) => "mul.lo",
                Inst8Kind::MulHi(..) => "mul.hi",
                Inst8Kind::And8(..) => "and",
                Inst8Kind::Or8(..) => "or ",
                Inst8Kind::Xor8(..) => "xor",
                Inst8Kind::Eq(..) => "eq ",
                Inst8Kind::Ne(..) => "ne ",
                Inst8Kind::LtU(..) => "lt_u",
                _ => "ge_u",
            };
            w!(out, "{op} {} {}", fmt_val8(*l), fmt_val8(*r));
        }
        Inst8Kind::BoolAnd(op) => w!(out, "bool.and {}", fmt_bool_nary(op)),
        Inst8Kind::BoolOr(op) => w!(out, "bool.or  {}", fmt_bool_nary(op)),
        Inst8Kind::BoolNot(v) => w!(out, "bool.not {}", fmt_val8(*v)),
        Inst8Kind::Sel(c, t, f) => w!(
            out,
            "sel {} {} {}",
            fmt_val8(*c),
            fmt_val8(*t),
            fmt_val8(*f)
        ),
        Inst8Kind::GlobalGetByte { global_idx, lane } => {
            w!(out, "global.get g{global_idx}[{lane}]")
        }
        Inst8Kind::GlobalSetByte {
            global_idx,
            lane,
            val,
        } => w!(out, "global.set g{global_idx}[{lane}] {}", fmt_val8(*val)),
        Inst8Kind::LoadMem { base, addr, lane } => w!(
            out,
            "load.mem [{base:#x}+{}:{}] lane={lane}",
            fmt_val8(addr.lo),
            fmt_val8(addr.hi)
        ),
        Inst8Kind::MemInc32 { base, addr, delta } => w!(
            out,
            "inc.mem32 [{base:#x}+{}:{}] {delta:#x}",
            fmt_val8(addr.lo),
            fmt_val8(addr.hi)
        ),
        Inst8Kind::StoreMem {
            base,
            addr,
            lane,
            val,
        } => w!(
            out,
            "store.mem [{base:#x}+{}:{}] lane={lane} {}",
            fmt_val8(addr.lo),
            fmt_val8(addr.hi),
            fmt_val8(*val)
        ),
        Inst8Kind::RomReadByte { idx, lane } => w!(
            out,
            "rom.read [{}:{}:{}] lane={lane}",
            fmt_val8(idx.lo),
            fmt_val8(idx.hi),
            fmt_val8(idx.b2)
        ),
        Inst8Kind::Getchar { blocking } => w!(out, "{}", HostFn::getchar(*blocking).name()),
        Inst8Kind::Putchar(v) => w!(out, "putchar {}", fmt_val8(*v)),
        Inst8Kind::PutcharIf { val, enable } => {
            w!(
                out,
                "putchar.if {} when {}",
                fmt_val8(*val),
                fmt_val8(*enable)
            )
        }
        Inst8Kind::RandomByte { lane } => w!(out, "rand.byte {lane}"),
        Inst8Kind::CsStore { offset, val } => {
            w!(out, "cs.store [cs_sp+{offset}] {}", fmt_val8(*val))
        }
        Inst8Kind::CsLoad { offset } => w!(out, "cs.load [cs_sp+{offset}]"),
        Inst8Kind::CsStorePc { offset, val } => {
            w!(out, "cs.store_pc [cs_sp+{offset}] {}", fmt_pc(*val))
        }
        Inst8Kind::CsLoadPc { offset } => w!(out, "cs.load_pc [cs_sp+{offset}]"),
        Inst8Kind::CsAlloc(size) => w!(out, "cs.alloc {size}"),
        Inst8Kind::CsFree(size) => w!(out, "cs.free {size}"),
        Inst8Kind::ExcFlagSet { val } => w!(out, "exc.flag.set {}", fmt_val8(*val)),
        Inst8Kind::ExcFlagGet => w!(out, "exc.flag.get"),
        Inst8Kind::ExcTagSet { lane, val } => w!(out, "exc.tag.set lane={lane} {}", fmt_val8(*val)),
        Inst8Kind::ExcTagGet { lane } => w!(out, "exc.tag.get lane={lane}"),
        Inst8Kind::ExcPayloadSet { lane, val } => {
            w!(out, "exc.payload.set lane={lane} {}", fmt_val8(*val))
        }
        Inst8Kind::ExcPayloadGet { lane } => w!(out, "exc.payload.get lane={lane}"),
    }
}

fn write_words(out: &mut String, words: &[Word]) {
    out.push('[');
    for (i, word) in words.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        out.push_str(&fmt_word(*word));
    }
    out.push(']');
}

fn print_term8(out: &mut String, term: &Terminator8) {
    match term {
        Terminator8::Goto(pc) => w!(out, "goto {}", fmt_pc(*pc)),
        Terminator8::Branch {
            cond,
            if_true,
            if_false,
        } => w!(
            out,
            "branch {} {} {}",
            fmt_val8(*cond),
            fmt_pc(*if_true),
            fmt_pc(*if_false)
        ),
        Terminator8::Switch {
            index,
            targets,
            default,
        } => {
            w!(out, "switch {}", fmt_val8(*index));
            for (i, t) in targets.iter().enumerate() {
                w!(out, " {i}:{}", fmt_pc(*t));
            }
            w!(out, " default:{}", fmt_pc(*default));
        }
        Terminator8::Return { val: Some(w) } => w!(out, "return {}", fmt_value_words(*w)),
        Terminator8::Return { val: None } => w!(out, "return"),
        Terminator8::Exit { val: Some(w) } => w!(out, "exit {}", fmt_value_words(*w)),
        Terminator8::Exit { val: None } => w!(out, "exit"),
        Terminator8::CallSetup {
            callee_entry,
            cont,
            args,
            callee_arg_vregs,
        } => {
            w!(
                out,
                "call_setup {} cont={} args=",
                fmt_call_target(*callee_entry),
                fmt_pc(*cont)
            );
            write_words(out, args);
            out.push_str(" -> ");
            write_words(out, callee_arg_vregs);
        }
        Terminator8::Trap(code) => {
            let name = match code {
                TrapCode::CallstackOverflow => "callstack_overflow",
                TrapCode::Exited => "exited",
                TrapCode::Unreachable => "unreachable",
                TrapCode::InvalidMemoryAccess => "invalid_memory_access",
                TrapCode::DivisionByZero => "division_by_zero",
                TrapCode::UncaughtException => "uncaught_exception",
            };
            w!(out, "trap {name}");
        }
    }
}

// =====================================================================
// CSS expression AST (crate::css) printers
//
// Two output formats:
//   - print_css_expr / Node::to_css  — production CSS, math-context aware.
//   - dump_css_expr / Node::to_dump  — indented tree for debugging.
// =====================================================================

use crate::css::{
    Arm as CssArm, ListSep as CssListSep, Node as CssNode, Sign as CssSign, Term as CssTerm,
};

/// Render a CSS expression as a string suitable for emission.
pub fn print_css_expr(node: &CssNode) -> String {
    let mut out = String::new();
    write_css_expr(node, false, &mut out);
    out
}

/// Render a CSS expression AST as an indented tree.
#[cfg(test)]
pub fn dump_css_expr(node: &CssNode) -> String {
    let mut out = String::new();
    write_css_dump(node, 0, &mut out);
    out
}

impl CssNode {
    pub fn to_css(&self) -> String {
        print_css_expr(self)
    }
    #[cfg(test)]
    pub fn to_dump(&self) -> String {
        dump_css_expr(self)
    }
}

fn write_joined<'a, T: 'a>(
    items: impl IntoIterator<Item = &'a T>,
    sep: &str,
    out: &mut String,
    mut f: impl FnMut(&'a T, &mut String),
) {
    for (i, item) in items.into_iter().enumerate() {
        if i > 0 {
            out.push_str(sep);
        }
        f(item, out);
    }
}

fn with_calc(math_ctx: bool, out: &mut String, f: impl FnOnce(&mut String)) {
    if !math_ctx {
        out.push_str("calc(");
    }
    f(out);
    if !math_ctx {
        out.push(')');
    }
}

fn write_css_expr(node: &CssNode, math_ctx: bool, out: &mut String) {
    match node {
        CssNode::Invalid => {}
        CssNode::Int(n) => w!(out, "{n}"),
        CssNode::Var { name, fallback } => {
            w!(out, "var({name}");
            if let Some(fb) = fallback {
                out.push_str(", ");
                write_css_expr(fb, false, out);
            }
            out.push(')');
        }
        CssNode::Calc(inner) => with_calc(false, out, |out| write_css_expr(inner, true, out)),
        CssNode::MathFn { name, args } | CssNode::Fn { name, args } => {
            let is_math = matches!(node, CssNode::MathFn { .. });
            w!(out, "{name}(");
            write_joined(args, ", ", out, |arg, out| {
                if is_math {
                    write_css_expr(arg, true, out);
                } else {
                    write_css_arg(arg, out);
                }
            });
            out.push(')');
        }
        CssNode::Sum(terms) => with_calc(math_ctx, out, |out| write_css_sum(terms, out)),
        CssNode::Product(factors) => {
            with_calc(math_ctx, out, |out| write_css_product(factors, out))
        }
        CssNode::Div(l, r) => with_calc(math_ctx, out, |out| {
            write_css_factor(l, out);
            out.push_str(" / ");
            write_css_factor(r, out);
        }),
        CssNode::Paren(inner) => {
            out.push('(');
            write_css_expr(inner, math_ctx, out);
            out.push(')');
        }
        CssNode::If { arms, default } => {
            out.push_str("if(");
            write_joined(arms, "; ", out, write_css_arm);
            if **default != CssNode::Invalid {
                if !arms.is_empty() {
                    out.push_str("; ");
                }
                out.push_str("else: ");
                write_css_expr(default, false, out);
            }
            out.push(')');
        }
        CssNode::Style { prop, value } => {
            w!(out, "style({prop}: ");
            write_css_expr(value, false, out);
            out.push(')');
        }
        CssNode::Or(conds) => {
            if let Some(prop) = same_style_prop(conds) {
                out.push_str("style(");
                write_joined(conds, " or ", out, |c, out| {
                    let CssNode::Style { value, .. } = c else {
                        unreachable!()
                    };
                    w!(out, "({prop}: ");
                    write_css_expr(value, false, out);
                    out.push(')');
                });
                out.push(')');
            } else {
                write_joined(conds, " or ", out, |c, out| write_css_expr(c, false, out));
            }
        }
        CssNode::Ident(s) | CssNode::Str(s) | CssNode::Raw(s) => out.push_str(s),
        CssNode::Dim { value, unit } => w!(out, "{value}{unit}"),
        CssNode::Hash(s) => w!(out, "#{s}"),
        CssNode::List { sep, items } => {
            let sep = match sep {
                CssListSep::Space => " ",
                CssListSep::Comma => ", ",
                CssListSep::Adjacent => "",
            };
            write_joined(items, sep, out, |item, out| {
                write_css_expr(item, false, out)
            });
        }
    }
}

/// If every conjunct in an `Or` chain is a `style(--p: v)` query with
/// the same `--p`, return that property name. Used by the printer to
/// pick the compact `style((--p: a) or (--p: b))` form.
fn same_style_prop(conds: &[CssNode]) -> Option<&str> {
    let mut shared: Option<&str> = None;
    for c in conds {
        let CssNode::Style { prop, .. } = c else {
            return None;
        };
        match shared {
            None => shared = Some(prop),
            Some(s) if s == prop => {}
            _ => return None,
        }
    }
    shared
}

fn write_css_arg(node: &CssNode, out: &mut String) {
    match node {
        CssNode::Sum(_) | CssNode::Product(_) | CssNode::Div(_, _) => {
            with_calc(false, out, |out| write_css_expr(node, true, out));
        }
        _ => write_css_expr(node, false, out),
    }
}

fn write_css_sum(terms: &[CssTerm], out: &mut String) {
    for (i, t) in terms.iter().enumerate() {
        if i == 0 {
            if matches!(t.sign, CssSign::Neg) {
                match &t.node {
                    CssNode::Int(_) => out.push('-'),
                    _ => out.push_str("0 - "),
                }
            }
        } else {
            out.push_str(match t.sign {
                CssSign::Pos => " + ",
                CssSign::Neg => " - ",
            });
        }
        write_css_factor(&t.node, out);
    }
}

fn write_css_product(factors: &[CssNode], out: &mut String) {
    write_joined(factors, " * ", out, write_css_factor);
}

/// A factor inside a Product or Div lhs/rhs: wrap a Sum in `(...)` so
/// the binding stays tighter than `+`/`-`.
fn write_css_factor(node: &CssNode, out: &mut String) {
    match node {
        CssNode::Sum(_) => {
            out.push('(');
            write_css_expr(node, true, out);
            out.push(')');
        }
        _ => write_css_expr(node, true, out),
    }
}

fn write_css_arm(arm: &CssArm, out: &mut String) {
    write_css_expr(&arm.cond, false, out);
    out.push_str(": ");
    write_css_expr(&arm.value, false, out);
}

// ---------------------------------------------------------------------
// CSS dump format
// ---------------------------------------------------------------------

#[cfg(test)]
fn write_css_dump(node: &CssNode, indent: usize, out: &mut String) {
    let pad = " ".repeat(indent);
    match node {
        CssNode::Invalid => wl!(out, "{pad}Invalid"),
        CssNode::Int(n) => wl!(out, "{pad}Int({n})"),
        CssNode::Var { name, fallback } => {
            wl!(out, "{pad}Var {name}");
            if let Some(fb) = fallback {
                wl!(out, "{pad}  fallback:");
                write_css_dump(fb, indent + 4, out);
            }
        }
        CssNode::Calc(inner) => {
            wl!(out, "{pad}Calc");
            write_css_dump(inner, indent + 2, out);
        }
        CssNode::MathFn { name, args } | CssNode::Fn { name, args } => {
            let kind = if matches!(node, CssNode::MathFn { .. }) {
                "MathFn"
            } else {
                "Fn"
            };
            wl!(
                out,
                "{pad}{kind} {name} ({} arg{})",
                args.len(),
                pluralize(args.len())
            );
            for a in args {
                write_css_dump(a, indent + 2, out);
            }
        }
        CssNode::Sum(terms) => {
            wl!(
                out,
                "{pad}Sum ({} term{})",
                terms.len(),
                pluralize(terms.len())
            );
            for t in terms {
                let sign = match t.sign {
                    CssSign::Pos => "+",
                    CssSign::Neg => "-",
                };
                wl!(out, "{pad}  [{sign}]");
                write_css_dump(&t.node, indent + 4, out);
            }
        }
        CssNode::Product(factors) => {
            wl!(
                out,
                "{pad}Product ({} factor{})",
                factors.len(),
                pluralize(factors.len())
            );
            for f in factors {
                write_css_dump(f, indent + 2, out);
            }
        }
        CssNode::Div(l, r) => {
            wl!(out, "{pad}Div");
            wl!(out, "{pad}  lhs:");
            write_css_dump(l, indent + 4, out);
            wl!(out, "{pad}  rhs:");
            write_css_dump(r, indent + 4, out);
        }
        CssNode::Paren(inner) => {
            wl!(out, "{pad}Paren");
            write_css_dump(inner, indent + 2, out);
        }
        CssNode::If { arms, default } => {
            wl!(out, "{pad}If ({} arm{})", arms.len(), pluralize(arms.len()));
            for (i, arm) in arms.iter().enumerate() {
                wl!(out, "{pad}  arm[{i}].cond:");
                write_css_dump(&arm.cond, indent + 4, out);
                wl!(out, "{pad}  arm[{i}].value:");
                write_css_dump(&arm.value, indent + 4, out);
            }
            wl!(out, "{pad}  default:");
            write_css_dump(default, indent + 4, out);
        }
        CssNode::Style { prop, value } => {
            wl!(out, "{pad}Style {prop}:");
            write_css_dump(value, indent + 2, out);
        }
        CssNode::Or(conds) => {
            let plural = if conds.len() == 1 { "" } else { "es" };
            wl!(out, "{pad}Or ({} branch{plural})", conds.len());
            for c in conds {
                write_css_dump(c, indent + 2, out);
            }
        }
        CssNode::Ident(s) => wl!(out, "{pad}Ident {s}"),
        CssNode::Str(s) => wl!(out, "{pad}Str {s}"),
        CssNode::Dim { value, unit } => wl!(out, "{pad}Dim {value}{unit}"),
        CssNode::Hash(s) => wl!(out, "{pad}Hash #{s}"),
        CssNode::List { sep, items } => {
            wl!(out, "{pad}List {sep:?} ({})", items.len());
            for item in items {
                write_css_dump(item, indent + 2, out);
            }
        }
        CssNode::Raw(s) => wl!(out, "{pad}Raw {s:?}"),
    }
}

#[cfg(test)]
fn pluralize(n: usize) -> &'static str {
    if n == 1 { "" } else { "s" }
}
