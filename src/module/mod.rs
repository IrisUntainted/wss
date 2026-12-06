use anyhow::{Context, bail};
use wasmparser::{
    CompositeInnerType, DataKind, ElementItems, ElementKind, ExternalKind, Parser, Payload::*,
    RefType, TableInit, TagKind, TypeRef, ValType,
};

use crate::ast::Node;
use crate::ir::{BasicBlock, BlockId};

mod const_expr;
mod helpers;

use const_expr::{parse_const_expr, parse_ref_const_expr};
use helpers::{build_table_info, clone_func_type, is_entry_export_name};

/// A function the runtime provides, imported by name.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum HostFn {
    Getchar,
    TryGetchar,
    Putchar,
    Rand,
    RomRead,
}

impl HostFn {
    pub(crate) const ALL: [HostFn; 5] = [
        HostFn::Getchar,
        HostFn::TryGetchar,
        HostFn::Putchar,
        HostFn::Rand,
        HostFn::RomRead,
    ];

    pub(crate) fn name(self) -> &'static str {
        match self {
            HostFn::Getchar => "getchar",
            HostFn::TryGetchar => "try_getchar",
            HostFn::Putchar => "putchar",
            HostFn::Rand => "rand",
            HostFn::RomRead => "rom_read",
        }
    }

    /// The import behind a blocking or non-blocking key read.
    pub(crate) fn getchar(blocking: bool) -> Self {
        if blocking {
            HostFn::Getchar
        } else {
            HostFn::TryGetchar
        }
    }

    fn from_name(name: &str) -> Option<Self> {
        Self::ALL.into_iter().find(|f| f.name() == name)
    }

    /// Parameter types; every host function returns one i32.
    // TODO(i64): imported runtime ABI is currently fixed to i32 signatures.
    pub(crate) fn params(self) -> &'static [ValType] {
        match self {
            HostFn::Putchar | HostFn::RomRead => &[ValType::I32],
            HostFn::Getchar | HostFn::TryGetchar | HostFn::Rand => &[],
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ConstInit {
    I32(i32),
    I64(i64),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum RefConstInit {
    Null,
    Func(u32),
}

#[derive(Clone, Debug)]
pub(crate) struct GlobalInfo {
    content_type: ValType,
    init: ConstInit,
}

macro_rules! slice_get {
    ($($name:ident -> $field:ident : $ty:ty),* $(,)?) => {
        $(pub(crate) fn $name(&self) -> &[$ty] { &self.$field })*
    };
}
macro_rules! val_get {
    ($($name:ident -> $field:ident : $ty:ty),* $(,)?) => {
        $(pub(crate) fn $name(&self) -> $ty { self.$field })*
    };
}
#[cfg(test)]
macro_rules! mut_get {
    ($($name:ident -> $field:ident : $ty:ty),* $(,)?) => {
        $(pub(crate) fn $name(&mut self) -> &mut Vec<$ty> { &mut self.$field })*
    };
}

impl GlobalInfo {
    pub(crate) fn new(content_type: ValType, init: ConstInit) -> Self {
        Self { content_type, init }
    }
    val_get!(content_type -> content_type: ValType, init -> init: ConstInit);
}

#[derive(Clone, Debug)]
pub(crate) struct TableInfo {
    element_type: RefType,
    entries: Vec<Option<u32>>,
}

impl TableInfo {
    pub(crate) fn new(element_type: RefType, entries: Vec<Option<u32>>) -> Self {
        Self {
            element_type,
            entries,
        }
    }
    val_get!(element_type -> element_type: RefType);
    slice_get!(entries -> entries: Option<u32>);
    pub(crate) fn set_entry(&mut self, entry_index: usize, value: Option<u32>) {
        self.entries[entry_index] = value;
    }
}

#[derive(Clone, Debug, Default)]
pub(crate) struct ModuleInfo {
    types: Vec<FuncType>,
    functions: Vec<FuncType>,
    globals: Vec<GlobalInfo>,
    tables: Vec<TableInfo>,
    tags: Vec<TagInfo>,
    num_pages: u64,
    preloaded_data: Vec<(usize, Vec<u8>)>,
    num_imported_funcs: usize,
    /// The host function behind each imported function index, if any.
    host_imports: Vec<Option<HostFn>>,
    entry_export: Option<u32>,
}

#[derive(Clone, Debug)]
pub(crate) struct TagInfo {
    type_index: u32,
}

impl TagInfo {
    pub(crate) fn new(type_index: u32) -> Self {
        Self { type_index }
    }
    val_get!(type_index -> type_index: u32);
}

#[derive(Clone, Debug)]
pub(crate) struct FuncType {
    params: Box<[ValType]>,
    results: Box<[ValType]>,
}

impl FuncType {
    pub(crate) fn new(params: Box<[ValType]>, results: Box<[ValType]>) -> Self {
        Self { params, results }
    }
    slice_get!(params -> params: ValType, results -> results: ValType);
}

fn parse_i32_const_offset(init: ConstInit, nonnegative_label: &str) -> anyhow::Result<usize> {
    match init {
        ConstInit::I32(v) => {
            usize::try_from(v).with_context(|| format!("{nonnegative_label} must be >= 0, got {v}"))
        }
        ConstInit::I64(v) => {
            bail!("{nonnegative_label} must be initialized with i32.const, got i64.const {v}")
        }
    }
}

fn ensure_function_exists(func_index: u32, func_count: usize, context: &str) -> anyhow::Result<()> {
    if func_index as usize >= func_count {
        bail!(
            "{context} references function {} but module only has {} functions",
            func_index,
            func_count
        );
    }
    Ok(())
}

impl ModuleInfo {
    slice_get!(
        types -> types: FuncType,
        functions -> functions: FuncType,
        globals -> globals: GlobalInfo,
        tables -> tables: TableInfo,
        preloaded_data -> preloaded_data: (usize, Vec<u8>),
    );
    val_get!(
        num_pages -> num_pages: u64,
        num_imported_funcs -> num_imported_funcs: usize,
        entry_export -> entry_export: Option<u32>,
    );

    pub(crate) fn tag_at(&self, tag_index: u32) -> Option<&TagInfo> {
        self.tags.get(tag_index as usize)
    }

    pub(crate) fn set_num_pages(&mut self, num_pages: u64) {
        self.num_pages = num_pages;
    }

    pub(crate) fn set_num_imported_funcs(&mut self, num_imported_funcs: usize) {
        self.num_imported_funcs = num_imported_funcs;
    }

    pub(crate) fn host_fn(&self, func_index: u32) -> Option<HostFn> {
        self.host_imports
            .get(func_index as usize)
            .copied()
            .flatten()
    }

    pub(crate) fn host_imports(&self) -> impl Iterator<Item = (u32, HostFn)> + '_ {
        self.host_imports
            .iter()
            .enumerate()
            .filter_map(|(i, f)| Some((i as u32, (*f)?)))
    }

    pub(crate) fn set_host_import(&mut self, func_index: u32, host_fn: HostFn) {
        let i = func_index as usize;
        if self.host_imports.len() <= i {
            self.host_imports.resize(i + 1, None);
        }
        self.host_imports[i] = Some(host_fn);
    }

    pub(crate) fn set_entry_export(&mut self, entry_export: Option<u32>) {
        self.entry_export = entry_export;
    }

    pub(crate) fn type_at(&self, type_index: u32) -> Option<&FuncType> {
        self.types.get(type_index as usize)
    }

    pub(crate) fn func_type_at(&self, func_index: u32) -> Option<&FuncType> {
        self.functions.get(func_index as usize)
    }

    pub(crate) fn table_at(&self, table_index: u32) -> Option<&TableInfo> {
        self.tables.get(table_index as usize)
    }

    pub(crate) fn table_mut_at(&mut self, table_index: u32) -> Option<&mut TableInfo> {
        self.tables.get_mut(table_index as usize)
    }
}

#[cfg(test)]
impl ModuleInfo {
    mut_get!(
        types_mut -> types: FuncType,
        functions_mut -> functions: FuncType,
        globals_mut -> globals: GlobalInfo,
        tables_mut -> tables: TableInfo,
        tags_mut -> tags: TagInfo,
        preloaded_data_mut -> preloaded_data: (usize, Vec<u8>),
    );
}

fn push_exception_tag(
    tags: &mut Vec<TagInfo>,
    kind: TagKind,
    func_type_idx: u32,
) -> anyhow::Result<()> {
    if kind != TagKind::Exception {
        bail!("only exception tags are supported");
    }
    tags.push(TagInfo::new(func_type_idx));
    Ok(())
}

fn parse_ref_init(expr: wasmparser::ConstExpr<'_>, ctx: &str) -> anyhow::Result<Option<u32>> {
    Ok(
        match parse_ref_const_expr(expr).with_context(|| ctx.to_string())? {
            RefConstInit::Null => None,
            RefConstInit::Func(i) => Some(i),
        },
    )
}

pub(crate) fn decode_module_info(wasm_bytes: &[u8]) -> anyhow::Result<ModuleInfo> {
    let parser = Parser::new(0);
    let mut module = ModuleInfo::default();
    let mut num_imports = 0usize;
    let mut seen_memory = false;

    for payload in parser.parse_all(wasm_bytes) {
        let payload = payload.context("WASM parse")?;
        match payload {
            TypeSection(s) => {
                for group in s {
                    for sub_ty in group.context("type group")?.into_types() {
                        if let CompositeInnerType::Func(ft) = sub_ty.composite_type.inner {
                            module.types.push(FuncType::new(
                                ft.params().to_vec().into_boxed_slice(),
                                ft.results().to_vec().into_boxed_slice(),
                            ));
                        }
                    }
                }
            }
            ImportSection(s) => {
                for import in s.into_imports() {
                    let import = import.context("import")?;
                    match import.ty {
                        TypeRef::Func(type_index) => {
                            let ty = clone_func_type(&module, type_index)?;
                            module.functions.push(ty);
                            if let Some(host_fn) = HostFn::from_name(import.name) {
                                module.set_host_import(num_imports as u32, host_fn);
                            }
                            num_imports += 1;
                        }
                        TypeRef::Table(_) => bail!("imported tables are not supported"),
                        TypeRef::Memory(_) => bail!("imported memories are not supported"),
                        TypeRef::Global(_) => bail!("imported globals are not supported"),
                        TypeRef::Tag(tag) => {
                            push_exception_tag(&mut module.tags, tag.kind, tag.func_type_idx)?;
                        }
                        _ => {}
                    }
                }
            }
            FunctionSection(s) => {
                for func in s {
                    let ty = clone_func_type(&module, func.context("function")?)?;
                    module.functions.push(ty);
                }
            }
            TableSection(s) => {
                for table in s {
                    let table = table.context("table")?;
                    let init = match table.init {
                        TableInit::RefNull => None,
                        TableInit::Expr(expr) => parse_ref_init(
                            expr,
                            "table init expression must be ref.null or ref.func",
                        )?,
                    };
                    if let Some(func_index) = init {
                        ensure_function_exists(func_index, module.functions.len(), "table init")?;
                    }
                    module
                        .tables
                        .push(build_table_info(table.ty, init).context("table section")?);
                }
            }
            TagSection(s) => {
                for tag in s {
                    let tag = tag.context("tag")?;
                    push_exception_tag(&mut module.tags, tag.kind, tag.func_type_idx)?;
                }
            }
            ExportSection(s) => {
                for export in s {
                    let export = export.context("export")?;
                    if is_entry_export_name(export.name) && export.kind == ExternalKind::Func {
                        module.set_entry_export(Some(export.index));
                    }
                }
            }
            GlobalSection(s) => {
                for global in s {
                    let global = global.context("global")?;
                    module.globals.push(GlobalInfo::new(
                        global.ty.content_type,
                        parse_const_expr(global.init_expr)?,
                    ));
                }
            }
            MemorySection(s) => {
                for memory in s {
                    let memory = memory.context("memory")?;
                    if seen_memory {
                        bail!("multiple memories are not supported");
                    }
                    seen_memory = true;
                    module.set_num_pages(memory.initial);
                }
            }
            DataSection(s) => {
                for data in s {
                    let data = data.context("data")?;
                    let bytes = data.data.to_vec();
                    match data.kind {
                        DataKind::Active {
                            memory_index,
                            offset_expr,
                        } => {
                            if memory_index != 0 {
                                bail!("only memory index 0 is supported for active data segments");
                            }
                            let offset = parse_const_expr(offset_expr)
                                .context("active data segment offset expr")?;
                            let offset =
                                parse_i32_const_offset(offset, "active data segment offset")?;
                            module.preloaded_data.push((offset, bytes));
                        }
                        DataKind::Passive => bail!("passive data segments are not supported"),
                    }
                }
            }
            ElementSection(s) => {
                for element in s {
                    let element = element.context("element")?;
                    let (table_index, offset_expr) = match element.kind {
                        ElementKind::Active {
                            table_index,
                            offset_expr,
                        } => (table_index.unwrap_or(0), offset_expr),
                        ElementKind::Passive => bail!("passive element segments are not supported"),
                        ElementKind::Declared => {
                            bail!("declared element segments are not supported")
                        }
                    };
                    let table_len = module
                        .table_at(table_index)
                        .with_context(|| {
                            format!("element segment targets missing table {table_index}")
                        })?
                        .entries()
                        .len();
                    let offset =
                        parse_const_expr(offset_expr).context("element segment offset expr")?;
                    let offset = parse_i32_const_offset(offset, "element segment offset")?;

                    let mut updates = Vec::new();
                    match element.items {
                        ElementItems::Functions(functions) => {
                            for (i, func) in functions.into_iter().enumerate() {
                                updates.push((offset + i, Some(func.context("element function")?)));
                            }
                        }
                        ElementItems::Expressions(ref_ty, exprs) => {
                            if ref_ty != RefType::FUNCREF {
                                bail!("unsupported element expression ref type {ref_ty:?}");
                            }
                            for (i, expr) in exprs.into_iter().enumerate() {
                                let value = parse_ref_init(
                                    expr.context("element expr")?,
                                    "unsupported element expression",
                                )?;
                                updates.push((offset + i, value));
                            }
                        }
                    }

                    let func_count = module.functions.len();
                    let table = module.table_mut_at(table_index).with_context(|| {
                        format!("element segment targets missing mutable table {table_index}")
                    })?;
                    for (entry_index, value) in updates {
                        if entry_index >= table_len {
                            bail!(
                                "element segment writes table[{table_index}] index {entry_index} but table length is {table_len}"
                            );
                        }
                        if let Some(func_index) = value {
                            ensure_function_exists(func_index, func_count, "element segment")?;
                        }
                        table.set_entry(entry_index, value);
                    }
                }
            }
            _ => {}
        }
    }

    module.set_num_imported_funcs(num_imports);
    Ok(module)
}

macro_rules! delegate_info {
    ($($vis:vis fn $name:ident(&self $(, $arg:ident : $argt:ty)*) -> $ret:ty;)*) => {
        $(
            $vis fn $name(&self $(, $arg: $argt)*) -> $ret { self.info.$name($($arg),*) }
        )*
    };
}

#[derive(Clone, Debug)]
pub(crate) struct AstModule {
    info: ModuleInfo,
    bodies: Vec<Option<AstFuncBody>>,
}

impl AstModule {
    pub(crate) fn new(info: ModuleInfo, bodies: Vec<Option<AstFuncBody>>) -> Self {
        Self { info, bodies }
    }

    pub(crate) fn info(&self) -> &ModuleInfo {
        &self.info
    }

    pub(crate) fn into_info(self) -> ModuleInfo {
        self.info
    }

    #[cfg(test)]
    pub(crate) fn body_at(&self, func_index: u32) -> Option<&AstFuncBody> {
        self.bodies.get(func_index as usize)?.as_ref()
    }

    pub(crate) fn set_body(
        &mut self,
        func_index: u32,
        body: Option<AstFuncBody>,
    ) -> anyhow::Result<()> {
        let slot = self
            .bodies
            .get_mut(func_index as usize)
            .with_context(|| format!("invalid function index {}", func_index))?;
        if slot.is_some() {
            bail!("function index {} already has a body", func_index);
        }
        *slot = body;
        Ok(())
    }

    pub(crate) fn bodies(&self) -> &[Option<AstFuncBody>] {
        &self.bodies
    }

    delegate_info! {
        pub(crate) fn type_at(&self, type_index: u32) -> Option<&FuncType>;
        pub(crate) fn func_type_at(&self, func_index: u32) -> Option<&FuncType>;
        pub(crate) fn globals(&self) -> &[GlobalInfo];
        pub(crate) fn num_imported_funcs(&self) -> usize;
        pub(crate) fn host_fn(&self, func_index: u32) -> Option<HostFn>;
        pub(crate) fn entry_export(&self) -> Option<u32>;
    }
}

impl AstModule {
    pub(crate) fn bodies_mut(&mut self) -> &mut Vec<Option<AstFuncBody>> {
        &mut self.bodies
    }
}

#[cfg(test)]
macro_rules! delegate_mut {
    ($($name:ident(&mut self $(, $arg:ident : $argt:ty)*) -> $ret:ty;)*) => {
        $(pub(crate) fn $name(&mut self $(, $arg: $argt)*) -> $ret { self.info.$name($($arg),*) })*
    };
}

#[derive(Clone, Debug)]
pub(crate) struct AstFuncBody {
    locals: Vec<ValType>,
    insts: Vec<Node>,
}

impl AstFuncBody {
    pub(crate) fn new(locals: Vec<ValType>, insts: Vec<Node>) -> Self {
        Self { locals, insts }
    }
    slice_get!(locals -> locals: ValType, insts -> insts: Node);
}

#[derive(Clone, Debug)]
pub(crate) struct IrModule {
    info: ModuleInfo,
    bodies: Vec<Option<IrFuncBody>>,
}

impl IrModule {
    pub(crate) fn new(info: ModuleInfo, bodies: Vec<Option<IrFuncBody>>) -> Self {
        Self { info, bodies }
    }

    pub(crate) fn body_at(&self, func_index: u32) -> Option<&IrFuncBody> {
        self.bodies.get(func_index as usize)?.as_ref()
    }

    pub(crate) fn bodies(&self) -> &[Option<IrFuncBody>] {
        &self.bodies
    }

    delegate_info! {
        pub(crate) fn type_at(&self, type_index: u32) -> Option<&FuncType>;
        pub(crate) fn func_type_at(&self, func_index: u32) -> Option<&FuncType>;
        pub(crate) fn globals(&self) -> &[GlobalInfo];
        pub(crate) fn table_at(&self, table_index: u32) -> Option<&TableInfo>;
        pub(crate) fn num_pages(&self) -> u64;
        pub(crate) fn preloaded_data(&self) -> &[(usize, Vec<u8>)];
        pub(crate) fn host_fn(&self, func_index: u32) -> Option<HostFn>;
        pub(crate) fn entry_export(&self) -> Option<u32>;
    }
}

#[cfg(test)]
impl IrModule {
    delegate_mut! {
        set_num_pages(&mut self, num_pages: u64) -> ();
        set_entry_export(&mut self, entry_export: Option<u32>) -> ();
        set_num_imported_funcs(&mut self, num_imported_funcs: usize) -> ();
        set_host_import(&mut self, func_index: u32, host_fn: HostFn) -> ();
        types_mut(&mut self) -> &mut Vec<FuncType>;
        functions_mut(&mut self) -> &mut Vec<FuncType>;
        globals_mut(&mut self) -> &mut Vec<GlobalInfo>;
        tables_mut(&mut self) -> &mut Vec<TableInfo>;
        preloaded_data_mut(&mut self) -> &mut Vec<(usize, Vec<u8>)>;
    }

    pub(crate) fn bodies_mut(&mut self) -> &mut Vec<Option<IrFuncBody>> {
        &mut self.bodies
    }
}

#[derive(Clone, Debug)]
pub(crate) struct IrFuncBody {
    locals: Vec<ValType>,
    entry: BlockId,
    blocks: Vec<BasicBlock>,
}

impl IrFuncBody {
    pub(crate) fn new(locals: Vec<ValType>, entry: BlockId, blocks: Vec<BasicBlock>) -> Self {
        Self {
            locals,
            entry,
            blocks,
        }
    }
    slice_get!(locals -> locals: ValType, blocks -> blocks: BasicBlock);
    val_get!(entry -> entry: BlockId);
}

#[cfg(test)]
mod tests {
    use super::decode_module_info;

    fn reject_msg(wasm_bytes: &[u8], needle: &str) {
        let err = decode_module_info(wasm_bytes).expect_err("should be rejected");
        assert!(format!("{err:#}").contains(needle));
    }

    #[test]
    fn decode_module_info_rejects_multiple_memories() {
        reject_msg(
            &[
                0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00, 0x05, 0x05, 0x02, 0x00, 0x00, 0x00,
                0x00,
            ],
            "multiple memories",
        );
    }

    #[test]
    fn decode_module_info_rejects_imported_memory() {
        reject_msg(
            &[
                0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00, 0x02, 0x0a, 0x01, 0x03, 0x65, 0x6e,
                0x76, 0x01, 0x6d, 0x02, 0x00, 0x00,
            ],
            "imported memories",
        );
    }

    #[test]
    fn decode_module_info_rejects_imported_global() {
        reject_msg(
            &[
                0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00, 0x02, 0x0a, 0x01, 0x03, 0x65, 0x6e,
                0x76, 0x01, 0x67, 0x03, 0x7f, 0x00,
            ],
            "imported globals",
        );
    }
}
