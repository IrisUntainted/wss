use super::*;

macro_rules! reject_ops {
    ($op:expr, $loc:expr, $msg:literal; $($u:ident)*; $($s:ident)*) => {
        if matches!($op, $(Operator::$u)|* $(| Operator::$s { .. })*) {
            bail!(concat!($msg, " at {}"), $loc);
        }
    };
}

macro_rules! memarg_memory {
    ($op:expr; $($v:ident)*) => {
        match $op {
            $(Operator::$v { memarg } => Some(memarg.memory),)*
            _ => None,
        }
    };
}

pub(super) fn validate_operator(
    op: &Operator,
    module: &ModuleInfo,
    location: &str,
) -> anyhow::Result<()> {
    use Operator::*;
    reject_ops!(
        op, location, "floating point not supported";
        F32Eq F32Ne F32Lt F32Gt F32Le F32Ge F64Eq F64Ne F64Lt F64Gt F64Le F64Ge
        F32Abs F32Neg F32Ceil F32Floor F32Trunc F32Nearest F32Sqrt F32Add F32Sub
        F32Mul F32Div F32Min F32Max F32Copysign F64Abs F64Neg F64Ceil F64Floor
        F64Trunc F64Nearest F64Sqrt F64Add F64Sub F64Mul F64Div F64Min F64Max
        F64Copysign I32TruncF32S I32TruncF32U I32TruncF64S I32TruncF64U I64TruncF32S
        I64TruncF32U I64TruncF64S I64TruncF64U F32ConvertI32S F32ConvertI32U
        F32ConvertI64S F32ConvertI64U F32DemoteF64 F64ConvertI32S F64ConvertI32U
        F64ConvertI64S F64ConvertI64U F64PromoteF32 I32ReinterpretF32 I64ReinterpretF64
        F32ReinterpretI32 F64ReinterpretI64 I32TruncSatF32S I32TruncSatF32U
        I32TruncSatF64S I32TruncSatF64U I64TruncSatF32S I64TruncSatF32U I64TruncSatF64S
        I64TruncSatF64U;
        F32Load F32Store F64Load F64Store F32Const F64Const
    );
    reject_ops!(
        op, location, "reference/GC types not supported";
        ArrayLen RefIsNull RefEq RefI31 I31GetS I31GetU AnyConvertExtern ExternConvertAny;
        StructNew StructNewDefault StructGet StructGetS StructSet StructGetU ArrayNew
        ArrayNewDefault ArrayNewFixed ArrayNewData ArrayNewElem ArrayGet ArrayGetS
        ArrayGetU ArraySet ArrayFill ArrayCopy ArrayInitData ArrayInitElem RefNull
        RefFunc RefTestNonNull RefTestNullable RefCastNonNull RefCastNullable BrOnCast
        BrOnCastFail StructNewDesc StructNewDefaultDesc RefGetDesc RefCastDescEqNonNull
        RefCastDescEqNullable BrOnCastDescEq BrOnCastDescEqFail MemoryDiscard
    );
    reject_ops!(
        op, location, "atomics not supported";
        AtomicFence;
        I32AtomicLoad I64AtomicLoad I32AtomicLoad8U I32AtomicLoad16U I64AtomicLoad8U
        I64AtomicLoad16U I64AtomicLoad32U I32AtomicStore I64AtomicStore I32AtomicStore8
        I32AtomicStore16 I64AtomicStore8 I64AtomicStore16 I64AtomicStore32 I32AtomicRmwAdd
        I64AtomicRmwAdd I32AtomicRmw8AddU I32AtomicRmw16AddU I64AtomicRmw8AddU
        I64AtomicRmw16AddU I64AtomicRmw32AddU I32AtomicRmwSub I64AtomicRmwSub
        I32AtomicRmw8SubU I32AtomicRmw16SubU I64AtomicRmw8SubU I64AtomicRmw16SubU
        I64AtomicRmw32SubU I32AtomicRmwAnd I64AtomicRmwAnd I32AtomicRmw8AndU
        I32AtomicRmw16AndU I64AtomicRmw8AndU I64AtomicRmw16AndU I64AtomicRmw32AndU
        I32AtomicRmwOr I64AtomicRmwOr I32AtomicRmw8OrU I32AtomicRmw16OrU I64AtomicRmw8OrU
        I64AtomicRmw16OrU I64AtomicRmw32OrU I32AtomicRmwXor I64AtomicRmwXor
        I32AtomicRmw8XorU I32AtomicRmw16XorU I64AtomicRmw8XorU I64AtomicRmw16XorU
        I64AtomicRmw32XorU I32AtomicRmwXchg I64AtomicRmwXchg I32AtomicRmw8XchgU
        I32AtomicRmw16XchgU I64AtomicRmw8XchgU I64AtomicRmw16XchgU I64AtomicRmw32XchgU
        I32AtomicRmwCmpxchg I64AtomicRmwCmpxchg I32AtomicRmw8CmpxchgU
        I32AtomicRmw16CmpxchgU I64AtomicRmw8CmpxchgU I64AtomicRmw16CmpxchgU
        I64AtomicRmw32CmpxchgU MemoryAtomicNotify MemoryAtomicWait32 MemoryAtomicWait64
    );
    if let Some(mem) = memarg_memory!(
        op;
        I32Load I32Load8S I32Load8U I32Load16S I32Load16U I64Load I64Load8S I64Load8U
        I64Load16S I64Load16U I64Load32S I64Load32U I32Store I32Store8 I32Store16
        I64Store I64Store8 I64Store16 I64Store32
    ) {
        return validate_memory_index(mem, location);
    }

    match op {
        Block { blockty } | Loop { blockty } | If { blockty } | Try { blockty } => {
            validate_block_type(*blockty, module, location)?;
        }
        MemoryGrow { .. } => bail!("memory.grow not supported at {location}"),
        MemoryFill { mem } => validate_memory_index(*mem, location)?,
        MemoryCopy { dst_mem, src_mem } => {
            validate_memory_index(*dst_mem, location)?;
            validate_memory_index(*src_mem, location)?;
        }
        MemoryInit { .. }
        | DataDrop { .. }
        | TableInit { .. }
        | ElemDrop { .. }
        | TableCopy { .. }
        | TableFill { .. }
        | TableGrow { .. }
        | TableGet { .. }
        | TableSet { .. } => bail!("unsupported bulk/table op: {op:?} at {location}"),
        TypedSelect { ty } => validate_valtype(*ty, location)?,
        TypedSelectMulti { tys } => {
            for t in tys {
                validate_valtype(*t, location)?;
            }
        }
        CallIndirect {
            type_index,
            table_index,
        }
        | ReturnCallIndirect {
            type_index,
            table_index,
        } => validate_indirect_call(*type_index, *table_index, module, location)?,
        MemorySize { mem } if *mem != 0 => validate_memory_index(*mem, location)?,
        TableSize { table } => {
            module.table_at(*table).with_context(|| {
                format!("table.size table index {table} out of bounds at {location}")
            })?;
        }
        TryTable { .. } => bail!("try_table not supported at {location}"),
        ThrowRef => bail!("throw_ref not supported at {location}"),
        Throw { tag_index } | Catch { tag_index } => {
            validate_tag_payload(*tag_index, module, location)?;
        }
        _ => {}
    }
    Ok(())
}

fn validate_indirect_call(
    type_index: u32,
    table_index: u32,
    module: &ModuleInfo,
    location: &str,
) -> anyhow::Result<()> {
    let ty = module.type_at(type_index).with_context(|| {
        format!("call_indirect type index {type_index} out of bounds at {location}")
    })?;
    for (kind, slice) in [("param", ty.params()), ("result", ty.results())] {
        for (i, &v) in slice.iter().enumerate() {
            validate_valtype(v, &format!("type[{type_index}].{kind}[{i}]"))?;
        }
    }
    let table = module.table_at(table_index).with_context(|| {
        format!("call_indirect table index {table_index} out of bounds at {location}")
    })?;
    if table.element_type() != RefType::FUNCREF {
        bail!(
            "call_indirect requires funcref table, found {:?} at {location}",
            table.element_type()
        );
    }
    Ok(())
}

fn validate_memory_index(memory_index: u32, location: &str) -> anyhow::Result<()> {
    if memory_index != 0 {
        bail!("multiple memories not supported at {location}");
    }
    Ok(())
}

fn validate_tag_payload(tag_index: u32, module: &ModuleInfo, location: &str) -> anyhow::Result<()> {
    let tag = module
        .tag_at(tag_index)
        .with_context(|| format!("tag index {tag_index} out of bounds at {location}"))?;
    let ty = module.type_at(tag.type_index()).with_context(|| {
        format!(
            "tag {tag_index} references missing type {} at {location}",
            tag.type_index()
        )
    })?;
    if !ty.results().is_empty() {
        bail!(
            "tag {tag_index} must not produce results at {location} (exception tag results must be empty)"
        );
    }
    match ty.params() {
        [] | [ValType::I32] => Ok(()),
        [other] => bail!(
            "tag {tag_index} has non-i32 payload {other:?}; only zero- or single-i32-payload exception tags are supported at {location}"
        ),
        params => bail!(
            "tag {tag_index} has {} payload value(s); only zero- or single-i32-payload exception tags are supported at {location}",
            params.len()
        ),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::module::{FuncType, TagInfo};
    use wasmparser::{BlockType, MemArg};

    fn module_with_tag(params: &[ValType], results: &[ValType]) -> ModuleInfo {
        let mut module = ModuleInfo::default();
        module.types_mut().push(FuncType::new(
            params.to_vec().into_boxed_slice(),
            results.to_vec().into_boxed_slice(),
        ));
        module.tags_mut().push(TagInfo::new(0));
        module
    }

    fn ok(op: &Operator, module: &ModuleInfo) {
        validate_operator(op, module, "loc").unwrap();
    }

    fn err_has(op: &Operator, module: &ModuleInfo, needle: &str) {
        let err = validate_operator(op, module, "loc").expect_err("operator should fail");
        let msg = format!("{err:#}");
        assert!(msg.contains(needle), "expected '{needle}', got: {msg}");
    }

    #[test]
    fn validator_accepts_throw_with_zero_payload_tag() {
        ok(
            &Operator::Throw { tag_index: 0 },
            &module_with_tag(&[], &[]),
        );
    }

    #[test]
    fn validator_accepts_catch_and_catch_all() {
        let m = module_with_tag(&[], &[]);
        ok(&Operator::Catch { tag_index: 0 }, &m);
        ok(&Operator::CatchAll, &m);
    }

    #[test]
    fn validator_accepts_try_rethrow_delegate() {
        let m = ModuleInfo::default();
        ok(
            &Operator::Try {
                blockty: BlockType::Empty,
            },
            &m,
        );
        ok(&Operator::Rethrow { relative_depth: 0 }, &m);
        ok(&Operator::Delegate { relative_depth: 0 }, &m);
    }

    #[test]
    fn validator_accepts_throw_with_i32_payload_tag() {
        ok(
            &Operator::Throw { tag_index: 0 },
            &module_with_tag(&[ValType::I32], &[]),
        );
    }

    #[test]
    fn validator_rejects_throw_with_multi_payload_tag() {
        err_has(
            &Operator::Throw { tag_index: 0 },
            &module_with_tag(&[ValType::I32, ValType::I32], &[]),
            "only zero- or single-i32-payload",
        );
    }

    #[test]
    fn validator_rejects_throw_with_missing_tag_index() {
        err_has(
            &Operator::Throw { tag_index: 0 },
            &ModuleInfo::default(),
            "tag index 0 out of bounds",
        );
    }

    #[test]
    fn validator_rejects_try_table_and_throw_ref() {
        let m = ModuleInfo::default();
        err_has(
            &Operator::TryTable {
                try_table: wasmparser::TryTable {
                    ty: BlockType::Empty,
                    catches: Vec::new(),
                },
            },
            &m,
            "try_table",
        );
        err_has(&Operator::ThrowRef, &m, "throw_ref");
    }

    #[test]
    fn validator_accepts_memory_fill_for_memory_zero() {
        ok(&Operator::MemoryFill { mem: 0 }, &ModuleInfo::default());
    }

    #[test]
    fn validator_rejects_memory_fill_for_nonzero_memory() {
        err_has(
            &Operator::MemoryFill { mem: 1 },
            &ModuleInfo::default(),
            "multiple memories",
        );
    }

    #[test]
    fn validator_accepts_memory_copy_for_memory_zero() {
        ok(
            &Operator::MemoryCopy {
                dst_mem: 0,
                src_mem: 0,
            },
            &ModuleInfo::default(),
        );
    }

    #[test]
    fn validator_rejects_memory_copy_with_nonzero_memory_index() {
        let m = ModuleInfo::default();
        for (dst, src) in [(0, 1), (1, 0), (1, 1)] {
            err_has(
                &Operator::MemoryCopy {
                    dst_mem: dst,
                    src_mem: src,
                },
                &m,
                "multiple memories",
            );
        }
    }

    #[test]
    fn validator_rejects_nonzero_memory_index_for_supported_load_store_ops() {
        let m = ModuleInfo::default();
        let memarg = MemArg {
            align: 0,
            max_align: 2,
            offset: 0,
            memory: 1,
        };
        err_has(&Operator::I32Load { memarg }, &m, "multiple memories");
        err_has(&Operator::I32Store { memarg }, &m, "multiple memories");
    }
}
