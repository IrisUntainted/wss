use anyhow::Context;
use wasmparser::Operator;

use super::{ConstInit, RefConstInit};

fn parse_single_op<T>(
    expr: wasmparser::ConstExpr<'_>,
    kind: &str,
    map: impl FnOnce(Operator<'_>) -> anyhow::Result<T>,
) -> anyhow::Result<T> {
    let mut reader = expr.get_operators_reader();
    let val = map(reader.read().context("const expr")?)?;
    let end = reader.read().context("const expr end")?;
    anyhow::ensure!(
        matches!(end, Operator::End),
        "expected End after const {kind}init, got {end:?}"
    );
    Ok(val)
}

pub(super) fn parse_const_expr(expr: wasmparser::ConstExpr<'_>) -> anyhow::Result<ConstInit> {
    parse_single_op(expr, "", |op| match op {
        Operator::I32Const { value } => Ok(ConstInit::I32(value)),
        Operator::I64Const { value } => Ok(ConstInit::I64(value)),
        other => anyhow::bail!("unsupported const init operator: {other:?}"),
    })
}

pub(super) fn parse_ref_const_expr(
    expr: wasmparser::ConstExpr<'_>,
) -> anyhow::Result<RefConstInit> {
    parse_single_op(expr, "ref ", |op| match op {
        Operator::RefNull { .. } => Ok(RefConstInit::Null),
        Operator::RefFunc { function_index } => Ok(RefConstInit::Func(function_index)),
        other => anyhow::bail!("unsupported const ref operator: {other:?}"),
    })
}
