use std::collections::HashMap;

use crate::css::{Body, Decl, DeclItem, Doc, Item, ListSep, Node, Prelude};

const SLOT_PREFIXES: &[&str] = &["cri", "crp", "csi", "csp", "mri", "msc", "msp"];

pub(super) fn inline_slot_indicators(logic: &mut String, support: &mut String) {
    let mut subs: Vec<(String, String)> = Vec::new();
    let mut kept = String::with_capacity(logic.len());

    for line in logic.split_inclusive('\n') {
        if let Some((name, value)) = parse_trivial_slot_decl(line) {
            subs.push((name, value));
        } else {
            kept.push_str(line);
        }
    }

    if subs.is_empty() {
        return;
    }
    *logic = kept;

    for (name, value) in &subs {
        let pattern = format!("var({})", name);
        *support = support.replace(&pattern, value);
        *logic = logic.replace(&pattern, value);
    }
}

/// Run the CSS AST fold over every property value in both buffers.
pub(super) fn fold_value_expressions(logic: &mut String, support: &mut String) {
    *support = fold_buffer(support);
    *logic = fold_buffer(logic);
}

/// Replace reads of provably constant properties and fold provably equal
/// properties onto one representative (see `css::propagate_state_facts`).
/// `extra_external` names must stay observable (read from JS).
pub(super) fn propagate_facts(
    logic: &mut Doc,
    support: &mut Doc,
    props: &str,
    external: &HashMap<String, usize>,
    extra_external: &[String],
) {
    let regs = crate::css::parse_registrations(props);
    // Anything the template mentions may be written outside the analyzed
    // rules (static CSS or the JS runtime): treat it as unknown.
    let external: std::collections::HashSet<String> = external
        .keys()
        .map(|k| format!("--{}", k))
        .chain(extra_external.iter().cloned())
        .collect();
    crate::css::propagate_state_facts(&mut [logic, support], &regs, &external);
}

fn fold_buffer(s: &str) -> String {
    let mut doc = crate::css::parse_doc(s);
    crate::css::fold_doc(&mut doc);
    crate::css::print_doc(&doc)
}

/// Remove `--name: <value>;` declarations that have no reader anywhere
/// in the cascaded output, and inline single-use decls. Iterates to
/// fixpoint because each pass can expose work for the other. `external`
/// refs (see [`build_external_refs`]) keep their backing decls alive.
pub(super) fn eliminate_dead_decls(
    logic_doc: &mut Doc,
    support_doc: &mut Doc,
    external: &HashMap<String, usize>,
) {
    loop {
        let dce_seed = build_dce_seed(logic_doc, support_doc, external);
        let dropped_a = crate::css::dce(logic_doc, &dce_seed);
        let dropped_b = crate::css::dce(support_doc, &dce_seed);
        // For inlining, the seed must include refs from the OTHER doc
        // plus externals — `inline_single_use` adds the current doc's
        // refs internally.
        let logic_external = merge_refs(external, &crate::css::count_refs(support_doc));
        let support_external = merge_refs(external, &crate::css::count_refs(logic_doc));
        let inlined_a = crate::css::inline_single_use(logic_doc, &logic_external);
        let inlined_b = crate::css::inline_single_use(support_doc, &support_external);
        if dropped_a == 0 && dropped_b == 0 && inlined_a == 0 && inlined_b == 0 {
            break;
        }
    }
}

/// Marker the execute keyframe sets: present in the animated cascade pass
/// only (see [`skip_base_pass`]).
const LIVE_MARKER: &str = "--_0live";

/// Skip the logic in the base cascade pass. Blink resolves `.terminal`
/// twice per recalc: a base pass without animations, where every latch
/// read falls back to its initial value and every `if()` chain is still
/// evaluated arm by arm, then the animated pass that computes the real
/// values. The base pass is discarded, so wrap each heavy declaration in
/// the two-var trick: `--x: var(--nb, 0) var(--na, V)`. `--nb` is invalid
/// in the base pass (so `0` is substituted) and empty in the animated
/// pass; `--na` is the reverse, so `V` is substituted only there. A skipped
/// fallback is tokenized but never evaluated. The passes are told apart by
/// `--_0live: 1`, a literal the execute keyframe sets: an animation's value
/// exists in the animated pass only, from the recalc it starts in.
pub(super) fn skip_base_pass(logic: &mut Doc, support: &mut Doc) {
    let Some(decls) = execute_keyframe_decls(support) else {
        return;
    };
    let wrapped = logic
        .items
        .iter_mut()
        .filter_map(|item| match item {
            Item::Decl(decl) if matches!(decl.value, Node::If { .. } | Node::Fn { .. }) => {
                Some(decl)
            }
            _ => None,
        })
        .map(|decl| {
            let value = std::mem::replace(&mut decl.value, Node::Invalid);
            decl.value = Node::List {
                sep: ListSep::Space,
                items: vec![
                    var_with_fallback("--nb", Node::Int(0)),
                    var_with_fallback("--na", value),
                ],
            };
        })
        .count();
    if wrapped == 0 {
        return;
    }
    decls.insert(
        0,
        DeclItem::Decl(Decl::new(LIVE_MARKER.to_string(), Node::Int(1))),
    );
    let flags = crate::css::parse_doc(&format!(
        " --nb: if(style({LIVE_MARKER}: 1):);\n --na: if(not style({LIVE_MARKER}: 1):);\n"
    ));
    logic.items.extend(flags.items);
}

fn var_with_fallback(name: &str, fallback: Node) -> Node {
    Node::Var {
        name: name.to_string(),
        fallback: Some(Box::new(fallback)),
    }
}

/// The declarations of the `@keyframes execute` frame.
fn execute_keyframe_decls(support: &mut Doc) -> Option<&mut Vec<DeclItem>> {
    let frames = support.items.iter_mut().find_map(|item| match item {
        Item::Rule(rule) if matches!(&rule.prelude, Prelude::Keyframes(name) if name == "execute") => {
            match &mut rule.body {
                Body::Nested(items) => Some(items),
                Body::Decls(_) => None,
            }
        }
        _ => None,
    })?;
    frames.iter_mut().find_map(|item| match item {
        Item::Rule(frame) => match &mut frame.body {
            Body::Decls(decls) => Some(decls),
            Body::Nested(_) => None,
        },
        _ => None,
    })
}

/// References that live outside the parsed buffers — base.html's
/// static rules (not parsed into the AST) and the JS coprocessor /
/// debugger runtime.
pub(super) fn build_external_refs(base_html: &str) -> HashMap<String, usize> {
    let mut refs = HashMap::new();
    crate::css::count_refs_in_text(base_html, &mut refs);
    for name in JS_READ_PROPERTIES {
        *refs.entry((*name).to_string()).or_insert(0) += 1;
    }
    refs
}

fn build_dce_seed(
    logic: &crate::css::Doc,
    support: &crate::css::Doc,
    external: &HashMap<String, usize>,
) -> HashMap<String, usize> {
    let mut refs = crate::css::count_refs(logic);
    for (k, v) in crate::css::count_refs(support) {
        *refs.entry(k).or_insert(0) += v;
    }
    for (k, v) in external {
        *refs.entry(k.clone()).or_insert(0) += v;
    }
    refs
}

fn merge_refs(a: &HashMap<String, usize>, b: &HashMap<String, usize>) -> HashMap<String, usize> {
    let mut out = a.clone();
    for (k, v) in b {
        *out.entry(k.clone()).or_insert(0) += v;
    }
    out
}

/// Names that look like custom properties never read via `var(...)` or
/// `style(...)` from CSS but ARE read by the JS coprocessor / debugger
/// runtime in base.html. They MUST survive DCE.
const JS_READ_PROPERTIES: &[&str] = &[
    "_1pc", "pc", "cop_op", "cop_a0", "cop_a1", "cop_a2", "cop_a3", "cop_b0", "cop_b1", "cop_b2",
    "cop_b3",
];

fn parse_trivial_slot_decl(line: &str) -> Option<(String, String)> {
    let trimmed = line.trim();
    let rest = trimmed.strip_prefix("--")?;
    let colon = rest.find(':')?;
    let name = &rest[..colon];
    if !is_slot_indicator_name(name) {
        return None;
    }
    let value = rest[colon + 1..].trim().strip_suffix(';')?.trim();
    if !is_trivial_value(value) {
        return None;
    }
    Some((format!("--{}", name), value.to_string()))
}

fn is_slot_indicator_name(name: &str) -> bool {
    for &prefix in SLOT_PREFIXES {
        if let Some(rest) = name.strip_prefix(prefix) {
            let digits = rest.strip_suffix('b').unwrap_or(rest);
            if !digits.is_empty() && digits.bytes().all(|b| b.is_ascii_digit()) {
                return true;
            }
        }
    }
    false
}

fn is_trivial_value(value: &str) -> bool {
    is_int_literal(value) || is_single_arm_int_if(value)
}

fn is_int_literal(s: &str) -> bool {
    let t = s.trim();
    let body = t.strip_prefix('-').unwrap_or(t);
    !body.is_empty() && body.bytes().all(|b| b.is_ascii_digit())
}

fn is_single_arm_int_if(value: &str) -> bool {
    let Some(body) = value.strip_prefix("if(").and_then(|s| s.strip_suffix(')')) else {
        return false;
    };
    let mut depth = 0i32;
    let mut semi = None;
    for (i, b) in body.bytes().enumerate() {
        match b {
            b'(' => depth += 1,
            b')' => depth -= 1,
            b';' if depth == 0 => {
                if semi.is_some() {
                    return false;
                }
                semi = Some(i);
            }
            _ => {}
        }
    }
    let Some(s) = semi else { return false };
    let arm_part = body[..s].trim();
    let else_part = body[s + 1..].trim();
    let Some(idx) = arm_part.rfind("): ") else {
        return false;
    };
    let arm_val = arm_part[idx + 3..].trim();
    let Some(else_val) = else_part.strip_prefix("else:").map(str::trim) else {
        return false;
    };
    is_int_literal(arm_val) && is_int_literal(else_val)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn detects_slot_indicator_names() {
        for n in ["crp28", "csi0", "msc12b", "msp0b"] {
            assert!(is_slot_indicator_name(n));
        }
        for n in ["mso0", "pcg5", "crp", "crpb"] {
            assert!(!is_slot_indicator_name(n));
        }
    }

    #[test]
    fn parses_integer_decl() {
        let (n, v) = parse_trivial_slot_decl(" --crp28: 0;\n").unwrap();
        assert_eq!((n.as_str(), v.as_str()), ("--crp28", "0"));
    }

    #[test]
    fn parses_single_arm_int_if() {
        let (n, v) =
            parse_trivial_slot_decl(" --crp31: if(style(--_1pc: 5156): 1; else: 0);\n").unwrap();
        assert_eq!(
            (n.as_str(), v.as_str()),
            ("--crp31", "if(style(--_1pc: 5156): 1; else: 0)")
        );
    }

    #[test]
    fn rejects_multi_arm_if() {
        let line = " --csi0: if(style(--pcg3: 1): var(--_1cs_sp); style(--_1pc: 5157): calc(var(--_1cs_sp) + 16); else: 0);\n";
        assert!(parse_trivial_slot_decl(line).is_none());
    }

    #[test]
    fn rejects_arm_with_expression() {
        let line = " --csi2: if(style(--pcg11: 1): calc(var(--_1cs_sp) + 1); else: 0);\n";
        assert!(parse_trivial_slot_decl(line).is_none());
    }

    #[test]
    fn accepts_or_chain_arm() {
        let (n, v) = parse_trivial_slot_decl(
            " --crp0: if(style(--_1pc: 3030) or style(--_1pc: 4003): 2; else: 0);\n",
        )
        .unwrap();
        assert_eq!(n, "--crp0");
        assert!(v.starts_with("if(") && v.ends_with(')'));
    }

    #[test]
    fn ignores_non_slot_indicator() {
        assert!(parse_trivial_slot_decl(" --mso0: 0;\n").is_none());
        assert!(parse_trivial_slot_decl(" --pcg5: 0;\n").is_none());
    }

    #[test]
    fn end_to_end_inlining() {
        let mut logic =
            String::from(" --crp28: 0;\n --cri0: if(style(--pcg3: 1): var(--_1cs_sp); else: 0);\n");
        let mut support = String::from(" foo: calc((var(--cri0) * 2) + --eq1(var(--crp28)));\n");
        inline_slot_indicators(&mut logic, &mut support);
        fold_value_expressions(&mut logic, &mut support);
        assert!(
            !logic.contains("--crp28:"),
            "trivial decl should be removed"
        );
        assert!(logic.contains("--cri0:"), "non-trivial decl preserved");
        // The AST fold collapses `--eq1(0)` to `0`, drops the `+ 0`,
        // and strips the redundant parens around `var(--cri0) * 2`.
        assert!(support.contains("foo: calc(var(--cri0) * 2);"));
    }

    #[test]
    fn end_to_end_inlining_single_arm_if() {
        let mut logic = String::from(" --crp31: if(style(--_1pc: 5156): 1; else: 0);\n");
        let mut support = String::from(" foo: --eq1(var(--crp31));\n");
        inline_slot_indicators(&mut logic, &mut support);
        fold_value_expressions(&mut logic, &mut support);
        assert!(!logic.contains("--crp31:"));
        // --eq1(<bool_if>) folds to <bool_if>.
        assert!(support.contains("foo: if(style(--_1pc: 5156): 1; else: 0);"));
    }
}
