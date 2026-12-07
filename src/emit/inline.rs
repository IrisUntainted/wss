use std::collections::{BTreeMap, HashMap, HashSet};

use crate::css::{Arm, Body, Decl, DeclItem, Doc, Item, ListSep, Node, Prelude, Sign, Term};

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
        let mut logic_external = merge_refs(external, &crate::css::count_refs(support_doc));
        for item in &logic_doc.items {
            if let Item::Decl(d) = item
                && d.name
                    .strip_prefix("--t")
                    .is_some_and(|s| !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit()))
            {
                *logic_external.entry(d.name[2..].to_string()).or_insert(0) += 2;
            }
        }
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
    for item in decls.iter_mut() {
        if let DeclItem::Decl(d) = item
            && let Node::List { sep, items } = &mut d.value
            && items.len() == 2
            && items.iter().all(|n| matches!(n, Node::Var { .. }))
        {
            *sep = ListSep::Adjacent;
        }
    }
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
            let sep = if is_unregistered_flag(&decl.name) {
                ListSep::Adjacent
            } else {
                ListSep::Space
            };
            decl.value = Node::List {
                sep,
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

fn is_unregistered_flag(name: &str) -> bool {
    let is_digits = |s: &str| !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit());
    let is_page_var = |s: &str| {
        let rest = s
            .strip_prefix('s')
            .or_else(|| s.strip_prefix('k'))
            .unwrap_or(s);
        is_digits(rest)
    };
    name.strip_prefix("--pcg").is_some_and(is_digits)
        || name.strip_prefix("--mwdp").is_some_and(is_page_var)
        || name.strip_prefix("--cswdp").is_some_and(is_page_var)
}

/// Prints `.terminal` logic with heavy next-state compute declarations gated
/// inside `@container style(--clk: 3) or style(--clk: 0)` so Phases 1 and 2
/// skip evaluating them (verified +30% speedup in Chrome 158).
///
/// Latch reads (`--_1*`) and base-pass flags (`--nb`/`--na`) stay ungated;
/// when `keep_phase2_loads` is true (`--js-memory`), load-address requests
/// (`--jmla*`, `--jml_n`, plus `--pc_hi*`/`--pcg*` they may reference) also
/// stay ungated so JS can service reads during Phase 2.
pub(super) fn print_phase_gated_logic(doc: &Doc, keep_phase2_loads: bool) -> String {
    let mut always = Doc { items: Vec::new() };
    let mut gated = Doc { items: Vec::new() };

    for item in &doc.items {
        let keep_ungated = match item {
            Item::Decl(decl) => {
                let n = decl.name.as_str();
                n.starts_with("--_1")
                    || n == "--nb"
                    || n == "--na"
                    || (keep_phase2_loads
                        && (n.starts_with("--jmla")
                            || n == "--jml_n"
                            || n.starts_with("--jroma")
                            || n == "--jrom_n"
                            || n.starts_with("--mb")
                            || n == "--pc_hi"
                            || n == "--pc_hi_r"
                            || n.starts_with("--pcg")))
            }
            _ => true,
        };
        if keep_ungated {
            always.items.push(item.clone());
        } else {
            gated.items.push(item.clone());
        }
    }

    let mut out = crate::css::print_doc(&always);
    if !gated.items.is_empty() {
        out.push_str("@container style(--clk: 3) or style(--clk: 0) {\n");
        out.push_str(&crate::css::print_doc(&gated));
        out.push_str("}\n");
    }
    out
}

fn is_reg_name(name: &str) -> bool {
    name.strip_prefix("--r")
        .is_some_and(|s| !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit()))
}

fn is_self_reg_copy(reg_name: &str, node: &Node) -> bool {
    let Some(idx) = reg_name.strip_prefix("--r") else {
        return false;
    };
    matches!(node, Node::Var { name, .. } if name.strip_prefix("--_2r") == Some(idx))
}

fn is_prop_with_matching_initial(name: &str) -> bool {
    matches!(
        name,
        "--jml_n"
            | "--jms_n"
            | "--jrom_n"
            | "--cop_op"
            | "--mik"
            | "--mio"
            | "--mid"
            | "--wait_input"
    ) || name.starts_with("--jmla")
        || name.starts_with("--jmsa")
        || name.starts_with("--jmsv")
        || name.starts_with("--jroma")
        || name.starts_with("--cop_a")
        || name.starts_with("--cop_b")
        || name.starts_with("--t")
        || name.starts_with("--ctl")
        || name.starts_with("--cth")
        || name.starts_with("--cvl")
        || name.starts_with("--cvh")
        || name.starts_with("--mta")
}

fn rewrite_r1_to_r2(node: &mut Node) {
    match node {
        Node::Var { name, fallback } => {
            if let Some(rest) = name.strip_prefix("--_1r")
                && !rest.is_empty()
                && rest.bytes().all(|b| b.is_ascii_digit())
            {
                *name = format!("--_2r{rest}");
                *fallback = Some(Box::new(Node::Int(0)));
            } else if let Some(fb) = fallback {
                rewrite_r1_to_r2(fb);
            }
        }
        Node::Style { prop, value } => {
            if let Some(rest) = prop.strip_prefix("--_1r")
                && !rest.is_empty()
                && rest.bytes().all(|b| b.is_ascii_digit())
            {
                *prop = format!("--_2r{rest}");
            }
            rewrite_r1_to_r2(value);
        }
        Node::Calc(inner) | Node::Paren(inner) => rewrite_r1_to_r2(inner),
        Node::Div(a, b) => {
            rewrite_r1_to_r2(a);
            rewrite_r1_to_r2(b);
        }
        Node::Sum(terms) => {
            for t in terms {
                rewrite_r1_to_r2(&mut t.node);
            }
        }
        Node::Product(xs)
        | Node::Or(xs)
        | Node::List { items: xs, .. }
        | Node::MathFn { args: xs, .. }
        | Node::Fn { args: xs, .. } => {
            for x in xs {
                rewrite_r1_to_r2(x);
            }
        }
        Node::If { arms, default } => {
            for arm in arms {
                rewrite_r1_to_r2(&mut arm.cond);
                rewrite_r1_to_r2(&mut arm.value);
            }
            rewrite_r1_to_r2(default);
        }
        _ => {}
    }
}

fn subst_pc_var(node: &mut Node, pc: i64) {
    match node {
        Node::Var { name, fallback } => {
            if name == "--_1pc" {
                *node = Node::Int(pc);
            } else if let Some(fb) = fallback {
                subst_pc_var(fb, pc);
            }
        }
        Node::Calc(inner) | Node::Paren(inner) | Node::Style { value: inner, .. } => {
            subst_pc_var(inner, pc)
        }
        Node::Div(a, b) => {
            subst_pc_var(a, pc);
            subst_pc_var(b, pc);
        }
        Node::Sum(terms) => {
            for t in terms {
                subst_pc_var(&mut t.node, pc);
            }
        }
        Node::Product(xs)
        | Node::Or(xs)
        | Node::List { items: xs, .. }
        | Node::MathFn { args: xs, .. }
        | Node::Fn { args: xs, .. } => {
            for x in xs {
                subst_pc_var(x, pc);
            }
        }
        Node::If { arms, default } => {
            for arm in arms {
                subst_pc_var(&mut arm.cond, pc);
                subst_pc_var(&mut arm.value, pc);
            }
            subst_pc_var(default, pc);
        }
        _ => {}
    }
}

fn strip_reg_properties(props_css: &str) -> String {
    let mut out = String::with_capacity(props_css.len());
    let mut pos = 0;
    while let Some(rel) = props_css[pos..].find("@property ") {
        let start = pos + rel;
        out.push_str(&props_css[pos..start]);
        let Some(end_rel) = props_css[start..].find('}') else {
            out.push_str(&props_css[start..]);
            return out;
        };
        let end = start + end_rel + 1;
        let rule = &props_css[start..end];
        let name = rule
            .strip_prefix("@property ")
            .and_then(|s| s.split_whitespace().next())
            .unwrap_or("");
        if !is_reg_name(name) {
            out.push_str(rule);
        }
        pos = end;
    }
    out.push_str(&props_css[pos..]);
    out
}

/// Lowers `.terminal` PC-keyed `if()` chains into O(1) `#p{N}` ID-selector
/// rules with sparse register write-ports (`--w0..--wM`) and zero `--_1r*`
/// aliases.
///
/// Returns `(base_logic_css, pc_rules_css, p2_pcs)`.
pub(super) fn lower_to_fast_pc_rules(
    logic: &mut Doc,
    support: &mut Doc,
    props_css: &mut String,
    active_pcs: &[u16],
    js_memory: bool,
    js_coprocessor: bool,
) -> (String, String, Vec<i64>) {
    transform_doc_nodes(logic, &mut rewrite_r1_to_r2);
    transform_doc_nodes(support, &mut rewrite_r1_to_r2);
    *props_css = strip_reg_properties(props_css);

    let mut base_always: Vec<Item> = Vec::new();
    let mut base_gated: Vec<Item> = Vec::new();
    let mut phase2_by_pc: BTreeMap<i64, Vec<(String, Node)>> = BTreeMap::new();
    let mut phase3_by_pc: BTreeMap<i64, Vec<(String, Node)>> = BTreeMap::new();

    for item in std::mem::take(&mut logic.items) {
        let Item::Decl(decl) = item else {
            base_always.push(item);
            continue;
        };
        if decl
            .name
            .strip_prefix("--_1r")
            .is_some_and(|s| !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit()))
        {
            continue;
        }
        if decl.name.starts_with("--_1") {
            base_always.push(Item::Decl(decl));
            continue;
        }

        let is_pure_pc_if = matches!(
            &decl.value,
            Node::If { arms, .. }
                if !arms.is_empty() && arms.iter().all(|a| extract_pc_style_values(&a.cond).is_some())
        );

        if is_pure_pc_if {
            let Node::If { arms, default } = decl.value else {
                unreachable!()
            };
            let is_reg = is_reg_name(&decl.name);
            let is_phase2_only = matches!(decl.name.as_str(), "--jml_n" | "--jrom_n" | "--cop_op")
                || decl.name.starts_with("--jmla")
                || decl.name.starts_with("--jroma")
                || decl.name.starts_with("--cop_a")
                || decl.name.starts_with("--cop_b");
            let is_mb = decl.name.starts_with("--mb");
            let mut seen_pcs: HashSet<i64> = HashSet::new();

            for arm in arms {
                let pcs = extract_pc_style_values(&arm.cond).unwrap();
                for pc in pcs {
                    seen_pcs.insert(pc);
                    let mut val = arm.value.clone();
                    subst_pc_var(&mut val, pc);
                    val = crate::css::fold(val);
                    inline_node(&mut val);
                    if is_reg && is_self_reg_copy(&decl.name, &val) {
                        continue;
                    }
                    if is_phase2_only {
                        phase2_by_pc
                            .entry(pc)
                            .or_default()
                            .push((decl.name.clone(), val));
                    } else if is_mb && (js_memory || js_coprocessor) {
                        phase2_by_pc
                            .entry(pc)
                            .or_default()
                            .push((decl.name.clone(), val.clone()));
                        phase3_by_pc
                            .entry(pc)
                            .or_default()
                            .push((decl.name.clone(), val));
                    } else {
                        phase3_by_pc
                            .entry(pc)
                            .or_default()
                            .push((decl.name.clone(), val));
                    }
                }
            }

            if decl.name == "--pc" {
                base_always.push(Item::Decl(Decl::new(
                    "--pc".to_string(),
                    Node::Var {
                        name: "--_1pc".to_string(),
                        fallback: None,
                    },
                )));
                for &active_pc in active_pcs {
                    let pc = i64::from(active_pc);
                    if !seen_pcs.contains(&pc) {
                        let mut val = (*default).clone();
                        subst_pc_var(&mut val, pc);
                        val = crate::css::fold(val);
                        inline_node(&mut val);
                        phase3_by_pc
                            .entry(pc)
                            .or_default()
                            .push(("--pc".to_string(), val));
                    }
                }
            } else if is_reg || is_prop_with_matching_initial(&decl.name) {
                // Unmodified registers fall back to var(--_2rK, 0) in execute;
                // other properties fall back to their @property initial-value.
            } else if is_mb {
                base_always.push(Item::Decl(Decl::new(decl.name, *default)));
            } else {
                base_gated.push(Item::Decl(Decl::new(decl.name, *default)));
            }
        } else if decl.name == "--pc" {
            base_always.push(Item::Decl(decl));
        } else if is_reg_name(&decl.name) {
            if !is_self_reg_copy(&decl.name, &decl.value) {
                base_gated.push(Item::Decl(decl));
            }
        } else {
            base_gated.push(Item::Decl(decl));
        }
    }

    // Expand all `@function --sel()` calls inline in fast_pc mode: Blink's
    // StyleCascade flags `--pc: --sel(var(--t0), ...)` -> `--t0: --sel(...)`
    // as a recursive `@function` cycle and invalidates both declarations!
    for decls in phase2_by_pc.values_mut() {
        for (_, v) in decls.iter_mut() {
            expand_sel_calls(v);
            *v = crate::css::fold(v.clone());
        }
    }
    for decls in phase3_by_pc.values_mut() {
        for (_, v) in decls.iter_mut() {
            expand_sel_calls(v);
            *v = crate::css::fold(v.clone());
        }
    }
    for item in &mut base_gated {
        if let Item::Decl(d) = item {
            expand_sel_calls(&mut d.value);
            d.value = crate::css::fold(d.value.clone());
        }
    }

    // Build a dense 0..num_live_regs map from surviving post-DCE keyframe
    // registers so cross-PC dead-register pruning leaves zero half-empty cells.
    let live_reg_map = build_live_reg_map(support);

    // Unpack 2x8-bit register reads from `--_2rg{g}` (using `--u*` read-ports
    // for style() checks and multi-use regs) and pack register writes into
    // 16-bit `--rg{g}` cells via `--w*` write-ports.
    let mut max_u = 0usize;
    let mut max_w = 0usize;

    for decls in phase2_by_pc.values_mut() {
        unpack_reads_in_decls(decls, &live_reg_map, &mut max_u);
    }
    for decls in phase3_by_pc.values_mut() {
        unpack_reads_in_decls(decls, &live_reg_map, &mut max_u);
        pack_reg_writes_in_decls(decls, &live_reg_map, &mut max_w);
    }
    {
        let mut base_decls: Vec<(String, Node)> = Vec::new();
        let mut other_items: Vec<Item> = Vec::new();
        for item in base_gated {
            match item {
                Item::Decl(d) => base_decls.push((d.name, d.value)),
                other => other_items.push(other),
            }
        }
        unpack_reads_in_decls(&mut base_decls, &live_reg_map, &mut max_u);
        pack_reg_writes_in_decls(&mut base_decls, &live_reg_map, &mut max_w);
        base_gated = base_decls
            .into_iter()
            .map(|(n, v)| Item::Decl(Decl::new(n, v)))
            .chain(other_items)
            .collect();
    }

    for u in 0..max_u {
        use std::fmt::Write;
        let _ = writeln!(
            props_css,
            "@property --u{u} {{ syntax: \"<integer>\"; initial-value: 0; inherits: false; }}"
        );
    }
    for w in 0..max_w {
        use std::fmt::Write;
        let _ = writeln!(
            props_css,
            "@property --w{w} {{ syntax: \"<integer>\"; initial-value: 0; inherits: false; }}"
        );
    }

    let mut base_logic_css = crate::css::print_doc(&Doc { items: base_always });
    if !base_gated.is_empty() {
        base_logic_css.push_str(&crate::css::print_doc(&Doc { items: base_gated }));
    }

    let mut p2_pcs: Vec<i64> = Vec::new();
    let mut pc_rules_css = String::new();
    if !phase2_by_pc.is_empty() && (js_memory || js_coprocessor) {
        for (pc, decls) in &phase2_by_pc {
            use std::fmt::Write;
            p2_pcs.push(*pc);
            let _ = write!(pc_rules_css, "#l{pc} {{");
            for (name, val) in decls {
                let _ = write!(pc_rules_css, " {name}: {};", val.to_css());
            }
            pc_rules_css.push_str(" }\n");
        }
    }
    if !phase3_by_pc.is_empty() {
        for (pc, decls) in &phase3_by_pc {
            use std::fmt::Write;
            let _ = write!(pc_rules_css, "#p{pc} {{");
            for (name, val) in decls {
                let _ = write!(pc_rules_css, " {name}: {};", val.to_css());
            }
            pc_rules_css.push_str(" }\n");
        }
    }

    // Prune any `@property --t{k}` that was never emitted in any `#pN` rule.
    let mut used_temps: HashSet<String> = HashSet::new();
    for decls in phase3_by_pc.values() {
        for (name, _) in decls {
            if name
                .strip_prefix("--t")
                .is_some_and(|s| !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit()))
            {
                used_temps.insert(name.clone());
            }
        }
    }
    *props_css = strip_unused_temp_properties(props_css, &used_temps);

    rewrite_keyframes_to_packed_regs(support, live_reg_map.len().div_ceil(2));
    (base_logic_css, pc_rules_css, p2_pcs)
}

fn strip_unused_temp_properties(props_css: &str, used_temps: &HashSet<String>) -> String {
    let mut out = String::with_capacity(props_css.len());
    let mut pos = 0;
    while let Some(rel) = props_css[pos..].find("@property ") {
        let start = pos + rel;
        out.push_str(&props_css[pos..start]);
        let Some(end_rel) = props_css[start..].find('}') else {
            out.push_str(&props_css[start..]);
            return out;
        };
        let end = start + end_rel + 1;
        let rule = &props_css[start..end];
        let name = rule
            .strip_prefix("@property ")
            .and_then(|s| s.split_whitespace().next())
            .unwrap_or("");
        let is_unused_temp = name
            .strip_prefix("--t")
            .is_some_and(|s| !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit()))
            && !used_temps.contains(name);
        if !is_unused_temp {
            out.push_str(rule);
        }
        pos = end;
    }
    out.push_str(&props_css[pos..]);
    out
}

fn expand_sel_calls(node: &mut Node) {
    match node {
        Node::Fn { name, args } if name == "--sel" && args.len() == 3 => {
            for a in args.iter_mut() {
                expand_sel_calls(a);
            }
            let c = args[0].clone();
            let t = args[1].clone();
            let f = args[2].clone();
            let b = mk_math("abs", vec![mk_math("sign", vec![c])]);
            let mut terms = vec![Term {
                sign: Sign::Pos,
                node: Node::Product(vec![b.clone(), atom_for_mul(t)]),
            }];
            if !matches!(f, Node::Int(0)) {
                let one_minus_b = Node::Paren(Box::new(Node::Sum(vec![
                    Term {
                        sign: Sign::Pos,
                        node: Node::Int(1),
                    },
                    Term {
                        sign: Sign::Neg,
                        node: b,
                    },
                ])));
                terms.push(Term {
                    sign: Sign::Pos,
                    node: Node::Product(vec![one_minus_b, atom_for_mul(f)]),
                });
            }
            *node = Node::Calc(Box::new(Node::Sum(terms)));
        }
        Node::Calc(inner) | Node::Paren(inner) | Node::Style { value: inner, .. } => {
            expand_sel_calls(inner)
        }
        Node::Div(a, b) => {
            expand_sel_calls(a);
            expand_sel_calls(b);
        }
        Node::Sum(terms) => {
            for t in terms {
                expand_sel_calls(&mut t.node);
            }
        }
        Node::Product(xs)
        | Node::Or(xs)
        | Node::List { items: xs, .. }
        | Node::MathFn { args: xs, .. }
        | Node::Fn { args: xs, .. } => {
            for x in xs {
                expand_sel_calls(x);
            }
        }
        Node::If { arms, default } => {
            for arm in arms {
                expand_sel_calls(&mut arm.cond);
                expand_sel_calls(&mut arm.value);
            }
            expand_sel_calls(default);
        }
        _ => {}
    }
}

fn build_live_reg_map(support: &Doc) -> HashMap<usize, usize> {
    let mut live_regs: std::collections::BTreeSet<usize> = std::collections::BTreeSet::new();
    for item in &support.items {
        if let Item::Rule(rule) = item
            && matches!(&rule.prelude, Prelude::Keyframes(n) if n == "execute" || n == "store")
            && let Body::Nested(frames) = &rule.body
        {
            for frame in frames {
                if let Item::Rule(fr) = frame
                    && let Body::Decls(decls) = &fr.body
                {
                    for di in decls {
                        if let DeclItem::Decl(d) = di
                            && let Some(r) = d
                                .name
                                .strip_prefix("--_0r")
                                .or_else(|| d.name.strip_prefix("--_2r"))
                                .and_then(|s| s.parse::<usize>().ok())
                        {
                            live_regs.insert(r);
                        }
                    }
                }
            }
        }
    }
    live_regs
        .into_iter()
        .enumerate()
        .map(|(dense, r)| (r, dense))
        .collect()
}

fn rewrite_keyframes_to_packed_regs(support: &mut Doc, num_groups: usize) {
    for item in &mut support.items {
        let Item::Rule(rule) = item else { continue };
        let is_execute = match &rule.prelude {
            Prelude::Keyframes(n) if n == "execute" => true,
            Prelude::Keyframes(n) if n == "store" => false,
            _ => continue,
        };
        let Body::Nested(frames) = &mut rule.body else {
            continue;
        };
        for frame in frames {
            let Item::Rule(fr) = frame else { continue };
            let Body::Decls(decls) = &mut fr.body else {
                continue;
            };
            decls.retain(|di| match di {
                DeclItem::Decl(d) => {
                    let is_reg_kf = d
                        .name
                        .strip_prefix("--_0r")
                        .or_else(|| d.name.strip_prefix("--_2r"))
                        .is_some_and(|s| !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit()));
                    !is_reg_kf
                }
                _ => true,
            });
            for g in 0..num_groups {
                let decl = if is_execute {
                    Decl::new(
                        format!("--_0rg{g}"),
                        Node::Var {
                            name: format!("--rg{g}"),
                            fallback: Some(Box::new(reg_group_var(g))),
                        },
                    )
                } else {
                    Decl::new(
                        format!("--_2rg{g}"),
                        Node::Var {
                            name: format!("--_0rg{g}"),
                            fallback: Some(Box::new(Node::Int(0))),
                        },
                    )
                };
                decls.push(DeclItem::Decl(decl));
            }
        }
    }
}

fn parse_r2_idx(name: &str) -> Option<usize> {
    name.strip_prefix("--_2r")?.parse().ok()
}

fn parse_reg_idx(name: &str) -> Option<usize> {
    name.strip_prefix("--r")?.parse().ok()
}

fn reg_group_var(g: usize) -> Node {
    Node::Var {
        name: format!("--_2rg{g}"),
        fallback: Some(Box::new(Node::Int(0))),
    }
}

fn reg_lane_expr(g: usize, lane: usize) -> Node {
    let v = reg_group_var(g);
    match lane {
        0 => mk_math("mod", vec![v, Node::Int(256)]),
        _ => mk_math(
            "round",
            vec![
                Node::Ident("down".to_string()),
                Node::Calc(Box::new(Node::Div(Box::new(v), Box::new(Node::Int(256))))),
            ],
        ),
    }
}

fn count_r2_uses(
    node: &Node,
    counts: &mut BTreeMap<usize, usize>,
    style_used: &mut HashSet<usize>,
) {
    match node {
        Node::Var { name, fallback } => {
            if let Some(k) = parse_r2_idx(name) {
                *counts.entry(k).or_insert(0) += 1;
            } else if let Some(fb) = fallback {
                count_r2_uses(fb, counts, style_used);
            }
        }
        Node::Style { prop, value } => {
            if let Some(k) = parse_r2_idx(prop) {
                style_used.insert(k);
                *counts.entry(k).or_insert(0) += 1;
            }
            count_r2_uses(value, counts, style_used);
        }
        Node::Calc(inner) | Node::Paren(inner) => count_r2_uses(inner, counts, style_used),
        Node::Div(a, b) => {
            count_r2_uses(a, counts, style_used);
            count_r2_uses(b, counts, style_used);
        }
        Node::Sum(terms) => {
            for t in terms {
                count_r2_uses(&t.node, counts, style_used);
            }
        }
        Node::Product(xs)
        | Node::Or(xs)
        | Node::List { items: xs, .. }
        | Node::MathFn { args: xs, .. }
        | Node::Fn { args: xs, .. } => {
            for x in xs {
                count_r2_uses(x, counts, style_used);
            }
        }
        Node::If { arms, default } => {
            for arm in arms {
                count_r2_uses(&arm.cond, counts, style_used);
                count_r2_uses(&arm.value, counts, style_used);
            }
            count_r2_uses(default, counts, style_used);
        }
        _ => {}
    }
}

fn rewrite_r2_reads(
    node: &mut Node,
    u_map: &HashMap<usize, String>,
    live_reg_map: &HashMap<usize, usize>,
) {
    match node {
        Node::Var { name, fallback } => {
            if let Some(k) = parse_r2_idx(name) {
                if let Some(u) = u_map.get(&k) {
                    *node = Node::Var {
                        name: u.clone(),
                        fallback: None,
                    };
                } else if let Some(&d) = live_reg_map.get(&k) {
                    *node = reg_lane_expr(d / 2, d % 2);
                } else {
                    *node = Node::Int(0);
                }
            } else if let Some(fb) = fallback {
                rewrite_r2_reads(fb, u_map, live_reg_map);
            }
        }
        Node::Style { prop, value } => {
            if let Some(k) = parse_r2_idx(prop)
                && let Some(u) = u_map.get(&k)
            {
                *prop = u.clone();
            }
            rewrite_r2_reads(value, u_map, live_reg_map);
        }
        Node::Calc(inner) | Node::Paren(inner) => rewrite_r2_reads(inner, u_map, live_reg_map),
        Node::Div(a, b) => {
            rewrite_r2_reads(a, u_map, live_reg_map);
            rewrite_r2_reads(b, u_map, live_reg_map);
        }
        Node::Sum(terms) => {
            for t in terms {
                rewrite_r2_reads(&mut t.node, u_map, live_reg_map);
            }
        }
        Node::Product(xs)
        | Node::Or(xs)
        | Node::List { items: xs, .. }
        | Node::MathFn { args: xs, .. }
        | Node::Fn { args: xs, .. } => {
            for x in xs {
                rewrite_r2_reads(x, u_map, live_reg_map);
            }
        }
        Node::If { arms, default } => {
            for arm in arms {
                rewrite_r2_reads(&mut arm.cond, u_map, live_reg_map);
                rewrite_r2_reads(&mut arm.value, u_map, live_reg_map);
            }
            rewrite_r2_reads(default, u_map, live_reg_map);
        }
        _ => {}
    }
}

fn unpack_reads_in_decls(
    decls: &mut Vec<(String, Node)>,
    live_reg_map: &HashMap<usize, usize>,
    max_u: &mut usize,
) {
    let mut counts: BTreeMap<usize, usize> = BTreeMap::new();
    let mut style_used: HashSet<usize> = HashSet::new();
    for (_, val) in decls.iter() {
        count_r2_uses(val, &mut counts, &mut style_used);
    }
    if counts.is_empty() {
        return;
    }

    let mut next_u = 0usize;
    let mut u_map: HashMap<usize, String> = HashMap::new();
    let mut prefix: Vec<(String, Node)> = Vec::new();
    for (k, c) in &counts {
        if *c >= 2 || style_used.contains(k) {
            let u_name = format!("--u{next_u}");
            next_u += 1;
            u_map.insert(*k, u_name.clone());
            let expr = match live_reg_map.get(k) {
                Some(&d) => reg_lane_expr(d / 2, d % 2),
                None => Node::Int(0),
            };
            prefix.push((u_name, expr));
        }
    }
    for (_, val) in decls.iter_mut() {
        rewrite_r2_reads(val, &u_map, live_reg_map);
    }
    if !prefix.is_empty() {
        prefix.append(decls);
        *decls = prefix;
        *max_u = (*max_u).max(next_u);
    }
}

fn atom_for_mul(n: Node) -> Node {
    if matches!(
        n,
        Node::Int(_) | Node::Var { .. } | Node::MathFn { .. } | Node::Fn { .. } | Node::Paren(_)
    ) {
        n
    } else {
        Node::Paren(Box::new(n))
    }
}

fn pack_reg_writes_in_decls(
    decls: &mut Vec<(String, Node)>,
    live_reg_map: &HashMap<usize, usize>,
    max_w: &mut usize,
) {
    let mut out: Vec<(String, Node)> = Vec::with_capacity(decls.len());
    let mut groups: BTreeMap<usize, [Option<Node>; 2]> = BTreeMap::new();

    for (name, val) in decls.drain(..) {
        if let Some(k) = parse_reg_idx(&name) {
            if let Some(&d) = live_reg_map.get(&k) {
                groups.entry(d / 2).or_insert([None, None])[d % 2] = Some(val);
            }
        } else {
            out.push((name, val));
        }
    }

    let mut next_w = 0usize;
    for (g, [b0, b1]) in groups {
        let combined = match (b0, b1) {
            (Some(e0), None) => Node::Calc(Box::new(Node::Sum(vec![
                Term {
                    sign: Sign::Pos,
                    node: reg_group_var(g),
                },
                Term {
                    sign: Sign::Neg,
                    node: mk_math("mod", vec![reg_group_var(g), Node::Int(256)]),
                },
                Term {
                    sign: Sign::Pos,
                    node: atom_for_mul(e0),
                },
            ]))),
            (None, Some(e1)) => Node::Calc(Box::new(Node::Sum(vec![
                Term {
                    sign: Sign::Pos,
                    node: mk_math("mod", vec![reg_group_var(g), Node::Int(256)]),
                },
                Term {
                    sign: Sign::Pos,
                    node: Node::Product(vec![atom_for_mul(e1), Node::Int(256)]),
                },
            ]))),
            (Some(e0), Some(e1)) => Node::Calc(Box::new(Node::Sum(vec![
                Term {
                    sign: Sign::Pos,
                    node: atom_for_mul(e0),
                },
                Term {
                    sign: Sign::Pos,
                    node: Node::Product(vec![atom_for_mul(e1), Node::Int(256)]),
                },
            ]))),
            (None, None) => unreachable!(),
        };
        let folded = crate::css::fold(combined);
        if matches!(folded, Node::Int(_)) {
            out.push((format!("--rg{g}"), folded));
        } else {
            let w_name = format!("--w{next_w}");
            next_w += 1;
            out.push((w_name.clone(), folded));
            out.push((
                format!("--rg{g}"),
                Node::Var {
                    name: w_name,
                    fallback: None,
                },
            ));
        }
    }
    *max_w = (*max_w).max(next_w);
    *decls = out;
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

const PC_BUCKET_SIZE: i64 = 32;
const PC_BUCKET_THRESHOLD: usize = 24;

/// Groups large flat `if(style(--_1pc: N): ...)` chains into 2-level
/// `style(--pc_hi: B)` buckets of 32 PCs each, cutting Blink's linear
/// `CSSIfParser` arm scan from O(P) to O(P/32 + 32).
///
/// `--pc_hi_r` is a registered `<integer>` (`inherits: false`) that evaluates
/// `round(down, calc(var(--_1pc) / 32))` once per recalc, and `--pc_hi` is an
/// unregistered copy `var(--pc_hi_r)` so every `style(--pc_hi: B)` check uses
/// Blink's raw 8-bit `memcmp` fast path.
pub(super) fn bucket_pc_dispatches(logic: &mut Doc, props_css: &mut String) {
    let mut did_bucket = false;
    for item in &mut logic.items {
        if let Item::Decl(decl) = item
            && bucket_pc_if_node(&mut decl.value)
        {
            did_bucket = true;
        }
    }
    if !did_bucket {
        return;
    }
    props_css.push_str(
        "@property --pc_hi_r { syntax: \"<integer>\"; initial-value: 0; inherits: true; }\n",
    );
    let hi_decls = crate::css::parse_doc(
        " --pc_hi_r: round(down, calc(var(--_1pc) / 32));\n --pc_hi: var(--pc_hi_r);\n",
    );
    logic.items.splice(0..0, hi_decls.items);
}

fn extract_pc_style_values(cond: &Node) -> Option<Vec<i64>> {
    match cond {
        Node::Style { prop, value } if prop == "--_1pc" => match value.as_ref() {
            Node::Int(n) if *n >= 0 => Some(vec![*n]),
            _ => None,
        },
        Node::Or(parts) if !parts.is_empty() => {
            let mut out = Vec::with_capacity(parts.len());
            for p in parts {
                match p {
                    Node::Style { prop, value } if prop == "--_1pc" => match value.as_ref() {
                        Node::Int(n) if *n >= 0 => out.push(*n),
                        _ => return None,
                    },
                    _ => return None,
                }
            }
            Some(out)
        }
        _ => None,
    }
}

fn make_pc_style_cond(pcs: Vec<i64>) -> Node {
    let mut nodes: Vec<Node> = pcs
        .into_iter()
        .map(|n| Node::Style {
            prop: "--_1pc".to_string(),
            value: Box::new(Node::Int(n)),
        })
        .collect();
    if nodes.len() == 1 {
        nodes.pop().unwrap()
    } else {
        Node::Or(nodes)
    }
}

fn bucket_pc_if_node(node: &mut Node) -> bool {
    let Node::If { arms, default } = node else {
        return false;
    };
    if !matches!(default.as_ref(), Node::Invalid) && node_size(default) > 10 {
        return false;
    }

    let mut pc_cond_count = 0usize;
    let mut non_pc_arms: Vec<Arm> = Vec::new();
    let mut buckets: BTreeMap<i64, Vec<Arm>> = BTreeMap::new();

    for arm in arms.iter() {
        if let Some(pcs) = extract_pc_style_values(&arm.cond) {
            pc_cond_count += pcs.len();
            let mut by_bucket: BTreeMap<i64, Vec<i64>> = BTreeMap::new();
            for pc in pcs {
                by_bucket.entry(pc / PC_BUCKET_SIZE).or_default().push(pc);
            }
            for (b, b_pcs) in by_bucket {
                buckets.entry(b).or_default().push(Arm {
                    cond: make_pc_style_cond(b_pcs),
                    value: arm.value.clone(),
                });
            }
        } else {
            non_pc_arms.push(arm.clone());
        }
    }

    if pc_cond_count < PC_BUCKET_THRESHOLD || buckets.len() < 2 {
        return false;
    }

    let bucket_arms: Vec<Arm> = buckets
        .into_iter()
        .map(|(b, b_arms)| Arm {
            cond: Node::Style {
                prop: "--pc_hi".to_string(),
                value: Box::new(Node::Int(b)),
            },
            value: Node::If {
                arms: b_arms,
                default: default.clone(),
            },
        })
        .collect();

    let bucketed = Node::If {
        arms: bucket_arms,
        default: default.clone(),
    };

    *node = if non_pc_arms.is_empty() {
        bucketed
    } else {
        Node::If {
            arms: non_pc_arms,
            default: Box::new(bucketed),
        }
    };
    true
}

/// Late-pass inlining of tiny `@function` helpers (`--mhalf`, `--mpar`,
/// `--mlo`, `--mhi`, `--lt`, `--ge`, `--eq`, `--ne`, `--eqz`, `--nez`,
/// `--eq1`) and lazy `--sel()` lowering, followed by pruning unused
/// `@function` rules in `support`.
///
/// Runs AFTER `fold_value_expressions`, `propagate_facts`, and
/// `eliminate_dead_decls` so existing folds and range analyses remain intact.
pub(super) fn inline_tiny_functions(logic: &mut Doc, support: &mut Doc, base_html: &str) {
    transform_doc_nodes(logic, &mut inline_node);
    transform_doc_nodes(support, &mut inline_node);
    prune_unused_support_functions(logic, support, base_html);
}

fn transform_doc_nodes(doc: &mut Doc, f: &mut impl FnMut(&mut Node)) {
    for item in &mut doc.items {
        transform_item_nodes(item, f);
    }
}

fn transform_item_nodes(item: &mut Item, f: &mut impl FnMut(&mut Node)) {
    match item {
        Item::Decl(decl) => f(&mut decl.value),
        Item::Rule(rule) => match &mut rule.body {
            Body::Decls(decls) => {
                for di in decls {
                    if let DeclItem::Decl(decl) = di {
                        f(&mut decl.value);
                    }
                }
            }
            Body::Nested(items) => {
                for sub in items {
                    transform_item_nodes(sub, f);
                }
            }
        },
        Item::Verbatim(_) => {}
    }
}

fn is_kb_var(node: &Node) -> bool {
    matches!(node, Node::Var { name, .. } if name == "--kb")
}

/// Preserves the blocking `Getchar` pattern `--sel(--ne(var(--kb), -1), ...)`
/// matched by `tests/blackbox-runner/src/runner/probe.rs::infer_getchar_pcs`.
fn is_getchar_sel_cond(cond: &Node) -> bool {
    matches!(
        cond,
        Node::Fn { name, args }
            if name == "--ne"
                && args.len() == 2
                && is_kb_var(&args[0])
                && matches!(args[1], Node::Int(-1))
    )
}

fn is_bool_expr(node: &Node) -> bool {
    match node {
        Node::Fn { name, .. } => matches!(
            name.as_str(),
            "--lt" | "--ge" | "--eq" | "--ne" | "--eqz" | "--nez" | "--eq1" | "--inrange"
        ),
        Node::MathFn { name, args } if name == "abs" && args.len() == 1 => {
            matches!(&args[0], Node::MathFn { name: inner, .. } if inner == "sign")
        }
        _ => false,
    }
}

fn is_cheap_branch(node: &Node) -> bool {
    match node {
        Node::Int(_) | Node::Ident(_) | Node::Str(_) | Node::Dim { .. } | Node::Hash(_) => true,
        Node::Var { fallback, .. } => fallback.as_deref().is_none_or(is_cheap_branch),
        Node::Calc(inner) | Node::Paren(inner) => is_cheap_branch(inner),
        Node::Div(a, b) => is_cheap_branch(a) && is_cheap_branch(b),
        Node::Sum(terms) => terms.iter().all(|t| is_cheap_branch(&t.node)),
        Node::Product(xs) | Node::List { items: xs, .. } => xs.iter().all(is_cheap_branch),
        Node::MathFn { args, .. } => args.iter().all(is_cheap_branch),
        Node::Fn { .. }
        | Node::If { .. }
        | Node::Style { .. }
        | Node::Or(_)
        | Node::Raw(_)
        | Node::Invalid => false,
    }
}

fn node_size(node: &Node) -> usize {
    match node {
        Node::Int(_)
        | Node::Ident(_)
        | Node::Str(_)
        | Node::Dim { .. }
        | Node::Hash(_)
        | Node::Raw(_)
        | Node::Invalid => 1,
        Node::Var { fallback, .. } => 1 + fallback.as_deref().map_or(0, node_size),
        Node::Calc(inner) | Node::Paren(inner) => 1 + node_size(inner),
        Node::Div(a, b) => 1 + node_size(a) + node_size(b),
        Node::Sum(terms) => 1 + terms.iter().map(|t| node_size(&t.node)).sum::<usize>(),
        Node::Product(xs) | Node::Or(xs) | Node::List { items: xs, .. } => {
            1 + xs.iter().map(node_size).sum::<usize>()
        }
        Node::MathFn { args, .. } | Node::Fn { args, .. } => {
            1 + args.iter().map(node_size).sum::<usize>()
        }
        Node::Style { value, .. } => 1 + node_size(value),
        Node::If { arms, default } => {
            1 + node_size(default)
                + arms
                    .iter()
                    .map(|a| node_size(&a.cond) + node_size(&a.value))
                    .sum::<usize>()
        }
    }
}

fn mk_diff(a: Node, b: Node) -> Node {
    Node::Calc(Box::new(Node::Sum(vec![
        Term {
            sign: Sign::Pos,
            node: a,
        },
        Term {
            sign: Sign::Neg,
            node: b,
        },
    ])))
}

fn mk_math(name: &str, args: Vec<Node>) -> Node {
    Node::MathFn {
        name: name.to_string(),
        args,
    }
}

fn inline_node(node: &mut Node) {
    // Preserve blocking Getchar `--sel(--ne(var(--kb), -1), ...)` for probe.rs.
    if let Node::Fn { name, args } = node
        && name == "--sel"
        && args.len() == 3
        && is_getchar_sel_cond(&args[0])
    {
        inline_node(&mut args[1]);
        inline_node(&mut args[2]);
        return;
    }

    let sel_cond_is_bool = matches!(
        node,
        Node::Fn { name, args } if name == "--sel" && args.len() == 3 && is_bool_expr(&args[0])
    );

    // Bottom-up: recurse into children first.
    match node {
        Node::Var {
            fallback: Some(fb), ..
        } => inline_node(fb),
        Node::Calc(inner) | Node::Paren(inner) | Node::Style { value: inner, .. } => {
            inline_node(inner)
        }
        Node::Div(a, b) => {
            inline_node(a);
            inline_node(b);
        }
        Node::Sum(terms) => {
            for t in terms {
                inline_node(&mut t.node);
            }
        }
        Node::Product(xs)
        | Node::Or(xs)
        | Node::List { items: xs, .. }
        | Node::MathFn { args: xs, .. }
        | Node::Fn { args: xs, .. } => {
            for x in xs {
                inline_node(x);
            }
        }
        Node::If { arms, default } => {
            for arm in arms {
                inline_node(&mut arm.cond);
                inline_node(&mut arm.value);
            }
            inline_node(default);
        }
        _ => {}
    }

    let Node::Fn { name, args } = node else {
        return;
    };

    let replacement = match (name.as_str(), args.len()) {
        ("--mhalf", 1) => {
            let x = std::mem::replace(&mut args[0], Node::Invalid);
            Some(mk_math(
                "round",
                vec![
                    Node::Ident("down".to_string()),
                    Node::Calc(Box::new(Node::Div(Box::new(x), Box::new(Node::Int(2))))),
                ],
            ))
        }
        ("--mpar", 1) => {
            let x = std::mem::replace(&mut args[0], Node::Invalid);
            Some(mk_math("mod", vec![x, Node::Int(2)]))
        }
        ("--mlo", 1) => {
            let x = std::mem::replace(&mut args[0], Node::Invalid);
            Some(mk_math("mod", vec![x, Node::Int(256)]))
        }
        ("--mhi", 1) => {
            let x = std::mem::replace(&mut args[0], Node::Invalid);
            Some(mk_math(
                "mod",
                vec![
                    mk_math(
                        "round",
                        vec![
                            Node::Ident("down".to_string()),
                            Node::Calc(Box::new(Node::Div(Box::new(x), Box::new(Node::Int(256))))),
                        ],
                    ),
                    Node::Int(256),
                ],
            ))
        }
        ("--lt", 2) => {
            let a = std::mem::replace(&mut args[0], Node::Invalid);
            let b = std::mem::replace(&mut args[1], Node::Invalid);
            let numer = Node::Paren(Box::new(Node::Sum(vec![
                Term {
                    sign: Sign::Pos,
                    node: Node::Int(1),
                },
                Term {
                    sign: Sign::Neg,
                    node: mk_math("sign", vec![mk_diff(a, b)]),
                },
            ])));
            Some(mk_math(
                "round",
                vec![
                    Node::Ident("down".to_string()),
                    Node::Calc(Box::new(Node::Div(Box::new(numer), Box::new(Node::Int(2))))),
                ],
            ))
        }
        ("--ge", 2) => {
            let a = std::mem::replace(&mut args[0], Node::Invalid);
            let b = std::mem::replace(&mut args[1], Node::Invalid);
            let numer = Node::Paren(Box::new(Node::Sum(vec![
                Term {
                    sign: Sign::Pos,
                    node: mk_math("sign", vec![mk_diff(a, b)]),
                },
                Term {
                    sign: Sign::Pos,
                    node: Node::Int(1),
                },
            ])));
            Some(mk_math(
                "round",
                vec![
                    Node::Ident("up".to_string()),
                    Node::Calc(Box::new(Node::Div(Box::new(numer), Box::new(Node::Int(2))))),
                ],
            ))
        }
        ("--eq", 2) => {
            let a = std::mem::replace(&mut args[0], Node::Invalid);
            let b = std::mem::replace(&mut args[1], Node::Invalid);
            let rd = mk_math(
                "round",
                vec![Node::Ident("down".to_string()), mk_diff(a, b)],
            );
            Some(Node::Calc(Box::new(Node::Sum(vec![
                Term {
                    sign: Sign::Pos,
                    node: Node::Int(1),
                },
                Term {
                    sign: Sign::Neg,
                    node: mk_math("abs", vec![mk_math("sign", vec![rd])]),
                },
            ]))))
        }
        ("--ne", 2) => {
            let a = std::mem::replace(&mut args[0], Node::Invalid);
            let b = std::mem::replace(&mut args[1], Node::Invalid);
            Some(mk_math("abs", vec![mk_math("sign", vec![mk_diff(a, b)])]))
        }
        ("--eqz", 1) => {
            let a = std::mem::replace(&mut args[0], Node::Invalid);
            Some(Node::Calc(Box::new(Node::Sum(vec![
                Term {
                    sign: Sign::Pos,
                    node: Node::Int(1),
                },
                Term {
                    sign: Sign::Neg,
                    node: mk_math("abs", vec![mk_math("sign", vec![a])]),
                },
            ]))))
        }
        ("--nez", 1) => {
            let a = std::mem::replace(&mut args[0], Node::Invalid);
            Some(mk_math("abs", vec![mk_math("sign", vec![a])]))
        }
        ("--eq1", 1) => {
            let a = std::mem::replace(&mut args[0], Node::Invalid);
            Some(Node::Calc(Box::new(Node::Sum(vec![
                Term {
                    sign: Sign::Pos,
                    node: Node::Int(1),
                },
                Term {
                    sign: Sign::Neg,
                    node: mk_math("abs", vec![mk_math("sign", vec![mk_diff(a, Node::Int(1))])]),
                },
            ]))))
        }
        ("--sel", 3) => {
            if let Node::Var {
                name: cond_var,
                fallback: None,
            } = &args[0]
            {
                let cond_var = cond_var.clone();
                let t = std::mem::replace(&mut args[1], Node::Invalid);
                let f = std::mem::replace(&mut args[2], Node::Invalid);
                Some(Node::If {
                    arms: vec![Arm {
                        cond: Node::Style {
                            prop: cond_var,
                            value: Box::new(Node::Int(0)),
                        },
                        value: f,
                    }],
                    default: Box::new(t),
                })
            } else if sel_cond_is_bool
                && is_cheap_branch(&args[1])
                && is_cheap_branch(&args[2])
                && node_size(&args[0]) <= 12
                && node_size(&args[1]) <= 8
                && node_size(&args[2]) <= 8
            {
                if matches!(args[2], Node::Int(0)) {
                    let c = std::mem::replace(&mut args[0], Node::Invalid);
                    let t = std::mem::replace(&mut args[1], Node::Invalid);
                    Some(Node::Calc(Box::new(Node::Product(vec![c, t]))))
                } else if matches!(args[1], Node::Int(0)) {
                    let c = std::mem::replace(&mut args[0], Node::Invalid);
                    let f = std::mem::replace(&mut args[2], Node::Invalid);
                    let one_minus_c = Node::Paren(Box::new(Node::Sum(vec![
                        Term {
                            sign: Sign::Pos,
                            node: Node::Int(1),
                        },
                        Term {
                            sign: Sign::Neg,
                            node: c,
                        },
                    ])));
                    Some(Node::Calc(Box::new(Node::Product(vec![one_minus_c, f]))))
                } else if matches!(args[2], Node::Int(_) | Node::Var { fallback: None, .. }) {
                    let c = std::mem::replace(&mut args[0], Node::Invalid);
                    let t = std::mem::replace(&mut args[1], Node::Invalid);
                    let f = std::mem::replace(&mut args[2], Node::Invalid);
                    let diff = Node::Paren(Box::new(Node::Sum(vec![
                        Term {
                            sign: Sign::Pos,
                            node: t,
                        },
                        Term {
                            sign: Sign::Neg,
                            node: f.clone(),
                        },
                    ])));
                    Some(Node::Calc(Box::new(Node::Sum(vec![
                        Term {
                            sign: Sign::Pos,
                            node: f,
                        },
                        Term {
                            sign: Sign::Pos,
                            node: Node::Product(vec![c, diff]),
                        },
                    ]))))
                } else {
                    None
                }
            } else {
                None
            }
        }
        _ => None,
    };

    if let Some(rep) = replacement {
        *node = rep;
    }
}

fn collect_fn_calls_in_node(node: &Node, out: &mut HashSet<String>) {
    match node {
        Node::Fn { name, args } => {
            out.insert(name.clone());
            for a in args {
                collect_fn_calls_in_node(a, out);
            }
        }
        Node::Var {
            fallback: Some(fb), ..
        } => collect_fn_calls_in_node(fb, out),
        Node::Calc(inner) | Node::Paren(inner) | Node::Style { value: inner, .. } => {
            collect_fn_calls_in_node(inner, out)
        }
        Node::Div(a, b) => {
            collect_fn_calls_in_node(a, out);
            collect_fn_calls_in_node(b, out);
        }
        Node::Sum(terms) => {
            for t in terms {
                collect_fn_calls_in_node(&t.node, out);
            }
        }
        Node::Product(xs)
        | Node::Or(xs)
        | Node::List { items: xs, .. }
        | Node::MathFn { args: xs, .. } => {
            for x in xs {
                collect_fn_calls_in_node(x, out);
            }
        }
        Node::If { arms, default } => {
            for arm in arms {
                collect_fn_calls_in_node(&arm.cond, out);
                collect_fn_calls_in_node(&arm.value, out);
            }
            collect_fn_calls_in_node(default, out);
        }
        _ => {}
    }
}

fn collect_fn_calls_in_item(item: &Item, out: &mut HashSet<String>) {
    match item {
        Item::Decl(decl) => collect_fn_calls_in_node(&decl.value, out),
        Item::Rule(rule) => match &rule.body {
            Body::Decls(decls) => {
                for di in decls {
                    if let DeclItem::Decl(decl) = di {
                        collect_fn_calls_in_node(&decl.value, out);
                    }
                }
            }
            Body::Nested(items) => {
                for sub in items {
                    collect_fn_calls_in_item(sub, out);
                }
            }
        },
        Item::Verbatim(_) => {}
    }
}

fn prune_unused_support_functions(logic: &Doc, support: &mut Doc, base_html: &str) {
    let mut base_calls = HashSet::new();
    for item in &logic.items {
        collect_fn_calls_in_item(item, &mut base_calls);
    }
    if base_calls.contains("--mload") {
        base_calls.insert("--read_m16".to_string());
    }
    // Keep any @function referenced by base.html static CSS (e.g. --hex).
    for name in ["--hex", "--i2char", "--cond_char"] {
        if base_html.contains(&format!("{name}(")) {
            base_calls.insert(name.to_string());
        }
    }

    loop {
        let mut called = base_calls.clone();
        for item in &support.items {
            collect_fn_calls_in_item(item, &mut called);
        }
        let before = support.items.len();
        support.items.retain(|item| match item {
            Item::Rule(rule) => match &rule.prelude {
                Prelude::Function(head) => called.contains(&head.name),
                _ => true,
            },
            _ => true,
        });
        if support.items.len() == before {
            break;
        }
    }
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
