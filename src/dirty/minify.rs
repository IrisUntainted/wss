use std::collections::{HashMap, HashSet};

use super::{SplitMix64, fisher_yates};
use crate::css::{
    Arm, Body, Decl, DeclItem, Doc, Item, Node, Prelude, count_custom_names, is_custom_name_cont,
    is_custom_name_start, rename_custom_names, scrub_verbatim, skip_css_comment, skip_css_string,
};
use crate::page::Page;

const RESERVED: &[&str] = &[
    "cop_a", "cop_a0", "cop_a1", "cop_a2", "cop_a3", "cop_b", "cop_b0", "cop_b1", "cop_b2",
    "cop_b3",
];

// =====================================================================
// minify (variable renaming + cosmetic cleanup)
// =====================================================================

pub fn minify(page: &mut Page, seed: u64) {
    rename_short(page, seed);
    for doc in page.style_docs_mut() {
        scrub_verbatim(doc, &strip_and_flatten_text);
    }
    sort_decls(page, seed);
}

fn rename_short(page: &mut Page, seed: u64) {
    let mut counts: HashMap<String, usize> = HashMap::new();
    for doc in page.style_docs() {
        count_custom_names(doc, &mut counts);
    }
    for s in page.text_and_scripts() {
        let mut i = 0;
        while let Some((a, b)) = next_raw_custom_name(s.as_bytes(), i) {
            *counts.entry(s[a..b].to_string()).or_insert(0) += 1;
            i = b;
        }
    }

    let reserved: HashSet<&str> = RESERVED.iter().copied().collect();
    let mut names: Vec<(String, usize)> = counts
        .into_iter()
        .filter(|(n, _)| !reserved.contains(n.as_str()) && !n.starts_with("__WSS_"))
        .collect();
    names.sort_by(|a, b| b.1.cmp(&a.1).then(a.0.cmp(&b.0)));

    let mut rng = SplitMix64::new(seed);
    let mut start = 0;
    while start < names.len() {
        let mut end = start + 1;
        while end < names.len() && names[end].1 == names[start].1 {
            end += 1;
        }
        fisher_yates(&mut names[start..end], &mut rng);
        start = end;
    }

    let mut counter = 0usize;
    let mut rename: HashMap<String, String> = HashMap::with_capacity(names.len());
    for (old, _) in names {
        let short = loop {
            let n = encode(counter);
            counter += 1;
            if !reserved.contains(n.as_str()) {
                break n;
            }
        };
        rename.insert(old, short);
    }

    for doc in page.style_docs_mut() {
        rename_custom_names(doc, &rename);
    }
    page.map_text_and_scripts(|s| rewrite_names_raw(s, &rename));
}

fn next_raw_custom_name(bytes: &[u8], mut i: usize) -> Option<(usize, usize)> {
    while i + 2 < bytes.len() {
        if bytes[i] == b'-' && bytes[i + 1] == b'-' && is_custom_name_start(bytes[i + 2]) {
            let start = i + 2;
            let mut j = start;
            while j < bytes.len() && is_custom_name_cont(bytes[j]) {
                j += 1;
            }
            return Some((start, j));
        }
        i += 1;
    }
    None
}

fn rewrite_names_raw(s: &str, rename: &HashMap<String, String>) -> String {
    let mut out = String::with_capacity(s.len());
    let (mut last, mut i) = (0, 0);
    while let Some((a, b)) = next_raw_custom_name(s.as_bytes(), i) {
        if let Some(new) = rename.get(&s[a..b]) {
            out.push_str(&s[last..a]);
            out.push_str(new);
            last = b;
        }
        i = b;
    }
    out.push_str(&s[last..]);
    out
}

fn strip_and_flatten_text(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    let bytes = s.as_bytes();
    let mut i = 0;
    let mut last_was_space = false;
    while i < bytes.len() {
        let b = bytes[i];
        if b == b'"' || b == b'\'' {
            let end = skip_css_string(bytes, i);
            out.push_str(&s[i..end]);
            i = end;
            last_was_space = false;
        } else if b == b'/' && bytes.get(i + 1) == Some(&b'*') {
            i = skip_css_comment(bytes, i);
        } else if matches!(b, b' ' | b'\t' | b'\n' | b'\r') {
            if !last_was_space {
                out.push(' ');
                last_was_space = true;
            }
            i += 1;
        } else {
            out.push(b as char);
            last_was_space = false;
            i += 1;
        }
    }
    out
}

// =====================================================================
// shuffle / decoy / split-pc passes (each operates on every Doc)
// =====================================================================

pub fn shuffle_arms_in_styles(page: &mut Page, seed: u64) {
    let mut rng = SplitMix64::new(seed);
    visit_page_exprs_mut(page, false, &mut |node| {
        if let Node::If { arms, .. } = node
            && mutually_exclusive_arms(arms).is_some()
        {
            fisher_yates(arms, &mut rng);
        }
    });
}

pub fn shuffle_commutative_ops(page: &mut Page, seed: u64) {
    let mut rng = SplitMix64::new(seed);
    visit_page_exprs_mut(page, false, &mut |node| match node {
        Node::Sum(terms) => fisher_yates(terms, &mut rng),
        Node::Product(xs) | Node::Or(xs) => fisher_yates(xs, &mut rng),
        Node::MathFn { name, args } if matches!(name.as_str(), "min" | "max" | "hypot") => {
            fisher_yates(args, &mut rng);
        }
        _ => {}
    });
}

pub fn shuffle_at_rule_order(page: &mut Page, seed: u64) {
    let mut rng = SplitMix64::new(seed);
    for doc in page.style_docs_mut() {
        permute_at_rules(&mut doc.items, &mut rng);
        for item in &mut doc.items {
            if let Item::Rule(r) = item
                && let Body::Nested(inner) = &mut r.body
            {
                permute_at_rules(inner, &mut rng);
            }
        }
    }
}

pub fn inject_var_fallbacks(page: &mut Page, seed: u64) {
    let mut registered: HashSet<String> = HashSet::new();
    for doc in page.style_docs() {
        for item in &doc.items {
            if let Item::Rule(r) = item
                && let Prelude::Property(name) = &r.prelude
                && let Some(stripped) = name.strip_prefix("--")
            {
                registered.insert(stripped.to_string());
            }
        }
    }
    let mut rng = SplitMix64::new(seed);
    visit_page_exprs_mut(page, true, &mut |node| {
        if let Node::Var {
            name,
            fallback: fallback @ None,
        } = node
            && registered.contains(name.strip_prefix("--").unwrap_or(name.as_str()))
        {
            let n = (rng.next_u64() as i64) & 0xFFFF;
            *fallback = Some(Box::new(Node::Int(n)));
        }
    });
}

pub fn inject_lut_decoy_arms(page: &mut Page, seed: u64) {
    let mut candidates: Vec<String> = Vec::new();
    for doc in page.style_docs() {
        collect_integer_var_candidates(doc, &mut candidates);
    }
    if candidates.is_empty() {
        return;
    }
    let mut rng = SplitMix64::new(seed);
    for doc in page.style_docs_mut() {
        for item in &mut doc.items {
            bake_in_item(item, &candidates, &mut rng);
        }
    }
}

pub fn split_pc_branches(page: &mut Page, seed: u64) {
    let mut rng = SplitMix64::new(seed);
    let mut counter: u32 = 0;
    for doc in page.style_docs_mut() {
        for item in &mut doc.items {
            split_pc_in_item(item, &mut counter, &mut rng);
        }
    }
}

pub fn minify_embedded_js(page: &mut Page) {
    for body in page.scripts_mut() {
        let mut out = String::with_capacity(body.len());
        minify_js_run(body, &mut out);
        *body = out;
    }
}

fn visit_page_exprs_mut(page: &mut Page, skip_property: bool, f: &mut impl FnMut(&mut Node)) {
    fn in_items(items: &mut [Item], skip_property: bool, f: &mut impl FnMut(&mut Node)) {
        for item in items {
            match item {
                Item::Decl(d) => visit_expr_post_mut(&mut d.value, f),
                Item::Rule(r) if !(skip_property && r.prelude.is_property()) => match &mut r.body {
                    Body::Decls(decls) => {
                        for di in decls {
                            if let DeclItem::Decl(d) = di {
                                visit_expr_post_mut(&mut d.value, f);
                            }
                        }
                    }
                    Body::Nested(inner) => in_items(inner, skip_property, f),
                },
                _ => {}
            }
        }
    }
    for doc in page.style_docs_mut() {
        in_items(&mut doc.items, skip_property, f);
    }
}

fn visit_expr_post_mut(node: &mut Node, f: &mut impl FnMut(&mut Node)) {
    match node {
        Node::Sum(terms) => terms
            .iter_mut()
            .for_each(|t| visit_expr_post_mut(&mut t.node, f)),
        Node::Product(xs) | Node::Or(xs) => {
            xs.iter_mut().for_each(|x| visit_expr_post_mut(x, f));
        }
        Node::MathFn { args, .. } | Node::Fn { args, .. } => {
            args.iter_mut().for_each(|a| visit_expr_post_mut(a, f));
        }
        Node::If { arms, default } => {
            for arm in arms {
                visit_expr_post_mut(&mut arm.cond, f);
                visit_expr_post_mut(&mut arm.value, f);
            }
            visit_expr_post_mut(default, f);
        }
        Node::Calc(inner)
        | Node::Paren(inner)
        | Node::Var {
            fallback: Some(inner),
            ..
        } => {
            visit_expr_post_mut(inner, f);
        }
        Node::Div(l, r) => {
            visit_expr_post_mut(l, f);
            visit_expr_post_mut(r, f);
        }
        _ => {}
    }
    f(node);
}

// =====================================================================
// reorder / shuffle_at_rule_order
// =====================================================================

fn reorder_matching<T, U>(
    items: &mut [T],
    mut extract: impl FnMut(&T) -> Option<U>,
    mut wrap: impl FnMut(U) -> T,
    arrange: impl FnOnce(&mut [U]),
) {
    let positions: Vec<usize> = items
        .iter()
        .enumerate()
        .filter_map(|(i, it)| extract(it).map(|_| i))
        .collect();
    if positions.len() < 2 {
        return;
    }
    let mut vals: Vec<U> = positions
        .iter()
        .filter_map(|&i| extract(&items[i]))
        .collect();
    arrange(&mut vals);
    for (i, v) in positions.into_iter().zip(vals) {
        items[i] = wrap(v);
    }
}

fn permute_at_rules(items: &mut [Item], rng: &mut SplitMix64) {
    reorder_matching(
        items,
        |it| {
            matches!(it, Item::Rule(r) if r.prelude.is_property() || r.prelude.is_function())
                .then(|| it.clone())
        },
        |x| x,
        |v| fisher_yates(v, rng),
    );
}

// =====================================================================
// inject_lut_decoy_arms
// =====================================================================

fn collect_integer_var_candidates(doc: &Doc, out: &mut Vec<String>) {
    for item in &doc.items {
        if let Item::Rule(r) = item
            && let Prelude::Property(name) = &r.prelude
            && let Some(stripped) = name.strip_prefix("--")
            && let Body::Decls(items) = &r.body
            && items.iter().any(|di| {
                matches!(
                    di,
                    DeclItem::Decl(d) if d.name == "syntax"
                        && matches!(d.value.string_contents(), Some("<integer>" | "<number>"))
                )
            })
        {
            out.push(stripped.to_string());
        }
    }
}

fn bake_in_item(item: &mut Item, candidates: &[String], rng: &mut SplitMix64) {
    let Item::Rule(r) = item else { return };
    let Prelude::Function(f) = &r.prelude else {
        return;
    };
    if f.returns.as_deref() != Some("<integer>") {
        return;
    }
    let Body::Decls(items) = &mut r.body else {
        return;
    };
    for di in items {
        if let DeclItem::Decl(d) = di
            && d.name == "result"
        {
            bake_into_result(&mut d.value, candidates, rng);
        }
    }
}

fn bake_into_result(node: &mut Node, candidates: &[String], rng: &mut SplitMix64) {
    let Node::If { arms, .. } = node else { return };
    if arms.is_empty() {
        return;
    }
    let Some(prop) = lut_key_prop(arms) else {
        return;
    };
    let decoy_count = (arms.len() / 4).clamp(2, 12);
    let mut used: HashSet<i64> = HashSet::new();
    for _ in 0..decoy_count {
        let mut idx = -(((rng.next_u64() % 1024) + 1) as i64);
        for _ in 0..16 {
            if used.insert(idx) {
                break;
            }
            idx -= 1;
        }
        let var_name = &candidates[(rng.next_u64() as usize) % candidates.len()];
        let decoy = Arm {
            cond: Node::Style {
                prop: prop.clone(),
                value: Box::new(Node::Int(idx)),
            },
            value: Node::Var {
                name: format!("--{var_name}"),
                fallback: None,
            },
        };
        let pos = (rng.next_u64() as usize) % (arms.len() + 1);
        arms.insert(pos, decoy);
    }
}

// =====================================================================
// split_pc_branches
// =====================================================================

fn split_pc_in_item(item: &mut Item, counter: &mut u32, rng: &mut SplitMix64) {
    if let Item::Rule(r) = item {
        match &mut r.body {
            Body::Decls(items) => split_pc_vec(
                items,
                |di| match di {
                    DeclItem::Decl(d) => Some(d),
                    _ => None,
                },
                DeclItem::Decl,
                DeclItem::Verbatim,
                counter,
                rng,
            ),
            Body::Nested(inner) => {
                split_pc_vec(
                    inner,
                    |it| match it {
                        Item::Decl(d) => Some(d),
                        _ => None,
                    },
                    Item::Decl,
                    Item::Verbatim,
                    counter,
                    rng,
                );
                for it in inner {
                    split_pc_in_item(it, counter, rng);
                }
            }
        }
    }
}

fn split_pc_vec<T>(
    items: &mut Vec<T>,
    extract: fn(&T) -> Option<&Decl>,
    wrap: fn(Decl) -> T,
    verbatim: fn(String) -> T,
    counter: &mut u32,
    rng: &mut SplitMix64,
) {
    let mut out = Vec::with_capacity(items.len() * 2);
    for it in items.drain(..) {
        if let Some(d) = extract(&it)
            && let Some((helpers, modified)) = try_split_pc_decl(d, counter, rng)
        {
            for h in helpers {
                out.push(wrap(h));
                out.push(verbatim(" ".to_string()));
            }
            out.push(wrap(modified));
            continue;
        }
        out.push(it);
    }
    *items = out;
}

fn try_split_pc_decl(
    d: &Decl,
    counter: &mut u32,
    rng: &mut SplitMix64,
) -> Option<(Vec<Decl>, Decl)> {
    let Node::If { arms, default } = &d.value else {
        return None;
    };
    if arms.len() < 3 {
        return None;
    }
    let prop = mutually_exclusive_arms(arms)?;
    if !matches!(prop.as_str(), "--pc" | "--_0pc" | "--_1pc" | "--_2pc") {
        return None;
    }
    let bucket_count = (2 + (rng.next_u64() as usize) % 3).min(arms.len());
    let mut chunks = chunk_arms(arms, bucket_count, rng);
    if chunks.len() < 2 {
        return None;
    }
    let first_chunk = chunks.remove(0);
    let mut tail_default = (**default).clone();
    let mut helpers_rev = Vec::with_capacity(chunks.len());
    for chunk in chunks.into_iter().rev() {
        let helper_name = format!("--__{}", *counter);
        *counter += 1;
        helpers_rev.push(Decl::new(
            helper_name.clone(),
            Node::If {
                arms: chunk,
                default: Box::new(tail_default),
            },
        ));
        tail_default = Node::Var {
            name: helper_name,
            fallback: None,
        };
    }
    helpers_rev.reverse();
    let modified = Decl {
        value: Node::If {
            arms: first_chunk,
            default: Box::new(tail_default),
        },
        ..d.clone()
    };
    Some((helpers_rev, modified))
}

fn chunk_arms(arms: &[Arm], bucket_count: usize, rng: &mut SplitMix64) -> Vec<Vec<Arm>> {
    if arms.len() < bucket_count || bucket_count < 2 {
        return vec![arms.to_vec()];
    }
    let mut splits: Vec<usize> = Vec::with_capacity(bucket_count - 1);
    let mut taken: HashSet<usize> = HashSet::new();
    while splits.len() < bucket_count - 1 {
        let p = 1 + ((rng.next_u64() as usize) % (arms.len() - 1));
        if taken.insert(p) {
            splits.push(p);
        }
    }
    splits.sort_unstable();
    let mut chunks = Vec::with_capacity(bucket_count);
    let mut start = 0;
    for end in splits {
        chunks.push(arms[start..end].to_vec());
        start = end;
    }
    chunks.push(arms[start..].to_vec());
    chunks
}

// =====================================================================
// minify_embedded_js
// =====================================================================

fn minify_js_run(s: &str, out: &mut String) {
    let bytes = s.as_bytes();
    let mut i = 0;
    let mut last_sig: u8 = b'\n';
    while i < bytes.len() {
        let b = bytes[i];
        if b == b'"' || b == b'\'' || b == b'`' {
            let end = skip_js_string(bytes, i);
            out.push_str(&s[i..end]);
            last_sig = b;
            i = end;
            continue;
        }
        if b == b'/' && i + 1 < bytes.len() {
            if bytes[i + 1] == b'/' {
                while i < bytes.len() && bytes[i] != b'\n' {
                    i += 1;
                }
                continue;
            }
            if bytes[i + 1] == b'*' {
                i = skip_css_comment(bytes, i);
                continue;
            }
            if b"(,=;:!&|?+-*/%<>^~[{\n".contains(&last_sig) {
                let end = skip_js_regex(bytes, i);
                out.push_str(&s[i..end]);
                last_sig = b')';
                i = end;
                continue;
            }
        }
        if matches!(b, b' ' | b'\t' | b'\r') {
            if !matches!(out.as_bytes().last().copied(), Some(b' ' | b'\n') | None) {
                out.push(' ');
            }
        } else if b == b'\n' {
            out.truncate(out.trim_end_matches(' ').len());
            if !out.ends_with('\n') {
                out.push('\n');
            }
        } else {
            out.push(b as char);
            last_sig = b;
        }
        i += 1;
    }
}

fn skip_js_string(bytes: &[u8], start: usize) -> usize {
    let quote = bytes[start];
    let mut i = start + 1;
    while i < bytes.len() {
        let b = bytes[i];
        if b == b'\\' && i + 1 < bytes.len() {
            i += 2;
        } else if quote == b'`' && b == b'$' && bytes.get(i + 1) == Some(&b'{') {
            i += 2;
            let mut depth = 1;
            while i < bytes.len() && depth > 0 {
                match bytes[i] {
                    b'"' | b'\'' | b'`' => i = skip_js_string(bytes, i),
                    b'{' => {
                        depth += 1;
                        i += 1;
                    }
                    b'}' => {
                        depth -= 1;
                        i += 1;
                    }
                    _ => i += 1,
                }
            }
        } else if b == quote {
            return i + 1;
        } else {
            i += 1;
        }
    }
    bytes.len()
}

fn skip_js_regex(bytes: &[u8], start: usize) -> usize {
    let mut i = start + 1;
    let mut in_class = false;
    while i < bytes.len() {
        match bytes[i] {
            b'\\' if i + 1 < bytes.len() => i += 2,
            b'[' => {
                in_class = true;
                i += 1;
            }
            b']' if in_class => {
                in_class = false;
                i += 1;
            }
            b'/' if !in_class => {
                i += 1;
                while i < bytes.len() && bytes[i].is_ascii_alphabetic() {
                    i += 1;
                }
                return i;
            }
            b'\n' => return i,
            _ => i += 1,
        }
    }
    i
}

// =====================================================================
// shared helpers
// =====================================================================

fn lut_key_prop(arms: &[Arm]) -> Option<String> {
    let mut prop: Option<String> = None;
    for arm in arms {
        for (p, _) in collect_style_terms(&arm.cond) {
            match &prop {
                None => prop = Some(p),
                Some(prev) if *prev == p => {}
                _ => return None,
            }
        }
    }
    prop
}

fn collect_style_terms(node: &Node) -> Vec<(String, String)> {
    match node {
        Node::Style { prop, value } => vec![(prop.clone(), value.to_css())],
        Node::Or(conds) => {
            let mut out = Vec::new();
            for c in conds {
                let inner = collect_style_terms(c);
                if inner.is_empty() {
                    return Vec::new();
                }
                out.extend(inner);
            }
            out
        }
        _ => Vec::new(),
    }
}

fn mutually_exclusive_arms(arms: &[Arm]) -> Option<String> {
    let mut prop: Option<String> = None;
    let mut seen: HashSet<String> = HashSet::new();
    for arm in arms {
        let styles = collect_style_terms(&arm.cond);
        if styles.is_empty() {
            return None;
        }
        for (p, v) in styles {
            match &prop {
                None => prop = Some(p),
                Some(prev) if *prev == p => {}
                _ => return None,
            }
            if !seen.insert(v) {
                return None;
            }
        }
    }
    prop
}

// =====================================================================
// minify sort_decls
// =====================================================================

fn sort_decls(page: &mut Page, seed: u64) {
    let mut rng = SplitMix64::new(seed ^ 0xA5A5_5A5A_DEAD_BEEF);
    for doc in page.style_docs_mut() {
        sort_rules_in_items(&mut doc.items, &mut rng);
    }
}

fn sort_rules_in_items(items: &mut [Item], rng: &mut SplitMix64) {
    for item in items {
        if let Item::Rule(r) = item {
            let randomize = r.prelude.is_property();
            match &mut r.body {
                Body::Decls(decls) => reorder_matching(
                    decls,
                    |di| match di {
                        DeclItem::Decl(d) => Some(d.clone()),
                        _ => None,
                    },
                    DeclItem::Decl,
                    |v| {
                        if randomize {
                            fisher_yates(v, rng);
                        } else {
                            v.sort_by(|a, b| a.name.cmp(&b.name));
                        }
                    },
                ),
                Body::Nested(nested) => {
                    let mut start = 0;
                    while start < nested.len() {
                        let end = nested[start..]
                            .iter()
                            .position(|it| matches!(it, Item::Rule(_)))
                            .map_or(nested.len(), |p| start + p);
                        reorder_matching(
                            &mut nested[start..end],
                            |it| match it {
                                Item::Decl(d) => Some(d.clone()),
                                _ => None,
                            },
                            Item::Decl,
                            |v| v.sort_by(|a, b| a.name.cmp(&b.name)),
                        );
                        start = end + 1;
                    }
                    sort_rules_in_items(nested, rng);
                }
            }
        }
    }
}

fn encode(mut n: usize) -> String {
    const ALPHA: &[u8] = b"abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ";
    let mut buf = Vec::new();
    n += 1;
    while n > 0 {
        n -= 1;
        buf.push(ALPHA[n % ALPHA.len()]);
        n /= ALPHA.len();
    }
    buf.reverse();
    String::from_utf8(buf).unwrap()
}

// =====================================================================
// tests
// =====================================================================

#[cfg(test)]
mod tests {
    use super::*;

    fn run(html: &str, mut f: impl FnMut(&mut Page)) -> String {
        let mut page = Page::from_html(html);
        f(&mut page);
        page.print()
    }

    #[test]
    fn encode_short_names() {
        for (i, want) in [
            (0, "a"),
            (25, "z"),
            (26, "A"),
            (51, "Z"),
            (52, "aa"),
            (53, "ab"),
            (52 + 51, "aZ"),
            (52 + 52, "ba"),
        ] {
            assert_eq!(encode(i), want);
        }
    }

    #[test]
    fn minify_renames_sorts_and_strips() {
        let out = run(
            "<style>:root{--cop_a:1;--m0000:2;--m0000-x:3;--m0001:var(--m0000);}</style>",
            |p| minify(p, 0),
        );
        assert!(out.contains("--cop_a") && !out.contains("--m0000") && out.contains("--a"));

        let out = run(
            "<style>:root{--rare:1;--hot:var(--hot);--hot2:var(--hot);}</style>",
            |p| minify(p, 0),
        );
        assert!(out.contains("--a:") && out.contains("var(--a)"));

        let out = run("<style>:root{--z:1;--a:2;--m:3;}</style>", |p| minify(p, 0));
        let body = &out[out.find('{').unwrap()..out.find('}').unwrap()];
        let (pa, pb, pc) = (
            body.find("--a:").unwrap(),
            body.find("--b:").unwrap(),
            body.find("--c:").unwrap(),
        );
        assert!(pa < pb && pb < pc, "expected sorted: {body}");

        assert!(
            run("<style>:root{--__WSS_KEEP_X__: 1;--foo:2;}</style>", |p| {
                minify(p, 0)
            })
            .contains("--__WSS_KEEP_X__")
        );

        let out = run(
            "<style>:root{--myprop: 1;}</style><script>const v = getComputedStyle(e).getPropertyValue('--myprop');</script>",
            |p| minify(p, 0),
        );
        assert!(!out.contains("--myprop"));
        let new_name = out
            .split("--")
            .nth(1)
            .and_then(|s| s.split(|c: char| !c.is_ascii_alphanumeric()).next())
            .unwrap();
        assert!(out.matches(&format!("--{new_name}")).count() >= 2);

        let out = run(
            "<style>:root{--foo: 1;}</style><div style=\"counter-reset: ind-foo var(--foo); width: 10px;\">x</div>",
            |p| minify(p, 0),
        );
        assert!(!out.contains("--foo"));

        assert!(
            !run(
                "<style>/* gone */:root{--x: 1;/* also gone */}</style>",
                |p| minify(p, 0)
            )
            .contains("gone")
        );
        assert!(
            run(
                "<style>:root{--label: \"/* not a comment */\";}</style>",
                |p| minify(p, 0)
            )
            .contains("/* not a comment */")
        );

        let out = run("<style>:root  {\n    --x:    1;\n}</style>", |p| {
            minify(p, 0)
        });
        assert!(!out.contains("  ") && !out.contains('\n'));
    }

    #[test]
    fn shuffle_and_injection_passes() {
        let css = "<style>.a { --x: if(style(--p: 1): 1; style(--p: 2): 2; style(--p: 3): 3; style(--p: 4): 4; else: 0); }</style>";
        assert_eq!(
            run(css, |p| shuffle_arms_in_styles(p, 42)),
            run(css, |p| shuffle_arms_in_styles(p, 42))
        );

        let css = "<style>.a { --x: if(style(--p: 1): 1; style(--p: 2): 2; style(--p: 3): 3; style(--p: 4): 4; style(--p: 5): 5; style(--p: 6): 6; else: 0); }</style>";
        assert_ne!(
            run(css, |p| shuffle_arms_in_styles(p, 1)),
            run(css, |p| shuffle_arms_in_styles(p, 999))
        );

        let out = run(
            "<style>.a { --x: if(style(--p: 1): 10; style(--p: 2): 20; style(--p: 3): 30; else: 0); }</style>",
            |p| shuffle_arms_in_styles(p, 7),
        );
        for e in [
            "style(--p: 1): 10",
            "style(--p: 2): 20",
            "style(--p: 3): 30",
        ] {
            assert!(out.contains(e), "missing {e} in {out}");
        }

        let out = run("<style>.a { --x: calc(11 + 22 + 33 + 44); }</style>", |p| {
            shuffle_commutative_ops(p, 5)
        });
        for n in ["11", "22", "33", "44"] {
            assert!(out.contains(n), "lost {n}");
        }

        let out = run(
            "<style>@property --a { syntax: \"<integer>\"; initial-value: 0; inherits: true; }@property --b { syntax: \"<integer>\"; initial-value: 0; inherits: true; }@property --c { syntax: \"<integer>\"; initial-value: 0; inherits: true; }</style>",
            |p| shuffle_at_rule_order(p, 11),
        );
        for n in ["--a", "--b", "--c"] {
            assert!(out.contains(n));
        }

        let out = run(
            "<style>@property --reg { syntax: \"<integer>\"; initial-value: 0; inherits: true; }.x { --y: var(--reg); --z: var(--unreg); }</style>",
            |p| inject_var_fallbacks(p, 3),
        );
        assert!(out.contains("var(--reg, ") && out.contains("var(--unreg);"));

        let arms = (0..16)
            .map(|i| format!("style(--_1pc: {i}): {i};"))
            .collect::<Vec<_>>()
            .join(" ");
        let css = format!(
            "<style>@property --src {{ syntax: \"<integer>\"; initial-value: 0; inherits: true; }}@function --lut() returns <integer> {{ result: if({arms} else: 0); }}</style>"
        );
        assert!(
            run(&css, |p| inject_lut_decoy_arms(p, 17))
                .matches("style(--_1pc:")
                .count()
                > 16
        );

        assert!(
            !run(
                "<style>.x { --pc: if(style(--pc: 0): 1; style(--pc: 1): 2; else: 0); }</style>",
                |p| split_pc_branches(p, 5)
            )
            .contains("--__")
        );
        assert!(run("<style>.x { --pc: if(style(--pc: 0): 0; style(--pc: 1): 1; style(--pc: 2): 2; style(--pc: 3): 3; style(--pc: 4): 4; else: -1); }</style>", |p| split_pc_branches(p, 1)).contains("--__"));
    }

    #[test]
    fn minify_js_cases() {
        let out = run(
            "<script>\n  let   x   =   1;\n  let   y   =   2;\n</script>",
            minify_embedded_js,
        );
        assert!(!out.contains("   ") && out.contains("let x = 1;"));
        assert!(
            run(
                "<script>const s = '  spaced  string  ';</script>",
                minify_embedded_js
            )
            .contains("'  spaced  string  '")
        );
        let out = run(
            "<script>// kill me\nvar x = 1; /* and me */ var y = 2;</script>",
            minify_embedded_js,
        );
        assert!(!out.contains("kill me") && !out.contains("and me"));
    }

    #[test]
    fn full_pipeline_chain_runs_each_pass_once() {
        let html = "<style>@property --pc { syntax: \"<integer>\"; initial-value: 0; inherits: true; }.x { --pc: if(style(--pc: 0): 0; style(--pc: 1): 1; style(--pc: 2): 2; style(--pc: 3): 3; else: -1); --y: calc(1 + 2 + 3); }</style><script>const v = '--pc';</script>";
        let mut page = Page::from_html(html);
        split_pc_branches(&mut page, 1);
        shuffle_arms_in_styles(&mut page, 2);
        shuffle_commutative_ops(&mut page, 3);
        shuffle_at_rule_order(&mut page, 4);
        inject_var_fallbacks(&mut page, 5);
        minify(&mut page, 6);
        minify_embedded_js(&mut page);
        let out = page.print();
        assert!(out.contains("<style>") && out.contains("</style>"));
        assert!(out.contains("<script>") && out.contains("</script>"));
    }
}
