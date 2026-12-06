use std::collections::{HashMap, HashSet};

use super::Node;

#[derive(Clone, Debug, PartialEq)]
pub struct Doc {
    pub items: Vec<Item>,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Item {
    /// Whitespace, comments, or text the parser does not model.
    Verbatim(String),
    Rule(Rule),
    Decl(Decl),
}

#[derive(Clone, Debug, PartialEq)]
pub struct Rule {
    pub prelude: Prelude,
    /// Whitespace between the prelude and `{`.
    pub head_pad: String,
    pub open_pad: String,
    pub body: Body,
    pub close_pad: String,
}

/// What a rule applies to: the text before its `{`.
#[derive(Clone, Debug, PartialEq)]
pub enum Prelude {
    /// A selector list (`.clk`, `0%, 100%`), kept as text.
    Selector(String),
    /// `@property --name`
    Property(String),
    /// `@function --name(--p <type>, ...) returns <type>`
    Function(FunctionHead),
    /// `@keyframes name`
    Keyframes(String),
    /// `@container <condition>`
    Container(Node),
    /// Any other at-rule, e.g. `@media (max-width: 720px)`.
    AtRule { name: String, prelude: String },
}

#[derive(Clone, Debug, PartialEq)]
pub struct FunctionHead {
    pub name: String,
    pub params: Vec<Param>,
    /// The `returns` type, e.g. `<integer>`.
    pub returns: Option<String>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Param {
    pub name: String,
    /// The parameter type, e.g. `<number>`.
    pub syntax: Option<String>,
}

impl Prelude {
    pub fn is_property(&self) -> bool {
        matches!(self, Prelude::Property(_))
    }

    pub fn is_function(&self) -> bool {
        matches!(self, Prelude::Function(_))
    }

    pub fn is_keyframes(&self) -> bool {
        matches!(self, Prelude::Keyframes(_))
    }

    pub fn to_css(&self) -> String {
        let mut out = String::new();
        print_prelude(self, &mut out);
        out
    }
}

#[derive(Clone, Debug, PartialEq)]
pub enum Body {
    Decls(Vec<DeclItem>),
    Nested(Vec<Item>),
}

#[derive(Clone, Debug, PartialEq)]
pub enum DeclItem {
    /// Whitespace, comments, or text the parser does not model.
    Verbatim(String),
    Decl(Decl),
}

#[derive(Clone, Debug, PartialEq)]
pub struct Decl {
    pub name: String,
    pub value: Node,
    pub important: bool,
}

impl Decl {
    pub fn new(name: String, value: Node) -> Self {
        Self {
            name,
            value,
            important: false,
        }
    }
}

// =====================================================================
// Parser
// =====================================================================

pub fn parse_doc(input: &str) -> Doc {
    let mut p = DocParser::new(input);
    let items = p.parse_items_to_end();
    Doc { items }
}

struct DocParser<'a> {
    input: &'a str,
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> DocParser<'a> {
    fn new(input: &'a str) -> Self {
        Self {
            input,
            bytes: input.as_bytes(),
            pos: 0,
        }
    }

    /// Parse items until end of input. Used both for the top-level
    /// document and for nested rule bodies (`@keyframes`, `@container`).
    fn parse_items_to_end(&mut self) -> Vec<Item> {
        let mut items: Vec<Item> = Vec::new();
        let mut verbatim_start = self.pos;
        // Where the next rule's head would start: just past the last
        // top-level `;` or `}`.
        let mut head_start = self.pos;
        let mut depth: i32 = 0;
        while self.pos < self.bytes.len() {
            match self.bytes[self.pos] {
                // Skip over a quoted string literal so it doesn't confuse
                // brace-matching.
                b'"' | b'\'' => {
                    self.pos = super::parse::skip_css_string(self.bytes, self.pos);
                    continue;
                }
                b'(' => depth += 1,
                b')' => depth -= 1,
                b';' if depth == 0 => head_start = self.pos + 1,
                b'}' => head_start = self.pos + 1,
                _ => {}
            }
            if self.bytes[self.pos] == b'{' {
                let pre_text = &self.input[verbatim_start..head_start];
                push_text_as_items(pre_text, &mut items);
                let (trivia, head) = split_leading_trivia(&self.input[head_start..self.pos]);
                if !trivia.is_empty() {
                    items.push(Item::Verbatim(trivia.to_string()));
                }
                let head_end = head.trim_end_matches(is_css_space).len();
                let prelude = parse_prelude(&head[..head_end]);
                self.pos += 1; // consume `{`
                let (open_pad, body, close_pad) = self.parse_rule_body(&prelude);
                items.push(Item::Rule(Rule {
                    prelude,
                    head_pad: head[head_end..].to_string(),
                    open_pad,
                    body,
                    close_pad,
                }));
                verbatim_start = self.pos;
                head_start = self.pos;
                depth = 0;
                continue;
            }
            self.pos += 1;
        }
        let tail = &self.input[verbatim_start..self.pos];
        push_text_as_items(tail, &mut items);
        items
    }

    fn parse_rule_body(&mut self, prelude: &Prelude) -> (String, Body, String) {
        // Find matching `}` while respecting nested braces and string
        // literals.
        let body_start = self.pos;
        let mut depth: i32 = 1;
        let mut i = self.pos;
        while i < self.bytes.len() {
            match self.bytes[i] {
                b'"' | b'\'' => {
                    i = super::parse::skip_css_string(self.bytes, i);
                    continue;
                }
                b'{' => depth += 1,
                b'}' => {
                    depth -= 1;
                    if depth == 0 {
                        break;
                    }
                }
                _ => {}
            }
            i += 1;
        }
        let body_end = i;
        // Skip past the closing `}` (if present).
        self.pos = body_end + if body_end < self.bytes.len() { 1 } else { 0 };

        let body_text = &self.input[body_start..body_end];
        let (open_pad, inner, close_pad) = trim_pads(body_text);
        let body = classify_body(prelude, inner);
        (open_pad.to_string(), body, close_pad.to_string())
    }
}

fn push_text_as_items(text: &str, out: &mut Vec<Item>) {
    if text.is_empty() {
        return;
    }
    if any_unquoted(text, |b, _| b == b'{' || b == b'}') {
        out.push(Item::Verbatim(text.to_string()));
        return;
    }
    for di in parse_decl_items(text) {
        match di {
            DeclItem::Verbatim(s) => out.push(Item::Verbatim(s)),
            DeclItem::Decl(d) => out.push(Item::Decl(d)),
        }
    }
}

fn is_css_space(c: char) -> bool {
    matches!(c, ' ' | '\t' | '\n' | '\r')
}

fn split_leading_trivia(s: &str) -> (&str, &str) {
    let bytes = s.as_bytes();
    let mut i = 0;
    loop {
        let rest = &s[i..];
        let ws = rest.len() - rest.trim_start_matches(is_css_space).len();
        if ws > 0 {
            i += ws;
        } else if rest.starts_with("/*") {
            i = skip_css_comment(bytes, i);
        } else {
            return s.split_at(i);
        }
    }
}

pub(crate) fn skip_css_comment(bytes: &[u8], start: usize) -> usize {
    let mut i = start + 2;
    while i + 1 < bytes.len() && !(bytes[i] == b'*' && bytes[i + 1] == b'/') {
        i += 1;
    }
    (i + 2).min(bytes.len())
}

fn trim_pads(s: &str) -> (&str, &str, &str) {
    let leading_end = s.len() - s.trim_start_matches(is_css_space).len();
    let trailing_start = s.trim_end_matches(is_css_space).len();
    if trailing_start < leading_end {
        // All whitespace.
        return (s, "", "");
    }
    (
        &s[..leading_end],
        &s[leading_end..trailing_start],
        &s[trailing_start..],
    )
}

fn parse_prelude(text: &str) -> Prelude {
    let Some(rest) = text.strip_prefix('@') else {
        return Prelude::Selector(text.to_string());
    };
    let name_end = rest
        .bytes()
        .position(|b| !is_custom_name_cont(b))
        .unwrap_or(rest.len());
    let (name, prelude) = (&rest[..name_end], rest[name_end..].trim());
    let is_name = |s: &str| !s.is_empty() && s.bytes().all(is_custom_name_cont);
    match name {
        "property" if prelude.starts_with("--") && is_name(prelude) => {
            return Prelude::Property(prelude.to_string());
        }
        "keyframes" if is_name(prelude) => return Prelude::Keyframes(prelude.to_string()),
        "function" => {
            if let Some(head) = parse_function_head(prelude) {
                return Prelude::Function(head);
            }
        }
        "container" if !prelude.is_empty() => {
            return Prelude::Container(super::parse(prelude));
        }
        _ => {}
    }
    Prelude::AtRule {
        name: name.to_string(),
        prelude: prelude.to_string(),
    }
}

/// `--name(--a <number>, --b) returns <integer>`
fn parse_function_head(s: &str) -> Option<FunctionHead> {
    let open = s.find('(')?;
    let close = open + s[open..].find(')')?;
    let name = s[..open].trim();
    if !name.starts_with("--") || !name.bytes().all(is_custom_name_cont) {
        return None;
    }
    let params_text = s[open + 1..close].trim();
    let params = if params_text.is_empty() {
        Vec::new()
    } else {
        params_text
            .split(',')
            .map(|p| {
                let mut words = p.split_whitespace();
                let name = words.next().filter(|n| n.starts_with("--"))?;
                let syntax = words.next().map(str::to_string);
                // Defaults (`--a <number>: 0`) are not modeled.
                if words.next().is_some() || name.contains(':') {
                    return None;
                }
                Some(Param {
                    name: name.to_string(),
                    syntax,
                })
            })
            .collect::<Option<Vec<_>>>()?
    };
    let tail = s[close + 1..].trim();
    let returns = if tail.is_empty() {
        None
    } else {
        let ty = tail.strip_prefix("returns")?.trim();
        if ty.is_empty() || ty.contains(char::is_whitespace) {
            return None;
        }
        Some(ty.to_string())
    };
    Some(FunctionHead {
        name: name.to_string(),
        params,
        returns,
    })
}

fn classify_body(prelude: &Prelude, inner: &str) -> Body {
    if matches!(prelude, Prelude::Keyframes(_) | Prelude::Container(_))
        || any_unquoted(inner, |b, depth| b == b'{' && depth == 0)
    {
        return Body::Nested(DocParser::new(inner).parse_items_to_end());
    }
    Body::Decls(parse_decl_items(inner))
}

/// Whether `pred` holds for some byte of `s` outside string literals,
/// given the paren depth before it.
fn any_unquoted(s: &str, mut pred: impl FnMut(u8, i32) -> bool) -> bool {
    let bytes = s.as_bytes();
    let mut depth: i32 = 0;
    let mut i = 0;
    while i < bytes.len() {
        let b = bytes[i];
        if b == b'"' || b == b'\'' {
            i = super::parse::skip_css_string(bytes, i);
            continue;
        }
        if pred(b, depth) {
            return true;
        }
        match b {
            b'(' => depth += 1,
            b')' => depth -= 1,
            _ => {}
        }
        i += 1;
    }
    false
}

fn parse_decl_items(inner: &str) -> Vec<DeclItem> {
    let bytes = inner.as_bytes();
    let mut items: Vec<DeclItem> = Vec::new();
    let mut i = 0;
    while i < bytes.len() {
        // Leading whitespace and comments stay verbatim.
        let (trivia, _) = split_leading_trivia(&inner[i..]);
        if !trivia.is_empty() {
            items.push(DeclItem::Verbatim(trivia.to_string()));
            i += trivia.len();
        }
        if i >= bytes.len() {
            break;
        }
        let decl_start = i;
        let mut depth: i32 = 0;
        while i < bytes.len() {
            match bytes[i] {
                b'(' => depth += 1,
                b')' => depth -= 1,
                b';' if depth == 0 => {
                    i += 1; // include the `;`
                    break;
                }
                b'"' | b'\'' => {
                    i = super::parse::skip_css_string(bytes, i);
                    continue;
                }
                _ => {}
            }
            i += 1;
        }
        // Trailing whitespace before the end of a final, `;`-less
        // declaration is left for the next round.
        let decl_text = inner[decl_start..i].trim_end_matches(is_css_space);
        i = decl_start + decl_text.len();
        match parse_decl(decl_text) {
            Some(decl) => items.push(DeclItem::Decl(decl)),
            None => items.push(DeclItem::Verbatim(decl_text.to_string())),
        }
    }
    items
}

fn parse_decl(slice: &str) -> Option<Decl> {
    let trimmed = slice.strip_suffix(';').unwrap_or(slice);
    let colon = find_decl_colon(trimmed)?;
    let name = trimmed[..colon].trim();
    if name.is_empty() || !name.bytes().all(is_custom_name_cont) {
        return None;
    }
    let value_str = trimmed[colon + 1..].trim();
    let (value_str, important) = match value_str.strip_suffix("!important") {
        Some(v) => (v.trim_end(), true),
        None => (value_str, false),
    };
    Some(Decl {
        name: name.to_string(),
        value: super::parse(value_str),
        important,
    })
}

fn find_decl_colon(s: &str) -> Option<usize> {
    let bytes = s.as_bytes();
    let mut depth: i32 = 0;
    for (i, &b) in bytes.iter().enumerate() {
        match b {
            b'(' => depth += 1,
            b')' => depth -= 1,
            b':' if depth == 0 => {
                // Skip `::` pseudo-element prefix.
                if bytes.get(i + 1) == Some(&b':') {
                    continue;
                }
                return Some(i);
            }
            _ => {}
        }
    }
    None
}

// =====================================================================
// Printer
// =====================================================================

pub fn print_doc(doc: &Doc) -> String {
    let mut out = String::new();
    print_items(&doc.items, &mut out);
    out
}

fn print_decl(d: &Decl, out: &mut String) {
    out.push_str(&d.name);
    out.push_str(": ");
    out.push_str(&d.value.to_css());
    if d.important {
        out.push_str(" !important");
    }
    out.push(';');
}

fn print_items(items: &[Item], out: &mut String) {
    for item in items {
        match item {
            Item::Verbatim(s) => out.push_str(s),
            Item::Rule(r) => print_rule(r, out),
            Item::Decl(d) => print_decl(d, out),
        }
    }
}

fn print_prelude(prelude: &Prelude, out: &mut String) {
    let at_rule = |out: &mut String, name: &str, prelude: &str| {
        out.push('@');
        out.push_str(name);
        if !prelude.is_empty() {
            out.push(' ');
            out.push_str(prelude);
        }
    };
    match prelude {
        Prelude::Selector(s) => out.push_str(s),
        Prelude::Property(name) => at_rule(out, "property", name),
        Prelude::Keyframes(name) => at_rule(out, "keyframes", name),
        Prelude::Container(cond) => at_rule(out, "container", &cond.to_css()),
        Prelude::AtRule { name, prelude } => at_rule(out, name, prelude),
        Prelude::Function(f) => {
            out.push_str("@function ");
            out.push_str(&f.name);
            out.push('(');
            for (i, p) in f.params.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                out.push_str(&p.name);
                if let Some(syntax) = &p.syntax {
                    out.push(' ');
                    out.push_str(syntax);
                }
            }
            out.push(')');
            if let Some(ty) = &f.returns {
                out.push_str(" returns ");
                out.push_str(ty);
            }
        }
    }
}

fn print_rule(r: &Rule, out: &mut String) {
    print_prelude(&r.prelude, out);
    out.push_str(&r.head_pad);
    out.push('{');
    out.push_str(&r.open_pad);
    match &r.body {
        Body::Decls(items) => {
            for di in items {
                match di {
                    DeclItem::Verbatim(s) => out.push_str(s),
                    DeclItem::Decl(d) => print_decl(d, out),
                }
            }
        }
        Body::Nested(items) => print_items(items, out),
    }
    out.push_str(&r.close_pad);
    out.push('}');
}

// =====================================================================
// Reference counting + DCE
// =====================================================================

macro_rules! visit_node_impl {
    ($vis:vis fn $name:ident $(, $mut_kw:tt)?) => {
        $vis fn $name(node: & $($mut_kw)? Node, visit: &mut impl FnMut(& $($mut_kw)? Node)) {
            visit(node);
            match node {
                Node::Int(_)
                | Node::Raw(_)
                | Node::Invalid
                | Node::Ident(_)
                | Node::Str(_)
                | Node::Dim { .. }
                | Node::Hash(_)
                | Node::Var { fallback: None, .. } => {}
                Node::Style { value, .. }
                | Node::Calc(value)
                | Node::Paren(value)
                | Node::Var { fallback: Some(value), .. } => $name(value, visit),
                Node::List { items: xs, .. }
                | Node::MathFn { args: xs, .. }
                | Node::Fn { args: xs, .. }
                | Node::Product(xs)
                | Node::Or(xs) => {
                    for x in xs {
                        $name(x, visit);
                    }
                }
                Node::Sum(terms) => {
                    for t in terms {
                        $name(& $($mut_kw)? t.node, visit);
                    }
                }
                Node::Div(l, r) => {
                    $name(l, visit);
                    $name(r, visit);
                }
                Node::If { arms, default } => {
                    for arm in arms {
                        $name(& $($mut_kw)? arm.cond, visit);
                        $name(& $($mut_kw)? arm.value, visit);
                    }
                    $name(default, visit);
                }
            }
        }
    };
}

visit_node_impl!(fn visit_value);
visit_node_impl!(pub(super) fn visit_value_mut, mut);

pub fn count_refs(doc: &Doc) -> HashMap<String, usize> {
    let mut counts = HashMap::new();
    walk_items_with(&doc.items, false, &mut |name_or_text, node| match node {
        Some(v) => walk_value(v, &mut counts),
        None => count_refs_in_text(name_or_text, &mut counts),
    });
    counts
}

fn walk_items_with(
    items: &[Item],
    decl_verbatim: bool,
    visit: &mut impl FnMut(&str, Option<&Node>),
) {
    for item in items {
        match item {
            Item::Verbatim(s) => visit(s, None),
            Item::Decl(d) => visit(&d.name, Some(&d.value)),
            Item::Rule(r) => {
                if let Prelude::Container(cond) = &r.prelude {
                    visit("", Some(cond));
                }
                match &r.body {
                    Body::Decls(decls) => {
                        for di in decls {
                            match di {
                                DeclItem::Decl(d) => visit(&d.name, Some(&d.value)),
                                DeclItem::Verbatim(s) if decl_verbatim => visit(s, None),
                                DeclItem::Verbatim(_) => {}
                            }
                        }
                    }
                    Body::Nested(nested) => walk_items_with(nested, decl_verbatim, visit),
                }
            }
        }
    }
}

fn walk_value(node: &Node, counts: &mut HashMap<String, usize>) {
    visit_value(node, &mut |n| match n {
        Node::Var { name, .. } | Node::Style { prop: name, .. } => bump_ref(counts, name),
        Node::Raw(s) => count_refs_in_text(s, counts),
        _ => {}
    });
}

fn bump_ref(counts: &mut HashMap<String, usize>, full_name: &str) {
    let stripped = full_name.strip_prefix("--").unwrap_or(full_name);
    *counts.entry(stripped.to_string()).or_insert(0) += 1;
}

pub fn dce(doc: &mut Doc, seed_refs: &HashMap<String, usize>) -> usize {
    let mut total = 0;
    loop {
        let mut refs = count_refs(doc);
        for (k, v) in seed_refs {
            *refs.entry(k.clone()).or_insert(0) += v;
        }
        let dropped = retain_decls(&mut doc.items, true, &mut |d| {
            d.name
                .strip_prefix("--")
                .is_none_or(|k| refs.get(k).copied().unwrap_or(0) > 0)
        });
        if dropped == 0 {
            return total;
        }
        total += dropped;
    }
}

fn retain_decls(
    items: &mut Vec<Item>,
    skip_scoped: bool,
    keep: &mut impl FnMut(&Decl) -> bool,
) -> usize {
    let before = items.len();
    items.retain(|item| !matches!(item, Item::Decl(d) if !keep(d)));
    let mut dropped = before - items.len();
    for item in items {
        if let Item::Rule(r) = item {
            let scoped = skip_scoped && (r.prelude.is_function() || r.prelude.is_property());
            match &mut r.body {
                Body::Decls(decls) if !scoped => {
                    let b = decls.len();
                    decls.retain(|di| !matches!(di, DeclItem::Decl(d) if !keep(d)));
                    dropped += b - decls.len();
                }
                Body::Nested(inner) => dropped += retain_decls(inner, skip_scoped, keep),
                _ => {}
            }
        }
    }
    dropped
}

pub fn count_refs_in_text(s: &str, counts: &mut HashMap<String, usize>) {
    scan_text_for(s, b"var(", b',', b')', counts);
    scan_text_for(s, b"style(", b':', b':', counts);
}

pub fn fold_doc(doc: &mut Doc) {
    super::opt::rewrite_items(&mut doc.items, None, &mut |_, value| super::fold(value));
}

// =====================================================================
// Single-use inlining
// =====================================================================

pub fn inline_single_use(doc: &mut Doc, seed_refs: &HashMap<String, usize>) -> usize {
    let (var_refs, text_refs) = count_var_and_text_refs(doc);
    let mut total_refs = var_refs.clone();
    for (k, v) in text_refs {
        *total_refs.entry(k).or_insert(0) += v;
    }
    for (k, v) in seed_refs {
        *total_refs.entry(k.clone()).or_insert(0) += v;
    }

    let mut candidates = HashMap::new();
    collect_inline_candidates(&doc.items, &total_refs, &var_refs, &mut candidates);
    let names: HashSet<String> = candidates.keys().cloned().collect();
    candidates.retain(|_, v| !value_references_any(v, &names));
    if candidates.is_empty() {
        return 0;
    }

    let mut substituted = HashSet::new();
    substitute_in_items(&mut doc.items, &candidates, &mut substituted);
    retain_decls(&mut doc.items, false, &mut |d| {
        !substituted.contains(d.name.strip_prefix("--").unwrap_or(&d.name))
    });
    substituted.len()
}

fn count_var_and_text_refs(doc: &Doc) -> (HashMap<String, usize>, HashMap<String, usize>) {
    let (mut var_refs, mut text_refs) = (HashMap::new(), HashMap::new());
    walk_items_with(&doc.items, true, &mut |name_or_text, node| match node {
        None => count_refs_in_text(name_or_text, &mut text_refs),
        Some(v) if name_or_text.starts_with("--") => visit_value(v, &mut |n| match n {
            Node::Var { name, .. } => bump_ref(&mut var_refs, name),
            Node::Style { prop, .. } => bump_ref(&mut text_refs, prop),
            Node::Raw(s) => count_refs_in_text(s, &mut text_refs),
            _ => {}
        }),
        Some(v) => walk_value(v, &mut text_refs),
    });
    (var_refs, text_refs)
}

fn collect_inline_candidates(
    items: &[Item],
    total_refs: &HashMap<String, usize>,
    var_refs: &HashMap<String, usize>,
    candidates: &mut HashMap<String, Node>,
) {
    let consider = |d: &Decl, candidates: &mut HashMap<String, Node>| {
        if let Some(key) = d.name.strip_prefix("--")
            && total_refs.get(key).copied() == Some(1)
            && var_refs.get(key).copied() == Some(1)
            && !matches!(&d.value, Node::Var { fallback: None, .. })
        {
            candidates.insert(key.to_string(), d.value.clone());
        }
    };
    for item in items {
        match item {
            Item::Decl(d) => consider(d, candidates),
            Item::Rule(r)
                if !(r.prelude.is_function()
                    || r.prelude.is_property()
                    || r.prelude.is_keyframes()) =>
            {
                match &r.body {
                    Body::Decls(decls) => {
                        for di in decls {
                            if let DeclItem::Decl(d) = di {
                                consider(d, candidates);
                            }
                        }
                    }
                    Body::Nested(inner) => {
                        collect_inline_candidates(inner, total_refs, var_refs, candidates);
                    }
                }
            }
            _ => {}
        }
    }
}

fn value_references_any(node: &Node, names: &HashSet<String>) -> bool {
    let mut found = false;
    visit_value(node, &mut |n| {
        if let Node::Var { name, .. } = n {
            found |= names.contains(name.strip_prefix("--").unwrap_or(name));
        }
    });
    found
}

fn substitute_in_items(
    items: &mut [Item],
    candidates: &HashMap<String, Node>,
    substituted: &mut HashSet<String>,
) {
    for item in items {
        match item {
            Item::Decl(d) => substitute_in_node(&mut d.value, candidates, substituted),
            Item::Rule(r) if !r.prelude.is_property() => match &mut r.body {
                Body::Decls(decls) => {
                    for di in decls {
                        if let DeclItem::Decl(d) = di {
                            substitute_in_node(&mut d.value, candidates, substituted);
                        }
                    }
                }
                Body::Nested(inner) => substitute_in_items(inner, candidates, substituted),
            },
            _ => {}
        }
    }
}

fn substitute_in_node(
    node: &mut Node,
    candidates: &HashMap<String, Node>,
    substituted: &mut HashSet<String>,
) {
    match node {
        Node::Var { name, fallback } => {
            if let Some(fb) = fallback {
                substitute_in_node(fb, candidates, substituted);
            }
            let stripped = name.strip_prefix("--").unwrap_or(name);
            if let Some(value) = candidates.get(stripped) {
                substituted.insert(stripped.to_string());
                *node = value.clone();
            }
        }
        Node::Calc(x) | Node::Paren(x) => substitute_in_node(x, candidates, substituted),
        Node::MathFn { args: xs, .. }
        | Node::Fn { args: xs, .. }
        | Node::Product(xs)
        | Node::Or(xs)
        | Node::List { items: xs, .. } => {
            for x in xs {
                substitute_in_node(x, candidates, substituted);
            }
        }
        Node::Sum(terms) => {
            for t in terms {
                substitute_in_node(&mut t.node, candidates, substituted);
            }
        }
        Node::Div(l, r) => {
            substitute_in_node(l, candidates, substituted);
            substitute_in_node(r, candidates, substituted);
        }
        Node::If { arms, default } => {
            for arm in arms {
                substitute_in_node(&mut arm.cond, candidates, substituted);
                substitute_in_node(&mut arm.value, candidates, substituted);
            }
            substitute_in_node(default, candidates, substituted);
        }
        // A `style()` query compares against its value as written.
        Node::Style { .. }
        | Node::Int(_)
        | Node::Raw(_)
        | Node::Invalid
        | Node::Ident(_)
        | Node::Str(_)
        | Node::Dim { .. }
        | Node::Hash(_) => {}
    }
}

pub fn count_custom_names(doc: &Doc, counts: &mut HashMap<String, usize>) {
    count_custom_in_items(&doc.items, counts);
}

pub fn rename_custom_names(doc: &mut Doc, rename: &HashMap<String, String>) {
    rename_in_items(&mut doc.items, rename);
}

pub fn scrub_verbatim(doc: &mut Doc, transform: &impl Fn(&str) -> String) {
    scrub_in_items(&mut doc.items, transform);
}

fn scrub_in_items(items: &mut [Item], transform: &impl Fn(&str) -> String) {
    for item in items {
        match item {
            Item::Verbatim(s) => *s = transform(s),
            Item::Decl(_) => {}
            Item::Rule(r) => {
                if let Prelude::Selector(s) | Prelude::AtRule { prelude: s, .. } = &mut r.prelude {
                    *s = transform(s);
                }
                r.head_pad = transform(&r.head_pad);
                r.open_pad = transform(&r.open_pad);
                match &mut r.body {
                    Body::Decls(decls) => {
                        for di in decls {
                            if let DeclItem::Verbatim(s) = di {
                                *s = transform(s);
                            }
                        }
                    }
                    Body::Nested(nested) => scrub_in_items(nested, transform),
                }
                r.close_pad = transform(&r.close_pad);
            }
        }
    }
}

fn count_custom_in_items(items: &[Item], counts: &mut HashMap<String, usize>) {
    let count_decl = |d: &Decl, counts: &mut HashMap<String, usize>| {
        bump_custom(counts, &d.name);
        visit_value(&d.value, &mut |n| match n {
            Node::Raw(s) => {
                let mut i = 0;
                while let Some((a, b)) = next_custom_token(s.as_bytes(), i) {
                    *counts.entry(s[a..b].to_string()).or_insert(0) += 1;
                    i = b;
                }
            }
            Node::Var { name, .. }
            | Node::Style { prop: name, .. }
            | Node::MathFn { name, .. }
            | Node::Fn { name, .. }
            | Node::Ident(name) => bump_custom(counts, name),
            _ => {}
        });
    };
    let count_text = |s: &str, counts: &mut HashMap<String, usize>| {
        let mut i = 0;
        while let Some((a, b)) = next_custom_token(s.as_bytes(), i) {
            *counts.entry(s[a..b].to_string()).or_insert(0) += 1;
            i = b;
        }
    };
    for item in items {
        match item {
            Item::Verbatim(s) => count_text(s, counts),
            Item::Decl(d) => count_decl(d, counts),
            Item::Rule(r) => {
                match &r.prelude {
                    Prelude::Selector(s) | Prelude::AtRule { prelude: s, .. } => {
                        count_text(s, counts);
                    }
                    Prelude::Property(n) | Prelude::Keyframes(n) => bump_custom(counts, n),
                    Prelude::Function(f) => {
                        bump_custom(counts, &f.name);
                        for p in &f.params {
                            bump_custom(counts, &p.name);
                        }
                    }
                    Prelude::Container(cond) => {
                        let d = Decl::new(String::new(), cond.clone());
                        count_decl(&d, counts);
                    }
                }
                match &r.body {
                    Body::Decls(decls) => {
                        for di in decls {
                            match di {
                                DeclItem::Verbatim(s) => count_text(s, counts),
                                DeclItem::Decl(d) => count_decl(d, counts),
                            }
                        }
                    }
                    Body::Nested(nested) => count_custom_in_items(nested, counts),
                }
            }
        }
    }
}

fn bump_custom(counts: &mut HashMap<String, usize>, full_name: &str) {
    if let Some(stripped) = full_name.strip_prefix("--")
        && stripped
            .as_bytes()
            .first()
            .copied()
            .is_some_and(is_custom_name_start)
    {
        *counts.entry(stripped.to_string()).or_insert(0) += 1;
    }
}

fn rename_in_items(items: &mut [Item], rename: &HashMap<String, String>) {
    let rename_val = |v: &mut Node| {
        visit_value_mut(v, &mut |n| match n {
            Node::Raw(s) => *s = rewrite_custom_in_text(s, rename),
            Node::Var { name, .. }
            | Node::Style { prop: name, .. }
            | Node::MathFn { name, .. }
            | Node::Fn { name, .. }
            | Node::Ident(name) => rename_full_name(name, rename),
            _ => {}
        });
    };
    for item in items {
        match item {
            Item::Verbatim(s) => *s = rewrite_custom_in_text(s, rename),
            Item::Decl(d) => {
                rename_full_name(&mut d.name, rename);
                rename_val(&mut d.value);
            }
            Item::Rule(r) => {
                match &mut r.prelude {
                    Prelude::Selector(s) | Prelude::AtRule { prelude: s, .. } => {
                        *s = rewrite_custom_in_text(s, rename);
                    }
                    Prelude::Property(n) | Prelude::Keyframes(n) => rename_full_name(n, rename),
                    Prelude::Function(f) => {
                        rename_full_name(&mut f.name, rename);
                        for p in &mut f.params {
                            rename_full_name(&mut p.name, rename);
                        }
                    }
                    Prelude::Container(cond) => rename_val(cond),
                }
                match &mut r.body {
                    Body::Decls(decls) => {
                        for di in decls {
                            match di {
                                DeclItem::Verbatim(s) => *s = rewrite_custom_in_text(s, rename),
                                DeclItem::Decl(d) => {
                                    rename_full_name(&mut d.name, rename);
                                    rename_val(&mut d.value);
                                }
                            }
                        }
                    }
                    Body::Nested(nested) => rename_in_items(nested, rename),
                }
            }
        }
    }
}

fn rename_full_name(full_name: &mut String, rename: &HashMap<String, String>) {
    if let Some(stripped) = full_name.strip_prefix("--")
        && let Some(new) = rename.get(stripped)
    {
        *full_name = format!("--{new}");
    }
}

fn next_custom_token(bytes: &[u8], mut i: usize) -> Option<(usize, usize)> {
    while i < bytes.len() {
        let b = bytes[i];
        if b == b'"' || b == b'\'' {
            i = super::parse::skip_css_string(bytes, i);
        } else if b == b'/' && bytes.get(i + 1) == Some(&b'*') {
            i = skip_css_comment(bytes, i);
        } else if b == b'-'
            && i + 2 < bytes.len()
            && bytes[i + 1] == b'-'
            && is_custom_name_start(bytes[i + 2])
        {
            let start = i + 2;
            let mut j = start;
            while j < bytes.len() && is_custom_name_cont(bytes[j]) {
                j += 1;
            }
            return Some((start, j));
        } else {
            i += 1;
        }
    }
    None
}

fn rewrite_custom_in_text(s: &str, rename: &HashMap<String, String>) -> String {
    let mut out = String::with_capacity(s.len());
    let (mut last, mut i) = (0, 0);
    while let Some((a, b)) = next_custom_token(s.as_bytes(), i) {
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

pub(crate) fn is_custom_name_start(b: u8) -> bool {
    b.is_ascii_alphabetic() || b == b'_'
}

pub(crate) fn is_custom_name_cont(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_' || b == b'-'
}

fn scan_text_for(
    buf: &str,
    prefix: &[u8],
    end_a: u8,
    end_b: u8,
    counts: &mut HashMap<String, usize>,
) {
    let bytes = buf.as_bytes();
    let plen = prefix.len();
    let mut i = 0;
    while i + plen < bytes.len() {
        if &bytes[i..i + plen] == prefix {
            let start = i + plen;
            let mut j = start;
            while j < bytes.len() && is_custom_name_cont(bytes[j]) {
                j += 1;
            }
            if j > start
                && bytes.get(j).is_some_and(|&b| b == end_a || b == end_b)
                && let Some(stripped) = buf[start..j].strip_prefix("--")
            {
                *counts.entry(stripped.to_string()).or_insert(0) += 1;
            }
            i = j;
        } else {
            i += 1;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn rule_at(doc: &Doc, i: usize) -> &Rule {
        let Item::Rule(r) = &doc.items[i] else {
            panic!("expected rule at {i}: {:?}", doc.items);
        };
        r
    }

    fn decls_of(r: &Rule) -> &[DeclItem] {
        let Body::Decls(items) = &r.body else {
            panic!("expected decls");
        };
        items
    }

    #[track_caller]
    fn roundtrip(input: &str) {
        assert_eq!(print_doc(&parse_doc(input)), input);
    }

    fn fold_buffer(input: &str) -> String {
        let mut doc = parse_doc(input);
        fold_doc(&mut doc);
        print_doc(&doc)
    }

    #[test]
    fn parses_simple_selector_with_decls() {
        let doc = parse_doc(".foo { --a: 1; --b: 2; }");
        assert_eq!(doc.items.len(), 1);
        let r = rule_at(&doc, 0);
        assert_eq!(r.prelude, Prelude::Selector(".foo".into()));
        assert_eq!(r.head_pad, " ");
        let decls: Vec<_> = decls_of(r)
            .iter()
            .filter_map(|d| match d {
                DeclItem::Decl(d) => Some(d),
                _ => None,
            })
            .collect();
        assert_eq!(
            (decls.len(), decls[0].name.as_str(), decls[1].name.as_str()),
            (2, "--a", "--b")
        );
    }

    #[test]
    fn roundtrips_fragments() {
        for input in [
            ".foo { --a: 1; --b: 2; }",
            "@property --x { syntax: \"<integer>\"; initial-value: 0; inherits: true; }",
            "@function --eqz(--a <number>) returns <integer> { result: --eq(var(--a), 0); }",
            "@keyframes anim { 0%, 100% { --x: 0; } 50% { --x: 1; } }",
            "@container style(--c: 1) { .foo { --x: 1; } }",
            ".a { --x: 1; }\n.b { --y: 2; }\n",
            ".foo { color: #fff; }",
            "@property --pc { syntax: \"<integer>\"; initial-value: 0; inherits: true; }\n\
             @function --eqz(--a <number>) returns <integer> { result: --eq(var(--a), 0); }\n\
             @keyframes store { 0%, 100% { --_2pc: var(--_0pc); --_2r0: var(--_0r0); } }\n\
             .clk { --pc: 0; --r0: var(--_1r0); --cs_sp: if(style(--pcg0: 1): calc(var(--_1cs_sp) + 1); else: var(--_1cs_sp)); }",
            "@function --csmerge(--idx <number>, --prev <number>) returns <integer> { result: --m16(calc(var(--a) + 1), calc(var(--b) + 2)); }",
            ".clk { --cs000: if(style(--cswdp0: 1): --csmerge(0, var(--_1cs000)); else: var(--_1cs000)); }",
            "@keyframes store {\n  0%, 100% {\n    --_2pc: var(--_0pc);\n    --_2r0: var(--_0r0); --_2r1: var(--_0r1); --_2r2: var(--_0r2);\n    --_2g0_0: var(--_0g0_0); --_2g0_1: var(--_0g0_1); --_2g0_2: var(--_0g0_2); --_2g0_3: var(--_0g0_3);\n  }\n}",
            "@function --csmerge(--idx <number>, --prev <number>) returns <integer> { result: --m16(calc(if(style(--pcg0: 1): 0; else: 1)), calc(if(style(--pcg0: 1): 1; else: 0))); }",
            ".a { /* hi */ --x: 1; }",
            "/* top */ .a { --x: 1; }",
            ".a { --x: 1; /* between */ --y: 2; }",
        ] {
            roundtrip(input);
        }
    }

    #[test]
    fn value_parses_through_to_css_node() {
        let doc = parse_doc(".foo { --x: calc(var(--a) + 1); }");
        let DeclItem::Decl(d) = decls_of(rule_at(&doc, 0))
            .iter()
            .find(|d| matches!(d, DeclItem::Decl(_)))
            .unwrap()
        else {
            unreachable!()
        };
        assert!(matches!(d.value, Node::Calc(_)));
    }

    #[test]
    fn fold_preserves_style_cond_value() {
        let value = "if(style(--cswdp0: 1): --csmerge(0, var(--_1cs000)); else: var(--_1cs000))";
        assert_eq!(
            super::super::fold(super::super::parse(value)).to_css(),
            value
        );
    }

    #[test]
    fn count_refs_sees_fallback_in_multi_decl_line() {
        let doc = parse_doc(".clk { --_1g0_0: var(--_2g0_0, 68); --_1g0_1: var(--_2g0_1, 51); }");
        let counts = count_refs(&doc);
        assert_eq!(counts.get("_2g0_0").copied(), Some(1), "counts: {counts:?}");
        assert_eq!(counts.get("_2g0_1").copied(), Some(1));
    }

    #[test]
    fn inline_single_use_cases() {
        let mut doc = parse_doc(
            ".clk { --csv6: if(style(--_1pc: 2102): var(--_1r14); else: 0); --consumer: --eq(var(--csv6), 7); }",
        );
        assert_eq!(inline_single_use(&mut doc, &HashMap::new()), 1);
        let printed = print_doc(&doc);
        assert!(!printed.contains("--csv6:"), "decl not removed: {printed}");
        assert!(
            printed
                .contains("--consumer: --eq(if(style(--_1pc: 2102): var(--_1r14); else: 0), 7);")
        );

        for input in [
            ".clk { --r7: var(--_1r7); --consumer: var(--r7); }",
            "@keyframes execute { 0%,100% { --_0x: calc(var(--y) + 1); } } @keyframes store { 0%,100% { --_2x: var(--_0x); } }",
            ".clk { --csi0: if(style(--p: 1): 1; else: 0); --consumer: if(style(--csi0: 1): 5; else: 9); }",
        ] {
            let mut doc = parse_doc(input);
            assert_eq!(inline_single_use(&mut doc, &HashMap::new()), 0, "{input}");
        }
        assert!(
            print_doc(&parse_doc(
                ".clk { --r7: var(--_1r7); --consumer: var(--r7); }"
            ))
            .contains("--r7: var(--_1r7);")
        );

        let mut doc =
            parse_doc(".clk { --x: if(style(--p: 1): 1; else: 0); --y: --eq(var(--x), 0); }");
        let ext = HashMap::from([("x".to_string(), 1)]);
        assert_eq!(inline_single_use(&mut doc, &ext), 0);

        let mut doc =
            parse_doc(".m { --mv-0: 8px 8px red; box-shadow: var(--mv-0), 0 0 transparent; }");
        assert_eq!(inline_single_use(&mut doc, &HashMap::new()), 0);
        assert_eq!(count_refs(&doc).get("mv-0"), Some(&1));
    }

    #[test]
    fn dce_keeps_decls_referenced_from_other_buffer_via_seed() {
        let mut doc_a = parse_doc("@keyframes store { 0%, 100% { --_2g0_0: var(--_0g0_0); } }");
        let doc_b = parse_doc(".clk { --_1g0_0: var(--_2g0_0, 0); }");
        let mut refs = count_refs(&doc_a);
        for (k, v) in count_refs(&doc_b) {
            *refs.entry(k).or_insert(0) += v;
        }
        *refs.entry("_1g0_0".into()).or_insert(0) += 1;
        *refs.entry("_0g0_0".into()).or_insert(0) += 1;
        assert_eq!(dce(&mut doc_a, &refs), 0);
        assert!(print_doc(&doc_a).contains("--_2g0_0:"));
    }

    #[test]
    fn property_value_simplifies_through_to_css_fold() {
        let mut doc = parse_doc(".foo { --x: calc(var(--a) + 0); }");
        if let Item::Rule(r) = &mut doc.items[0]
            && let Body::Decls(items) = &mut r.body
        {
            for di in items {
                if let DeclItem::Decl(d) = di {
                    d.value = super::super::fold(d.value.clone());
                }
            }
        }
        assert!(print_doc(&doc).contains("--x: var(--a);"));
    }

    #[test]
    fn fold_doc_cases() {
        for (input, expected) in [
            (".foo { color: red; }\n", ".foo { color: red; }\n"),
            (" --r12: calc(var(--x) + 0);\n", " --r12: var(--x);\n"),
            (
                ".clk { --pc: if(style(--p: 1): --eq1(1); else: 0); }",
                ".clk { --pc: if(style(--p: 1): 1; else: 0); }",
            ),
            (
                ".btn:hover { color: red; }\n",
                ".btn:hover { color: red; }\n",
            ),
            (
                "@function --csmerge() { result: calc(var(--x) * 0 + var(--y)); }",
                "@function --csmerge() { result: var(--y); }",
            ),
            ("  color: #ff0000;\n", "  color: #ff0000;\n"),
            (".x { --x: --eq(2, 2); }", ".x { --x: 1; }"),
        ] {
            assert_eq!(fold_buffer(input), expected, "input: {input}");
        }
    }

    #[test]
    fn parses_preludes() {
        let doc = parse_doc(
            "@property --x { syntax: \"<integer>\"; }\n\
             @function --sel(--c <integer>, --t) returns <number> { result: 0; }\n\
             @keyframes store { 0%, 100% { --a: 1; } }\n\
             @container style(--clk: 3) { .m { --b: 1; } }\n\
             @media (max-width: 720px) { .m { --b: 1; } }",
        );
        assert_eq!(rule_at(&doc, 0).prelude, Prelude::Property("--x".into()));
        assert_eq!(
            rule_at(&doc, 2).prelude,
            Prelude::Function(FunctionHead {
                name: "--sel".into(),
                params: vec![
                    Param {
                        name: "--c".into(),
                        syntax: Some("<integer>".into())
                    },
                    Param {
                        name: "--t".into(),
                        syntax: None
                    },
                ],
                returns: Some("<number>".into()),
            })
        );
        assert_eq!(rule_at(&doc, 4).prelude, Prelude::Keyframes("store".into()));
        let Prelude::Container(Node::Style { prop, .. }) = &rule_at(&doc, 6).prelude else {
            panic!("expected a style() container query");
        };
        assert_eq!(prop, "--clk");
        assert!(matches!(
            &rule_at(&doc, 8).prelude,
            Prelude::AtRule { name, prelude } if name == "media" && prelude == "(max-width: 720px)"
        ));
    }

    #[test]
    fn parses_final_decl_important_and_braces_in_strings() {
        let doc = parse_doc("@keyframes r { 0% { --rng0: 0 } }");
        let Body::Nested(stages) = &rule_at(&doc, 0).body else {
            panic!("expected keyframe stages");
        };
        let Item::Rule(stage) = &stages[0] else {
            panic!("expected a stage");
        };
        assert!(matches!(decls_of(stage), [DeclItem::Decl(d)] if d.name == "--rng0"));
        assert_eq!(print_doc(&doc), "@keyframes r { 0% { --rng0: 0; } }");

        let input = ".a { /* hi */ animation-play-state: paused, paused !important; }";
        let doc = parse_doc(input);
        let items = decls_of(rule_at(&doc, 0));
        assert!(matches!(&items[0], DeclItem::Verbatim(c) if c == "/* hi */ "));
        assert!(matches!(&items[1], DeclItem::Decl(d) if d.important));
        assert_eq!(print_doc(&doc), input);

        let input = "@function --c(--i <integer>) returns <string> { result: if(style(--i: 1): \"{\"; else: \"}\"); }";
        let doc = parse_doc(input);
        assert!(matches!(decls_of(rule_at(&doc, 0)), [DeclItem::Decl(d)] if d.name == "result"));
        assert_eq!(print_doc(&doc), input);
    }
}
