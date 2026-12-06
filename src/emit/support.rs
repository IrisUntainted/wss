use super::*;

const SLOT_ALIAS_PREFIXES: &[&str] = &["cri", "cro", "csi", "cso", "mri", "mro"];

/// Parses ` --{prefix}N: var(--{prefix}T);` (a slot-indicator alias) into
/// `(alias_name, canonical_name)`. Returns `None` for any other shape.
fn parse_slot_alias_line(line: &str) -> Option<(String, String)> {
    let trimmed = line.trim();
    let body = trimmed.strip_suffix(';')?.trim_end();
    let (name_with_dashes, value) = body.split_once(": ")?;
    let alias_full = name_with_dashes.trim();
    let alias = alias_full.strip_prefix("--")?;
    if !SLOT_ALIAS_PREFIXES.iter().any(|p| {
        alias
            .strip_prefix(p)
            .is_some_and(|r| r.bytes().all(|b| b.is_ascii_alphanumeric()))
    }) {
        return None;
    }
    let inner = value.trim().strip_prefix("var(")?.strip_suffix(')')?.trim();
    if !inner.starts_with("--") {
        return None;
    }
    Some((alias_full.to_string(), inner.to_string()))
}

/// Extracts the property name from an `@property --foo { ... }` line.
fn parse_property_name(line: &str) -> Option<&str> {
    let trimmed = line.trim_start();
    let rest = trimmed.strip_prefix("@property ")?;
    let end = rest.find(|c: char| c.is_whitespace() || c == '{')?;
    Some(&rest[..end])
}

impl<'a> Emitter<'a> {
    pub(super) fn emit_support(&self, out: &mut String) {
        fn terminal_codes(
            uses_callstack: bool,
            mem_trap: bool,
            cs_trap: bool,
        ) -> impl Iterator<Item = TrapCode> {
            TrapCode::TERMINAL
                .into_iter()
                .filter(move |code| match code {
                    TrapCode::CallstackOverflow => uses_callstack && cs_trap,
                    TrapCode::InvalidMemoryAccess => mem_trap,
                    _ => true,
                })
        }

        self.emit_i2char(out);
        out.push_str("@function --cond_char(--c <integer>, --v <integer>) returns <string> { result: if(style(--c: 0): \"\"; else: --i2char(var(--v))); }\n");
        self.emit_hex_digit(out);
        if self.uses_bitcount {
            Self::emit_byte_lookup(out, "--byte_clz", |b| {
                if b == 0 { 8 } else { b.leading_zeros() as u8 }
            });
            Self::emit_byte_lookup(out, "--byte_ctz", |b| {
                if b == 0 { 8 } else { b.trailing_zeros() as u8 }
            });
        }

        // Loads read memory as of the end of the previous cycle: the store
        // snapshot, which is also the merge's `prev`. The scheduler relies
        // on this when it lets a load share a cycle with a later store to
        // the same byte (the load must see the old value). The execute
        // snapshot (`--_0m*`) would not do: it is captured from the cells
        // in the same recalc that merges this cycle's stores, so a load
        // would see them. Increments read the same stage, which also keeps
        // their merge free of a dependency cycle.
        if !self.js_memory {
            let mem_reads = (0..self.mem_names.len())
                .map(|i| (i, self.mem_prev_expr(i)))
                .collect::<Vec<_>>();
            Self::emit_chunked_read_function(out, "--read_m16", &mem_reads);
        }

        if self.uses_rom {
            self.emit_rom_lut(out);
        }

        if self.uses_callstack() {
            let cs_reads = (0..self.cs_names.len())
                .map(|i| (i, self.cs_prev_expr(i)))
                .collect::<Vec<_>>();
            Self::emit_chunked_read_function(out, "--read_cs", &cs_reads);
        }

        if let Some(merge_fn) = self.mem_merge_fn.get() {
            out.push_str(merge_fn);
        }
        if self.uses_callstack() && self.max_cs_store_slots > 0 {
            self.emit_cs_dispatch_merge_function(out);
        }
        self.emit_keyframes(out);
        if self.features.contains(TemplateFeatures::MEM_VISUALIZER) {
            self.emit_memory_visualizer(out);
        }
        if self.features.contains(TemplateFeatures::CS_VISUALIZER) {
            self.emit_callstack_visualizer(out);
        }

        let codes: Vec<TrapCode> =
            terminal_codes(self.uses_callstack(), self.mem_trap, self.cs_trap).collect();
        out.push_str(".screen::after { white-space: pre-wrap; word-break: break-all; ");
        out.push_str("content: if(");
        for code in &codes {
            if *code == TrapCode::Exited {
                let _ = write!(
                    out,
                    "style(--pc: {}): var(--fb, \"\") \"\\a[Program exited with code \" var(--ra, \"{}\") \"]\"; ",
                    code.pc(),
                    DEFAULT_RA_DISPLAY
                );
                continue;
            }
            let _ = write!(
                out,
                "style(--pc: {}): var(--fb, \"\") \"\\a[{}]\"; ",
                code.pc(),
                code.screen_label().unwrap_or("")
            );
        }
        out.push_str("else: var(--fb, \"\")); ");
        out.push_str("color: if(");
        for code in &codes {
            if *code == TrapCode::Exited {
                continue;
            }
            let _ = write!(out, "style(--pc: {}): #d00; ", code.pc());
        }
        out.push_str("else: #222); display: block; flex: 0 0 auto; }\n");

        if !codes.is_empty() && !self.fast_pc {
            let cond = codes
                .iter()
                .map(|code| format!("style(--pc: {})", code.pc()))
                .collect::<Vec<_>>()
                .join(" or ");
            let _ = writeln!(
                out,
                ".clk:has(.terminal) {{ @container {} {{ .terminal {{ animation-play-state: paused, paused !important; }} }} }}",
                cond
            );
        }
    }

    fn emit_byte_lookup(out: &mut String, name: &str, f: impl Fn(u8) -> u8) {
        let reads = (0u16..=255u16)
            .map(|v| (v as usize, f(v as u8).to_string()))
            .collect::<Vec<_>>();
        Self::emit_chunked_read_function(out, name, &reads);
    }

    fn emit_i2char(&self, out: &mut String) {
        out.push_str("@function --i2char_u(--i) { result: if(");
        out.push_str("style(--i: -1): \"\"; style(--i: 8): \"\"; style(--i: 9): \"    \"; style(--i: 10): \"\\a \"; ");
        for code in 32u8..=126u8 {
            let lit = match code as char {
                '"' => "\\\"".to_string(),
                '\\' => "\\\\".to_string(),
                ch => ch.to_string(),
            };
            let _ = write!(out, "style(--i: {}): \"{}\"; ", code, lit);
        }
        out.push_str("else: \"?\"); }\n");
        out.push_str("@function --i2char(--i <integer>) { result: --i2char_u(var(--i)); }\n");
    }

    fn emit_hex_digit(&self, out: &mut String) {
        out.push_str("@function --hex_u(--i) { result: if(");
        for v in 0..=15u8 {
            let _ = write!(out, "style(--i: {}): \"{:x}\"; ", v, v);
        }
        out.push_str("else: \"0\"); }\n");
        out.push_str("@function --hex(--i <integer>) { result: --hex_u(var(--i)); }\n");
    }

    pub(super) fn shadow_name(stage: u8, base: &str) -> String {
        let tail = base.strip_prefix("--").unwrap_or(base);
        format!("--_{}{}", stage, tail)
    }

    /// Memory cell `i` as of the last store: the store snapshot, or the
    /// initial value before the first store. Read in place rather than via
    /// a `--_1m*` alias: one declaration fewer per cell on every recalc.
    pub(super) fn mem_prev_expr(&self, i: usize) -> String {
        format!(
            "var({}, {})",
            Self::shadow_name(2, &self.mem_names[i]),
            self.mem_init[i]
        )
    }

    pub(super) fn memory_layout_json(&self) -> String {
        let cells = self
            .mem_names
            .iter()
            .zip(&self.mem_init)
            .enumerate()
            .map(|(i, (name, init))| {
                format!(
                    "{{\"key\":\"{}\",\"addr\":{},\"exec\":\"{}\",\"prev\":\"{}\",\"init\":{}}}",
                    name,
                    2 * i,
                    Self::shadow_name(0, name),
                    Self::shadow_name(2, name),
                    init
                )
            })
            .collect::<Vec<_>>();
        format!("[{}]", cells.join(","))
    }

    /// Callstack cell `i` as of the last store, like [`Self::mem_prev_expr`].
    pub(super) fn cs_prev_expr(&self, i: usize) -> String {
        format!("var({}, 0)", Self::shadow_name(2, &self.cs_names[i]))
    }

    /// Emits `style(--i: A) or style(--i: B): V; style(--i: C): W; ...`,
    /// grouping consecutive arms with byte-identical values under a single
    /// `or` chain. Skips entries whose value is `"0"` (caller emits an
    /// `else: 0` arm). Preserves first-occurrence order across distinct
    /// values so output is stable.
    pub(super) fn emit_grouped_style_arms(out: &mut String, arms: &[(usize, String)]) {
        let mut order: Vec<String> = Vec::new();
        let mut by_val: std::collections::HashMap<String, Vec<usize>> =
            std::collections::HashMap::new();
        for (idx, val) in arms {
            let v = val.trim();
            if v == "0" {
                continue;
            }
            if !by_val.contains_key(v) {
                order.push(v.to_string());
            }
            by_val.entry(v.to_string()).or_default().push(*idx);
        }
        for val in &order {
            let idxs = &by_val[val];
            for (i, idx) in idxs.iter().enumerate() {
                if i != 0 {
                    out.push_str(" or ");
                }
                let _ = write!(out, "style(--i: {})", idx);
            }
            out.push_str(": ");
            out.push_str(val);
            out.push_str("; ");
        }
    }

    /// A call of a read function from [`Self::emit_chunked_read_function`]
    /// over `entries` entries: `func(chunk, idx)`. `chunk` is
    /// `floor(idx / READ_LOOKUP_CHUNK)` (computed here when `None`), or `0`
    /// when there is a single chunk.
    pub(super) fn read_call(func: &str, entries: usize, idx: &str, chunk: Option<&str>) -> String {
        let chunk = match chunk {
            _ if entries <= READ_LOOKUP_CHUNK => "0".to_string(),
            Some(chunk) => chunk.to_string(),
            None => format!(
                "round(down, {} / {READ_LOOKUP_CHUNK})",
                Self::calc_inner(idx)
            ),
        };
        format!("{func}({chunk}, {idx})")
    }

    pub(super) fn emit_chunked_read_function(
        out: &mut String,
        func: &str,
        reads: &[(usize, String)],
    ) {
        // Every shape takes the chunk `--c` (see [`Self::read_call`]), so
        // callers don't depend on how many chunks are live.
        const PARAMS: &str = "(--c <integer>, --i <integer>) returns <integer>";
        let chunked: Vec<&[(usize, String)]> = reads.chunks(READ_LOOKUP_CHUNK).collect();
        let live_idx: Vec<usize> = (0..chunked.len())
            .filter(|c| !chunked[*c].iter().all(|(_, v)| v.trim() == "0"))
            .collect();

        if live_idx.is_empty() {
            let _ = writeln!(out, "@function {func}{PARAMS} {{ result: 0; }}");
            return;
        }
        if live_idx.len() == 1 {
            let arms = chunked[live_idx[0]];
            let _ = write!(out, "@function {func}{PARAMS} {{ result: if(");
            Self::emit_grouped_style_arms(out, arms);
            out.push_str("else: 0); }\n");
            return;
        }
        for chunk_idx in &live_idx {
            let chunk_reads = chunked[*chunk_idx];
            let _ = write!(
                out,
                "@function {}_{}(--i) {{ result: if(",
                func, chunk_idx
            );
            Self::emit_grouped_style_arms(out, chunk_reads);
            out.push_str("else: 0); }\n");
        }
        // Two-level lookup: pick the chunk, then test only that chunk's arms
        // (instead of every arm of every chunk).
        let _ = write!(out, "@function {func}{PARAMS} {{ result: if(");
        for chunk in &live_idx {
            let _ = write!(out, "style(--c: {chunk}): {func}_{chunk}(var(--i)); ");
        }
        out.push_str("else: 0); }\n");
    }

    /// Emits a 3-level untyped `@function` ROM lookup table (`32 × 32` inner
    /// tree = 1024 words per L1 bucket) returning signed 32-bit integer words.
    /// All-zero leaves and buckets are omitted (falling back to `else: 0`).
    fn emit_rom_lut(&self, out: &mut String) {
        const L2_SIZE: usize = 32;
        const L1_SIZE: usize = 32;
        const L1_STRIDE: usize = L1_SIZE * L2_SIZE;

        let mut live_hi: Vec<usize> = Vec::new();
        for (hi, hi_chunk) in self.rom_words.chunks(L1_STRIDE).enumerate() {
            let mut live_mid: Vec<usize> = Vec::new();
            for (mid, mid_chunk) in hi_chunk.chunks(L2_SIZE).enumerate() {
                if mid_chunk.iter().all(|&w| w == 0) {
                    continue;
                }
                let mut order: Vec<i32> = Vec::new();
                let mut by_val: HashMap<i32, Vec<usize>> = HashMap::new();
                for (lo, &w) in mid_chunk.iter().enumerate() {
                    if w == 0 {
                        continue;
                    }
                    if !by_val.contains_key(&w) {
                        order.push(w);
                    }
                    by_val.entry(w).or_default().push(lo);
                }
                let _ = write!(out, "@function --rom_l2_{hi}_{mid}(--l) {{ result: if(");
                for val in order {
                    let idxs = &by_val[&val];
                    for (k, lo) in idxs.iter().enumerate() {
                        if k != 0 {
                            out.push_str(" or ");
                        }
                        let _ = write!(out, "style(--l: {lo})");
                    }
                    let _ = write!(out, ": {val}; ");
                }
                out.push_str("else: 0); }\n");
                live_mid.push(mid);
            }
            if !live_mid.is_empty() {
                let _ = write!(out, "@function --rom_l1_{hi}(--m, --l) {{ result: if(");
                for mid in live_mid {
                    let _ = write!(out, "style(--m: {mid}): --rom_l2_{hi}_{mid}(var(--l)); ");
                }
                out.push_str("else: 0); }\n");
                live_hi.push(hi);
            }
        }

        if live_hi.is_empty() {
            out.push_str("@function --rom_read(--i <integer>) { result: 0; }\n");
            return;
        }
        out.push_str("@function --rom_l0(--h, --m, --l) { result: if(");
        for hi in live_hi {
            let _ = write!(out, "style(--h: {hi}): --rom_l1_{hi}(var(--m), var(--l)); ");
        }
        out.push_str("else: 0); }\n");
        out.push_str(
            "@function --rom_d(--h <integer>, --m <integer>, --l <integer>) { result: --rom_l0(var(--h), var(--m), var(--l)); }\n",
        );
        out.push_str(
            "@function --rom_read(--i <integer>) { result: --rom_d(round(down, calc(var(--i) / 1024)), mod(round(down, calc(var(--i) / 32)), 32), mod(var(--i), 32)); }\n",
        );
    }

    pub(super) fn emit_chunked_shadow(
        out: &mut String,
        selector: &str,
        pseudo: &str,
        var_prefix: &str,
        entries: &[String],
    ) {
        if entries.is_empty() {
            let _ = writeln!(
                out,
                "{}{} {{ box-shadow: 0 0 transparent; }}",
                selector, pseudo
            );
            return;
        }
        let chunk_count = entries.len().div_ceil(VIS_SHADOW_CHUNK);
        for (chunk, chunk_entries) in entries.chunks(VIS_SHADOW_CHUNK).enumerate() {
            let value = chunk_entries.join(",");
            let _ = writeln!(
                out,
                "{} {{ --{}-{}: {}; }}",
                selector, var_prefix, chunk, value
            );
        }
        let _ = write!(out, "{}{} {{ box-shadow: ", selector, pseudo);
        for chunk in 0..chunk_count {
            let _ = write!(out, "var(--{}-{}),", var_prefix, chunk);
        }
        out.push_str("0 0 transparent; }\n");
    }

    pub(super) fn vis_slot_shadow_entry(
        idx_expr: &str,
        cols: usize,
        rgba: &str,
        alpha_expr: &str,
    ) -> String {
        let x = format!("calc((mod(({}), {}) * 8px) + 8px)", idx_expr, cols);
        let y = format!(
            "calc((round(down, calc(({}) / {})) * 8px) + 8px)",
            idx_expr, cols
        );
        format!("{} {} rgba({}, {})", x, y, rgba, alpha_expr)
    }

    /// The gray pixel for byte expression `byte`. Lightness takes the byte
    /// once, where `rgb(b, b, b)` would evaluate it three times: the pixels
    /// are most of a recalc's work, every cycle.
    fn vis_gray(byte: &str) -> String {
        format!("hsl(0 0% calc({} * 100% / 255))", byte)
    }

    fn emit_visualizer(
        &self,
        out: &mut String,
        cls: &str,
        (after_var, before_var): (&str, &str),
        bytes: usize,
        entries: &[String],
        hl_entries: &[String],
    ) {
        let rows = bytes.div_ceil(VIS_COLS).max(1);
        let _ = writeln!(
            out,
            "{cls} {{ width: {}px; height: {}px; }}",
            VIS_COLS * 8,
            rows * 8
        );
        let _ = writeln!(
            out,
            "{cls}::before {{ content: \"\"; position: absolute; left: -8px; top: -8px; width: 8px; height: 8px; background: transparent; pointer-events: none; z-index: 2; }}"
        );
        let _ = writeln!(out, "{cls}::after {{ z-index: 1; }}");
        self.with_vis_gate(out, |out| {
            Self::emit_chunked_shadow(out, cls, "::after", after_var, entries);
            Self::emit_chunked_shadow(out, cls, "::before", before_var, hl_entries);
        });
    }

    pub(super) fn emit_memory_visualizer(&self, out: &mut String) {
        // Memory never changes without stores: literal pixels, not a
        // `calc()` evaluated on every recalc.
        let bytes = self.memory_end as usize;
        let entries = Self::vis_cell_entries(bytes, &self.mem_names, |i| {
            (self.max_mem_store_slots == 0).then(|| (self.mem_init[i / 2] >> (8 * (i % 2))) & 0xff)
        });
        let mut hl = Vec::with_capacity(
            self.max_mem_read_slots
                .saturating_add(self.max_mem_store_slots * 2),
        );
        hl.extend((0..self.max_mem_read_slots).map(|s| {
            Self::vis_slot_shadow_entry(
                &format!("var(--mri{s})"),
                VIS_COLS,
                "48, 170, 84",
                &format!("calc(0.72 * var(--mro{s}))"),
            )
        }));
        hl.extend((0..self.max_mem_store_slots).flat_map(|s| {
            ["", "b"].into_iter().map(move |suffix| {
                Self::vis_slot_shadow_entry(
                    &format!("calc((var(--msc{s}{suffix}) * 2) + var(--msp{s}{suffix}))"),
                    VIS_COLS,
                    "38, 112, 255",
                    &format!("calc(0.88 * var(--mso{s}{suffix}))"),
                )
            })
        }));
        self.emit_visualizer(out, ".memvis", ("mv", "mvh"), bytes, &entries, &hl);
    }

    /// One gray pixel per byte of the two-byte `names` cells, read from the
    /// execute snapshot (the cells have no live declaration), or a literal
    /// pixel where `literal` gives the byte.
    fn vis_cell_entries(
        bytes: usize,
        names: &[String],
        literal: impl Fn(usize) -> Option<u16>,
    ) -> Vec<String> {
        (0..bytes)
            .map(|i| {
                let x = (i % VIS_COLS) * 8 + 8;
                let y = (i / VIS_COLS) * 8 + 8;
                if let Some(v) = literal(i) {
                    return format!("{}px {}px rgb({}, {}, {})", x, y, v, v, v);
                }
                let name = Self::shadow_name(0, &names[i / 2]);
                let half = if i % 2 == 0 { "--mlo" } else { "--mhi" };
                let byte = format!("{}(var({}, 0))", half, name);
                format!("{}px {}px {}", x, y, Self::vis_gray(&byte))
            })
            .collect()
    }

    /// With the JS clock, the page is painted only after an instruction's
    /// last phase (`--clk: 3`), yet every phase restyles everything below
    /// `.clk`. Gating the visualizers' pixels on that phase computes them
    /// once per instruction instead of four times. Not for the CSS clock,
    /// which paints every phase, nor the debugger, which starts paused at
    /// `--clk: 0`.
    fn with_vis_gate(&self, out: &mut String, body: impl FnOnce(&mut String)) {
        let gate = self.js_clock && !self.js_clock_debugger;
        if gate {
            out.push_str("@container style(--clk: 3) {\n");
        }
        body(out);
        if gate {
            out.push_str("}\n");
        }
    }

    pub(super) fn emit_callstack_visualizer(&self, out: &mut String) {
        // Never written without stores: every cell stays 0.
        let bytes = self.cs_names.len() * 2;
        let entries = Self::vis_cell_entries(bytes, &self.cs_names, |_| {
            (self.max_cs_store_slots == 0).then_some(0)
        });
        let mut hl = Vec::with_capacity(
            self.max_cs_read_slots
                .saturating_add(self.max_cs_store_slots),
        );
        hl.extend((0..self.max_cs_read_slots).map(|s| {
            Self::vis_slot_shadow_entry(
                &format!("calc((var(--cri{s}) * 2) + --eq1(var(--crp{s})))"),
                VIS_COLS,
                "48, 170, 84",
                &format!("calc(0.72 * var(--cro{s}))"),
            )
        }));
        hl.extend((0..self.max_cs_store_slots).map(|s| {
            Self::vis_slot_shadow_entry(
                &format!("calc((var(--csi{s}) * 2) + --eq1(var(--csp{s})))"),
                VIS_COLS,
                "38, 112, 255",
                &format!("calc(0.88 * var(--cso{s}))"),
            )
        }));
        self.emit_visualizer(out, ".csvis", ("csv", "csh"), bytes, &entries, &hl);
    }

    pub(super) fn pair_mem_stores(stores: Vec<MemStoreByte>) -> Vec<MemStorePair> {
        let mut out = Vec::with_capacity(stores.len().div_ceil(2));
        let mut it = stores.into_iter();
        while let Some(first) = it.next() {
            let second = it.next();
            out.push(MemStorePair { first, second });
        }
        out
    }

    /// `idx` when `ok` holds, else `-1` (an index no cell ever has).
    pub(super) fn gated_index_expr(ok: &str, idx: &str) -> String {
        if ok.trim() == "1" {
            return idx.to_string();
        }
        format!(
            "calc({} * ({} + 1) - 1)",
            Self::paren_if_needed(ok),
            Self::calc_inner(idx)
        )
    }

    /// Dirty-page flags for the dispatch merge: a page is dirty when some
    /// slot's page index (`--{page_prefix}{j}`, -1 when idle) equals it. An
    /// any-store gate makes the common no-store cycle one test per page.
    pub(super) fn emit_dispatch_page_flags(
        &self,
        out: &mut String,
        flag_prefix: &str,
        page_prefix: &str,
        slots: &[String],
        pages: usize,
    ) {
        for page in 0..pages {
            let flag = format!("--{}{}", flag_prefix, page);
            let _ = writeln!(
                out,
                " {}: if(style({}: 0):); {}: if(not style({}: 0):);",
                Self::page_skip_merge_name(flag_prefix, page),
                flag,
                Self::page_skip_prev_name(flag_prefix, page),
                flag
            );
        }
        if slots.is_empty() {
            for page in 0..pages {
                let _ = writeln!(out, " --{}{}: 0;", flag_prefix, page);
            }
            return;
        }
        let gate = format!("--{}_any", flag_prefix);
        let sum = slots
            .iter()
            .map(|j| format!("var(--{}{})", page_prefix, j))
            .collect::<Vec<_>>()
            .join(" + ");
        let _ = writeln!(out, " {}: calc({} + {});", gate, sum, slots.len());
        for page in 0..pages {
            let conds = slots
                .iter()
                .map(|j| format!("style(--{}{}: {})", page_prefix, j, page))
                .collect::<Vec<_>>()
                .join(" or ");
            // The gate's `0` arm equals the default, so the fold's
            // drop-redundant-arms rule would delete it (same value, but it
            // is a short-circuit): keep it by nesting the page tests.
            let _ = writeln!(
                out,
                " --{}{}: if(style({}: 0): 0; else: if({}: 1; else: 0));",
                flag_prefix, page, gate, conds
            );
        }
    }

    /// The next value of memory cell `i`: its previous value, merged with
    /// this cycle's stores when its page is dirty.
    pub(super) fn mem_cell_expr(&self, i: usize) -> String {
        let prev = self.mem_prev_expr(i);
        if self.max_mem_store_slots == 0 {
            return prev;
        }
        let merged = format!("--mmerge16({}, {}, {})", 2 * i, 2 * i + 1, prev);
        Self::page_select_expr("mwdp", i / MEM_DIRTY_PAGE_CELLS, &prev, &merged)
    }

    /// The next value of callstack cell `i`, like [`Self::mem_cell_expr`].
    pub(super) fn cs_cell_expr(&self, i: usize) -> String {
        let prev = self.cs_prev_expr(i);
        if self.max_cs_store_slots == 0 {
            return prev;
        }
        // cswdpN != 0 implies some csoN is 1 at this PC, which implies
        // csw_active = 1; so the outer check is redundant. Test against 0
        // (no store this cycle) so the dirty-page sum can be emitted
        // without a `min(1, …)` clamp.
        let merged = format!("--csmerge({}, {})", i, prev);
        Self::page_select_expr("cswdp", i / CALLSTACK_DIRTY_PAGE_CELLS, &prev, &merged)
    }

    /// Unregistered selector that is empty while page `page` is clean and
    /// guaranteed-invalid while it is dirty.
    pub(super) fn page_skip_merge_name(flag_prefix: &str, page: usize) -> String {
        format!("--{}s{}", flag_prefix, page)
    }

    /// The complement of [`Self::page_skip_merge_name`]: empty while dirty.
    pub(super) fn page_skip_prev_name(flag_prefix: &str, page: usize) -> String {
        format!("--{}k{}", flag_prefix, page)
    }

    /// `prev` while page `page` is clean, else `merged`, as two `var()`
    /// fallbacks of which exactly one is substituted. Cheaper per cell than
    /// `if(style(--flag: 0): prev; else: merged)`: Blink re-parses an `if()`
    /// condition on every evaluation, while a `var()` hit just skips its
    /// fallback.
    pub(super) fn page_select_expr(
        flag_prefix: &str,
        page: usize,
        prev: &str,
        merged: &str,
    ) -> String {
        format!(
            "var({}, {}) var({}, {})",
            Self::page_skip_merge_name(flag_prefix, page),
            merged,
            Self::page_skip_prev_name(flag_prefix, page),
            prev
        )
    }

    /// Byte-wise merge of a memory cell against the active store slots: each
    /// byte is the value of the last slot targeting it, else unchanged. The
    /// body lives in `--mmerge16` so the per-cell declarations stay short
    /// (untaken `if()` text is still tokenized on every recalc).
    pub(super) fn emit_mem_dispatch_merge_function(
        &self,
        out: &mut String,
        consts: &MemSlotConsts,
        addr_arms: &[String],
        addr_arms_b: &[String],
    ) {
        let mut slots: Vec<(String, String)> = Vec::new();
        for s in 0..self.max_mem_store_slots {
            for (suffix, arms, row) in [
                ("", &addr_arms[s], &consts.ms_val),
                ("b", &addr_arms_b[s], &consts.ms_val_b),
            ] {
                if arms.is_empty() {
                    continue;
                }
                let val = row[s]
                    .clone()
                    .unwrap_or_else(|| format!("var(--msv{}{})", s, suffix));
                slots.push((format!("{}{}", s, suffix), val));
            }
        }
        let inc = self.uses_mem_inc;
        let byte = |addr: &str, high: bool, keep: &str| -> String {
            let mut arms = String::new();
            if inc {
                // Cells rewritten by an increment (already merged values).
                for j in 0..3 {
                    let v = if high {
                        format!("round(down, var(--miv{j}) / 256)")
                    } else {
                        format!("mod(var(--miv{j}), 256)")
                    };
                    let _ = write!(arms, "style(--mic{j}: var(--lo)): {v}; ");
                }
            }
            for (j, val) in slots.iter().rev() {
                let _ = write!(arms, "style(--mta{}: var({})): {}; ", j, addr, val);
            }
            format!("if({}else: {})", arms, keep)
        };
        let lo = byte("--lo", false, "--mlo(var(--prev))");
        let hi = byte("--hi", true, "--mhi(var(--prev))");
        let _ = writeln!(
            out,
            "@function --mmerge16(--lo <integer>, --hi <integer>, --prev <integer>) returns <integer> {{ result: calc({} + 256 * {}); }}",
            lo, hi
        );
    }

    /// Callstack counterpart of [`emit_mem_dispatch_merge_function`].
    pub(super) fn emit_cs_dispatch_merge_function(&self, out: &mut String) {
        let byte = |target: &str, value: &str, keep: &str| -> String {
            let mut arms = String::new();
            for s in (0..self.max_cs_store_slots).rev() {
                let _ = write!(
                    arms,
                    "style(--{}{}: var(--idx)): var(--{}{}); ",
                    target, s, value, s
                );
            }
            format!("if({}else: {})", arms, keep)
        };
        let lo = byte("ctl", "cvl", "--mlo(var(--prev))");
        let hi = byte("cth", "cvh", "--mhi(var(--prev))");
        let _ = writeln!(
            out,
            "@function --csmerge(--idx <integer>, --prev <integer>) returns <integer> {{ result: calc({} + 256 * {}); }}",
            lo, hi
        );
    }

    /// New values of the (up to) three cells an active `MemInc32` rewrites.
    /// Cells are read once into `<integer>` properties; the 48-bit window
    /// only ever lives inside one `calc()` (registered `<number>` values are
    /// serialized with 6 significant digits when substituted).
    pub(super) fn emit_mem_inc_values(&self, out: &mut String) {
        for j in 0..3 {
            let _ = writeln!(
                out,
                " --mic{j}: if(style(--mik: -1): -1; else: calc(2 * var(--mik) + {}));",
                2 * j
            );
            let _ = writeln!(
                out,
                " --mir{j}: if(style(--mik: -1): 0; else: {});",
                Self::read_call(
                    "--read_m16",
                    self.mem_names.len(),
                    &format!("calc(var(--mik) + {j})"),
                    None
                )
            );
        }
        let window = "(var(--mir0) + 65536 * var(--mir1) + 4294967296 * var(--mir2))";
        let scale = "(1 + 255 * var(--mio))";
        let old = format!("mod(round(down, {window} / {scale}), 4294967296)");
        let new = format!("mod({old} + var(--mid), 4294967296)");
        let merged = format!("({window} + ({new} - {old}) * {scale})");
        let parts = [
            format!("mod({merged}, 65536)"),
            format!("mod(round(down, {merged} / 65536), 65536)"),
            format!("round(down, {merged} / 4294967296)"),
        ];
        for (j, part) in parts.iter().enumerate() {
            let _ = writeln!(out, " --miv{j}: if(style(--mik: -1): 0; else: {part});");
        }
    }

    pub(super) fn page_count(&self) -> usize {
        self.mem_names.len().div_ceil(MEM_DIRTY_PAGE_CELLS)
    }

    /// Sums `parts` and clamps to 0/1: `0` when empty, the single term when len 1,
    /// otherwise `min(1, calc(a + b + ...))`. Used to OR boolean (0/1) terms in CSS.
    pub(super) fn clamp_sum_or_zero(parts: &[String]) -> String {
        match parts.len() {
            0 => "0".to_string(),
            1 => parts[0].clone(),
            _ => format!("min(1, calc({}))", Self::join_peeled_terms(parts)),
        }
    }

    fn join_peeled_terms(parts: &[String]) -> String {
        parts
            .iter()
            .map(|p| {
                let t = p.trim();
                Self::peel_calc(t)
                    .map(str::to_string)
                    .unwrap_or_else(|| t.to_string())
            })
            .collect::<Vec<_>>()
            .join(" + ")
    }

    /// Collapses sequential bounds checks against the same base variable in
    /// a boolean-sum (truthy) context. The kept entry is the dominating one:
    /// for `--ge`, the easiest-to-satisfy effective threshold `K - I` (min);
    /// for `--lt`, the easiest-to-satisfy effective threshold (max). If any
    /// peer limit is non-integer, falls back to per-limit-string grouping
    /// keeping the extreme offset (largest I for `--ge`, smallest for `--lt`).
    /// `<base>` matches `var(--name)` (I=0) or `calc(var(--name) + I)`.
    pub(super) fn dedupe_bounds_checks(parts: &mut Vec<String>) {
        use std::collections::{HashMap, HashSet};
        let parse = |s: &str| -> Option<(&'static str, String, String, i64)> {
            let (cmp, rest) = if let Some(r) = s.strip_prefix("--ge(") {
                ("ge", r)
            } else {
                let r = s.strip_prefix("--lt(")?;
                ("lt", r)
            };
            let close = rest.rfind(", ")?;
            let inner = &rest[..close];
            let limit = rest[close + 2..].strip_suffix(')')?.trim().to_string();
            let (base, imm) = if let Some(t) = inner.strip_prefix("var(") {
                let name = t.strip_suffix(')')?;
                (name.to_string(), 0i64)
            } else {
                let t = inner.strip_prefix("calc(var(")?;
                let close_paren = t.find(')')?;
                let name = &t[..close_paren];
                let after = &t[close_paren + 1..];
                let body = after.strip_suffix(')')?;
                let imm = if let Some(p) = body.strip_prefix(" + ") {
                    p.parse::<i64>().ok()?
                } else {
                    let p = body.strip_prefix(" - ")?;
                    -p.parse::<i64>().ok()?
                };
                (name.to_string(), imm)
            };
            Some((cmp, base, limit, imm))
        };

        let mut by_base: HashMap<(&'static str, String), Vec<_>> = HashMap::new();
        for (i, part) in parts.iter().enumerate() {
            if let Some((cmp, base, limit, imm)) = parse(part) {
                by_base
                    .entry((cmp, base))
                    .or_default()
                    .push((i, limit, imm));
            }
        }
        if by_base.is_empty() {
            return;
        }

        let mut drop_idx: HashSet<usize> = HashSet::new();
        for ((cmp, _base), entries) in by_base {
            let parsed: Option<Vec<(usize, i64)>> = entries
                .iter()
                .map(|(i, lim, imm)| lim.parse::<i64>().ok().map(|k| (*i, k - imm)))
                .collect();
            if let Some(effs) = parsed {
                // All limits are integer literals: pick the dominating entry
                // across the whole group by effective threshold.
                if let Some(best) = effs.iter().copied().reduce(|a, b| {
                    let take = if cmp == "ge" { b.1 < a.1 } else { b.1 > a.1 };
                    if take { b } else { a }
                }) {
                    for (i, _) in effs {
                        if i != best.0 {
                            drop_idx.insert(i);
                        }
                    }
                }
            } else {
                // Mixed limits: fall back to per-limit-string subgrouping,
                // keeping the extreme offset within each subgroup.
                let mut by_lim: HashMap<String, (usize, i64)> = HashMap::new();
                for (i, lim, imm) in entries {
                    match by_lim.get(&lim) {
                        None => {
                            by_lim.insert(lim, (i, imm));
                        }
                        Some(&(prev_i, prev_imm)) => {
                            let take = if cmp == "ge" {
                                imm > prev_imm
                            } else {
                                imm < prev_imm
                            };
                            if take {
                                drop_idx.insert(prev_i);
                                by_lim.insert(lim, (i, imm));
                            } else {
                                drop_idx.insert(i);
                            }
                        }
                    }
                }
            }
        }

        if drop_idx.is_empty() {
            return;
        }
        let mut idx = 0usize;
        parts.retain(|_| {
            let keep = !drop_idx.contains(&idx);
            idx += 1;
            keep
        });
    }

    pub(super) fn cs_page_count(&self) -> usize {
        self.cs_names.len().div_ceil(CALLSTACK_DIRTY_PAGE_CELLS)
    }

    /// Removes slot-indicator alias declarations of the form
    /// ` --criN: var(--criT);` (also `cro`, `csi`, `cso`, `mri`, `mro`), then
    /// rewrites every `var(--{prefix}N)` reference in both `logic` and
    /// `support` to use the canonical slot `T`. Also drops the now-unused
    /// `@property --{prefix}N { ... }` declarations from `props`. The
    /// canonical slot's `@property` carries the original initial value, so
    /// downstream consumers see a single source of truth without a redundant
    /// per-cycle `var()` indirection.
    pub(super) fn collapse_slot_aliases(
        logic: &mut String,
        support: &mut String,
        props: &mut String,
    ) {
        use std::collections::HashMap;
        let mut aliases: HashMap<String, String> = HashMap::new();
        let mut kept = String::with_capacity(logic.len());
        for line in logic.split_inclusive('\n') {
            if let Some((alias, canonical)) = parse_slot_alias_line(line) {
                aliases.insert(alias, canonical);
            } else {
                kept.push_str(line);
            }
        }
        if aliases.is_empty() {
            return;
        }
        *logic = kept;
        for (alias, canonical) in &aliases {
            let needle = format!("var({})", alias);
            let replacement = format!("var({})", canonical);
            *logic = logic.replace(&needle, &replacement);
            *support = support.replace(&needle, &replacement);
        }
        let alias_names: std::collections::HashSet<&str> =
            aliases.keys().map(String::as_str).collect();
        let mut new_props = String::with_capacity(props.len());
        for line in props.split_inclusive('\n') {
            if let Some(name) = parse_property_name(line)
                && alias_names.contains(name)
            {
                continue;
            }
            new_props.push_str(line);
        }
        *props = new_props;
    }

    /// Finds long `style(--_1pc: N) or style(--_1pc: M) or ...` chains that
    /// appear multiple times in `logic` and replaces them with
    /// `style(--gK: 1)` indicator-property references, emitting the
    /// corresponding `@property --gK` declaration into `props` and the
    /// indicator's arm definition into `init_arms`.
    pub(super) fn dedupe_pc_groups(logic: &mut String, props: &mut String, init_arms: &mut String) {
        // 1. Scan logic for all maximal `style(--_1pc: N) or style(--_1pc: M) or ...`
        //    chains. Group by exact-string identity, count occurrences.
        use std::collections::HashMap;
        let mut counts: HashMap<String, usize> = HashMap::new();
        let mut i = 0usize;
        while i < logic.len() {
            if let Some(end) = Self::match_pc_chain(logic, i)
                && logic[i..end].contains(" or ")
            {
                *counts.entry(logic[i..end].to_string()).or_insert(0) += 1;
                i = end;
            } else {
                i += 1;
            }
        }

        // 2. Select profitable chains: K * (L - replacement_len) > arm_overhead + L.
        let mut groups: Vec<(String, String)> = Vec::new();
        let mut next_id = 0usize;
        let mut entries: Vec<(String, usize)> = counts.into_iter().collect();
        entries.sort_by(|(a, _), (b, _)| b.len().cmp(&a.len()).then_with(|| a.cmp(b)));
        for (chain, count) in entries {
            let l = chain.len();
            let replacement_len = 16usize;
            let arm_overhead = 110usize;
            let savings = count.saturating_mul(l.saturating_sub(replacement_len));
            if count >= 2 && savings > arm_overhead + l {
                let name = format!("--pcg{}", next_id);
                next_id += 1;
                groups.push((chain, name));
            }
        }

        let _ = props;
        for (chain, name) in &groups {
            let _ = writeln!(init_arms, " {}: if({}: 1; else: 0);", name, chain);
            *logic = logic.replace(chain, &format!("style({}: 1)", name));
        }
    }

    /// Returns the byte index just past the longest `style(--_1pc: N) or
    /// style(--_1pc: M) or ...` chain starting at byte `start`, or `None`
    /// when no chain starts there. The chain may be a single
    /// `style(--_1pc: N)`; the caller filters to require at least one `or`.
    fn match_pc_chain(s: &str, start: usize) -> Option<usize> {
        let mut end = Self::match_pc_atom(s, start)?;
        loop {
            let bridge = " or ";
            if s[end..].starts_with(bridge) {
                let next_start = end + bridge.len();
                if let Some(after) = Self::match_pc_atom(s, next_start) {
                    end = after;
                    continue;
                }
            }
            return Some(end);
        }
    }

    fn match_pc_atom(s: &str, start: usize) -> Option<usize> {
        let prefix = "style(--_1pc: ";
        if !s[start..].starts_with(prefix) {
            return None;
        }
        let bytes = s.as_bytes();
        let mut p = start + prefix.len();
        let digit_start = p;
        while p < bytes.len() && bytes[p].is_ascii_digit() {
            p += 1;
        }
        if p == digit_start || p >= bytes.len() || bytes[p] != b')' {
            return None;
        }
        Some(p + 1)
    }

    pub(super) fn split_top_level_arms(arms: &str) -> Vec<&str> {
        let mut out = Vec::new();
        let bytes = arms.as_bytes();
        let mut start = 0usize;
        let mut depth = 0i32;
        let mut i = 0usize;
        while i < bytes.len() {
            match bytes[i] {
                b'(' => depth += 1,
                b')' => depth -= 1,
                b';' if depth == 0 => {
                    let arm = arms[start..i].trim();
                    if !arm.is_empty() {
                        out.push(arm);
                    }
                    i += 1;
                    while i < bytes.len() && bytes[i] == b' ' {
                        i += 1;
                    }
                    start = i;
                    continue;
                }
                _ => {}
            }
            i += 1;
        }
        out
    }

    pub(super) fn if_or_fallback_decl(name: &str, arms: &str, fallback: &str) -> String {
        let pruned = Self::prune_redundant_arms(arms, fallback);
        let merged = Self::merge_arms_by_value(&pruned);
        if merged.is_empty() {
            format!(" {}: {};", name, fallback)
        } else {
            format!(" {}: if({}else: {});", name, merged, fallback)
        }
    }

    fn merge_arms_by_value(arms: &str) -> String {
        if arms.is_empty() {
            return String::new();
        }
        let mut parsed: Vec<(&str, &str)> = Vec::new();
        for arm in Self::split_top_level_arms(arms) {
            let Some(idx) = arm.rfind("): ") else {
                // Unrecognized shape; bail out and keep arms verbatim.
                return arms.to_string();
            };
            parsed.push((arm[..=idx].trim(), arm[idx + 3..].trim()));
        }
        if parsed.is_empty() {
            return String::new();
        }
        let mut order: Vec<&str> = Vec::new();
        let mut groups: std::collections::HashMap<&str, Vec<&str>> =
            std::collections::HashMap::new();
        for (cond, value) in parsed {
            if !groups.contains_key(value) {
                order.push(value);
            }
            groups.entry(value).or_default().push(cond);
        }
        let mut out = String::new();
        for value in order {
            out.push_str(&groups[value].join(" or "));
            out.push_str(": ");
            out.push_str(value);
            out.push_str("; ");
        }
        out
    }

    fn prune_redundant_arms(arms: &str, fallback: &str) -> String {
        let fb = fallback.trim();
        let kept: Vec<&str> = Self::split_top_level_arms(arms)
            .into_iter()
            .filter(|arm| {
                arm.rfind("): ")
                    .is_none_or(|idx| arm[idx + 3..].trim() != fb)
            })
            .collect();
        if kept.is_empty() {
            String::new()
        } else {
            format!("{}; ", kept.join("; "))
        }
    }

    pub(super) fn emit_if_or_fallback(out: &mut String, name: &str, arms: &str, fallback: &str) {
        let _ = writeln!(out, "{}", Self::if_or_fallback_decl(name, arms, fallback));
    }

    /// Emits one `--{prefix}{s}` declaration per slot. When an earlier slot
    /// has byte-identical arms, the later slot is aliased to `var(--{prefix}{t})`
    /// so the expensive `if(...)` chain is evaluated once and shared. CSS
    /// computed-value resolution handles the in-rule forward reference.
    pub(super) fn emit_slot_with_cse(
        out: &mut String,
        prefix: &str,
        arms: &[String],
        fallback: &str,
    ) {
        for s in 0..arms.len() {
            let alias = if arms[s].is_empty() {
                None
            } else {
                (0..s).find(|&t| !arms[t].is_empty() && arms[t] == arms[s])
            };
            if let Some(t) = alias {
                let _ = writeln!(out, " --{}{}: var(--{}{});", prefix, s, prefix, t);
            } else {
                Self::emit_if_or_fallback(out, &format!("--{}{}", prefix, s), &arms[s], fallback);
            }
        }
    }

    pub(super) fn emit_chunked_prefixed(
        out: &mut String,
        chunk_size: usize,
        line_prefix: &str,
        entries: impl IntoIterator<Item = String>,
    ) {
        let mut line = String::new();
        for (i, entry) in entries.into_iter().enumerate() {
            line.push_str(&entry);
            if (i + 1) % chunk_size == 0 {
                let _ = writeln!(out, "{}{}", line_prefix, line);
                line.clear();
            }
        }
        if !line.is_empty() {
            let _ = writeln!(out, "{}{}", line_prefix, line);
        }
    }

    fn emit_keyframe(&self, out: &mut String, kf: &str, dst: u8, src: &str, is_execute: bool) {
        let _ = writeln!(out, "@keyframes {kf} {{\n  0%, 100% {{");
        let _ = writeln!(out, "    --_{dst}pc: var(--{src}pc);");
        Self::emit_chunked_prefixed(
            out,
            8,
            "   ",
            (0..self.program.num_vregs)
                .map(|r| format!(" --_{dst}r{r}: var(--{src}r{r});")),
        );
        for g in 0..self.program.global_init.len() as u32 {
            // TODO(i64): staged global snapshots are currently fixed to 4 byte lanes.
            let line = (0..4u8)
                .map(|l| format!("    --_{dst}g{g}_{l}: var(--{src}g{g}_{l});"))
                .collect::<String>();
            let _ = writeln!(out, "{line}");
        }
        Self::emit_chunked_prefixed(
            out,
            8,
            "   ",
            self.mem_names.iter().enumerate().map(|(i, name)| {
                let rhs = if is_execute {
                    self.mem_cell_expr(i)
                } else {
                    format!("var({})", Self::shadow_name(0, name))
                };
                format!(" {}: {};", Self::shadow_name(dst, name), rhs)
            }),
        );
        if self.uses_callstack() {
            let _ = writeln!(out, "    --_{dst}cs_sp: var(--{src}cs_sp);");
            Self::emit_chunked_prefixed(
                out,
                8,
                "   ",
                self.cs_names.iter().enumerate().map(|(i, name)| {
                    let rhs = if is_execute {
                        self.cs_cell_expr(i)
                    } else {
                        format!("var({})", Self::shadow_name(0, name))
                    };
                    format!(" {}: {};", Self::shadow_name(dst, name), rhs)
                }),
            );
        }
        if self.uses_exceptions {
            let _ = writeln!(out, "    --_{dst}exc_flag: var(--{src}exc_flag);");
            for l in 0..4u8 {
                let _ = writeln!(out, "    --_{dst}exc_tag_{l}: var(--{src}exc_tag_{l});");
            }
        }
        if self.uses_exc_payload {
            for l in 0..4u8 {
                let _ = writeln!(
                    out,
                    "    --_{dst}exc_payload_{l}: var(--{src}exc_payload_{l});"
                );
            }
        }
        let _ = writeln!(out, "    --_{dst}fb: var(--{src}fb);");
        let _ = writeln!(out, "    --_{dst}ra: var(--{src}ra);");
        let _ = writeln!(out, "  }}\n}}");
    }

    pub(super) fn emit_keyframes(&self, out: &mut String) {
        self.emit_keyframe(out, "store", 2, "_0", false);
        self.emit_keyframe(out, "execute", 0, "", true);
    }
}
