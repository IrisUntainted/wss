mod inline;
mod logic;
mod properties;
mod support;

#[cfg(test)]
mod tests;
#[cfg(test)]
mod test_consts {
    pub(super) const MEMORY_BYTES_CAP: u32 = crate::constants::DEFAULT_MEMORY_BYTES_CAP;
    pub(super) const CALLSTACK_SLOTS_CAP: usize = crate::constants::DEFAULT_CALLSTACK_SLOTS_CAP;
}

use std::collections::{BTreeMap, HashMap};
use std::fmt::Write;

use anyhow::Context;
use bitflags::bitflags;
use pastey::paste;

#[cfg(test)]
use crate::constants::{
    DEFAULT_CALLSTACK_SLOTS_CAP, DEFAULT_JS_CLOCK_DEBUGGER_ENABLED, DEFAULT_JS_CLOCK_ENABLED,
    DEFAULT_JS_COPROCESSOR_ENABLED, DEFAULT_MEMORY_BYTES_CAP,
};
use crate::css::skip_css_string;
use crate::ir8::{BuiltinId, CallTarget, Inst8Kind, Ir8Program, Terminator8, TrapCode, Val8, Word};

const BASE_HTML: &str = include_str!("base.html");
const PROPS_PLACEHOLDER: &str = "/*__WSS_PROPS__*/";
const LOGIC_PLACEHOLDER: &str = "/*__WSS_LOGIC__*/";
const SUPPORT_PLACEHOLDER: &str = "/*__WSS_SUPPORT__*/";
const TERMINAL_PCS_PLACEHOLDER: &str = "/*__WSS_TERMINAL_PCS__*/";
const DEBUGGER_CYCLES_PLACEHOLDER: &str = "/*__WSS_DEBUGGER_CYCLES__*/";
const MLOAD_READ_PLACEHOLDER: &str = "/*__WSS_MLOAD_READ__*/";
const JS_MEM_SIZE_PLACEHOLDER: &str = "/*__WSS_JS_MEM_SIZE__*/";
const JS_MEM_INIT_B64_PLACEHOLDER: &str = "/*__WSS_JS_MEM_INIT_B64__*/";
const JS_ROM_B64_PLACEHOLDER: &str = "/*__WSS_JS_ROM_B64__*/";
const JS_X86_REGS_ADDR_PLACEHOLDER: &str = "/*__WSS_JS_X86_REGS_ADDR__*/";
const PC_RULES_PLACEHOLDER: &str = "/*__WSS_PC_RULES__*/";
const TERMINAL_ID_PLACEHOLDER: &str = "/*__WSS_TERMINAL_ID__*/";
const ENTRY_PC_PLACEHOLDER: &str = "/*__WSS_ENTRY_PC__*/";
const P2_PCS_PLACEHOLDER: &str = "/*__WSS_P2_PCS__*/";
const KB_READ_PCS_PLACEHOLDER: &str = "/*__WSS_KB_READ_PCS__*/";
const READ_LOOKUP_CHUNK: usize = 32;
const VIS_SHADOW_CHUNK: usize = 8;
const VIS_COLS: usize = 128;
const MEM_DIRTY_PAGE_CELLS: usize = 16;
const CALLSTACK_DIRTY_PAGE_CELLS: usize = 16;
const COP_OP_NONE: u8 = 0;
// TODO(i64): exit-code display currently formats return values as 32-bit hex words.
pub(super) const DEFAULT_RA_DISPLAY: &str = "0x00000000";

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EmitConfig {
    memory_bytes_cap: u32,
    callstack_slots_cap: usize,
    js_clock: bool,
    js_coprocessor: bool,
    js_memory: bool,
    js_x86_regs_addr: Option<u32>,
    fast_pc: bool,
    js_clock_debugger: bool,
    visualizers: bool,
    mem_trap: bool,
    cs_trap: bool,
    indicators: bool,
    rom_bytes: Vec<u8>,
}

#[cfg(test)]
impl Default for EmitConfig {
    fn default() -> Self {
        Self::new(
            DEFAULT_MEMORY_BYTES_CAP,
            DEFAULT_CALLSTACK_SLOTS_CAP,
            DEFAULT_JS_CLOCK_ENABLED,
            DEFAULT_JS_COPROCESSOR_ENABLED,
            DEFAULT_JS_CLOCK_DEBUGGER_ENABLED,
            true,
            true,
            true,
            true,
        )
        .expect("default emit config should be valid")
    }
}

macro_rules! emit_config_accessors {
    (get: [$($g:ident : $gt:ty),* $(,)?], with: [$($w:ident : $wt:ty),* $(,)?]) => {
        $(pub fn $g(&self) -> $gt { self.$g })*
        paste! {
            $(
                #[cfg(test)]
                pub fn [<with_ $w>](mut self, $w: $wt) -> anyhow::Result<Self> {
                    self.$w = $w;
                    self.validate()
                }
            )*
        }
    };
}

impl EmitConfig {
    #[allow(clippy::too_many_arguments)]
    pub fn new(
        memory_bytes_cap: u32,
        callstack_slots_cap: usize,
        js_clock: bool,
        js_coprocessor: bool,
        js_clock_debugger: bool,
        visualizers: bool,
        mem_trap: bool,
        cs_trap: bool,
        indicators: bool,
    ) -> anyhow::Result<Self> {
        Self {
            memory_bytes_cap,
            callstack_slots_cap,
            js_clock,
            js_coprocessor,
            js_memory: false,
            js_x86_regs_addr: None,
            fast_pc: false,
            js_clock_debugger,
            visualizers,
            mem_trap,
            cs_trap,
            indicators,
            rom_bytes: Vec::new(),
        }
        .validate()
    }

    pub fn with_js_memory(mut self, js_memory: bool) -> anyhow::Result<Self> {
        self.js_memory = js_memory;
        self.validate()
    }

    pub fn with_js_x86_regs_addr(mut self, addr: Option<u32>) -> anyhow::Result<Self> {
        self.js_x86_regs_addr = addr;
        self.validate()
    }

    pub fn with_fast_pc(mut self, fast_pc: bool) -> anyhow::Result<Self> {
        self.fast_pc = fast_pc;
        self.validate()
    }

    pub fn with_rom_bytes(mut self, rom_bytes: Vec<u8>) -> Self {
        self.rom_bytes = rom_bytes;
        self
    }

    pub fn rom_bytes(&self) -> &[u8] {
        &self.rom_bytes
    }

    fn validate(self) -> anyhow::Result<Self> {
        anyhow::ensure!(
            self.callstack_slots_cap > 0,
            "callstack slots cap must be greater than zero"
        );
        anyhow::ensure!(
            !self.js_coprocessor || self.js_clock,
            "js coprocessor requires js clock stepping to be enabled"
        );
        anyhow::ensure!(
            !self.js_memory || self.js_clock,
            "js memory requires js clock stepping to be enabled"
        );
        anyhow::ensure!(
            self.js_x86_regs_addr.is_none() || self.js_memory,
            "js x86 registers visualizer requires js memory to be enabled"
        );
        anyhow::ensure!(
            !self.fast_pc || self.js_clock,
            "fast PC dispatch requires js clock stepping to be enabled"
        );
        anyhow::ensure!(
            !self.js_clock_debugger || self.js_clock,
            "js clock debugger requires js clock stepping to be enabled"
        );
        Ok(self)
    }

    emit_config_accessors!(
        get: [
            memory_bytes_cap: u32,
            callstack_slots_cap: usize,
            js_clock: bool,
            js_coprocessor: bool,
            js_memory: bool,
            fast_pc: bool,
            js_clock_debugger: bool,
            visualizers: bool,
            mem_trap: bool,
            cs_trap: bool,
            indicators: bool,
        ],
        with: [
            memory_bytes_cap: u32,
            js_clock: bool,
            js_coprocessor: bool,
            js_clock_debugger: bool,
        ]
    );
}

bitflags! {
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    struct TemplateFeatures: u64 {
        const PROP_FB = 1 << 0;
        const PROP_RA = 1 << 1;
        const PROP_KB = 1 << 2;
        const PROP_RNG = 1 << 21;
        const FN_SEL = 1 << 3;
        const FN_EQZ = 1 << 4;
        const FN_NEZ = 1 << 5;
        const FN_EQ = 1 << 6;
        const FN_NE = 1 << 7;
        const FN_LT = 1 << 8;
        const FN_MHALF = 1 << 10;
        const FN_MPAR = 1 << 11;
        const FN_MLO = 1 << 12;
        const FN_MHI = 1 << 13;
        const FN_MLOAD = 1 << 15;
        const SP_INDICATOR = 1 << 16;
        const MEM_VISUALIZER = 1 << 17;
        const CS_VISUALIZER = 1 << 18;
        const FN_GE = 1 << 19;
        const FN_INRANGE = 1 << 20;
        const G0_INDICATOR = 1 << 22;
        const FN_EQ1 = 1 << 23;
    }
}

#[derive(Default)]
struct UsageScan {
    uses_getchar: bool,
    uses_random: bool,
    uses_memory_addr: bool,
    uses_memory_load: bool,
    uses_eq: bool,
    uses_ne: bool,
    uses_ge: bool,
    uses_bitcount: bool,
    uses_mem_inc: bool,
}

#[derive(Clone)]
struct MemStoreByte {
    cell: String,
    parity: String,
    /// Linear byte address (only meaningful when `ok`).
    addr: String,
    val: String,
    ok: String,
}

#[derive(Clone)]
struct MemStorePair {
    first: MemStoreByte,
    second: Option<MemStoreByte>,
}

#[derive(Clone)]
struct MemRead {
    byte: String,
    ok: String,
}

#[derive(Clone)]
struct CsStore {
    idx: String,
    parity: String,
    val: String,
    ok: String,
}

#[derive(Clone)]
struct CsRead {
    idx: String,
    parity: String,
    ok: String,
}

struct TermResult {
    pc_expr: String,
    trap_expr: String,
    exit_code_expr: Option<String>,
}

struct JsCoprocessorSetup {
    op_code: u8,
    lhs: [String; 4],
    rhs: [String; 4],
}

/// Per-slot constancy info computed during logic emission, consumed by the
/// support emitter to inline literals into the memory-merge helper.
#[derive(Default)]
pub(super) struct MemSlotConsts {
    /// `ms_val[s]` (low byte of slot s) is Some(literal) when every PC writing
    /// to slot s uses the same integer literal. None means the value depends
    /// on PC (or on a non-literal expression).
    pub(super) ms_val: Vec<Option<String>>,
    /// Same as `ms_val` but for the high-byte half of paired stores.
    pub(super) ms_val_b: Vec<Option<String>>,
}

struct Emitter<'a> {
    program: &'a Ir8Program,
    entry_pc: u16,
    /// The original entry cycle when it was skipped as a no-op: nothing can
    /// reach it, so it is not emitted.
    skipped_entry: Option<u16>,
    /// Nothing can jump back to the entry cycle: it runs once, at start.
    entry_runs_once: bool,
    js_clock: bool,
    js_coprocessor: bool,
    js_memory: bool,
    js_mem_visualizer: bool,
    js_x86_regs_addr: Option<u32>,
    fast_pc: bool,
    js_clock_debugger: bool,
    mem_trap: bool,
    cs_trap: bool,
    indicators: bool,
    features: TemplateFeatures,
    memory_end: u32,
    mem_names: Vec<String>,
    mem_init: Vec<u16>,
    rom_words: Vec<i32>,
    uses_rom: bool,
    cs_names: Vec<String>,
    uses_exceptions: bool,
    uses_exc_payload: bool,
    uses_bitcount: bool,
    uses_mem_inc: bool,
    max_mem_store_slots: usize,
    max_mem_read_slots: usize,
    max_mem_addr_slots: usize,
    max_rom_slots: usize,
    max_cycle_temps: usize,
    live_out: Vec<std::collections::HashSet<u16>>,
    max_js_load_slots: usize,
    max_js_store_slots: usize,
    max_cs_store_slots: usize,
    max_cs_read_slots: usize,
    /// The memory dispatch merge `@function`: built from per-cycle store
    /// arms while emitting logic, printed with the support rules.
    mem_merge_fn: std::cell::OnceCell<String>,
}

pub fn emit_program(program: &Ir8Program, config: EmitConfig) -> anyhow::Result<String> {
    emit_html(&Emitter::new(program, config)?, program)
}

/// [`emit_program`], plus the memory layout as JSON: one
/// `{"key", "addr", "exec", "prev", "init"}` per two-byte cell. A cell's
/// current value is its execute snapshot `exec`; where that is not declared
/// (nothing reads it), the store snapshot `prev`; before the first store,
/// `init` (see [`Emitter::mem_prev_expr`]).
pub fn emit_program_with_memory_layout(
    program: &Ir8Program,
    config: EmitConfig,
) -> anyhow::Result<(String, String)> {
    let emitter = Emitter::new(program, config)?;
    let html = emit_html(&emitter, program)?;
    Ok((html, emitter.memory_layout_json()))
}

fn emit_html(emitter: &Emitter, program: &Ir8Program) -> anyhow::Result<String> {
    let mut props_css = String::new();
    let mut logic_css = String::new();
    let mut support_css = String::new();

    emitter.emit_properties(&mut props_css);
    emitter.emit_logic(&mut logic_css);
    emitter.emit_support(&mut support_css);

    if !emitter.fast_pc {
        let mut group_arms = String::new();
        Emitter::dedupe_pc_groups(&mut logic_css, &mut props_css, &mut group_arms);
        logic_css.push_str(&group_arms);
    }

    Emitter::collapse_slot_aliases(&mut logic_css, &mut support_css, &mut props_css);
    inline::inline_slot_indicators(&mut logic_css, &mut support_css);
    inline::fold_value_expressions(&mut logic_css, &mut support_css);
    let mut logic_doc = crate::css::parse_doc(&logic_css);
    let mut support_doc = crate::css::parse_doc(&support_css);
    let mut external = inline::build_external_refs(BASE_HTML);
    if emitter.js_memory {
        for name in ["jml_n", "jms_n"] {
            *external.entry(name.to_string()).or_insert(0) += 1;
        }
        for s in 0..emitter.max_js_load_slots {
            *external.entry(format!("jmla{s}")).or_insert(0) += 1;
            *external.entry(format!("jmlv{s}")).or_insert(0) += 1;
        }
        for s in 0..emitter.max_js_store_slots {
            *external.entry(format!("jmsa{s}")).or_insert(0) += 1;
            *external.entry(format!("jmsv{s}")).or_insert(0) += 1;
        }
        if emitter.max_rom_slots > 0 {
            *external.entry("jrom_n".to_string()).or_insert(0) += 1;
            for s in 0..emitter.max_rom_slots {
                *external.entry(format!("jroma{s}")).or_insert(0) += 1;
                for lane in 0..4u8 {
                    *external.entry(format!("jromv{s}_{lane}")).or_insert(0) += 1;
                }
            }
        }
    }
    // The debugger reads every `--r{n}` from JS: keep them all observable.
    let debugger_regs: Vec<String> = if emitter.js_clock_debugger {
        (0..program.num_vregs).map(|r| format!("--r{r}")).collect()
    } else {
        Vec::new()
    };
    inline::propagate_facts(
        &mut logic_doc,
        &mut support_doc,
        &props_css,
        &external,
        &debugger_regs,
    );
    inline::eliminate_dead_decls(&mut logic_doc, &mut support_doc, &external);
    inline::inline_tiny_functions(&mut logic_doc, &mut support_doc, BASE_HTML);
    let (logic_css, pc_rules_css, p2_pcs) = if emitter.fast_pc {
        let active_pcs: Vec<u16> = program
            .cycles
            .iter()
            .map(|c| c.pc.index())
            .filter(|&pc| Some(pc) != emitter.skipped_entry)
            .collect();
        inline::lower_to_fast_pc_rules(
            &mut logic_doc,
            &mut support_doc,
            &mut props_css,
            &active_pcs,
            emitter.js_memory,
            emitter.js_coprocessor,
        )
    } else {
        inline::bucket_pc_dispatches(&mut logic_doc, &mut props_css);
        inline::skip_base_pass(&mut logic_doc, &mut support_doc);
        let logic_css = if emitter.js_clock && !emitter.js_coprocessor {
            inline::print_phase_gated_logic(&logic_doc, emitter.js_memory)
        } else {
            crate::css::print_doc(&logic_doc)
        };
        (logic_css, String::new(), Vec::new())
    };
    let support_css = crate::css::print_doc(&support_doc);

    let terminal_pcs = TrapCode::TERMINAL
        .iter()
        .map(|code| code.pc().to_string())
        .collect::<Vec<_>>()
        .join(", ");
    let debugger_cycles = if emitter.js_clock_debugger {
        emitter.build_debugger_cycles_json()
    } else {
        String::from("{}")
    };
    // Cell `byte / 2` lies in chunk `byte / (2 * READ_LOOKUP_CHUNK)`.
    let mload_read = Emitter::read_call(
        "--read_m16",
        emitter.mem_names.len(),
        "--mhalf(var(--byte))",
        Some(&format!(
            "round(down, var(--byte) / {})",
            2 * READ_LOOKUP_CHUNK
        )),
    );
    let js_mem_size = emitter.memory_end.to_string();
    let js_mem_init_b64 = if emitter.js_memory {
        let trimmed_end = program
            .init_bytes
            .iter()
            .rposition(|&b| b != 0)
            .map_or(0, |i| i + 1);
        encode_base64(&program.init_bytes[..trimmed_end])
    } else {
        String::new()
    };
    let js_rom_b64 = if emitter.js_memory && emitter.max_rom_slots > 0 {
        let trimmed_words = emitter
            .rom_words
            .iter()
            .rposition(|&w| w != 0)
            .map_or(0, |i| i + 1);
        let mut rom_bytes = Vec::with_capacity(trimmed_words * 4);
        for &w in &emitter.rom_words[..trimmed_words] {
            rom_bytes.extend_from_slice(&w.to_le_bytes());
        }
        encode_base64(&rom_bytes)
    } else {
        String::new()
    };
    let terminal_id_attr = String::new();
    let entry_pc_str = emitter.entry_pc.to_string();
    let p2_pcs_str = p2_pcs
        .iter()
        .map(|pc| pc.to_string())
        .collect::<Vec<_>>()
        .join(",");
    let kb_read_pcs_str = program
        .cycles
        .iter()
        .filter(|c| {
            c.ops
                .iter()
                .any(|op| matches!(op.kind, Inst8Kind::Getchar { .. }))
        })
        .map(|c| c.pc.index().to_string())
        .collect::<Vec<_>>()
        .join(",");
    let js_x86_regs_addr_str = emitter
        .js_x86_regs_addr
        .map_or_else(|| "0".to_string(), |a| a.to_string());
    let mut html = BASE_HTML.to_string();
    for (ph, rep) in [
        (PROPS_PLACEHOLDER, props_css.as_str()),
        (LOGIC_PLACEHOLDER, logic_css.as_str()),
        (PC_RULES_PLACEHOLDER, pc_rules_css.as_str()),
        (TERMINAL_ID_PLACEHOLDER, terminal_id_attr.as_str()),
        (ENTRY_PC_PLACEHOLDER, entry_pc_str.as_str()),
        (P2_PCS_PLACEHOLDER, p2_pcs_str.as_str()),
        (KB_READ_PCS_PLACEHOLDER, kb_read_pcs_str.as_str()),
        (SUPPORT_PLACEHOLDER, support_css.as_str()),
        (TERMINAL_PCS_PLACEHOLDER, &terminal_pcs),
        (DEBUGGER_CYCLES_PLACEHOLDER, &debugger_cycles),
        (MLOAD_READ_PLACEHOLDER, &mload_read),
        (JS_MEM_SIZE_PLACEHOLDER, &js_mem_size),
        (JS_MEM_INIT_B64_PLACEHOLDER, &js_mem_init_b64),
        (JS_ROM_B64_PLACEHOLDER, &js_rom_b64),
        (JS_X86_REGS_ADDR_PLACEHOLDER, &js_x86_regs_addr_str),
    ] {
        html = render(&html, ph, rep)?;
    }
    let html = emitter.apply_template_features(html, &[&logic_css, &pc_rules_css, &support_css])?;
    Ok(map_style_bodies(&html, compact_css_run))
}

/// Drop optional whitespace inside every `<style>` block: after `:`, `;` and
/// `,`, and around `*` / `/` inside parentheses (math). Blink re-tokenizes
/// custom property values on every style recalc (untaken `if()` arms
/// included), so whitespace tokens are a measurable per-frame cost.
pub fn compact_css_tokens(html: &str) -> String {
    map_style_bodies(html, compact_css_tokens_run)
}

/// Copies `html`, passing the body of every `<style>` block through `run`.
fn map_style_bodies(html: &str, run: fn(&str, &mut String)) -> String {
    let mut out = String::with_capacity(html.len());
    let mut search_from = 0;
    while let Some(rel) = html[search_from..].find("<style") {
        let open_tag = search_from + rel;
        let Some(gt_rel) = html[open_tag..].find('>') else {
            break;
        };
        let body_start = open_tag + gt_rel + 1;
        let Some(close_rel) = html[body_start..].find("</style>") else {
            break;
        };
        let body_end = body_start + close_rel;
        out.push_str(&html[search_from..body_start]);
        run(&html[body_start..body_end], &mut out);
        search_from = body_end;
    }
    out.push_str(&html[search_from..]);
    out
}

fn compact_css_tokens_run(s: &str, out: &mut String) {
    let bytes = s.as_bytes();
    let mut depth = 0i32;
    let mut i = 0;
    while i < bytes.len() {
        let b = bytes[i];
        if b == b'"' || b == b'\'' {
            let end = skip_css_string(bytes, i);
            out.push_str(&s[i..end]);
            i = end;
            continue;
        }
        match b {
            b'(' => depth += 1,
            b')' => depth -= 1,
            b' ' => {
                let prev = out.as_bytes().last().copied();
                let next = bytes.get(i + 1).copied();
                let after_sep = matches!(prev, Some(b':' | b';' | b','));
                let math_op = depth > 0
                    && (matches!(prev, Some(b'*' | b'/')) || matches!(next, Some(b'*' | b'/')));
                if after_sep || math_op {
                    i += 1;
                    continue;
                }
            }
            _ => {}
        }
        let ch = s[i..].chars().next().expect("index is on a char boundary");
        out.push(ch);
        i += ch.len_utf8();
    }
}

fn compact_css_run(s: &str, out: &mut String) {
    let bytes = s.as_bytes();
    let mut i = 0;
    let mut last_was_ws = false;
    let mut saw_newline = false;
    let mut last_non_ws: Option<u8> = None;
    while i < bytes.len() {
        let b = bytes[i];
        if b == b'"' || b == b'\'' {
            let end = skip_css_string(bytes, i);
            out.push_str(&s[i..end]);
            last_was_ws = false;
            saw_newline = false;
            last_non_ws = Some(bytes[end - 1]);
            i = end;
            continue;
        }
        if b == b' ' || b == b'\t' || b == b'\n' || b == b'\r' {
            saw_newline |= b == b'\n';
            if !last_was_ws {
                let break_safe = matches!(last_non_ws, Some(b';' | b'{' | b'}'));
                if saw_newline && break_safe {
                    out.push('\n');
                } else {
                    out.push(' ');
                }
                last_was_ws = true;
            }
            i += 1;
            continue;
        }
        out.push(b as char);
        last_was_ws = false;
        saw_newline = false;
        last_non_ws = Some(b);
        i += 1;
    }
}

fn json_string(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                let _ = write!(out, "\\u{:04x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

fn render(template: &str, placeholder: &str, replacement: &str) -> anyhow::Result<String> {
    let idx = template.find(placeholder).with_context(|| {
        format!(
            "template placeholder {} must appear exactly once (found 0)",
            placeholder
        )
    })?;
    let tail = &template[idx + placeholder.len()..];
    anyhow::ensure!(
        !tail.contains(placeholder),
        "template placeholder {} must appear exactly once",
        placeholder
    );
    let mut out = String::with_capacity(template.len() - placeholder.len() + replacement.len());
    out.push_str(&template[..idx]);
    out.push_str(replacement);
    out.push_str(tail);
    Ok(out)
}

impl<'a> Emitter<'a> {
    fn new(program: &'a Ir8Program, config: EmitConfig) -> anyhow::Result<Self> {
        let entry_pc = program
            .func_entries
            .get(program.entry_func as usize)
            .map(|p| p.index())
            .unwrap_or(0);
        let runs_once = Self::entry_runs_once(program, entry_pc);
        let skip_to = runs_once
            .then(|| Self::trivial_entry_target(program, entry_pc))
            .flatten();
        let skipped_entry = skip_to.map(|_| entry_pc);
        let entry_pc = skip_to.unwrap_or(entry_pc);
        // A skipped entry still jumps to the new one, so the new entry is
        // not known to run only once.
        let entry_runs_once = runs_once && skipped_entry.is_none();

        let js_memory = config.js_memory();
        let memory_end = if config.memory_bytes_cap() == 0 {
            program.memory_end
        } else {
            config.memory_bytes_cap()
        };
        let (mem_names, mem_init) = if js_memory {
            (Vec::new(), Vec::new())
        } else {
            let mem_cells = (memory_end as usize).div_ceil(2);
            let mut mem_init = vec![0u16; mem_cells];
            for (i, cell) in mem_init.iter_mut().enumerate() {
                let lo = program.init_bytes.get(i * 2).copied().unwrap_or(0) as u16;
                let hi = program.init_bytes.get(i * 2 + 1).copied().unwrap_or(0) as u16;
                *cell = lo | (hi << 8);
            }
            let mem_hex_width = Self::cell_offset_hex_width(mem_cells);
            let mem_names = (0..mem_cells)
                .map(|i| Self::cell_name("m", i, mem_hex_width))
                .collect::<Vec<_>>();
            (mem_names, mem_init)
        };

        let rom_words: Vec<i32> = config
            .rom_bytes()
            .chunks(4)
            .map(|c| {
                let mut b = [0u8; 4];
                b[..c.len()].copy_from_slice(c);
                i32::from_le_bytes(b)
            })
            .collect();

        let (uses_callstack, uses_exceptions, uses_exc_payload, usage) =
            Self::scan_program(program);
        let cs_names = if uses_callstack {
            // Without recursion the call stack depth is bounded statically;
            // cells beyond it can never be touched, so don't emit them.
            let cs_slots = match Self::static_callstack_depth(program) {
                Some(depth) => config.callstack_slots_cap().min(depth.max(1)),
                None => config.callstack_slots_cap(),
            };
            let cs_hex_width = Self::cell_offset_hex_width(cs_slots);
            (0..cs_slots)
                .map(|i| Self::cell_name("cs", i, cs_hex_width))
                .collect::<Vec<_>>()
        } else {
            Vec::new()
        };
        // Increments use the store merge machinery: they need a store slot.
        let mut max_mem_store_slots = if js_memory {
            0
        } else {
            usize::from(usage.uses_mem_inc)
        };
        let mut max_mem_read_slots = 0usize;
        let mut max_mem_addr_slots = 0usize;
        let mut max_rom_slots = 0usize;
        let mut uses_rom = false;
        let mut max_js_load_slots = 0usize;
        let mut max_js_store_slots = 0usize;
        let mut max_cs_store_slots = 0usize;
        let mut max_cs_read_slots = 0usize;
        for cycle in &program.cycles {
            let mut mem_stores = 0usize;
            let mut mem_reads = 0usize;
            let mut cs_stores = 0usize;
            let mut cs_reads = 0usize;
            let mut addr_counts: HashMap<crate::ir8::Addr, usize> = HashMap::new();
            let mut rom_addrs: std::collections::HashSet<crate::ir8::Addr> =
                std::collections::HashSet::new();
            for op in &cycle.ops {
                match op.kind {
                    Inst8Kind::StoreMem { addr, .. } => {
                        mem_stores += 1;
                        *addr_counts.entry(addr).or_insert(0) += 1;
                    }
                    Inst8Kind::LoadMem { addr, .. } => {
                        mem_reads += 1;
                        *addr_counts.entry(addr).or_insert(0) += 1;
                    }
                    Inst8Kind::MemInc32 { addr, .. } => {
                        // Computes two bounds addresses.
                        *addr_counts.entry(addr).or_insert(0) += 2;
                    }
                    Inst8Kind::RomReadByte { idx, .. } => {
                        uses_rom = true;
                        if idx.imm_value().is_none() {
                            rom_addrs.insert(idx);
                        }
                    }
                    Inst8Kind::CsStore { .. } | Inst8Kind::CsStorePc { .. } => cs_stores += 1,
                    Inst8Kind::CsLoad { .. } | Inst8Kind::CsLoadPc { .. } => cs_reads += 1,
                    _ => {}
                }
            }
            let addr_slots = addr_counts.values().filter(|&&n| n >= 2).count();
            if js_memory {
                max_js_load_slots = max_js_load_slots.max(mem_reads);
                max_js_store_slots = max_js_store_slots.max(mem_stores);
            } else {
                max_mem_store_slots = max_mem_store_slots.max(mem_stores.div_ceil(2));
                max_mem_read_slots = max_mem_read_slots.max(mem_reads);
            }
            max_mem_addr_slots = max_mem_addr_slots.max(addr_slots);
            max_rom_slots = max_rom_slots.max(rom_addrs.len());
            max_cs_store_slots = max_cs_store_slots.max(cs_stores);
            max_cs_read_slots = max_cs_read_slots.max(cs_reads);
        }
        let features = Self::compute_template_features(
            &usage,
            uses_callstack,
            !program.global_init.is_empty(),
            config.visualizers() && !js_memory,
            max_mem_store_slots > 0
                || max_mem_read_slots > 0
                || (uses_callstack && (max_cs_store_slots > 0 || max_cs_read_slots > 0)),
        );

        let fast_pc = config.fast_pc();
        let max_cycle_temps = if fast_pc {
            program
                .cycles
                .iter()
                .map(|c| c.ops.iter().filter(|op| op.dst.is_some()).count())
                .max()
                .unwrap_or(0)
        } else {
            0
        };
        let live_out = if fast_pc && !uses_exceptions {
            Self::compute_cycle_liveness(program)
        } else {
            Vec::new()
        };

        Ok(Self {
            program,
            entry_pc,
            skipped_entry,
            entry_runs_once,
            js_clock: config.js_clock(),
            js_coprocessor: config.js_coprocessor(),
            js_memory,
            js_mem_visualizer: config.visualizers() && js_memory,
            js_x86_regs_addr: if config.visualizers() && js_memory {
                config.js_x86_regs_addr
            } else {
                None
            },
            fast_pc,
            js_clock_debugger: config.js_clock_debugger(),
            mem_trap: config.mem_trap(),
            cs_trap: config.cs_trap(),
            indicators: config.indicators(),
            features,
            memory_end,
            mem_names,
            mem_init,
            rom_words,
            uses_rom,
            cs_names,
            uses_exceptions,
            uses_exc_payload,
            uses_bitcount: usage.uses_bitcount,
            uses_mem_inc: if js_memory { false } else { usage.uses_mem_inc },
            max_mem_store_slots,
            max_mem_read_slots,
            max_mem_addr_slots,
            max_rom_slots,
            max_cycle_temps,
            live_out,
            max_js_load_slots,
            max_js_store_slots,
            max_cs_store_slots,
            max_cs_read_slots,
            mem_merge_fn: std::cell::OnceCell::new(),
        })
    }

    /// Backward register liveness across scheduled cycles for `--fast-pc`
    /// cross-PC dead-register pruning.
    fn compute_cycle_liveness(program: &Ir8Program) -> Vec<std::collections::HashSet<u16>> {
        use std::collections::HashSet;
        let n = program.cycles.len();
        let pc_to_idx: HashMap<u16, usize> = program
            .cycles
            .iter()
            .enumerate()
            .map(|(i, c)| (c.pc.index(), i))
            .collect();

        // Collect all continuation PCs (conservative Return targets).
        let mut all_cont_idxs: Vec<usize> = Vec::new();
        for c in &program.cycles {
            if let Terminator8::CallSetup { cont, .. } = c.terminator
                && let Some(&idx) = pc_to_idx.get(&cont.index())
            {
                all_cont_idxs.push(idx);
            }
        }

        let mut succs: Vec<Vec<usize>> = vec![Vec::new(); n];
        let mut uses: Vec<HashSet<u16>> = vec![HashSet::new(); n];
        let mut defs: Vec<HashSet<u16>> = vec![HashSet::new(); n];

        for (i, c) in program.cycles.iter().enumerate() {
            let mut has_blocking_getchar = false;
            for op in &c.ops {
                if matches!(op.kind, Inst8Kind::Getchar { blocking: true }) {
                    has_blocking_getchar = true;
                }
                for u in op.uses() {
                    let r = u.expect_vreg();
                    if !defs[i].contains(&r) {
                        uses[i].insert(r);
                    }
                }
                if let Some(d) = op.dst {
                    defs[i].insert(d.expect_vreg());
                }
            }
            for u in c.terminator.uses() {
                let r = u.expect_vreg();
                if !defs[i].contains(&r) {
                    uses[i].insert(r);
                }
            }
            if has_blocking_getchar {
                succs[i].push(i);
            }
            let mut push_pc = |pc: crate::ir8::Pc| {
                if let Some(&idx) = pc_to_idx.get(&pc.index()) {
                    succs[i].push(idx);
                }
            };
            match &c.terminator {
                Terminator8::Goto(pc) => push_pc(*pc),
                Terminator8::Branch {
                    if_true, if_false, ..
                } => {
                    push_pc(*if_true);
                    push_pc(*if_false);
                }
                Terminator8::Switch {
                    targets, default, ..
                } => {
                    for &t in targets {
                        push_pc(t);
                    }
                    push_pc(*default);
                }
                Terminator8::CallSetup {
                    callee_entry,
                    cont,
                    callee_arg_vregs,
                    ..
                } => match callee_entry {
                    CallTarget::Pc(pc) => {
                        push_pc(*pc);
                        push_pc(*cont);
                        for w in callee_arg_vregs {
                            for b in w.bytes() {
                                if let Val8::VReg(r) = b {
                                    defs[i].insert(r);
                                }
                            }
                        }
                    }
                    CallTarget::Builtin(_) => {
                        push_pc(*cont);
                        for r in 0..4u16 {
                            defs[i].insert(r);
                        }
                    }
                },
                Terminator8::Return { val } => {
                    succs[i].extend_from_slice(&all_cont_idxs);
                    if let Some(vw) = val {
                        for r in 0..4u16 {
                            defs[i].insert(r);
                        }
                        if vw.hi.is_some() {
                            for r in 4..8u16 {
                                defs[i].insert(r);
                            }
                        }
                    }
                }
                Terminator8::Exit { .. } | Terminator8::Trap(_) => {}
            }
        }

        let mut live_in: Vec<HashSet<u16>> = vec![HashSet::new(); n];
        let mut live_out: Vec<HashSet<u16>> = vec![HashSet::new(); n];

        loop {
            let mut changed = false;
            for i in (0..n).rev() {
                let mut new_out = HashSet::new();
                for &s in &succs[i] {
                    new_out.extend(live_in[s].iter().copied());
                }
                let mut new_in = uses[i].clone();
                for &r in &new_out {
                    if !defs[i].contains(&r) {
                        new_in.insert(r);
                    }
                }
                if new_out != live_out[i] || new_in != live_in[i] {
                    live_out[i] = new_out;
                    live_in[i] = new_in;
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }

        live_out
    }

    /// Upper bound on the call stack cells any execution touches, or `None`
    /// when it cannot be bounded (recursion, or a loop that keeps growing the
    /// stack). Within each function `cs_sp` is tracked relative to its entry
    /// along every path; a function needs `max(sp + offset + 1)` over its
    /// stack accesses and `sp + depth(callee)` over its calls.
    fn static_callstack_depth(program: &Ir8Program) -> Option<usize> {
        use crate::ir8::Pc;
        let by_pc: HashMap<Pc, &crate::ir8::Cycle> =
            program.cycles.iter().map(|c| (c.pc, c)).collect();
        let entry = *program.func_entries.get(program.entry_func as usize)?;
        let limit = program.cycles.len() as i64 * 64 + 1024;

        fn depth(
            f: Pc,
            by_pc: &HashMap<Pc, &crate::ir8::Cycle>,
            limit: i64,
            memo: &mut HashMap<Pc, (i64, i64)>,
            active: &mut std::collections::HashSet<Pc>,
        ) -> Option<(i64, i64)> {
            if let Some(&d) = memo.get(&f) {
                return Some(d);
            }
            if !active.insert(f) {
                return None; // recursion
            }
            // Highest `cs_sp` (relative to entry) on entry to each cycle.
            let mut sp_at: HashMap<Pc, i64> = HashMap::new();
            let mut work = vec![(f, 0i64)];
            let mut need = 0i64;
            // Highest `cs_sp` change seen at a return (the callee pops the
            // RA its caller pushed, so this is usually negative).
            let mut ret_delta: Option<i64> = None;
            while let Some((pc, sp_in)) = work.pop() {
                match sp_at.get(&pc) {
                    Some(&seen) if seen >= sp_in => continue,
                    Some(_) if sp_in > limit => return None, // unbounded growth
                    _ => {}
                }
                sp_at.insert(pc, sp_in);
                let cycle = by_pc.get(&pc)?;
                let mut sp = sp_in;
                for op in &cycle.ops {
                    match op.kind {
                        Inst8Kind::CsAlloc(n) => sp += i64::from(n),
                        Inst8Kind::CsFree(n) => sp -= i64::from(n),
                        Inst8Kind::CsStore { offset, .. } | Inst8Kind::CsLoad { offset } => {
                            need = need.max(sp + i64::from(offset / 2) + 1);
                        }
                        Inst8Kind::CsStorePc { offset, .. } | Inst8Kind::CsLoadPc { offset } => {
                            need = need.max(sp + i64::from(offset) + 1);
                        }
                        _ => {}
                    }
                }
                need = need.max(sp);
                match &cycle.terminator {
                    Terminator8::CallSetup {
                        callee_entry, cont, ..
                    } => {
                        let mut after = sp;
                        if let CallTarget::Pc(callee) = callee_entry {
                            let (callee_need, callee_ret) =
                                depth(*callee, by_pc, limit, memo, active)?;
                            need = need.max(sp + callee_need);
                            if *callee == *cont {
                                // Tail call: transfers directly to callee; callee's
                                // return is this function's return (do not re-walk cont).
                                ret_delta = Some(
                                    ret_delta.map_or(sp + callee_ret, |d| d.max(sp + callee_ret)),
                                );
                                continue;
                            }
                            after = sp + callee_ret;
                        }
                        work.push((*cont, after));
                    }
                    Terminator8::Return { .. } => {
                        ret_delta = Some(ret_delta.map_or(sp, |d| d.max(sp)));
                    }
                    t => work.extend(t.successors().into_iter().map(|s| (s, sp))),
                }
            }
            active.remove(&f);
            let out = (need, ret_delta.unwrap_or(0));
            memo.insert(f, out);
            Some(out)
        }
        let (d, _) = depth(
            entry,
            &by_pc,
            limit,
            &mut HashMap::new(),
            &mut std::collections::HashSet::new(),
        )?;
        usize::try_from(d).ok()
    }

    /// True when no terminator, call, or saved return address can transfer
    /// control to `entry_pc`, i.e. it executes exactly once, at start.
    fn entry_runs_once(program: &Ir8Program, entry_pc: u16) -> bool {
        program.cycles.iter().all(|cycle| {
            let stored = cycle.ops.iter().any(
                |op| matches!(op.kind, Inst8Kind::CsStorePc { val, .. } if val.index() == entry_pc),
            );
            let callee = match cycle.terminator {
                Terminator8::CallSetup {
                    callee_entry: CallTarget::Pc(c),
                    ..
                } => Some(c),
                _ => None,
            };
            !stored
                && (cycle.terminator.successors().into_iter())
                    .chain(callee)
                    .all(|t| t.index() != entry_pc)
        })
    }

    /// A run-once entry cycle that only rewrites initial values (registers
    /// start at 0, globals at their init) and then jumps on does nothing:
    /// returns its target, to start there instead and save a frame.
    fn trivial_entry_target(program: &Ir8Program, entry_pc: u16) -> Option<u16> {
        let cycle = program.cycles.iter().find(|c| c.pc.index() == entry_pc)?;
        let Terminator8::Goto(next) = cycle.terminator else {
            return None;
        };
        let noop = cycle.ops.iter().all(|op| match op.kind {
            Inst8Kind::Copy(v) => op.dst.is_some() && v.imm_value() == Some(0),
            Inst8Kind::GlobalSetByte {
                global_idx,
                lane,
                val,
            } => val.imm_value().map(u32::from) == Some(program.global_init_byte(global_idx, lane)),
            _ => false,
        });
        noop.then_some(next.index())
    }

    fn uses_callstack(&self) -> bool {
        !self.cs_names.is_empty()
    }

    fn cell_offset_hex_width(cell_count: usize) -> usize {
        let max_offset = cell_count.saturating_sub(1).saturating_mul(2);
        let mut width = 1usize;
        let mut value = max_offset;
        while value >= 16 {
            value /= 16;
            width += 1;
        }
        width
    }

    fn cell_name(prefix: &str, cell_index: usize, hex_width: usize) -> String {
        format!(
            "--{}{offset:0width$x}",
            prefix,
            offset = cell_index * 2,
            width = hex_width
        )
    }

    fn global_name(global_idx: u32) -> String {
        format!("g{}", global_idx)
    }

    fn global_lane_name(global_idx: u32, lane: u8) -> String {
        format!("--{}_{}", Self::global_name(global_idx), lane)
    }

    fn staged_global_lane_name(stage: u8, global_idx: u32, lane: u8) -> String {
        format!("--_{}{}_{}", stage, Self::global_name(global_idx), lane)
    }

    fn scan_program(program: &Ir8Program) -> (bool, bool, bool, UsageScan) {
        let mut uses_callstack = false;
        let mut uses_exceptions = false;
        let mut uses_exc_payload = false;
        let mut usage = UsageScan::default();
        for cycle in &program.cycles {
            for op in &cycle.ops {
                match &op.kind {
                    Inst8Kind::CsStore { .. }
                    | Inst8Kind::CsLoad { .. }
                    | Inst8Kind::CsStorePc { .. }
                    | Inst8Kind::CsLoadPc { .. }
                    | Inst8Kind::CsAlloc(_)
                    | Inst8Kind::CsFree(_) => uses_callstack = true,
                    Inst8Kind::ExcPayloadSet { .. } | Inst8Kind::ExcPayloadGet { .. } => {
                        uses_exceptions = true;
                        uses_exc_payload = true;
                    }
                    Inst8Kind::ExcFlagSet { .. }
                    | Inst8Kind::ExcFlagGet
                    | Inst8Kind::ExcTagSet { .. }
                    | Inst8Kind::ExcTagGet { .. } => uses_exceptions = true,
                    Inst8Kind::Getchar { .. } => {
                        usage.uses_getchar = true;
                        usage.uses_ne = true;
                    }
                    Inst8Kind::RandomByte { .. } => usage.uses_random = true,
                    Inst8Kind::LoadMem { .. } => {
                        usage.uses_memory_addr = true;
                        usage.uses_memory_load = true;
                    }
                    Inst8Kind::StoreMem { .. } => usage.uses_memory_addr = true,
                    Inst8Kind::MemInc32 { .. } => usage.uses_mem_inc = true,
                    Inst8Kind::Eq(_, _) => usage.uses_eq = true,
                    Inst8Kind::Ne(_, _) => usage.uses_ne = true,
                    Inst8Kind::GeU(_, _) => usage.uses_ge = true,
                    _ => {}
                }
            }
            if let Terminator8::CallSetup {
                callee_entry: CallTarget::Builtin(BuiltinId::Clz32 | BuiltinId::Ctz32),
                ..
            } = cycle.terminator
            {
                usage.uses_ne = true;
                usage.uses_bitcount = true;
            }
            if matches!(cycle.terminator, Terminator8::Switch { .. }) {
                usage.uses_eq = true;
            }
        }
        (uses_callstack, uses_exceptions, uses_exc_payload, usage)
    }

    fn compute_template_features(
        usage: &UsageScan,
        uses_callstack: bool,
        has_globals: bool,
        visualizers: bool,
        has_slot_eq: bool,
    ) -> TemplateFeatures {
        type F = TemplateFeatures;
        let mut features = F::PROP_FB | F::PROP_RA | F::FN_SEL | F::FN_LT | F::FN_MLO | F::FN_MHI;
        for (cond, flags) in [
            (visualizers, F::MEM_VISUALIZER),
            (usage.uses_getchar, F::PROP_KB),
            (usage.uses_random, F::PROP_RNG),
            (usage.uses_memory_addr, F::FN_MHALF | F::FN_MPAR | F::FN_GE),
            (
                usage.uses_memory_load,
                F::FN_MLOAD | F::FN_MHALF | F::FN_MPAR | F::FN_EQZ | F::FN_NEZ,
            ),
            (usage.uses_eq || has_slot_eq, F::FN_EQ | F::FN_EQZ),
            (usage.uses_ne, F::FN_NE | F::FN_NEZ | F::FN_EQZ),
            (usage.uses_ge, F::FN_GE),
            (has_globals, F::G0_INDICATOR),
            (
                uses_callstack,
                F::SP_INDICATOR
                    | F::FN_GE
                    | F::FN_INRANGE
                    | if visualizers {
                        F::CS_VISUALIZER
                    } else {
                        F::empty()
                    },
            ),
        ] {
            if cond {
                features |= flags;
            }
        }
        features
    }

    fn apply_marked_section(
        out: &mut String,
        start: &str,
        end: &str,
        keep: bool,
    ) -> anyhow::Result<()> {
        fn marker_line_bounds(s: &str, marker_idx: usize) -> (usize, usize) {
            let line_start = s[..marker_idx].rfind('\n').map(|i| i + 1).unwrap_or(0);
            let line_end = s[marker_idx..]
                .find('\n')
                .map(|i| marker_idx + i + 1)
                .unwrap_or(s.len());
            (line_start, line_end)
        }

        let start_count = out.match_indices(start).count();
        let end_count = out.match_indices(end).count();
        anyhow::ensure!(
            start_count == end_count,
            "template marker counts differ for {} and {} ({} vs {})",
            start,
            end,
            start_count,
            end_count
        );

        while let Some(start_idx) = out.find(start) {
            let after_start = start_idx + start.len();
            let rel_end_idx = out[after_start..].find(end).with_context(|| {
                format!("template marker {} is missing matching {}", start, end)
            })?;
            let end_idx = after_start + rel_end_idx;
            let (start_line_start, start_line_end) = marker_line_bounds(out, start_idx);
            let (end_line_start, end_line_end) = marker_line_bounds(out, end_idx);
            if keep {
                out.replace_range(end_line_start..end_line_end, "");
                out.replace_range(start_line_start..start_line_end, "");
            } else {
                out.replace_range(start_line_start..end_line_end, "");
            }
        }
        Ok(())
    }

    fn build_debugger_cycles_json(&self) -> String {
        let mut out = String::from("{");
        for (i, cycle) in self.program.cycles.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            let _ = write!(out, "\"{}\":[", cycle.pc.index());
            for op in &cycle.ops {
                let _ = write!(out, "{},", json_string(&crate::print::format_inst8(op)));
            }
            let _ = write!(
                out,
                "{}]",
                json_string(&crate::print::format_term8(&cycle.terminator))
            );
        }
        out.push('}');
        out
    }

    /// Helper `@function`s actually called by the final CSS after folding,
    /// dead-declaration elimination, and late-pass inlining.
    fn helpers_called(css: &[&str]) -> TemplateFeatures {
        type F = TemplateFeatures;
        const HELPERS: [(&str, TemplateFeatures); 14] = [
            ("--sel(", F::FN_SEL),
            ("--eqz(", F::FN_EQZ),
            ("--nez(", F::FN_NEZ),
            ("--eq(", F::FN_EQ),
            ("--eq1(", F::FN_EQ1),
            ("--ne(", F::FN_NE),
            ("--lt(", F::FN_LT),
            ("--ge(", F::FN_GE),
            ("--inrange(", F::FN_INRANGE),
            ("--mhalf(", F::FN_MHALF),
            ("--mpar(", F::FN_MPAR),
            ("--mlo(", F::FN_MLO),
            ("--mhi(", F::FN_MHI),
            ("--mload(", F::FN_MLOAD),
        ];
        let calls = |text: &str, call: &str| {
            text.match_indices(call).any(|(i, _)| {
                !text[..i]
                    .bytes()
                    .next_back()
                    .is_some_and(crate::css::is_custom_name_cont)
            })
        };
        let mut out = HELPERS
            .into_iter()
            .filter(|(call, _)| css.iter().any(|text| calls(text, call)))
            .fold(F::empty(), |acc, (_, flag)| acc | flag);
        // Transitive dependencies inside base.html `@function` bodies:
        if out.contains(F::FN_INRANGE) {
            out |= F::FN_LT;
        }
        if out.contains(F::FN_MLOAD) {
            out |= F::FN_MHALF;
        }
        out
    }

    fn apply_template_features(&self, mut html: String, css: &[&str]) -> anyhow::Result<String> {
        type F = TemplateFeatures;
        const ALL_FNS: F = F::FN_SEL
            .union(F::FN_EQZ)
            .union(F::FN_NEZ)
            .union(F::FN_EQ)
            .union(F::FN_EQ1)
            .union(F::FN_NE)
            .union(F::FN_LT)
            .union(F::FN_GE)
            .union(F::FN_INRANGE)
            .union(F::FN_MHALF)
            .union(F::FN_MPAR)
            .union(F::FN_MLO)
            .union(F::FN_MHI)
            .union(F::FN_MLOAD);
        let f = &((self.features & !ALL_FNS) | Self::helpers_called(css));
        let has = |flag| f.contains(flag);
        for (keep, is_html, name) in [
            (has(F::PROP_FB), false, "PROP_FB"),
            (has(F::PROP_RA), false, "PROP_RA"),
            (has(F::PROP_KB), false, "PROP_KB"),
            (has(F::PROP_RNG), false, "PROP_RNG"),
            (has(F::FN_SEL), false, "FN_SEL"),
            (has(F::FN_EQZ), false, "FN_EQZ"),
            (has(F::FN_NEZ), false, "FN_NEZ"),
            (has(F::FN_EQ), false, "FN_EQ"),
            (has(F::FN_EQ1), false, "FN_EQ1"),
            (has(F::FN_NE), false, "FN_NE"),
            (has(F::FN_LT), false, "FN_LT"),
            (has(F::FN_GE), false, "FN_GE"),
            (has(F::FN_INRANGE), false, "FN_INRANGE"),
            (has(F::FN_MHALF), false, "FN_MHALF"),
            (has(F::FN_MPAR), false, "FN_MPAR"),
            (has(F::FN_MLO), false, "FN_MLO"),
            (has(F::FN_MHI), false, "FN_MHI"),
            (has(F::FN_MLOAD), false, "FN_MLOAD"),
            (self.indicators, false, "INDS_CSS"),
            (self.indicators, true, "INDS_HTML"),
            (
                self.indicators && has(F::SP_INDICATOR),
                false,
                "SP_INDICATOR_CSS",
            ),
            (
                self.indicators && has(F::SP_INDICATOR),
                true,
                "SP_INDICATOR_HTML",
            ),
            (
                self.indicators && has(F::G0_INDICATOR),
                false,
                "G0_INDICATOR_CSS",
            ),
            (
                self.indicators && has(F::G0_INDICATOR),
                true,
                "G0_INDICATOR_HTML",
            ),
            (has(F::MEM_VISUALIZER), false, "MEM_VISUALIZER_CSS"),
            (has(F::MEM_VISUALIZER), true, "MEM_VISUALIZER_HTML"),
            (has(F::CS_VISUALIZER), false, "CS_VISUALIZER_CSS"),
            (has(F::CS_VISUALIZER), true, "CS_VISUALIZER_HTML"),
            (has(F::PROP_KB), false, "KB_CSS"),
            (has(F::PROP_KB), false, "KB_HINT_CSS"),
            (has(F::PROP_KB), false, "KB_CLK_DEFAULT"),
            (has(F::PROP_KB) && !self.js_clock, false, "KB_INPUT_CSS"),
            (has(F::PROP_KB) && !self.js_clock, true, "KB_HTML_CSS_CLOCK"),
            (has(F::PROP_KB) && self.js_clock, true, "KB_HTML_JS_CLOCK"),
            (self.js_coprocessor, false, "JS_COPROCESSOR_RUNTIME"),
            (self.js_memory, false, "JS_MEMORY_RUNTIME"),
            (
                self.js_memory && self.max_rom_slots > 0,
                false,
                "JS_ROM_RUNTIME",
            ),
            (self.js_mem_visualizer, false, "JS_MEM_VIS_CSS"),
            (self.js_mem_visualizer, true, "JS_MEM_VIS_HTML"),
            (self.js_mem_visualizer, false, "JS_MEM_VIS_RUNTIME"),
            (
                self.js_x86_regs_addr.is_some(),
                false,
                "JS_X86_REGS_VIS_CSS",
            ),
            (
                self.js_x86_regs_addr.is_some(),
                true,
                "JS_X86_REGS_VIS_HTML",
            ),
            (
                self.js_x86_regs_addr.is_some(),
                false,
                "JS_X86_REGS_VIS_RUNTIME",
            ),
            (!self.fast_pc, false, "CONTAINER_CLK_CSS"),
            (self.fast_pc, false, "FAST_PC_CSS"),
            (!self.fast_pc, false, "CONTAINER_CLK_RUNTIME"),
            (self.fast_pc, false, "FAST_PC_RUNTIME"),
            (self.js_clock, true, "JS_CLOCK_RUNTIME"),
            (self.js_clock_debugger, false, "JS_CLOCK_DEBUGGER_CSS"),
            (self.js_clock_debugger, false, "JS_CLOCK_DEBUGGER_RUNTIME"),
            (
                self.js_clock && !self.js_clock_debugger,
                false,
                "JS_CLOCK_FAST_BATCH",
            ),
            (
                self.js_clock_debugger && has(F::PROP_RNG),
                false,
                "DEBUGGER_RNG",
            ),
        ] {
            let (start, end) = if is_html {
                (
                    format!("<!--__WSS_KEEP_{name}_START__-->"),
                    format!("<!--__WSS_KEEP_{name}_END__-->"),
                )
            } else {
                (
                    format!("/*__WSS_KEEP_{name}_START__*/"),
                    format!("/*__WSS_KEEP_{name}_END__*/"),
                )
            };
            Self::apply_marked_section(&mut html, &start, &end, keep)?;
        }
        Ok(html)
    }
}

fn encode_base64(bytes: &[u8]) -> String {
    const TABLE: &[u8; 64] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    let mut out = String::with_capacity(bytes.len().div_ceil(3) * 4);
    for chunk in bytes.chunks(3) {
        let b0 = chunk[0] as u32;
        let b1 = *chunk.get(1).unwrap_or(&0) as u32;
        let b2 = *chunk.get(2).unwrap_or(&0) as u32;
        let n = (b0 << 16) | (b1 << 8) | b2;
        out.push(TABLE[((n >> 18) & 63) as usize] as char);
        out.push(TABLE[((n >> 12) & 63) as usize] as char);
        out.push(if chunk.len() > 1 {
            TABLE[((n >> 6) & 63) as usize] as char
        } else {
            '='
        });
        out.push(if chunk.len() > 2 {
            TABLE[(n & 63) as usize] as char
        } else {
            '='
        });
    }
    out
}
