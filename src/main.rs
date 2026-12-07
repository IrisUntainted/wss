use crate::constants::{
    DEFAULT_CALLSTACK_SLOTS_CAP, DEFAULT_MAX_PHYS_REGS, DEFAULT_MEMORY_BYTES_CAP,
};
use crate::emit::{EmitConfig, emit_program, emit_program_with_memory_layout};
use crate::lower8::{Lower8Config, lower8_module_with_config};
use crate::module::decode_module_info;
use crate::print::{print_ir8_program, print_module_ast, print_module_ir, print_program};
use crate::regalloc::regalloc_with_config;
use crate::schedule::schedule_with_config;
use crate::validate::validate;
use crate::{lower::lower_module, parse::parse_module};
use anyhow::{Context, Result};
use clap::{ArgAction, Parser};
use std::path::PathBuf;

mod ast;
mod constants;
mod css;
mod dirty;
mod emit;
mod ir;
mod ir8;
mod lower;
mod lower8;
mod module;
mod opt8;
mod page;
mod parse;
mod print;
mod regalloc;
mod schedule;
mod validate;

/// A `--flag[=SEED]` argument: bare flag uses a random seed, `--flag=N` uses that seed.
#[derive(Debug, Clone, Copy)]
struct OptionalSeed(Option<u64>);

impl OptionalSeed {
    fn resolve(self, fallback: u64) -> u64 {
        self.0.unwrap_or_else(|| {
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .map(|d| d.as_nanos() as u64)
                .unwrap_or(fallback)
        })
    }
}

impl std::str::FromStr for OptionalSeed {
    type Err = std::num::ParseIntError;
    fn from_str(s: &str) -> Result<Self, Self::Err> {
        if s.is_empty() {
            Ok(Self(None))
        } else {
            Ok(Self(Some(s.parse()?)))
        }
    }
}

#[derive(Debug, Clone, Copy, Default)]
struct DumpConfig {
    ast: bool,
    ir: bool,
    ir8: bool,
    ir8_opt: bool,
    program: bool,
}

macro_rules! cli {
    (@build [$($acc:tt)*]) => {
        #[derive(Debug, Parser)]
        #[command(name = "wss")]
        #[command(about = "Transpile WebAssembly into an HTML/CSS runtime")]
        struct Cli { $($acc)* }
    };
    (@build [$($acc:tt)*] $(#[$m:meta])* seed $name:ident ($long:literal, $($extra:tt)+); $($rest:tt)*) => {
        cli!(@build [$($acc)*
            $(#[$m])*
            #[arg(long = $long, num_args = 0..=1, default_missing_value = "", require_equals = true, value_name = "SEED", $($extra)+)]
            $name: Option<OptionalSeed>,
        ] $($rest)*);
    };
    (@build [$($acc:tt)*] $(#[$m:meta])* flag $name:ident ($($arg:tt)+); $($rest:tt)*) => {
        cli!(@build [$($acc)* $(#[$m])* #[arg($($arg)+, action = ArgAction::SetTrue)] $name: bool,] $($rest)*);
    };
    (@build [$($acc:tt)*] $(#[$m:meta])* $name:ident : $ty:ty; $($rest:tt)*) => {
        cli!(@build [$($acc)* $(#[$m])* $name: $ty,] $($rest)*);
    };
    ($($body:tt)*) => { cli!(@build [] $($body)*); };
}

cli! {
    /// Input WebAssembly file.
    wasm_file: PathBuf;
    /// Output HTML path.
    #[arg(short, long, default_value = "a.html")]
    output: PathBuf;
    /// Runtime linear memory cap in bytes (max: 65536, 0 = use global 0 SP).
    #[arg(long = "memory-bytes", default_value_t = DEFAULT_MEMORY_BYTES_CAP)]
    memory_bytes: u32;
    /// Runtime callstack cap in 16-bit slots.
    #[arg(long = "stack-slots", default_value_t = DEFAULT_CALLSTACK_SLOTS_CAP)]
    stack_slots: usize;
    /// Enable JS-based clock stepping.
    flag js_clock (long = "js-clock", conflicts_with = "no_js_clock");
    /// Disable JS-based clock stepping.
    flag no_js_clock (long = "no-js-clock", conflicts_with = "js_clock");
    /// Enable JS coprocessor for div/rem and bitwise builtins.
    flag js_coprocessor (long = "js-coprocessor", conflicts_with = "no_js_clock");
    /// Back linear memory with a JS Uint8Array instead of CSS custom properties.
    flag js_memory (long = "js-memory", conflicts_with = "no_js_clock");
    /// Use O(1) `#pN` ID-based PC dispatch and sparse register write-ports.
    flag fast_pc (long = "fast-pc", conflicts_with_all = ["no_js_clock", "js_clock_debugger", "split_pc"]);
    /// Optional binary ROM image served via `rom_read(word_idx)`.
    #[arg(long = "rom")]
    rom: Option<PathBuf>;
    /// Optional linear-memory byte address of 8086tiny `regs16`/`regs8` for the live x86 registers visualizer (requires `--js-memory`).
    #[arg(long = "js-x86-regs", requires = "js_memory")]
    js_x86_regs: Option<u32>;
    /// Enable JS clock debugger popup with speed controls and step execution.
    flag js_clock_debugger (long = "js-clock-debugger", conflicts_with = "no_js_clock");
    /// Permute the program counter labels assigned by the scheduler.
    seed randomize_pc ("randomize-pc", conflicts_with_all = ["js_clock_debugger", "sparse_pc"]);
    /// Sample PC labels uniformly from the full 16-bit space.
    seed sparse_pc ("sparse-pc", conflicts_with = "js_clock_debugger");
    /// Rename CSS custom properties to short identifiers and alphabetise decls.
    seed minify_vars ("minify-vars", conflicts_with = "js_clock_debugger");
    /// Shuffle mutually exclusive `if()` arms.
    seed shuffle_arms ("shuffle-arms", conflicts_with = "js_clock_debugger");
    /// Reorder operands of commutative CSS operations.
    seed shuffle_ops ("shuffle-ops", conflicts_with = "js_clock_debugger");
    /// Permute `@property` and `@function` definitions.
    seed shuffle_at_rules ("shuffle-at-rules", conflicts_with = "js_clock_debugger");
    /// Add decoy integer fallbacks to `var()` references.
    seed decoy_fallbacks ("decoy-fallbacks", conflicts_with = "js_clock_debugger");
    /// Inject unreachable decoy arms into LUT `@function` definitions.
    seed decoy_arms ("decoy-arms", conflicts_with = "js_clock_debugger");
    /// Minify embedded `<script>` blocks.
    flag minify_js (long = "minify-js", conflicts_with = "js_clock_debugger");
    /// Split PC-keyed `if()` chains into helper decls (`--__{N}`).
    seed split_pc ("split-pc", conflicts_with = "js_clock_debugger");
    /// Max total physical regs (including reserved r0-r3) after register allocation.
    #[arg(long = "max-phys-regs", default_value_t = DEFAULT_MAX_PHYS_REGS)]
    max_phys_regs: u16;
    /// Skip embedding the invoking compile command as an HTML comment at the top of the artifact.
    flag no_embed_compile_command (long = "no-embed-compile-command");
    /// Also write the memory cell layout as JSON (for test harnesses).
    #[arg(long = "memory-layout", conflicts_with = "minify_vars")]
    memory_layout: Option<PathBuf>;
    /// Disable memory and callstack visualizers in the emitted runtime.
    flag no_visualizers (long = "no-visualizers");
    /// Skip the linear-memory bounds check; OOB accesses become silent.
    flag no_memory_trap (long = "no-memory-trap");
    /// Skip the callstack-overflow check; pushes past the cap wrap silently.
    flag no_callstack_trap (long = "no-callstack-trap");
    /// Drop the PC / SP / G0 indicator panel.
    flag no_indicators (long = "no-indicators");
    /// Dump all compiler stages to stdout.
    flag dump_all (long);
    /// Dump parsed AST to stdout.
    flag dump_ast (long);
    /// Dump lowered IR to stdout.
    flag dump_ir (long);
    /// Dump pre-optimization IR8 to stdout.
    flag dump_ir8 (long);
    /// Dump post-optimization IR8 to stdout.
    flag dump_ir8_opt (long);
    /// Dump scheduled program to stdout.
    flag dump_program (long);
}

impl Cli {
    fn js_clock_enabled(&self) -> bool {
        !self.no_js_clock
    }

    fn dump_config(&self) -> DumpConfig {
        DumpConfig {
            ast: self.dump_all || self.dump_ast,
            ir: self.dump_all || self.dump_ir,
            ir8: self.dump_all || self.dump_ir8,
            ir8_opt: self.dump_all || self.dump_ir8_opt,
            program: self.dump_all || self.dump_program,
        }
    }
}

fn dump_stage(enabled: bool, label: &str, f: impl FnOnce() -> String) {
    if enabled {
        println!("\n--- {label} ---\n");
        print!("{}", f());
    }
}

fn main() -> Result<()> {
    let args = Cli::parse();
    let js_clock = args.js_clock_enabled();
    let dump = args.dump_config();
    let fast_pc =
        args.fast_pc || (args.js_memory && !args.js_clock_debugger && args.split_pc.is_none());
    let emit_config = EmitConfig::new(
        args.memory_bytes,
        args.stack_slots,
        js_clock,
        args.js_coprocessor,
        args.js_clock_debugger,
        !args.no_visualizers,
        !args.no_memory_trap,
        !args.no_callstack_trap,
        !args.no_indicators,
    )?
    .with_js_memory(args.js_memory)?
    .with_js_x86_regs_addr(args.js_x86_regs)?
    .with_fast_pc(fast_pc)?;
    let emit_config = if let Some(rom_path) = &args.rom {
        let rom_bytes = std::fs::read(rom_path)
            .with_context(|| format!("failed to read ROM file '{}'", rom_path.display()))?;
        emit_config.with_rom_bytes(rom_bytes)
    } else {
        emit_config
    };

    let wasm_bytes = std::fs::read(&args.wasm_file).with_context(|| {
        format!(
            "failed to read WebAssembly file '{}'",
            args.wasm_file.display()
        )
    })?;

    let module_info = decode_module_info(&wasm_bytes)?;
    validate(&module_info, &wasm_bytes)?;

    let module = parse_module(module_info, &wasm_bytes)?;
    dump_stage(dump.ast, "AST", || print_module_ast(&module));

    let module = lower_module(module)?;
    dump_stage(dump.ir, "IR", || print_module_ir(&module));

    let mut ir8 = lower8_module_with_config(
        &module,
        args.memory_bytes,
        Lower8Config {
            js_coprocessor: args.js_coprocessor,
        },
    )?;
    dump_stage(dump.ir8, "IR8", || print_ir8_program(&ir8));

    opt8::run_with_config(&mut ir8, args.js_memory);
    dump_stage(dump.ir8_opt, "IR8 (opt)", || print_ir8_program(&ir8));

    let mut ir8 = regalloc_with_config(ir8, args.max_phys_regs, fast_pc)?;
    schedule_with_config(&mut ir8, fast_pc, args.js_memory, args.js_coprocessor)?;

    let mut seeds_used: Vec<(&'static str, u64)> = Vec::new();
    let mut take = |name: &'static str, slot: Option<OptionalSeed>, fallback: u64| {
        let s = slot?.resolve(fallback);
        seeds_used.push((name, s));
        Some(s)
    };
    if let Some(seed) = take("randomize-pc", args.randomize_pc, 0xDEADBEEF) {
        dirty::randomize::randomize_pcs(&mut ir8, seed)?;
    }
    if let Some(seed) = take("sparse-pc", args.sparse_pc, 0x005C_477E_5EED) {
        dirty::randomize::sparsify_pcs(&mut ir8, seed)?;
    }

    dump_stage(dump.program, "Program", || print_program(&ir8));

    let html = if let Some(path) = &args.memory_layout {
        let (html, layout) = emit_program_with_memory_layout(&ir8, emit_config)?;
        std::fs::write(path, layout)
            .with_context(|| format!("failed to write memory layout '{}'", path.display()))?;
        html
    } else {
        emit_program(&ir8, emit_config)?
    };
    let mut page = page::Page::from_html(&html);
    type PagePass = (
        &'static str,
        Option<OptionalSeed>,
        u64,
        fn(&mut page::Page, u64),
    );
    let page_passes: [PagePass; 7] = [
        (
            "split-pc",
            args.split_pc,
            0x5912_5912,
            dirty::minify::split_pc_branches,
        ),
        (
            "minify-vars",
            args.minify_vars,
            0xC0FFEE,
            dirty::minify::minify,
        ),
        (
            "shuffle-arms",
            args.shuffle_arms,
            0xBADF00D,
            dirty::minify::shuffle_arms_in_styles,
        ),
        (
            "shuffle-ops",
            args.shuffle_ops,
            0xFEEDFACE,
            dirty::minify::shuffle_commutative_ops,
        ),
        (
            "shuffle-at-rules",
            args.shuffle_at_rules,
            0xD15EA5E,
            dirty::minify::shuffle_at_rule_order,
        ),
        (
            "decoy-fallbacks",
            args.decoy_fallbacks,
            0xDEC0_FA11,
            dirty::minify::inject_var_fallbacks,
        ),
        (
            "decoy-arms",
            args.decoy_arms,
            0xBADC_0DE0,
            dirty::minify::inject_lut_decoy_arms,
        ),
    ];
    for (name, slot, fallback, f) in page_passes {
        if let Some(seed) = take(name, slot, fallback) {
            f(&mut page, seed);
        }
    }
    if args.minify_js {
        dirty::minify::minify_embedded_js(&mut page);
    }
    let mut result = page.print();
    result = emit::compact_css_tokens(&result);
    if !args.no_embed_compile_command {
        let cmd = std::env::args()
            .map(shell_quote)
            .collect::<Vec<_>>()
            .join(" ")
            .replace("-->", "--&gt;");
        let seeds_line = if seeds_used.is_empty() {
            String::new()
        } else {
            let pairs: Vec<String> = seeds_used.iter().map(|(n, s)| format!("{n}={s}")).collect();
            format!("\n<!-- seeds: {} -->", pairs.join(" "))
        };
        result = format!("<!-- compile command: {cmd} -->{seeds_line}\n{result}");
    }
    std::fs::write(&args.output, result)
        .with_context(|| format!("failed to write output HTML '{}'", args.output.display()))?;

    Ok(())
}

fn shell_quote(arg: String) -> String {
    if !arg.is_empty()
        && arg.bytes().all(|b| {
            b.is_ascii_alphanumeric() || matches!(b, b'_' | b'-' | b'.' | b'/' | b'=' | b':' | b',')
        })
    {
        arg
    } else {
        format!("'{}'", arg.replace('\'', "'\\''"))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use clap::error::ErrorKind;

    #[test]
    fn dump_all_enables_all_dump_stages() {
        let args = Cli::try_parse_from(["wss", "input.wasm", "--dump-all"]).unwrap();
        let dump = args.dump_config();

        assert!(dump.ast);
        assert!(dump.ir);
        assert!(dump.ir8);
        assert!(dump.ir8_opt);
        assert!(dump.program);
    }

    #[test]
    fn individual_dump_flags_only_enable_requested_stages() {
        let args =
            Cli::try_parse_from(["wss", "input.wasm", "--dump-ast", "--dump-program"]).unwrap();
        let dump = args.dump_config();

        assert!(dump.ast);
        assert!(!dump.ir);
        assert!(!dump.ir8);
        assert!(!dump.ir8_opt);
        assert!(dump.program);
    }

    #[test]
    fn js_clock_defaults_to_enabled() {
        let args = Cli::try_parse_from(["wss", "input.wasm"]).unwrap();

        assert!(args.js_clock_enabled());
    }

    #[test]
    fn no_js_clock_disables_js_clock() {
        let args = Cli::try_parse_from(["wss", "input.wasm", "--no-js-clock"]).unwrap();

        assert!(!args.js_clock_enabled());
    }

    fn assert_conflict(flags: &[&str]) {
        let argv = ["wss", "input.wasm"]
            .into_iter()
            .chain(flags.iter().copied());
        let err = Cli::try_parse_from(argv).expect_err("parse should fail");
        assert_eq!(err.kind(), ErrorKind::ArgumentConflict);
    }

    #[test]
    fn js_coprocessor_conflicts_with_no_js_clock() {
        assert_conflict(&["--no-js-clock", "--js-coprocessor"]);
    }

    #[test]
    fn js_clock_debugger_conflicts_with_no_js_clock() {
        assert_conflict(&["--no-js-clock", "--js-clock-debugger"]);
    }

    #[test]
    fn js_clock_conflicts_with_no_js_clock() {
        assert_conflict(&["--js-clock", "--no-js-clock"]);
    }

    #[test]
    fn randomize_pc_conflicts_with_js_clock_debugger() {
        assert_conflict(&["--randomize-pc", "--js-clock-debugger"]);
    }

    #[test]
    fn minify_vars_conflicts_with_js_clock_debugger() {
        assert_conflict(&["--minify-vars", "--js-clock-debugger"]);
    }

    #[test]
    fn randomize_pc_and_minify_vars_coexist() {
        let args = Cli::try_parse_from(["wss", "input.wasm", "--randomize-pc=42", "--minify-vars"])
            .unwrap();

        assert_eq!(args.randomize_pc.expect("set").0, Some(42));
        assert!(args.minify_vars.is_some());
        assert!(args.minify_vars.unwrap().0.is_none());
    }
}
