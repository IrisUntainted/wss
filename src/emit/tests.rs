use super::test_consts::{CALLSTACK_SLOTS_CAP, MEMORY_BYTES_CAP};
use super::*;
use crate::ir8::{Cycle, Inst8, Pc};

fn prog(num_vregs: u16, cycles: Vec<Cycle>) -> Ir8Program {
    Ir8Program {
        entry_func: 0,
        num_vregs,
        func_blocks: Vec::new(),
        cycles,
        func_entries: Vec::new(),
        func_num_locals: Vec::new(),
        memory_end: 0,
        init_bytes: Vec::new(),
        global_init: Vec::new(),
    }
}

fn cycle(pc: u16, ops: Vec<Inst8>, terminator: Terminator8) -> Cycle {
    Cycle {
        pc: Pc::new(pc),
        ops,
        terminator,
    }
}

fn exit_prog(num_vregs: u16, ops: Vec<Inst8>) -> Ir8Program {
    prog(
        num_vregs,
        vec![cycle(0, ops, Terminator8::Exit { val: None })],
    )
}

fn minimal_program_with_cycle(c: Cycle) -> Ir8Program {
    prog(0, vec![c])
}

fn minimal_exit_program() -> Ir8Program {
    exit_prog(0, Vec::new())
}

fn reg_word(base: u16) -> Word {
    Word::new(
        Val8::reg(base),
        Val8::reg(base + 1),
        Val8::reg(base + 2),
        Val8::reg(base + 3),
    )
}

fn emit_program(program: &Ir8Program) -> anyhow::Result<String> {
    super::emit_program(program, EmitConfig::default())
}

fn emit_program_with_config(program: &Ir8Program, config: EmitConfig) -> anyhow::Result<String> {
    super::emit_program(program, config)
}

fn register_exprs(count: u16) -> HashMap<u16, String> {
    (0..count)
        .map(|idx| (idx, format!("var(--r{idx})")))
        .collect()
}

#[test]
fn emitter_new_uses_program_memory_end_when_memory_cap_is_zero() {
    let mut program = minimal_exit_program();
    program.memory_end = 17;

    let emitter = Emitter::new(
        &program,
        EmitConfig::default()
            .with_memory_bytes_cap(0)
            .expect("test config should be valid"),
    )
    .expect("emitter should initialize");
    assert_eq!(emitter.memory_end, 17);
    assert_eq!(emitter.mem_names.len(), 9);
}

#[test]
fn expr_byte_hex_masks_input_to_single_byte() {
    let expr = Emitter::byte_hex_expr("foo");
    assert!(expr.contains("mod(calc((foo) + 256), 256)"));
    assert!(expr.contains("--hex("));
}

#[test]
fn expr_add32_byte_reads_only_required_prefix_bytes() {
    let expr = Emitter::add32_byte_expr(&HashMap::new(), reg_word(0), reg_word(4), 1);
    for r in [0, 1, 4, 5] {
        assert!(expr.contains(&format!("var(--_1r{r})")));
    }
    for r in [2, 3, 6, 7] {
        assert!(!expr.contains(&format!("var(--_1r{r})")));
    }
    assert!(expr.contains("/ 256"));
}

#[test]
fn expr_sub32_byte_reads_only_required_prefix_bytes() {
    let expr = Emitter::sub32_byte_expr(&HashMap::new(), reg_word(0), reg_word(4), 2);
    for r in [0, 1, 2, 4, 5, 6] {
        assert!(expr.contains(&format!("var(--_1r{r})")));
    }
    for r in [3, 7] {
        assert!(!expr.contains(&format!("var(--_1r{r})")));
    }
    // The borrow into lane 2 is one flat expression over the low 16 bits.
    assert!(expr.contains("/ 65536"));
}

#[test]
fn expr_add32_byte_folds_literal_carry_terms() {
    let expr = Emitter::add32_byte_expr(&HashMap::new(), reg_word(0), Word::from_u32_imm(1), 3);

    // One flat carry over the low 24 bits; the immediate's bytes fold into a
    // single constant instead of per-byte terms.
    assert!(expr.contains("/ 16777216"));
    assert!(expr.contains("+ 1)"));
    assert_eq!(expr.matches("round(down").count(), 1);
}

#[test]
fn expr_word_hex_is_big_endian_without_u32_widening() {
    let now: HashMap<u16, String> = (0..4u16)
        .map(|i| (10 + i, format!("var(--b{i})")))
        .collect();
    let expr = Emitter::word_hex_expr(&now, reg_word(10));

    assert!(expr.starts_with("\"0x\" "));
    let pos: Vec<_> = [3, 2, 1, 0]
        .into_iter()
        .map(|i| expr.find(&format!("var(--b{i})")).unwrap())
        .collect();
    assert!(pos.windows(2).all(|w| w[0] < w[1]));
}

#[test]
fn eval_builtin_division_entries_trap_when_js_coprocessor_is_disabled() {
    let program = minimal_exit_program();
    let emitter = Emitter::new(&program, EmitConfig::default()).expect("emitter should initialize");
    let now = register_exprs(8);

    for builtin in [
        BuiltinId::DivU32,
        BuiltinId::RemU32,
        BuiltinId::DivS32,
        BuiltinId::RemS32,
    ] {
        let (ret, trap) = emitter.eval_builtin(builtin, &[reg_word(0), reg_word(4)], &now);
        assert_eq!(trap, "1", "builtin {:?} should hard-trap", builtin);
        assert_eq!(ret, ["0", "0", "0", "0"]);
    }
}

#[test]
fn eval_builtin_division_uses_js_coprocessor_channel_when_enabled() {
    let program = minimal_exit_program();
    let emitter = Emitter::new(
        &program,
        EmitConfig::default()
            .with_js_coprocessor(true)
            .expect("test config should be valid"),
    )
    .expect("emitter should initialize");
    let now = register_exprs(8);
    let args = [reg_word(0), reg_word(4)];

    let (ret, trap) = emitter.eval_builtin(BuiltinId::DivU32, &args, &now);
    assert_eq!(
        ret,
        [
            "var(--cop_o0)",
            "var(--cop_o1)",
            "var(--cop_o2)",
            "var(--cop_o3)"
        ]
    );
    assert_eq!(trap, "--lt(var(--cop_o0), 0)");

    let (_, shift_trap) = emitter.eval_builtin(BuiltinId::Shl32, &args, &now);
    assert_eq!(shift_trap, "0");
}

#[test]
fn eval_builtin_clz_ctz_css_path_never_traps() {
    let program = minimal_exit_program();
    let emitter = Emitter::new(&program, EmitConfig::default()).expect("emitter should initialize");
    let now = register_exprs(4);

    for b in [BuiltinId::Clz32, BuiltinId::Ctz32] {
        let (_, trap) = emitter.eval_builtin(b, &[reg_word(0)], &now);
        assert_eq!(trap, "0");
    }
}

#[test]
fn emit_html_includes_js_coprocessor_runtime_when_enabled() {
    let program = minimal_exit_program();
    let html = emit_program_with_config(
        &program,
        EmitConfig::default()
            .with_js_coprocessor(true)
            .expect("test config should be valid"),
    )
    .expect("emit should succeed");
    assert!(html.contains("@property --cop_op"));
    assert!(html.contains("@property --cop_a0"));
    assert!(html.contains("@property --cop_b3"));
    assert!(html.contains("@property --cop_o3"));
    assert!(html.contains("--cop_op: "));
}

#[test]
fn emit_html_omits_js_clock_runtime_when_disabled() {
    let program = minimal_exit_program();
    let html = emit_program_with_config(
        &program,
        EmitConfig::default()
            .with_js_clock(false)
            .expect("test config should be valid"),
    )
    .expect("emit should succeed");
    assert!(!html.contains("<script>"));
}

#[test]
fn emit_html_includes_js_clock_debugger_when_enabled() {
    let program = minimal_exit_program();
    let html = emit_program_with_config(
        &program,
        EmitConfig::default()
            .with_js_clock_debugger(true)
            .expect("test config should be valid"),
    )
    .expect("emit should succeed");
    assert!(html.contains("let paused = true;"));
    assert!(html.contains("let speedMultiplier = 1;"));
    assert!(html.contains("popup.hidden = false;"));
    assert!(html.contains("className = \"wss-debug-trigger\";"));
    assert!(html.contains("data-wss-debug-step=\"1\""));
    assert!(html.contains("data-wss-debug-run=\"1\">Run</button>"));
    assert!(html.contains("data-wss-debug-state=\"1\">paused</dd>"));
    assert!(html.contains(".wss-debug-trigger {"));
}

#[test]
fn emit_html_rejects_js_clock_debugger_without_js_clock() {
    let err = EmitConfig::default()
        .with_js_clock(false)
        .and_then(|config| config.with_js_clock_debugger(true))
        .expect_err("config construction should fail without js_clock");
    assert!(
        err.to_string()
            .contains("js clock debugger requires js clock stepping to be enabled")
    );
}

#[test]
fn emit_html_includes_callstack_overflow_trap_ui_and_guard() {
    let alloc = (CALLSTACK_SLOTS_CAP + 1) as u16;
    let program = minimal_program_with_cycle(crate::ir8::Cycle {
        pc: crate::ir8::Pc::new(0),
        ops: vec![crate::ir8::Inst8::no_dst(Inst8Kind::CsAlloc(alloc))],
        terminator: Terminator8::Exit { val: None },
    });

    let html = emit_program(&program).expect("emit should succeed");
    assert!(html.contains("style(--pc: -5)"));
    assert!(html.contains("[Trap: callstack overflow]"));
    // An alloc past the cap can never fit: the success check
    // `--inrange(sp + alloc, 0, cap + 1)` folds to 0, so sp never moves.
    assert!(!html.contains(&format!("calc(var(--_1cs_sp) + {})", alloc)));
    // CsAlloc(N) folds the offset into the trap bound: ge(idx, K)
    // becomes ge(B, K-N). K = cs slot count + 1 (the alloc extend
    // bit); with alloc == K the threshold is 0, and the
    // known-nonneg fold collapses `--ge(--_1cs_sp, 0)` to `1` (sp
    // is non-negative by construction, so the guard always fires).
    // The trap target `-5` survives in the `--sel` else-arm.
    assert!(html.contains(", -5,"));
}

#[test]
fn emit_html_screen_after_uses_pc_status_fallback() {
    let program = minimal_exit_program();

    let html = emit_program(&program).expect("emit should succeed");
    assert!(
        html.contains(
            ".screen::after { white-space: pre-wrap; word-break: break-all; content: if("
        )
    );
    assert!(html.contains("new Set([-1, -2, -3, -4, -5, -6])"));
    assert!(html.contains("style(--pc: -4): var(--fb, \"\") \"\\a[Trap: division by zero]\";"));
    assert!(html.contains("color: if(style(--pc: -2): #d00; style(--pc: -3): #d00; style(--pc: -4): #d00; style(--pc: -6): #d00; else: #222);"));
}

#[test]
fn emit_html_chunks_large_generated_css_sections() {
    let program = minimal_exit_program();
    let html = emit_program(&program).expect("emit should succeed");
    let max_line = html.lines().map(str::len).max().unwrap_or(0);
    assert!(
        max_line < 20_000,
        "expected chunked output, got line length {}",
        max_line
    );
    assert!(!html.contains("@function --read_m16_0"));
    assert!(html.contains(".memvis { width:"));
    assert!(html.contains("var(--mv-0)"));
}

#[test]
fn emit_html_gates_visualizer_pixels_on_painted_clock_phase() {
    let program = minimal_exit_program();
    let gated = |html: &str| {
        html.replace(' ', "")
            .contains("@containerstyle(--clk:3){\n.memvis{--mv-0:")
    };
    // JS clock (the default): the page is painted after phase 3 only, so
    // the pixels are computed there and not in every phase.
    let html = emit_program(&program).expect("emit should succeed");
    assert!(gated(&html));
    // The CSS clock paints every phase.
    let config = EmitConfig::new(
        crate::constants::DEFAULT_MEMORY_BYTES_CAP,
        crate::constants::DEFAULT_CALLSTACK_SLOTS_CAP,
        false,
        false,
        false,
        true,
        true,
        true,
        true,
    )
    .expect("config");
    let html = emit_program_with_config(&program, config).expect("emit should succeed");
    assert!(!gated(&html));
    assert!(html.contains("var(--mv-0)"));
}

#[test]
fn emit_rejects_missing_template_placeholder() {
    let err = super::render("no placeholder here", super::PROPS_PLACEHOLDER, "x")
        .expect_err("missing placeholder should fail");
    assert!(format!("{err:#}").contains("must appear exactly once"));
}

#[test]
fn emit_rejects_unbalanced_keep_markers() {
    let start = "/*__WSS_KEEP_FN_SEL_START__*/";
    let end = "/*__WSS_KEEP_FN_SEL_END__*/";
    let mut html = format!("{start}\ncontent\n");
    let err = super::Emitter::apply_marked_section(&mut html, start, end, true)
        .expect_err("unbalanced keep markers should fail");
    assert!(format!("{err:#}").contains("marker counts differ"));
}

#[test]
fn emit_html_memory_visualizer_tracks_read_and_write_slots() {
    let addr = crate::ir8::Addr::new(Val8::reg(0), Val8::reg(1));
    let program = exit_prog(
        3,
        vec![
            // Unknown address and value, so the cell is really written.
            Inst8::with_dst(Val8::reg(0), Inst8Kind::RandomByte { lane: 0 }),
            Inst8::with_dst(Val8::reg(1), Inst8Kind::RandomByte { lane: 0 }),
            Inst8::with_dst(Val8::reg(2), Inst8Kind::RandomByte { lane: 0 }),
            Inst8::with_dst(
                Val8::reg(2),
                Inst8Kind::LoadMem {
                    base: 0,
                    addr,
                    lane: 0,
                },
            ),
            Inst8::no_dst(Inst8Kind::StoreMem {
                base: 0,
                addr,
                lane: 1,
                val: Val8::reg(2),
            }),
        ],
    );

    let html = emit_program(&program).expect("emit should succeed");
    for s in [
        "--mri0:",
        "--mro0:",
        "--mvh-0",
        ".memvis::before {",
        // Loads read the store snapshot (the merge's `prev`), never the execute
        // snapshot, which already holds this cycle's stores.
        "style(--i: 0): var(--_2m000, 0)",
        // The visualizer reads the execute snapshot: cells have no declaration.
        "hsl(0 0% calc(mod(round(down, calc(var(--_0m000, 0) / 256)), 256) * 100% / 255))",
        "hsl(0 0% calc(mod(var(--_0m000, 0), 256) * 100% / 255))",
    ] {
        assert!(html.contains(s), "missing {s} in:\n{html}");
    }
    assert!(!html.contains("style(--i: 0): var(--_0m000)"));
}

#[test]
fn emit_html_callstack_visualizer_tracks_read_and_write_slots() {
    let program = exit_prog(
        1,
        vec![
            Inst8::no_dst(Inst8Kind::CsStore {
                offset: 0,
                val: Val8::reg(0),
            }),
            Inst8::with_dst(Val8::reg(0), Inst8Kind::CsLoad { offset: 0 }),
        ],
    );

    let html = emit_program(&program).expect("emit should succeed");
    let cs0_name = Emitter::cell_name("cs", 0, Emitter::cell_offset_hex_width(CALLSTACK_SLOTS_CAP));
    let cs0_prev = Emitter::shadow_name(2, &cs0_name);
    for s in [
        ".csvis { width:",
        "--cri0:",
        "--cro0:",
        "--csh-0",
        "#ind-sp::before",
        "id=\"ind-sp\"",
        "@function --csmerge(--idx <integer>, --prev <integer>) returns <integer>",
        "style(--ctl0: var(--idx))",
        "--cswdp0: var(--nb, 0)var(--na, if(style(--cswdp_any: 0): 0; else: if(",
        "--cswdps0: var(--nb, 0)var(--na, if(style(--cswdp0: 0): ));",
        "--cswdpk0: var(--nb, 0)var(--na, if(not style(--cswdp0: 0): ));",
        &format!(
            "{}: var(--cswdps0, --csmerge(0, var({}, 0)))var(--cswdpk0, var({}, 0));",
            Emitter::shadow_name(0, &cs0_name),
            cs0_prev,
            cs0_prev
        ),
    ] {
        assert!(html.contains(s), "missing {s}");
    }
    assert!(!html.contains("@property --cswdp0"));
    // No globals: the G0 indicator would read undefined `--g0_*` lanes.
    assert!(!html.contains("#ind-g0::before"));
    assert!(!html.contains("id=\"ind-g0\""));
}

#[test]
fn emit_html_mload_helper_avoids_local_aliasing() {
    let addr = crate::ir8::Addr::new(Val8::reg(0), Val8::reg(1));
    let program = exit_prog(
        2,
        vec![Inst8::with_dst(
            Val8::reg(0),
            Inst8Kind::LoadMem {
                base: 0,
                addr,
                lane: 0,
            },
        )],
    );
    let html = emit_program(&program).expect("emit should succeed");
    assert!(html.contains("@function --mload(--byte <number>) returns <integer>"));
    // The read function takes the chunk directly: no dispatch wrapper.
    assert!(html.contains("--read_m16(round(down, var(--byte) / 64), --mhalf(var(--byte)))"));
    assert!(!html.contains("--cell: --read_m16"));
}

fn random_byte_program() -> Ir8Program {
    exit_prog(
        1,
        vec![Inst8::with_dst(
            Val8::reg(0),
            Inst8Kind::RandomByte { lane: 0 },
        )],
    )
}

#[test]
fn emit_html_includes_rng_when_random_is_used() {
    let html = emit_program(&random_byte_program()).expect("emit should succeed");
    for s in [
        "@property --rng0",
        "@property --rng3",
        "@keyframes rng-roll-0",
        "rng-roll-0 257ms steps(256, jump-end) infinite",
        "mod(calc(var(--rng0, 0) * var(--rng1, 0) + var(--rng2, 0) + 1), 256)",
    ] {
        assert!(html.contains(s));
    }
    // Debugger is off by default in tests; the rand inspector should NOT
    // appear in this baseline (covered separately when both flags on).
}

#[test]
fn emit_html_includes_debugger_rng_when_random_used_and_debugger_on() {
    let html = emit_program_with_config(
        &random_byte_program(),
        EmitConfig::default()
            .with_js_clock_debugger(true)
            .expect("test config should be valid"),
    )
    .expect("emit should succeed");
    assert!(html.contains("data-wss-debug-rng-u32"));
    assert!(html.contains("data-wss-debug-rng-slider="));
    assert!(html.contains("function refreshDebuggerRng"));
}

#[test]
fn emit_html_wait_input_is_constant_when_getchar_is_unused() {
    let html = emit_program(&minimal_exit_program()).expect("emit should succeed");
    assert!(html.contains("--wait_input: 0;"));
}

#[test]
fn emit_html_includes_keyboard_ui_when_getchar_is_used() {
    let program = exit_prog(
        1,
        vec![Inst8::with_dst(
            Val8::reg(0),
            Inst8Kind::Getchar { blocking: true },
        )],
    );
    let html = emit_program(&program).expect("emit should succeed");
    for s in [
        "@property --kb",
        "@property --wait_input",
        "--wait_input: var(--nb, 0) var(--na, if(",
        // Blocking Getchar preserves `--sel(--ne(var(--kb), -1), ...)` for probe.rs.
        "--sel(--ne(var(--kb), -1), mod(var(--kb), 256),",
        "@function --ne(--a <number>, --b <number>) returns <integer>",
        "class=\"kb\"",
        "class=\"input-hint\"",
        "data-key=\"32\"",
        ".unsupported { --support: --support-test(); display: if(style(--support:2):none; else:flex); position: fixed; inset: 0; z-index: 100;",
    ] {
        assert!(html.contains(s), "missing {s}");
    }
    assert!(!html.contains("@function --eqz("));
}

#[test]
fn emit_html_inlines_and_prunes_tiny_helpers_for_clz_builtin() {
    let arg = reg_word(0);
    let program = prog(
        4,
        vec![
            cycle(
                0,
                Vec::new(),
                Terminator8::CallSetup {
                    callee_entry: CallTarget::Builtin(BuiltinId::Clz32),
                    cont: Pc::new(1),
                    args: vec![arg],
                    callee_arg_vregs: vec![arg],
                },
            ),
            cycle(1, Vec::new(), Terminator8::Exit { val: None }),
        ],
    );

    let html = emit_program(&program).expect("emit should succeed");
    assert!(!html.contains("@function --eqz("));
    assert!(!html.contains("@function --ne("));
}

#[test]
fn emit_html_untouched_registers_emit_no_empty_if() {
    let html = emit_program(&exit_prog(8, Vec::new())).expect("emit should succeed");
    assert!(!html.contains("--r7: if(else:"));
}

#[test]
fn emit_html_pc_fallback_increments_for_trivial_fallthrough() {
    let program = prog(
        0,
        vec![
            cycle(0, Vec::new(), Terminator8::Goto(Pc::new(1))),
            cycle(1, Vec::new(), Terminator8::Exit { val: None }),
        ],
    );

    let html = emit_program(&program).expect("emit should succeed");
    assert!(html.contains("round(down, calc((1 - sign(calc(var(--_1pc) - 0))) / 2))"));
    assert!(html.contains("calc(var(--_1pc) + 1)"));
}

#[test]
fn emit_html_pc_keeps_explicit_arm_when_cycle_has_trap_guard() {
    let addr = crate::ir8::Addr::new(Val8::reg(0), Val8::reg(1));
    let program = prog(
        2,
        vec![
            cycle(
                0,
                vec![
                    // Unknown address, so the bounds trap cannot fold away.
                    Inst8::with_dst(Val8::reg(0), Inst8Kind::RandomByte { lane: 0 }),
                    Inst8::with_dst(Val8::reg(1), Inst8Kind::RandomByte { lane: 1 }),
                    Inst8::no_dst(Inst8Kind::StoreMem {
                        base: 0,
                        addr,
                        lane: 0,
                        val: Val8::reg(0),
                    }),
                ],
                Terminator8::Goto(Pc::new(1)),
            ),
            cycle(1, Vec::new(), Terminator8::Exit { val: None }),
        ],
    );

    let html = emit_program(&program).expect("emit should succeed");
    assert!(html.contains("style(--_1pc: 0): --sel("));
}

#[test]
fn emit_html_globals_emit_all_lanes_on_single_line_per_global() {
    let mut program = minimal_exit_program();
    program.global_init = vec![0x1122_3344];
    let html = emit_program(&program).expect("emit should succeed");
    assert!(html.contains("#ind-g0::before"));
    assert!(html.contains("id=\"ind-g0\""));

    let lanes = [0, 1, 2, 3];
    let g0 = lanes.map(|l| Emitter::global_lane_name(0, l));
    let _2g0 = lanes.map(|l| Emitter::staged_global_lane_name(2, 0, l));
    let _0g0 = lanes.map(|l| Emitter::staged_global_lane_name(0, 0, l));

    let g_props = html
        .lines()
        .find(|line| line.contains(&format!("@property {}", g0[0])))
        .expect("missing global properties line");
    let g_line = html
        .lines()
        .find(|line| line.contains(&format!("{}:", g0[0])))
        .expect("missing --g line");
    let g_store = html
        .lines()
        .find(|line| line.contains(&format!("{}: var({}", _2g0[0], _0g0[0])))
        .expect("missing _2g line");
    let g_exec = html
        .lines()
        .find(|line| line.contains(&_0g0[0]))
        .expect("missing _0g line");
    let g_public = html
        .lines()
        .find(|line| line.contains(&format!("{}: var(", g0[0])))
        .expect("missing public --g0 line");

    for (l, init) in [(0, 68), (1, 51), (2, 34), (3, 17)] {
        assert!(g_props.contains(&format!("@property {}", g0[l])));
        assert!(g_line.contains(&format!("{}:", g0[l])));
        assert!(g_store.contains(&_2g0[l]));
        assert!(g_store.contains(&format!("var({})", _0g0[l])));
        assert!(g_exec.contains(&_0g0[l]));
        assert!(g_public.contains(&format!("var({}, {init})", _2g0[l])));
    }
}

#[test]
fn emit_html_memory_store_merge_expr_stays_compact() {
    let addr = crate::ir8::Addr::new(Val8::reg(10), Val8::reg(11));
    let mut ops: Vec<Inst8> = (10..16)
        .map(|r| Inst8::with_dst(Val8::reg(r), Inst8Kind::RandomByte { lane: 0 }))
        .collect();
    ops.extend((0..4u8).map(|lane| {
        Inst8::no_dst(Inst8Kind::StoreMem {
            base: 0,
            addr,
            lane,
            val: Val8::reg(12 + u16::from(lane)),
        })
    }));
    let html = emit_program(&exit_prog(16, ops)).expect("emit should succeed");
    let w = Emitter::cell_offset_hex_width((MEMORY_BYTES_CAP as usize).div_ceil(2));
    let m0_name = Emitter::cell_name("m", 0, w);
    let m1_name = Emitter::cell_name("m", 1, w);
    let m0_start = html
        .find(&format!("{}: ", Emitter::shadow_name(0, &m0_name)))
        .expect("must emit first memory cell");
    let next_decl = html[m0_start + 1..]
        .find(&format!("{}: ", Emitter::shadow_name(0, &m1_name)))
        .map(|idx| m0_start + 1 + idx)
        .or_else(|| html[m0_start..].find('\n').map(|idx| m0_start + idx))
        .unwrap_or(html.len());
    let m0 = &html[m0_start..next_decl];
    assert!(
        m0.len() < 4_000,
        "expected compact merge expression, got {} chars",
        m0.len()
    );
    assert!(html.contains("--msc0"));
}

#[test]
fn emit_html_memory_store_merge_expr_flattens_slot_conditions() {
    let addr = crate::ir8::Addr::new(Val8::reg(10), Val8::reg(11));
    let program = exit_prog(
        16,
        (0..2u8)
            .map(|lane| {
                Inst8::no_dst(Inst8Kind::StoreMem {
                    base: 0,
                    addr,
                    lane,
                    val: Val8::reg(12 + u16::from(lane)),
                })
            })
            .collect(),
    );

    let html = emit_program(&program).expect("emit should succeed");
    let m0_name = Emitter::cell_name(
        "m",
        0,
        Emitter::cell_offset_hex_width((MEMORY_BYTES_CAP as usize).div_ceil(2)),
    );
    let m0_prev = format!("var({}, 0)", Emitter::shadow_name(2, &m0_name));
    // The merge dispatches on each slot's written byte address instead of
    // multiplying out per-slot equality tests.
    for s in [
        "@function --mmerge16(--lo <integer>, --hi <integer>, --prev <integer>) returns <integer>",
        "style(--mta0: var(--lo))",
        "style(--mta0b: var(--hi))",
        "--mta0: var(--nb, 0) var(--na, if(",
        "--mta0b: var(--nb, 0) var(--na, if(",
        "--mwdp0: var(--nb, 0)var(--na, if(style(--mwdp_any: 0): 0; else: if(",
        "--mwdps0: var(--nb, 0)var(--na, if(style(--mwdp0: 0): ));",
        "--mwdpk0: var(--nb, 0)var(--na, if(not style(--mwdp0: 0): ));",
        &format!(
            "{}: var(--mwdps0, --mmerge16(0, 1, {}))var(--mwdpk0, {});",
            Emitter::shadow_name(0, &m0_name),
            m0_prev,
            m0_prev
        ),
    ] {
        assert!(html.contains(s), "missing {s}");
    }
    assert!(!html.contains("@property --mwdp0"));
}

#[test]
fn emit_html_prunes_unused_byte_helpers_after_inlining() {
    let html = emit_program(&minimal_exit_program()).expect("emit should succeed");
    assert!(!html.contains("@function --mlo("));
    assert!(!html.contains("@function --mhi("));
}

#[test]
fn emit_html_return_falls_back_to_callstack_top_when_cs_load_pc_is_in_prior_cycle() {
    let program = prog(
        0,
        vec![
            cycle(
                0,
                vec![Inst8::no_dst(Inst8Kind::CsLoadPc { offset: 0 })],
                Terminator8::Goto(Pc::new(1)),
            ),
            cycle(1, Vec::new(), Terminator8::Goto(Pc::new(2))),
            cycle(2, Vec::new(), Terminator8::Return { val: None }),
        ],
    );

    let html = emit_program(&program).expect("emit should succeed");
    assert!(html.contains("style(--_1pc: 2): --sel("));
    // `0 <= sp < N` folds to `sp < N` (inlined from `--lt`), keeping the bounds check.
    assert!(
        html.contains("style(--_1pc: 2): --sel(round(down, calc((1 - sign(calc(var(--_1cs_sp) - ")
    );
    assert!(html.contains("--read_cs(round(down, var(--_1cs_sp) / 32), var(--_1cs_sp))"));
}

#[test]
fn is_atomic_calc_term_recognizes_numerics() {
    for s in ["0", "42", "-1", "+255", "3.14", ""] {
        assert!(Emitter::is_atomic_calc_term(s));
    }
    // A bare double hyphen isn't a number or a function call.
    assert!(!Emitter::is_atomic_calc_term("--"));
}

#[test]
fn is_atomic_calc_term_recognizes_function_calls() {
    for s in [
        "var(--x)",
        "var(--x, 0)",
        "calc(1 + 2)",
        "calc(calc(1 + 2) + 3)",
        "mod(var(--x), 256)",
        "round(down, calc(var(--x) / 256))",
        "--lt(1, 2)",
        "--byte_ctz(mod(var(--x), 256))",
    ] {
        assert!(Emitter::is_atomic_calc_term(s));
    }
}

#[test]
fn is_atomic_calc_term_rejects_bare_operators() {
    for s in [
        "a + b",
        "var(--x) + 1",
        "calc(1) + calc(2)",
        // Two atoms side by side are not one atom.
        "var(--x)var(--y)",
    ] {
        assert!(!Emitter::is_atomic_calc_term(s));
    }
}

#[test]
fn paren_if_needed_only_wraps_when_required() {
    for (input, expected) in [
        ("var(--x)", "var(--x)"),
        ("0", "0"),
        ("calc(1 + 2)", "calc(1 + 2)"),
        ("a + b", "(a + b)"),
    ] {
        assert_eq!(Emitter::paren_if_needed(input), expected);
    }
}

#[test]
fn emit_html_coprocessor_division_retains_cop_a_and_cop_b_after_dce() {
    let program = prog(
        8,
        vec![
            cycle(
                0,
                Vec::new(),
                Terminator8::CallSetup {
                    callee_entry: CallTarget::Builtin(BuiltinId::DivU32),
                    cont: Pc::new(1),
                    args: vec![Word::from_u32_imm(10), Word::from_u32_imm(2)],
                    callee_arg_vregs: vec![reg_word(0), reg_word(4)],
                },
            ),
            cycle(1, Vec::new(), Terminator8::Exit { val: None }),
        ],
    );
    let html = emit_program_with_config(
        &program,
        EmitConfig::default()
            .with_js_coprocessor(true)
            .expect("test config should be valid"),
    )
    .expect("emit should succeed");
    assert!(
        html.contains("--cop_a0:"),
        "DCE must not remove --cop_a0 (read by JS coprocessor)"
    );
    assert!(
        html.contains("--cop_b0:"),
        "DCE must not remove --cop_b0 (read by JS coprocessor)"
    );
}

#[test]
fn emit_html_preserves_nested_calc_in_math_context() {
    use crate::css::{fold_doc, parse_doc, print_doc};
    let input = " --x: min(1, calc(var(--a) + var(--b)));\n";
    let mut doc = parse_doc(input);
    fold_doc(&mut doc);
    let result = print_doc(&doc);
    assert!(
        result.contains("calc("),
        "nested calc() inside min() must be preserved for Chrome compatibility: {result}"
    );
}

#[test]
fn emit_html_memory_visualizer_uses_literal_pixels_without_stores() {
    // Memory that is never stored to stays at its initial bytes: literal
    // pixels, not per-recalc `calc()`s over the cells.
    let mut program = minimal_exit_program();
    program.memory_end = 4;
    program.init_bytes = vec![0x12, 0x34];
    let html = emit_program(&program).expect("emit should succeed");
    assert!(html.contains("8px 8px rgb(18, 18, 18)"), "{}", html);
    assert!(html.contains("16px 8px rgb(52, 52, 52)"));
}

#[test]
fn helpers_called_matches_whole_names_only() {
    let css = " --x: calc(--lt(var(--a), 4) * --page(1)); --y: --nez(var(--b));";
    assert_eq!(
        Emitter::helpers_called(&[css]),
        TemplateFeatures::FN_LT | TemplateFeatures::FN_NEZ
    );
}

#[test]
fn inrange_expr_moves_offset_into_bounds() {
    assert_eq!(
        Emitter::inrange_expr("calc(var(--_1cs_sp) + 8)", 17),
        "--inrange(var(--_1cs_sp), -8, 9)"
    );
    assert_eq!(
        Emitter::inrange_expr("var(--_1cs_sp)", 17),
        "--inrange(var(--_1cs_sp), 0, 17)"
    );
}

#[test]
fn sub32_borrow_is_one_division() {
    let word = |base: u16| {
        crate::ir8::Word::new(
            Val8::reg(base),
            Val8::reg(base + 1),
            Val8::reg(base + 2),
            Val8::reg(base + 3),
        )
    };
    let borrow = Emitter::sub32_borrow_expr(&HashMap::new(), word(0), word(4));
    // `L < R` as `floor((2^32 - 1 - L + R) / 2^32)`, not a chain of byte steps.
    assert_eq!(borrow.matches("round(").count(), 1, "{borrow}");
    assert!(borrow.ends_with("/ 4294967296))"), "{borrow}");
}

#[test]
fn read_call_passes_chunk_directly() {
    assert_eq!(
        Emitter::read_call("--f", 32, "var(--x)", None),
        "--f(0, var(--x))"
    );
    assert_eq!(
        Emitter::read_call("--f", 64, "calc(var(--x) + 3)", None),
        "--f(round(down, (var(--x) + 3) / 32), calc(var(--x) + 3))"
    );
    let mut out = String::new();
    let reads: Vec<(usize, String)> = (0..64).map(|i| (i, (i + 1).to_string())).collect();
    Emitter::emit_chunked_read_function(&mut out, "--f", &reads);
    // One entry point dispatching on `--c`; no one-argument wrapper.
    assert!(out.contains("@function --f(--c <integer>, --i <integer>) returns <integer> { result: if(style(--c: 0): --f_0(var(--i)); style(--c: 1): --f_1(var(--i)); "));
    assert!(!out.contains("--f_d"));
}

#[test]
fn emit_html_skips_logic_in_base_pass() {
    let html = emit_program(&minimal_exit_program()).expect("emit should succeed");
    // The execute keyframe marks the animated pass; the flags derive from it.
    assert!(html.contains("--_0live: 1;"));
    assert!(html.contains("--nb: if(style(--_0live: 1): );"));
    assert!(html.contains("--na: if(not style(--_0live: 1): );"));
    // `if()` chains are evaluated in the animated pass only; latch reads
    // and other cheap declarations are left alone.
    assert!(html.contains("--pc: var(--nb, 0) var(--na, if("));
    assert!(html.contains("--_1pc: var(--_2pc, "));
    assert!(!html.contains("--_1pc: var(--nb"));
}

#[test]
fn emit_html_buckets_large_pc_chains_and_uses_non_inherited_internal_props() {
    // 40 cycles spanning 2 buckets (0..32 and 32..40), each writing r0 uniquely.
    let cycles: Vec<Cycle> = (0..40u16)
        .map(|i| {
            let term = if i + 1 < 40 {
                Terminator8::Goto(Pc::new(i + 1))
            } else {
                Terminator8::Exit { val: None }
            };
            cycle(
                i,
                vec![Inst8::with_dst(
                    Val8::reg(0),
                    Inst8Kind::Sub(Val8::reg(0), Val8::imm((i as u8).wrapping_add(1))),
                )],
                term,
            )
        })
        .collect();
    let html = emit_program(&prog(1, cycles)).expect("emit should succeed");
    assert!(
        html.contains(
            "@property --pc { syntax: \"<integer>\"; initial-value: 0; inherits: true; }"
        )
    );
    assert!(
        html.contains(
            "@property --r0 { syntax: \"<integer>\"; initial-value: 0; inherits: false; }"
        )
    );
    assert!(html.contains(
        "@property --pc_hi_r { syntax: \"<integer>\"; initial-value: 0; inherits: true; }"
    ));
    assert!(html.contains("--pc_hi: var(--pc_hi_r);"));
    assert!(html.contains("style(--pc_hi: 0)"));
    assert!(html.contains("style(--pc_hi: 1)"));
    assert!(html.contains("frameStart + 50"));
}

#[test]
fn emit_chunked_read_inner_functions_are_untyped() {
    let mut out = String::new();
    let reads: Vec<(usize, String)> = (0..64).map(|i| (i, (i + 1).to_string())).collect();
    Emitter::emit_chunked_read_function(&mut out, "--f", &reads);
    assert!(out.contains("@function --f_0(--i) { result: if("));
    assert!(out.contains("@function --f_1(--i) { result: if("));
}

#[test]
fn emit_html_js_memory_and_rom_lut() {
    let addr = crate::ir8::Addr::new24(Val8::reg(0), Val8::reg(1), Val8::reg(2));
    let program = exit_prog(
        4,
        vec![
            Inst8::with_dst(
                Val8::reg(3),
                Inst8Kind::LoadMem {
                    base: 0,
                    addr,
                    lane: 0,
                },
            ),
            Inst8::no_dst(Inst8Kind::StoreMem {
                base: 0,
                addr,
                lane: 1,
                val: Val8::reg(3),
            }),
            Inst8::with_dst(Val8::reg(3), Inst8Kind::RomReadByte { idx: addr, lane: 0 }),
        ],
    );
    let config = EmitConfig::default()
        .with_memory_bytes_cap(262144)
        .unwrap()
        .with_js_memory(true)
        .unwrap()
        .with_rom_bytes(vec![0x78, 0x56, 0x34, 0x12, 0xef, 0xbe, 0xad, 0xde]);
    let html = emit_program_with_config(&program, config).expect("emit should succeed");
    assert!(html.contains("const jsMem = new Uint8Array(262144);"));
    assert!(html.contains("@property --jml_n"));
    assert!(html.contains("@property --jmla0"));
    assert!(html.contains("@property --jms_n"));
    assert!(html.contains("@property --jmsa0"));
    assert!(!html.contains("--_0m000"));
    assert!(!html.contains("--read_m16"));
    assert!(html.contains("const jsRom ="));
    assert!(html.contains("function serviceJsRomReads"));
    assert!(html.contains("@property --jrom_n"));
    assert!(html.contains("@property --jroma0"));
    assert!(html.contains("@property --jromv0_0"));
    assert!(!html.contains("@function --rom_read"));
    assert!(!html.contains("@property --romv0"));
    assert!(html.contains("@container style(--clk: 3) or style(--clk: 0)"));

    // Without --js-memory, --rom still emits the pure-CSS 3-level @function LUT.
    let css_rom_config =
        EmitConfig::default().with_rom_bytes(vec![0x78, 0x56, 0x34, 0x12, 0xef, 0xbe, 0xad, 0xde]);
    let css_rom_html = emit_program_with_config(&program, css_rom_config)
        .expect("pure-CSS ROM emit should succeed");
    assert!(css_rom_html.contains("@function --rom_l2_0_0(--l) { result: if("));
    assert!(css_rom_html.contains("@function --rom_read(--i <integer>)"));
    assert!(!css_rom_html.contains("function serviceJsRomReads"));
}

#[test]
fn emit_html_fast_pc_id_dispatch_and_write_ports() {
    let addr = crate::ir8::Addr::new24(Val8::reg(0), Val8::reg(1), Val8::reg(2));
    let program = prog(
        4,
        vec![
            cycle(
                0,
                vec![
                    Inst8::with_dst(
                        Val8::reg(3),
                        Inst8Kind::LoadMem {
                            base: 0,
                            addr,
                            lane: 0,
                        },
                    ),
                    Inst8::with_dst(Val8::reg(0), Inst8Kind::Sub(Val8::reg(0), Val8::imm(1))),
                ],
                Terminator8::Goto(Pc::new(1)),
            ),
            cycle(
                1,
                Vec::new(),
                Terminator8::Exit {
                    val: Some(crate::ir8::ValueWords::one(reg_word(0))),
                },
            ),
        ],
    );
    let config = EmitConfig::default()
        .with_js_memory(true)
        .unwrap()
        .with_fast_pc(true)
        .unwrap();
    let html = emit_program_with_config(&program, config).expect("emit should succeed");
    assert!(html.contains("<div class=\"terminal\">"));
    assert!(html.contains("#l0 {"));
    assert!(html.contains("#p0 {"));
    assert!(html.contains(".c1 > .terminal { animation-play-state: running, paused; }"));
    assert!(
        html.contains(
            "@property --w0 { syntax: \"<integer>\"; initial-value: 0; inherits: false; }"
        ),
        "missing --w0 in:\n{html}"
    );
    assert!(html.contains("--rg0: var(--w0);"));
    assert!(!html.contains("@property --r0 "));
    assert!(!html.contains("--_1r0:"));
    assert!(html.contains("--_0rg0: var(--rg0, var(--_2rg0, 0));"));
    assert!(html.contains("--_2rg0: var(--_0rg0, 0);"));
    assert!(html.contains("clkEl.className = \"clk c\" + phase;"));
}
