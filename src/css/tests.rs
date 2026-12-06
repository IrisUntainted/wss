use super::{ListSep, Node, fold, parse};

#[track_caller]
fn idempotent(input: &str) {
    let first = parse(input);
    let printed1 = first.to_css();
    let second = parse(&printed1);
    let printed2 = second.to_css();
    assert_eq!(
        printed1,
        printed2,
        "parse → print unstable\ninput: {input}\nprinted1: {printed1}\nprinted2: {printed2}\nfirst: {}\nsecond: {}",
        first.to_dump(),
        second.to_dump()
    );
}

#[track_caller]
fn fold_str(input: &str) -> String {
    fold(parse(input)).to_css()
}

#[test]
fn parse_print_roundtrips_and_shapes() {
    assert_eq!(parse("42"), Node::Int(42));
    assert_eq!(parse("-3"), Node::Int(-3));
    assert_eq!(
        parse("var(--x)"),
        Node::Var {
            name: "--x".into(),
            fallback: None
        }
    );

    for (input, want) in [
        ("42", "42"),
        ("-3", "-3"),
        ("var(--x)", "var(--x)"),
        ("var(--x, 0)", "var(--x, 0)"),
        ("calc(var(--a) + var(--b))", "calc(var(--a) + var(--b))"),
        (
            "calc(var(--a) * 2 + var(--b))",
            "calc(var(--a) * 2 + var(--b))",
        ),
        (
            "calc((var(--a) + var(--b)) * var(--c))",
            "calc((var(--a) + var(--b)) * var(--c))",
        ),
        (
            "--read_cs(calc(var(--sp) + 1))",
            "--read_cs(calc(var(--sp) + 1))",
        ),
        (
            "if(style(--_1pc: 5): 1; else: 0)",
            "if(style(--_1pc: 5): 1; else: 0)",
        ),
        (
            "if(style(--_1pc: 5) or style(--_1pc: 6): 1; else: 0)",
            "if(style((--_1pc: 5) or (--_1pc: 6)): 1; else: 0)",
        ),
        (
            "if(style(--a: 1) or style(--b: 2): 1; else: 0)",
            "if(style(--a: 1) or style(--b: 2): 1; else: 0)",
        ),
        (
            "if(style((--p: 1) or (--p: 2)): 1; else: 0)",
            "if(style((--p: 1) or (--p: 2)): 1; else: 0)",
        ),
        (
            "if(style(--_1pc: 5): 1; style(--_1pc: 6): 2; else: 0)",
            "if(style(--_1pc: 5): 1; style(--_1pc: 6): 2; else: 0)",
        ),
        (
            "--sel(--ge(var(--mb0), 461), -3, 2001)",
            "--sel(--ge(var(--mb0), 461), -3, 2001)",
        ),
        ("calc(1 - var(--x))", "calc(1 - var(--x))"),
        (
            "calc((1 - var(--x)) * var(--y))",
            "calc((1 - var(--x)) * var(--y))",
        ),
    ] {
        assert_eq!(parse(input).to_css(), want, "input: {input}");
    }

    for input in [
        "min(1, calc(var(--a) + var(--b)))",
        "var(--cri0)",
        "calc(var(--cri0) * 2)",
        "--eq(var(--csi0), 2)",
        "--sel(--ge(var(--mb0), 461), -3, 2001)",
        "if(style(--_1pc: 5): 1; else: 0)",
        "if(style(--_1pc: 5) or style(--_1pc: 6): 1; else: 0)",
        "min(1, calc(var(--a) * var(--b)))",
        "--mload(calc(var(--mb0) + 512))",
        "--inrange(var(--x), 0, 64)",
        "--inrange(var(--x), -1, 256)",
    ] {
        idempotent(input);
    }

    let dump = parse("calc(var(--a) * 2 + 1)").to_dump();
    for s in ["Calc", "Sum", "Product", "Int(2)", "Int(1)", "Var --a"] {
        assert!(dump.contains(s), "missing {s} in {dump}");
    }

    for raw in ["weirdthing#yes", "a#b"] {
        let n = parse(raw);
        assert!(matches!(n, Node::Raw(_)), "{raw}");
        assert_eq!(n.to_css(), raw);
    }
}

#[test]
fn fold_cases() {
    for (input, want) in [
        ("--eq1(0)", "0"),
        ("--eq1(1)", "1"),
        ("--eq1(7)", "0"),
        ("--eqz(0)", "1"),
        ("--eqz(3)", "0"),
        ("--nez(0)", "0"),
        ("--nez(5)", "1"),
        ("--eq(2, 2)", "1"),
        ("--eq(2, 5)", "0"),
        ("--ne(2, 2)", "0"),
        ("--ne(2, 5)", "1"),
        ("--sel(1, 7, 9)", "7"),
        ("--sel(0, 7, 9)", "9"),
        ("--sel(42, var(--x), 0)", "var(--x)"),
        ("--sel(var(--c), 5, 5)", "5"),
        (
            "--sel(--eq(var(--a), var(--b)), var(--x), var(--x))",
            "var(--x)",
        ),
        ("--sel(--eq(var(--a), 2), 1, 0)", "--eq(var(--a), 2)"),
        ("--sel(--eq1(var(--a)), 0, 1)", "calc(1 - --eq1(var(--a)))"),
        ("--sel(--eq(var(--a), 2), 0, 1)", "--ne(var(--a), 2)"),
        (
            "--sel(calc(1 - --eq1(var(--a))), var(--x), var(--y))",
            "--sel(--eq1(var(--a)), var(--y), var(--x))",
        ),
        (
            "--sel(min(1, calc(var(--a) + var(--b))), 2011, 2023)",
            "--sel(calc(var(--a) + var(--b)), 2011, 2023)",
        ),
        ("--sel(min(var(--x), 5), 1, 0)", "--sel(var(--x), 1, 0)"),
        (
            "--sel(min(0, var(--x)), 1, 0)",
            "--sel(min(0, var(--x)), 1, 0)",
        ),
        (
            "--eq(if(style(--p: 1): 1; else: 0), 1)",
            "if(style(--p: 1): 1; else: 0)",
        ),
        (
            "--eq(if(style(--p: 1): 1; else: 0), 0)",
            "calc(1 - if(style(--p: 1): 1; else: 0))",
        ),
        (
            "--ne(if(style(--p: 1): 1; else: 0), 0)",
            "if(style(--p: 1): 1; else: 0)",
        ),
        ("--eq(if(style(--p: 1): 1; else: 0), 7)", "0"),
        ("--ne(if(style(--p: 1): 1; else: 0), 7)", "1"),
        (
            "--eq(if(style(--p: 1): 3; else: 4), 3)",
            "if(style(--p: 1): 1; else: 0)",
        ),
        (
            "--eq(if(style(--p: 1): 3; else: 4), 4)",
            "if(style(--p: 1): 0; else: 1)",
        ),
        (
            "--ne(if(style(--p: 1): 3; else: 4), 4)",
            "if(style(--p: 1): 1; else: 0)",
        ),
        (
            "--eq1(if(style(--p: 1): 1; else: 0))",
            "if(style(--p: 1): 1; else: 0)",
        ),
        ("calc(var(--a) + 0)", "var(--a)"),
        ("calc(0 + var(--a))", "var(--a)"),
        ("calc(var(--a) + 0 + var(--b))", "calc(var(--a) + var(--b))"),
        ("calc(1 * var(--a))", "var(--a)"),
        ("calc(var(--a) * 1)", "var(--a)"),
        ("calc(var(--a) * 1 + var(--b))", "calc(var(--a) + var(--b))"),
        ("calc(0 * var(--a))", "0"),
        ("calc(var(--a) * 0)", "0"),
        ("calc(var(--a) * 0 + var(--b))", "var(--b)"),
        ("calc(var(--a) + var(--a))", "calc(var(--a) * 2)"),
        ("calc(var(--a) + var(--a) + var(--a))", "calc(var(--a) * 3)"),
        ("calc(var(--a) - var(--a))", "0"),
        ("calc(var(--a) + var(--a) - var(--a))", "var(--a)"),
        (
            "calc(var(--a) + var(--b) + var(--a))",
            "calc(var(--a) * 2 + var(--b))",
        ),
        ("mod(var(--r) * 4, 256)", "calc(mod(var(--r), 64) * 4)"),
        ("mod(var(--r) * 16, 256)", "calc(mod(var(--r), 16) * 16)"),
        ("mod(var(--r) * 2, 256)", "calc(mod(var(--r), 128) * 2)"),
        ("mod(var(--r) * 3, 256)", "mod(var(--r) * 3, 256)"),
        (
            "mod(mod(var(--r) * 4, 256), 64)",
            "calc(mod(var(--r), 16) * 4)",
        ),
        ("mod(mod(var(--r), 256), 64)", "mod(var(--r), 64)"),
        ("mod(mod(var(--r), 64), 16)", "mod(var(--r), 16)"),
        ("mod(mod(var(--r), 64), 15)", "mod(mod(var(--r), 64), 15)"),
        ("mod(var(--_1r3), 256)", "var(--_1r3)"),
        ("mod(var(--_1r3, 0), 512)", "var(--_1r3, 0)"),
        ("mod(var(--_1r3), 128)", "mod(var(--_1r3), 128)"),
        ("mod(var(--_1r3, 300), 256)", "mod(var(--_1r3, 300), 256)"),
        ("mod(var(--r), 256)", "mod(var(--r), 256)"),
        ("mod(--lt(var(--a), 3), 256)", "--lt(var(--a), 3)"),
        ("mod(mod(var(--x), 128), 256)", "mod(var(--x), 128)"),
        (
            "mod(calc(var(--_1r1) + var(--_1r2)), 512)",
            "calc(var(--_1r1) + var(--_1r2))",
        ),
        (
            "mod(round(down, calc(var(--_1r3) / 128)), 2)",
            "round(down, calc(var(--_1r3) / 128))",
        ),
        ("--lt(var(--_1r3), 256)", "1"),
        ("--ge(var(--_1r3), 256)", "0"),
        ("--lt(var(--_1r3), 255)", "--lt(var(--_1r3), 255)"),
        ("--lt(-1, var(--_1cs_sp))", "1"),
        ("--lt(var(--_1cs_sp), 0)", "0"),
        ("--inrange(var(--_1r3), 0, 100)", "--lt(var(--_1r3), 100)"),
        ("--inrange(var(--_1r3), 7, 256)", "--ge(var(--_1r3), 7)"),
        ("--inrange(var(--_1r3), 0, 256)", "1"),
        ("--sel(mod(var(--_1r3), 2), 1, 0)", "mod(var(--_1r3), 2)"),
        (
            "mod(calc(var(--_1r108) + var(--_1r108)), 256)",
            "calc(mod(var(--_1r108), 128) * 2)",
        ),
        ("calc(1 + 2)", "3"),
        ("calc(1 - 1)", "0"),
        ("calc(1 - 0)", "1"),
        ("calc(var(--x) + 1 + 2)", "calc(var(--x) + 3)"),
        ("calc(var(--x))", "var(--x)"),
        ("calc(42)", "42"),
        ("calc((var(--x)))", "var(--x)"),
        ("calc((var(--x)) + 1)", "calc(var(--x) + 1)"),
        ("calc((1) + var(--x))", "calc(1 + var(--x))"),
        (
            "--read_cs(calc(var(--sp) + 1))",
            "--read_cs(calc(var(--sp) + 1))",
        ),
        ("--read_cs(calc(var(--sp) + 0))", "--read_cs(var(--sp))"),
        ("if(style(--p: 1): 0; else: 0)", "0"),
        (
            "if(style(--p: 1): var(--x); style(--p: 2): var(--x); else: var(--x))",
            "var(--x)",
        ),
        (
            "if(style(--p: 1): var(--y); style(--p: 2): var(--x); else: var(--x))",
            "if(style(--p: 1): var(--y); else: var(--x))",
        ),
        ("if(style(--f: 0): )", "if(style(--f: 0): )"),
        ("if(style(--f: 0): ; else: )", ""),
        ("calc((var(--a) + 8) + 1)", "calc(var(--a) + 9)"),
        ("calc(1 - (var(--a) + 8))", "calc(-7 - var(--a))"),
        (
            "calc(--inrange(calc(var(--a) + 8), 0, 17) * ((var(--a) + 8) + 1) - 1)",
            "calc(--inrange(var(--a), -8, 9) * (var(--a) + 9) - 1)",
        ),
        (
            "calc((1 - --ge(var(--a), 4)) * --sel(var(--c), -3, 3000))",
            "calc(--lt(var(--a), 4) * --sel(var(--c), -3, 3000))",
        ),
        ("calc(1 - --lt(var(--a), 4))", "--ge(var(--a), 4)"),
        ("calc(1 - --eqz(var(--a)))", "--nez(var(--a))"),
        ("calc(1 - --eq1(var(--a)))", "calc(1 - --eq1(var(--a)))"),
        (
            "--inrange(calc(var(--a) + 1), 0, 20)",
            "--inrange(var(--a), -1, 19)",
        ),
        (
            "--inrange(calc(var(--a) - 2 + var(--b)), 0, 20)",
            "--inrange(calc(var(--a) + var(--b)), 2, 22)",
        ),
        ("--inrange(5, 0, 20)", "1"),
        ("--inrange(20, 0, 20)", "0"),
        ("--inrange(var(--a), 3, 3)", "0"),
        (
            "--inrange(calc(var(--_1cs_sp) + 1), 0, 20)",
            "--lt(var(--_1cs_sp), 19)",
        ),
        (
            "--inrange(calc(var(--_1cs_sp) - 1), 0, 20)",
            "--inrange(var(--_1cs_sp), 1, 21)",
        ),
        (
            "--sel(abs(sign(calc(var(--a) - 66))), 1, 2)",
            "--sel(calc(var(--a) - 66), 1, 2)",
        ),
        (
            "--sel(calc(1 - abs(sign(calc(var(--a) + calc(var(--b) * 256) - 66)))), 2104, 2101)",
            "--sel(calc(var(--a) + var(--b) * 256 - 66), 2101, 2104)",
        ),
        (
            "calc(1 - abs(sign(calc(var(--a) - 2))))",
            "calc(1 - abs(sign(calc(var(--a) - 2))))",
        ),
        ("calc(calc(var(--a) + 3) * 5)", "calc((var(--a) + 3) * 5)"),
        ("calc(calc(var(--a) * 3) * 5)", "calc(var(--a) * 15)"),
        (
            "mod(calc(calc(var(--_1r37) + 30976) * 26125), 65536)",
            "mod(var(--_1r37) * 26125 + 9472, 65536)",
        ),
        (
            "mod(calc(calc(var(--_1r37) + 1831565568) * 26125 + mod(calc(calc(var(--_1r37) + 30976) * 25), 65536) * 65536), 4294967296)",
            "mod(var(--_1r37) * 1664525 - 1368709888, 4294967296)",
        ),
        (
            "mod(calc(var(--_1r1) * 70000 + 65537), 65536)",
            "mod(var(--_1r1) * 4464 + 1, 65536)",
        ),
        (
            "mod(calc(var(--x) * 70000 + 65537), 65536)",
            "mod(var(--x) * 70000 + 1, 65536)",
        ),
        (
            "mod(calc(mod(var(--x), 65536) * 65536 + var(--_1r1) * 65536), 4294967296)",
            "mod(calc(mod(var(--x), 65536) * 65536 + var(--_1r1) * 65536), 4294967296)",
        ),
        (
            "mod(calc(mod(var(--_1r2) * 300, 65536) * 65536 + var(--_1r1) * 65536), 4294967296)",
            "mod(var(--_1r2) * 19660800 + var(--_1r1) * 65536, 4294967296)",
        ),
        (
            "mod(calc(mod(var(--_1r2) * 300, 65536) * 65536 + var(--_1r1)), 4294967296)",
            "calc(mod(var(--_1r2) * 300, 65536) * 65536 + var(--_1r1))",
        ),
        (
            "mod(calc(mod(var(--x), 65536) * 65536 + var(--_1r1)), 4294967296)",
            "calc(mod(var(--x), 65536) * 65536 + var(--_1r1))",
        ),
        (
            "mod(calc(var(--_1r1) + var(--_1r2) * 256 + var(--_1r3) * 65536 + mod(calc(var(--_1r1) + var(--_1r2) * 256), 65536) * 65536), 4294967296)",
            "mod(var(--_1r1) * 65537 + var(--_1r2) * 16777472 + var(--_1r3) * 65536, 4294967296)",
        ),
        (
            "mod(calc(calc(var(--_1r1) + var(--_1r2)) * 300 + var(--_1r3)), 65536)",
            "mod(calc((var(--_1r1) + var(--_1r2)) * 300 + var(--_1r3)), 65536)",
        ),
        ("round(down, 52501 / 256)", "205"),
        ("round(down, calc(-1 / 256))", "-1"),
        ("round(up, 257 / 256)", "2"),
        ("round(to-zero, -257 / 256)", "-1"),
        (
            "calc(var(--x) * 8px - var(--x) * 8px)",
            "calc(var(--x) * 8px - var(--x) * 8px)",
        ),
        ("calc(0 * 1px)", "calc(0 * 1px)"),
        (
            "calc((mod((var(--x)), 128) * 8px) + 8px)",
            "calc((mod(var(--x), 128) * 8px) + 8px)",
        ),
    ] {
        assert_eq!(fold_str(input), want, "input: {input}");
    }

    let n1 = fold(parse("calc(var(--a) * 1 + 0 + --eq(2, 2))"));
    assert_eq!(n1, fold(n1.clone()));
    assert_eq!(n1.to_css(), "calc(var(--a) + 1)");
    idempotent("if(style(--f: 0): 1)");
}

#[test]
fn component_values_and_space_lists() {
    assert_eq!(parse("down"), Node::Ident("down".into()));
    assert_eq!(parse("\"a;b\""), Node::Str("\"a;b\"".into()));
    assert_eq!(parse("#ddd"), Node::Hash("ddd".into()));
    assert_eq!(
        parse("-4px"),
        Node::Dim {
            value: -4.0,
            unit: "px".into()
        }
    );
    assert_eq!(
        parse("0.5"),
        Node::Dim {
            value: 0.5,
            unit: String::new()
        }
    );
    assert_eq!(parse(""), Node::empty());
    let Node::List {
        sep: ListSep::Comma,
        items,
    } = parse("a 1s, b 2s")
    else {
        panic!("expected a comma list");
    };
    assert!(matches!(
        items.as_slice(),
        [
            Node::List {
                sep: ListSep::Space,
                ..
            },
            Node::List {
                sep: ListSep::Space,
                ..
            }
        ]
    ));

    for input in [
        "var(--a, --m(1, 2, var(--b, 0))) var(--c, var(--b, 0))",
        "1px solid #ddd",
        "8px 8px rgb(0, 0, 0), 16px 8px rgba(48, 170, 84, calc(0.72 * var(--o)))",
        "var(--fb, \"\") \"\\a[Trap: unreachable]\"",
        "anim 1024ms steps(4, jump-end) infinite",
        "--support-test()",
    ] {
        assert!(!matches!(parse(input), Node::Raw(_)), "{input}");
        assert_eq!(parse(input).to_css(), input);
        idempotent(input);
    }
}

#[test]
fn literal_helpers_and_metadata() {
    for (input, want) in [
        ("--mlo(27944)", 40),
        ("--mhi(27944)", 109),
        ("--mhalf(658)", 329),
        ("--mpar(7)", 1),
        ("mod(0, 16)", 0),
        ("mod(-6, 16)", 10),
        ("rem(-6, 16)", -6),
        ("round(down, calc(mod(42, 256) / 16))", 2),
        ("round(up, 33 / 16)", 3),
        ("round(7 / 2)", 4),
        ("min(3, -1, 2)", -1),
        ("abs(-5)", 5),
    ] {
        assert_eq!(fold(parse(input)), Node::Int(want), "{input}");
    }

    assert_eq!(fold(parse("--hex(10)")), Node::Str("\"a\"".into()));
    assert_eq!(fold(parse("--hex(16)")), Node::Str("\"0\"".into()));
    for (input, want) in [
        (
            "\"0x\" --hex(round(down, calc(42 / 16))) --hex(mod(42, 16))",
            "\"0x\" \"2\" \"a\"",
        ),
        ("--i2char(65)", "\"A\""),
        ("--i2char(10)", "\"\\a \""),
        ("--i2char(34)", "\"\\\"\""),
        ("--cond_char(0, var(--x))", "\"\""),
        ("--cond_char(1, 92)", "\"\\\\\""),
    ] {
        assert_eq!(fold_str(input), want, "{input}");
    }

    let Node::Style { prop, value } = parse("style(--p: var(--lo))") else {
        panic!("expected a style query");
    };
    assert_eq!(prop, "--p");
    assert!(matches!(*value, Node::Var { .. }));

    let regs = super::parse_registrations(
        "@property --pc { syntax: \"<integer>\"; initial-value: -2; inherits: true; }\n\
         @property --s { syntax: \"<content-list>\"; initial-value: \"\"; inherits: true; }",
    );
    assert_eq!(regs.get("--pc"), Some(&(true, Some(-2))));
    assert_eq!(regs.get("--s"), Some(&(false, None)));
}
