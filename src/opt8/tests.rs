use super::{
    copy_elim, dead_code_elim, instcombine::instcombine, instsimplify::instsimplify,
    local_dead_mem_store_elim, predicate_branch_putchar, run, store_to_load_forwarding,
    thread_empty_gotos_func,
};
use crate::ir8::{
    Addr, BasicBlock8, BoolNary8, BuiltinId, CallTarget, Inst8, Inst8Kind, Ir8Program, Pc,
    Terminator8, Val8, ValueWords, Word,
};

fn r(i: u16) -> Val8 {
    Val8::reg(i)
}
fn im(v: u8) -> Val8 {
    Val8::imm(v)
}
fn w(b0: Val8, b1: Val8, b2: Val8, b3: Val8) -> Word {
    Word::new(b0, b1, b2, b3)
}
fn i(dst: u16, kind: Inst8Kind) -> Inst8 {
    Inst8::with_dst(r(dst), kind)
}
fn v(kind: Inst8Kind) -> Inst8 {
    Inst8::no_dst(kind)
}
fn cp(dst: u16, src: Val8) -> Inst8 {
    i(dst, Inst8Kind::Copy(src))
}
fn st(base: u32, addr: Addr, lane: u8, val: Val8) -> Inst8 {
    v(Inst8Kind::StoreMem {
        base,
        addr,
        lane,
        val,
    })
}
fn ld(dst: u16, base: u32, addr: Addr, lane: u8) -> Inst8 {
    i(dst, Inst8Kind::LoadMem { base, addr, lane })
}
fn bb(id: u16, insts: Vec<Inst8>, terminator: Terminator8) -> BasicBlock8 {
    BasicBlock8 {
        id: Pc::new(id),
        insts,
        terminator,
    }
}
fn exit(val: Option<Word>) -> Terminator8 {
    Terminator8::Exit {
        val: val.map(ValueWords::one),
    }
}
fn goto(id: u16) -> Terminator8 {
    Terminator8::Goto(Pc::new(id))
}
fn br(cond: Val8, t: u16, f: u16) -> Terminator8 {
    Terminator8::Branch {
        cond,
        if_true: Pc::new(t),
        if_false: Pc::new(f),
    }
}
fn b_or(vals: &[Val8]) -> Inst8Kind {
    Inst8Kind::BoolOr(BoolNary8::from_vals(vals).unwrap())
}
fn b_and(vals: &[Val8]) -> Inst8Kind {
    Inst8Kind::BoolAnd(BoolNary8::from_vals(vals).unwrap())
}
fn push_ptr_inc(insts: &mut Vec<Inst8>, p: Word, add_dsts: [u16; 4]) {
    let one = Word::from_u32_imm(1);
    for (lane, &dst) in add_dsts.iter().enumerate() {
        insts.push(i(
            dst,
            Inst8Kind::Add32Byte {
                lhs: p,
                rhs: one,
                lane: lane as u8,
            },
        ));
    }
    for (reg, &dst) in p.bytes().into_iter().zip(&add_dsts) {
        insts.push(Inst8::with_dst(reg, Inst8Kind::Copy(r(dst))));
    }
}

fn mk_prog(blocks: Vec<BasicBlock8>) -> Ir8Program {
    Ir8Program {
        entry_func: 0,
        num_vregs: 64,
        func_blocks: vec![blocks],
        func_entries: vec![Pc::new(0)],
        func_num_locals: vec![0],
        cycles: Vec::new(),
        memory_end: 0,
        init_bytes: Vec::new(),
        global_init: Vec::new(),
    }
}

#[test]
fn opt8_dce_keeps_cs_load_pc_before_return() {
    let mut prog = mk_prog(vec![bb(
        0,
        vec![
            v(Inst8Kind::CsFree(1)),
            v(Inst8Kind::CsLoadPc { offset: 0 }),
        ],
        Terminator8::Return { val: None },
    )]);
    dead_code_elim(&mut prog);
    assert!(
        prog.func_blocks[0][0]
            .insts
            .iter()
            .any(|i| matches!(i.kind, Inst8Kind::CsLoadPc { .. }))
    );
}

#[test]
fn opt8_dce_drops_unused_add32_byte_lanes() {
    let (lhs, rhs) = (w(r(0), r(1), r(2), r(3)), w(r(4), r(5), r(6), r(7)));
    let insts = (0..4u8)
        .map(|lane| {
            i(
                20 + u16::from(lane),
                Inst8Kind::Add32Byte { lhs, rhs, lane },
            )
        })
        .collect();
    let mut prog = mk_prog(vec![bb(0, insts, exit(Some(Word::narrow(r(23)))))]);
    assert!(dead_code_elim(&mut prog));
    let out = &prog.func_blocks[0][0].insts;
    assert_eq!(out.len(), 1);
    assert!(matches!(out[0].kind, Inst8Kind::Add32Byte { lane: 3, .. }));
}

#[test]
fn opt8_local_dead_mem_store_elim_removes_overwritten_same_byte_store() {
    let addr = Addr::new(r(10), r(11));
    let mut prog = mk_prog(vec![bb(
        0,
        vec![st(0, addr, 0, r(20)), st(0, addr, 0, r(21))],
        exit(None),
    )]);
    assert!(local_dead_mem_store_elim(&mut prog));
    let insts = &prog.func_blocks[0][0].insts;
    assert_eq!(insts.len(), 1);
    let Inst8Kind::StoreMem { val, .. } = insts[0].kind else {
        panic!("expected store.mem");
    };
    assert_eq!(val, r(21));
}

#[test]
fn opt8_local_dead_mem_store_elim_keeps_store_when_intervening_load_may_observe() {
    let addr = Addr::new(r(10), r(11));
    let mut prog = mk_prog(vec![bb(
        0,
        vec![
            st(0, addr, 0, r(20)),
            ld(30, 0, addr, 0),
            st(0, addr, 0, r(21)),
        ],
        exit(None),
    )]);
    assert!(!local_dead_mem_store_elim(&mut prog));
    assert_eq!(prog.func_blocks[0][0].insts.len(), 3);
}

#[test]
fn opt8_local_dead_mem_store_elim_keeps_store_across_addr_reg_redefinition() {
    let addr = Addr::new(r(10), r(11));
    let mut prog = mk_prog(vec![bb(
        0,
        vec![st(0, addr, 0, r(20)), cp(10, im(7)), st(0, addr, 0, r(21))],
        exit(None),
    )]);
    assert!(!local_dead_mem_store_elim(&mut prog));
    assert_eq!(prog.func_blocks[0][0].insts.len(), 3);
}

#[test]
fn opt8_local_dead_mem_store_elim_matches_effective_byte_offset_base_plus_lane() {
    let addr = Addr::new(r(10), r(11));
    let mut prog = mk_prog(vec![bb(
        0,
        vec![st(1, addr, 0, r(20)), st(0, addr, 1, r(21))],
        exit(None),
    )]);
    assert!(
        local_dead_mem_store_elim(&mut prog),
        "second store overwrites the same effective byte (base + lane)"
    );
    let insts = &prog.func_blocks[0][0].insts;
    assert_eq!(insts.len(), 1);
    let Inst8Kind::StoreMem {
        base, lane, val, ..
    } = insts[0].kind
    else {
        panic!("expected remaining store.mem");
    };
    assert_eq!((base, lane, val), (0, 1, r(21)));
}

#[test]
fn opt8_local_dead_mem_store_elim_keeps_store_for_different_effective_offsets() {
    let addr = Addr::new(r(10), r(11));
    let mut prog = mk_prog(vec![bb(
        0,
        vec![st(1, addr, 0, r(20)), st(0, addr, 0, r(21))],
        exit(None),
    )]);
    assert!(!local_dead_mem_store_elim(&mut prog));
    assert_eq!(prog.func_blocks[0][0].insts.len(), 2);
}

#[test]
fn opt8_copy_elim_rewrites_cross_block_copy_uses_when_source_is_stable() {
    let mut prog = mk_prog(vec![
        bb(0, vec![cp(12, im(7)), cp(16, r(12))], goto(1)),
        bb(1, vec![], exit(Some(w(r(16), r(12), r(12), r(12))))),
    ]);
    copy_elim(&mut prog);
    assert!(
        prog.func_blocks[0][0]
            .insts
            .iter()
            .all(|i| i.dst != Some(r(16))),
        "copy result register should be eliminated"
    );
    let Terminator8::Exit { val: Some(val) } = &prog.func_blocks[0][1].terminator else {
        panic!("expected exit value");
    };
    assert_eq!(val.lo.b0, im(7));
}

#[test]
fn opt8_copy_elim_pools_repeated_constants() {
    let mut prog = mk_prog(vec![
        bb(0, vec![cp(4, im(0xff))], goto(1)),
        bb(
            1,
            vec![cp(8, im(0xff))],
            exit(Some(w(r(4), r(8), r(4), r(8)))),
        ),
    ]);
    copy_elim(&mut prog);
    let count_ff = prog.func_blocks[0]
        .iter()
        .flat_map(|bb| bb.insts.iter())
        .filter(|inst| matches!(inst.kind, Inst8Kind::Copy(src) if src == im(0xff)))
        .count();
    assert!(count_ff <= 1);
}

#[test]
fn opt8_coalesces_linear_goto_chain() {
    let mut prog = mk_prog(vec![
        bb(0, vec![cp(4, im(1))], goto(1)),
        bb(1, vec![cp(8, r(4))], goto(2)),
        bb(2, vec![cp(12, r(8))], goto(3)),
        bb(3, vec![], exit(Some(w(r(12), r(4), r(4), r(4))))),
    ]);
    run(&mut prog);
    assert_eq!(prog.func_blocks[0].len(), 1);
}

#[test]
fn opt8_threads_empty_goto_blocks() {
    let mut prog = mk_prog(vec![
        bb(0, vec![cp(4, im(1))], br(r(4), 1, 2)),
        bb(1, vec![], goto(3)),
        bb(2, vec![], goto(3)),
        bb(3, vec![], exit(None)),
    ]);
    run(&mut prog);
    assert!(
        prog.func_blocks[0]
            .iter()
            .all(|b| b.id != Pc::new(1) && b.id != Pc::new(2)),
        "threaded empty goto blocks should be removed"
    );
    let entry = prog.func_blocks[0]
        .iter()
        .find(|b| b.id == Pc::new(0))
        .expect("entry block should exist");
    assert!(
        entry
            .terminator
            .successors()
            .iter()
            .all(|&pc| pc != Pc::new(1) && pc != Pc::new(2)),
        "entry should no longer target empty goto blocks"
    );
}

#[test]
fn opt8_thread_empty_gotos_rewrites_callsetup_callee_and_cont_targets() {
    let mut blocks = vec![
        bb(
            0,
            vec![],
            Terminator8::CallSetup {
                callee_entry: CallTarget::Pc(Pc::new(1)),
                cont: Pc::new(2),
                args: vec![],
                callee_arg_vregs: vec![],
            },
        ),
        bb(1, vec![], goto(3)),
        bb(2, vec![], goto(4)),
        bb(3, vec![], exit(None)),
        bb(4, vec![], exit(None)),
    ];
    assert!(thread_empty_gotos_func(&mut blocks, Some(Pc::new(0))));
    let Terminator8::CallSetup {
        callee_entry, cont, ..
    } = blocks[0].terminator
    else {
        panic!("expected entry callsetup");
    };
    assert_eq!(callee_entry, CallTarget::Pc(Pc::new(3)));
    assert_eq!(cont, Pc::new(4));
}

#[test]
fn opt8_prefers_arch_register_after_copy() {
    let mut prog = mk_prog(vec![bb(
        0,
        vec![
            i(20, Inst8Kind::Sub(r(8), r(9))),
            cp(6, r(20)),
            i(30, Inst8Kind::Ne(r(20), r(4))),
        ],
        exit(Some(w(r(6), r(30), r(4), r(4)))),
    )]);
    run(&mut prog);
    let ne_inst = prog.func_blocks[0][0]
        .insts
        .iter()
        .find(|i| i.dst == Some(r(30)))
        .expect("ne inst should exist");
    let Inst8Kind::Ne(lhs, _) = ne_inst.kind else {
        panic!("expected ne");
    };
    assert_eq!(lhs, r(6));
}

#[test]
fn opt8_does_not_prefer_arbitrary_lower_temp_after_copy() {
    let mut prog = mk_prog(vec![bb(
        0,
        vec![
            i(20, Inst8Kind::Sub(r(8), r(9))),
            cp(16, r(20)),
            i(30, Inst8Kind::Ne(r(20), r(4))),
        ],
        exit(Some(w(r(16), r(30), r(4), r(4)))),
    )]);
    run(&mut prog);
    let ne_inst = prog.func_blocks[0][0]
        .insts
        .iter()
        .find(|i| i.dst == Some(r(30)))
        .expect("ne inst should exist");
    let Inst8Kind::Ne(lhs, _) = ne_inst.kind else {
        panic!("expected ne");
    };
    assert_eq!(lhs, r(20));
}

#[test]
fn opt8_combines_bool_or_tree_into_nary_bool_or() {
    let mut prog = mk_prog(vec![bb(
        0,
        vec![
            i(10, b_or(&[r(1), r(2)])),
            i(11, b_or(&[r(3), r(4)])),
            i(12, b_or(&[r(10), r(11)])),
        ],
        br(r(12), 1, 2),
    )]);
    run(&mut prog);
    let bb = &prog.func_blocks[0][0];
    let root = bb
        .insts
        .iter()
        .find(|i| i.dst == Some(r(12)))
        .expect("root bool.or should still exist");
    let Inst8Kind::BoolOr(op) = root.kind else {
        panic!("expected nary bool.or");
    };
    assert_eq!(op.as_slice(), &[r(1), r(2), r(3), r(4)]);
    assert!(
        bb.insts
            .iter()
            .all(|i| i.dst != Some(r(10)) && i.dst != Some(r(11))),
        "intermediate bool.or defs should be removed"
    );
}

#[test]
fn opt8_combines_large_bool_or_tree_into_single_nary_op() {
    let mut prog = mk_prog(vec![bb(
        0,
        vec![
            i(10, b_or(&[r(1), r(2)])),
            i(11, b_or(&[r(3), r(4)])),
            i(12, b_or(&[r(5), r(6)])),
            i(13, b_or(&[r(10), r(11)])),
            i(14, b_or(&[r(13), r(12)])),
        ],
        br(r(14), 1, 2),
    )]);
    run(&mut prog);
    let bb = &prog.func_blocks[0][0];
    let root = bb
        .insts
        .iter()
        .find(|i| i.dst == Some(r(14)))
        .expect("root bool.or should still exist");
    let Inst8Kind::BoolOr(op) = root.kind else {
        panic!("expected nary bool.or");
    };
    assert_eq!(op.as_slice(), &[r(1), r(2), r(3), r(4), r(5), r(6)]);
    assert!(
        bb.insts
            .iter()
            .all(|i| i.dst != Some(r(10)) && i.dst != Some(r(11)) && i.dst != Some(r(13))),
        "intermediate bool.or defs should be removed"
    );
}

#[test]
fn opt8_combines_ne_bool_or_tree_into_nary_bool_or() {
    let mut prog = mk_prog(vec![bb(
        0,
        vec![
            i(10, Inst8Kind::Ne(r(1), r(2))),
            i(11, Inst8Kind::Ne(r(3), r(4))),
            i(12, Inst8Kind::Ne(r(5), r(6))),
            i(13, Inst8Kind::Ne(r(7), r(8))),
            i(15, b_or(&[r(10), r(11)])),
            i(16, b_or(&[r(12), r(13)])),
            i(14, b_or(&[r(15), r(16)])),
        ],
        br(r(14), 1, 2),
    )]);
    run(&mut prog);
    let bb = &prog.func_blocks[0][0];
    let root = bb
        .insts
        .iter()
        .find(|i| i.dst == Some(r(14)))
        .expect("root logical result should still exist");
    let Inst8Kind::BoolOr(op) = root.kind else {
        panic!("expected nary bool.or");
    };
    assert_eq!(op.as_slice(), &[r(10), r(11), r(12), r(13)]);
    let ne_count = bb
        .insts
        .iter()
        .filter(|i| matches!(i.kind, Inst8Kind::Ne(_, _)))
        .count();
    assert_eq!(ne_count, 4, "compare leaves should stay explicit defs");
}

#[test]
fn opt8_pools_repeated_consts_even_with_redefined_dests() {
    let mut prog = mk_prog(vec![
        bb(0, vec![cp(20, im(0)), cp(21, im(0))], goto(1)),
        bb(
            1,
            vec![cp(20, im(0)), cp(22, r(20))],
            exit(Some(w(r(20), r(21), r(22), r(20)))),
        ),
    ]);
    run(&mut prog);
    let const_zero_count = prog.func_blocks[0]
        .iter()
        .flat_map(|bb| bb.insts.iter())
        .filter(|inst| matches!(inst.kind, Inst8Kind::Copy(src) if src == im(0)))
        .count();
    assert!(
        const_zero_count <= 1,
        "repeated const zero materializations should pool to one canonical const"
    );
}

#[test]
fn opt8_simplifies_false_compare_checks_inside_nary_bool_or() {
    let mut prog = mk_prog(vec![
        bb(
            0,
            vec![
                cp(2, im(0)),
                i(3, Inst8Kind::Ne(r(10), r(11))),
                i(20, Inst8Kind::Ne(r(3), r(2))),
                i(21, Inst8Kind::Ne(r(2), r(2))),
                i(22, Inst8Kind::Ne(r(2), r(2))),
                i(23, Inst8Kind::Ne(r(2), r(2))),
                i(4, b_or(&[r(20), r(21), r(22), r(23)])),
            ],
            br(r(4), 1, 2),
        ),
        bb(1, vec![], exit(None)),
        bb(2, vec![], exit(None)),
    ]);
    run(&mut prog);

    let entry = prog.func_blocks[0]
        .iter()
        .find(|b| b.id == Pc::new(0))
        .expect("entry block should remain");
    let Terminator8::Branch { cond, .. } = entry.terminator else {
        panic!("entry should still branch");
    };
    if cond == r(3) {
        return;
    }
    assert_eq!(
        cond,
        r(4),
        "branch should resolve to the folded boolean value"
    );
    let mut src = match entry
        .insts
        .iter()
        .find(|i| i.dst == Some(r(4)))
        .expect("root bool value should still be materialized")
        .kind
    {
        Inst8Kind::Copy(src) => src,
        other => panic!("expected folded root copy, got {other:?}"),
    };
    while src != r(3) {
        src = entry
            .insts
            .iter()
            .find(|i| i.dst == Some(src))
            .and_then(|i| match i.kind {
                Inst8Kind::Copy(next) => Some(next),
                _ => None,
            })
            .expect("folded root should resolve through copy chain to live boolean input");
    }
}

#[test]
fn opt8_instsimplify_treats_nonzero_constants_as_true_in_nary_bool_ops() {
    let mut blocks = vec![bb(
        0,
        vec![
            i(20, b_and(&[im(2), im(3), r(8)])),
            i(21, b_or(&[im(0), im(2), r(9)])),
        ],
        exit(None),
    )];
    assert!(instsimplify(&mut blocks));
    assert_eq!(blocks[0].insts[0].kind, Inst8Kind::Copy(r(8)));
    assert_eq!(blocks[0].insts[1].kind, Inst8Kind::Copy(im(1)));
}

#[test]
fn opt8_folds_ltu_self_comparison_to_false() {
    let mut prog = mk_prog(vec![
        bb(0, vec![i(20, Inst8Kind::LtU(r(8), r(8)))], br(r(20), 1, 2)),
        bb(1, vec![], exit(None)),
        bb(2, vec![], exit(None)),
    ]);
    run(&mut prog);
    let entry = prog.func_blocks[0]
        .iter()
        .find(|b| b.id == Pc::new(0))
        .expect("entry block should remain");
    assert!(
        !entry
            .insts
            .iter()
            .any(|i| matches!(i.kind, Inst8Kind::LtU(_, _))),
        "lt_u x x should fold away"
    );
    match entry.terminator {
        Terminator8::Goto(target) => assert_eq!(target, Pc::new(2)),
        Terminator8::Branch { cond, .. } => assert!(
            entry
                .insts
                .iter()
                .any(|i| i.dst == Some(cond) && matches!(i.kind, Inst8Kind::Copy(s) if s == im(0))),
            "branch condition should be folded to const false"
        ),
        Terminator8::Exit { .. } => {}
        _ => panic!("unexpected entry terminator"),
    }
}

#[test]
fn opt8_instcombine_simplifies_common_arithmetic_and_bitwise_identities() {
    let mut prog = mk_prog(vec![bb(
        0,
        vec![
            i(20, Inst8Kind::Sub(r(8), im(0))),
            i(21, Inst8Kind::Sub(r(9), im(0))),
            i(22, Inst8Kind::MulLo(r(10), im(1))),
            i(23, Inst8Kind::And8(r(11), r(11))),
            i(24, Inst8Kind::Xor8(r(12), r(12))),
        ],
        exit(Some(w(r(20), r(21), r(22), r(24)))),
    )]);
    assert!(instcombine(&mut prog));
    let insts = &prog.func_blocks[0][0].insts;
    let kinds: Vec<_> = insts.iter().map(|i| i.kind).collect();
    assert_eq!(
        kinds,
        vec![
            Inst8Kind::Copy(r(8)),
            Inst8Kind::Copy(r(9)),
            Inst8Kind::Copy(r(10)),
            Inst8Kind::Copy(r(11)),
            Inst8Kind::Copy(im(0)),
        ]
    );
}

#[test]
fn opt8_instcombine_pushes_bool_not_into_unique_boolean_defs() {
    let mut prog = mk_prog(vec![bb(
        0,
        vec![
            i(20, Inst8Kind::Eq(r(8), r(9))),
            i(21, Inst8Kind::BoolNot(r(20))),
            i(22, Inst8Kind::BoolNot(r(21))),
        ],
        exit(Some(w(r(20), r(21), r(22), r(4)))),
    )]);
    assert!(instcombine(&mut prog));
    let kinds: Vec<_> = prog.func_blocks[0][0]
        .insts
        .iter()
        .map(|i| i.kind)
        .collect();
    assert_eq!(
        kinds,
        vec![
            Inst8Kind::Eq(r(8), r(9)),
            Inst8Kind::Ne(r(8), r(9)),
            Inst8Kind::Copy(r(20)),
        ]
    );
}

#[test]
fn opt8_instcombine_simplifies_selects_that_reuse_boolean_condition() {
    let mut prog = mk_prog(vec![bb(
        0,
        vec![
            i(20, Inst8Kind::Ne(r(8), r(9))),
            i(21, Inst8Kind::Sel(r(20), r(20), im(0))),
            i(22, Inst8Kind::Sel(r(20), im(1), r(20))),
            i(23, Inst8Kind::Sel(r(20), im(0), r(20))),
            i(24, Inst8Kind::Sel(r(20), r(20), im(1))),
        ],
        exit(Some(w(r(21), r(22), r(23), r(24)))),
    )]);
    assert!(instcombine(&mut prog));
    let insts = &prog.func_blocks[0][0].insts;
    assert_eq!(insts[1].kind, Inst8Kind::Copy(r(20)));
    assert_eq!(insts[2].kind, Inst8Kind::Copy(r(20)));
    assert_eq!(insts[3].kind, Inst8Kind::Copy(im(0)));
    assert_eq!(insts[4].kind, Inst8Kind::Copy(im(1)));
}

#[test]
fn opt8_instcombine_flips_select_using_bool_not_inner_condition() {
    let mut prog = mk_prog(vec![bb(
        0,
        vec![
            i(20, Inst8Kind::Ne(r(8), r(9))),
            i(21, Inst8Kind::BoolNot(r(20))),
            i(22, Inst8Kind::Sel(r(21), r(10), r(11))),
        ],
        exit(Some(w(r(22), r(20), r(21), r(4)))),
    )]);
    assert!(instcombine(&mut prog));
    assert_eq!(
        prog.func_blocks[0][0].insts[2].kind,
        Inst8Kind::Sel(r(20), r(11), r(10))
    );
}

#[test]
fn opt8_instcombine_uses_inner_bool_for_ne_condition() {
    let mut prog = mk_prog(vec![bb(
        0,
        vec![
            i(20, Inst8Kind::Ne(r(8), r(9))),
            i(21, Inst8Kind::Ne(r(20), im(0))),
            i(22, Inst8Kind::Sel(r(21), r(10), r(11))),
        ],
        exit(Some(w(r(22), r(20), r(21), r(4)))),
    )]);
    assert!(instcombine(&mut prog));
    assert_eq!(
        prog.func_blocks[0][0].insts[2].kind,
        Inst8Kind::Sel(r(20), r(10), r(11))
    );
}

#[test]
fn opt8_instcombine_flips_branch_using_bool_not_inner_condition() {
    let mut prog = mk_prog(vec![
        bb(
            0,
            vec![
                i(20, Inst8Kind::Ne(r(8), r(9))),
                i(21, Inst8Kind::BoolNot(r(20))),
            ],
            br(r(21), 1, 2),
        ),
        bb(1, vec![], exit(None)),
        bb(2, vec![], exit(None)),
    ]);
    assert!(instcombine(&mut prog));
    assert_eq!(prog.func_blocks[0][0].terminator, br(r(20), 2, 1));
}

#[test]
fn opt8_instcombine_uses_inner_bool_for_ne_branch_condition() {
    let mut prog = mk_prog(vec![
        bb(
            0,
            vec![
                i(20, Inst8Kind::Ne(r(8), r(9))),
                i(21, Inst8Kind::Ne(r(20), im(0))),
            ],
            br(r(21), 1, 2),
        ),
        bb(1, vec![], exit(None)),
        bb(2, vec![], exit(None)),
    ]);
    assert!(instcombine(&mut prog));
    assert_eq!(prog.func_blocks[0][0].terminator, br(r(20), 1, 2));
}

#[test]
fn opt8_copy_elimination_does_not_rewrite_live_in_value_to_later_def() {
    let addr = Addr::new(r(12), r(13));
    let mut prog = mk_prog(vec![bb(
        0,
        vec![
            cp(20, r(8)),
            st(0, addr, 0, r(20)),
            ld(30, 0, addr, 0),
            cp(8, r(30)),
        ],
        exit(None),
    )]);
    run(&mut prog);
    let store = prog.func_blocks[0][0]
        .insts
        .iter()
        .find(|inst| matches!(inst.kind, Inst8Kind::StoreMem { .. }))
        .expect("store.mem should remain");
    let Inst8Kind::StoreMem { val, .. } = store.kind else {
        panic!("expected store.mem");
    };
    assert_ne!(
        val,
        r(30),
        "live-in source must not rewrite to a later load"
    );
}

#[test]
fn opt8_optimizer_keeps_saved_ret_lane_across_later_callsetup() {
    let call = |builtin, cont| Terminator8::CallSetup {
        callee_entry: CallTarget::Builtin(builtin),
        cont: Pc::new(cont),
        args: vec![],
        callee_arg_vregs: vec![],
    };
    let mut prog = mk_prog(vec![
        bb(0, vec![], call(BuiltinId::Shl32, 1)),
        bb(
            1,
            vec![cp(20, r(3)), i(21, Inst8Kind::Or8(r(20), im(0)))],
            call(BuiltinId::RemU32, 2),
        ),
        bb(
            2,
            vec![cp(22, r(3)), i(23, Inst8Kind::Xor8(r(21), r(22)))],
            exit(Some(w(im(0), im(0), im(0), r(23)))),
        ),
    ]);
    run(&mut prog);
    let exit_word = prog.func_blocks[0]
        .iter()
        .find_map(|bb| match bb.terminator {
            Terminator8::Exit { val: Some(w) } => Some(w),
            _ => None,
        })
        .expect("exit word should remain");
    assert_ne!(
        exit_word.lo.b3,
        im(0),
        "saved return lane should survive across a later callsetup"
    );
}

fn stlf_prog(insts: Vec<Inst8>) -> Ir8Program {
    mk_prog(vec![bb(0, insts, exit(Some(w(r(30), r(4), r(4), r(4)))))])
}

#[test]
fn opt8_stlf_forwards_store_to_matching_load() {
    let a = Addr::new(r(10), r(11));
    let mut prog = stlf_prog(vec![st(0, a, 0, r(20)), ld(30, 0, a, 0)]);
    assert!(store_to_load_forwarding(&mut prog));
    assert_eq!(prog.func_blocks[0][0].insts[1].kind, Inst8Kind::Copy(r(20)));
}

#[test]
fn opt8_stlf_forwards_matching_effective_offset() {
    let a = Addr::new(r(10), r(11));
    let mut prog = stlf_prog(vec![st(1, a, 0, r(20)), ld(30, 0, a, 1)]);
    assert!(store_to_load_forwarding(&mut prog));
    assert_eq!(prog.func_blocks[0][0].insts[1].kind, Inst8Kind::Copy(r(20)));
}

#[test]
fn opt8_stlf_does_not_forward_different_offset() {
    let a = Addr::new(r(10), r(11));
    let mut prog = stlf_prog(vec![st(0, a, 0, r(20)), ld(30, 0, a, 1)]);
    assert!(!store_to_load_forwarding(&mut prog));
}

#[test]
fn opt8_stlf_does_not_forward_different_addr() {
    let mut prog = stlf_prog(vec![
        st(0, Addr::new(r(10), r(11)), 0, r(20)),
        ld(30, 0, Addr::new(r(12), r(13)), 0),
    ]);
    assert!(!store_to_load_forwarding(&mut prog));
}

#[test]
fn opt8_stlf_invalidates_on_addr_reg_redefinition() {
    let a = Addr::new(r(10), r(11));
    let mut prog = stlf_prog(vec![st(0, a, 0, r(20)), cp(10, im(7)), ld(30, 0, a, 0)]);
    assert!(!store_to_load_forwarding(&mut prog));
}

#[test]
fn opt8_stlf_invalidates_on_stored_val_redefinition() {
    let a = Addr::new(r(10), r(11));
    let mut prog = stlf_prog(vec![st(0, a, 0, r(20)), cp(20, im(99)), ld(30, 0, a, 0)]);
    assert!(!store_to_load_forwarding(&mut prog));
}

#[test]
fn opt8_stlf_updates_forwarded_val_on_second_store() {
    let a = Addr::new(r(10), r(11));
    let mut prog = stlf_prog(vec![
        st(0, a, 0, r(20)),
        st(0, a, 0, r(21)),
        ld(30, 0, a, 0),
    ]);
    assert!(store_to_load_forwarding(&mut prog));
    assert_eq!(prog.func_blocks[0][0].insts[2].kind, Inst8Kind::Copy(r(21)));
}

#[test]
fn opt8_stlf_forwards_immediate_value() {
    let a = Addr::new(r(10), r(11));
    let mut prog = stlf_prog(vec![st(0, a, 0, im(42)), ld(30, 0, a, 0)]);
    assert!(store_to_load_forwarding(&mut prog));
    assert_eq!(
        prog.func_blocks[0][0].insts[1].kind,
        Inst8Kind::Copy(im(42))
    );
}

#[test]
fn opt8_simplifies_u8_boundary_comparisons_against_zero() {
    let mut prog = mk_prog(vec![bb(
        0,
        vec![
            i(20, Inst8Kind::LtU(r(8), im(0))),
            i(21, Inst8Kind::GeU(r(9), im(0))),
            i(22, Inst8Kind::LtU(im(0), r(10))),
            i(23, Inst8Kind::GeU(im(0), r(11))),
        ],
        exit(Some(w(r(20), r(21), r(22), r(23)))),
    )]);
    run(&mut prog);

    let bb = &prog.func_blocks[0][0];
    assert!(
        !bb.insts
            .iter()
            .any(|i| matches!(i.kind, Inst8Kind::LtU(_, _) | Inst8Kind::GeU(_, _))),
        "LtU/GeU against u8 0 should all fold away, got {:?}",
        bb.insts.iter().map(|i| i.kind).collect::<Vec<_>>(),
    );
    let Terminator8::Exit { val: Some(words) } = bb.terminator else {
        panic!("expected Exit with value");
    };
    assert_eq!(words.lo.b0, im(0), "LtU(r8, 0) should fold to 0");
    assert_eq!(words.lo.b1, im(1), "GeU(r9, 0) should fold to 1");
    assert!(
        bb.insts
            .iter()
            .any(|i| matches!(i.kind, Inst8Kind::Ne(reg, z) if reg == r(10) && z == im(0))),
        "LtU(0, r10) should fold to Ne(r10, 0)"
    );
    assert!(
        bb.insts
            .iter()
            .any(|i| matches!(i.kind, Inst8Kind::Eq(reg, z) if reg == r(11) && z == im(0))),
        "GeU(0, r11) should fold to Eq(r11, 0)"
    );
}

#[test]
fn opt8_canonicalizes_commutative_ops_with_constant_on_right() {
    let mut prog = mk_prog(vec![bb(
        0,
        vec![
            i(20, Inst8Kind::Xor8(im(5), r(8))),
            i(21, Inst8Kind::And8(im(0x0f), r(9))),
            i(22, Inst8Kind::Eq(im(7), r(10))),
        ],
        exit(Some(w(r(20), r(21), r(22), r(8)))),
    )]);
    run(&mut prog);
    let insts = &prog.func_blocks[0][0].insts;
    let def_of = |dst: Val8| insts.iter().find(|i| i.dst == Some(dst)).map(|i| i.kind);
    assert_eq!(def_of(r(20)), Some(Inst8Kind::Xor8(r(8), im(5))));
    assert_eq!(def_of(r(21)), Some(Inst8Kind::And8(r(9), im(0x0f))));
    assert_eq!(def_of(r(22)), Some(Inst8Kind::Eq(r(10), im(7))));
}

#[test]
fn opt8_xor_one_with_bool_becomes_bool_not() {
    let mut prog = mk_prog(vec![bb(
        0,
        vec![
            i(20, Inst8Kind::Eq(r(8), r(9))),
            i(21, Inst8Kind::Xor8(r(20), im(1))),
        ],
        exit(Some(w(r(21), r(8), r(8), r(8)))),
    )]);
    run(&mut prog);
    let bb = &prog.func_blocks[0][0];
    assert!(
        !bb.insts
            .iter()
            .any(|i| matches!(i.kind, Inst8Kind::Xor8(_, _))),
        "Xor8(bool, 1) should fold away, got {:?}",
        bb.insts.iter().map(|i| i.kind).collect::<Vec<_>>(),
    );
    assert!(
        bb.insts
            .iter()
            .any(|i| i.dst == Some(r(21)) && i.kind == Inst8Kind::Ne(r(8), r(9))),
        "Xor8(Eq(r8,r9), 1) should fold to Ne(r8, r9)"
    );
}

#[test]
fn opt8_stlf_clears_on_store_to_different_addr() {
    let (a1, a2) = (Addr::new(r(10), r(11)), Addr::new(r(12), r(13)));
    let mut prog = stlf_prog(vec![
        st(0, a1, 0, r(20)),
        st(0, a2, 0, r(21)),
        ld(30, 0, a1, 0),
    ]);
    assert!(!store_to_load_forwarding(&mut prog));
}

#[test]
fn opt8_predicate_branch_putchar_hoists_then_arm() {
    let mut prog = mk_prog(vec![
        bb(0, vec![], br(r(10), 1, 2)),
        bb(1, vec![v(Inst8Kind::Putchar(im(0x21)))], goto(2)),
        bb(2, vec![v(Inst8Kind::Putchar(r(20)))], exit(None)),
    ]);
    assert!(predicate_branch_putchar(&mut prog));
    let b0 = &prog.func_blocks[0][0];
    assert_eq!(b0.insts.len(), 1);
    assert_eq!(
        b0.insts[0].kind,
        Inst8Kind::PutcharIf {
            val: im(0x21),
            enable: r(10)
        }
    );
    assert_eq!(b0.terminator, goto(2));
}

#[test]
fn opt8_predicate_branch_putchar_inverts_else_arm() {
    let mut prog = mk_prog(vec![
        bb(0, vec![], br(r(10), 2, 1)),
        bb(1, vec![v(Inst8Kind::Putchar(im(0x5c)))], goto(2)),
        bb(2, vec![], exit(None)),
    ]);
    assert!(predicate_branch_putchar(&mut prog));
    let b0 = &prog.func_blocks[0][0];
    assert_eq!(b0.insts.len(), 2);
    let neg_dst = match (b0.insts[0].dst, b0.insts[0].kind) {
        (Some(d), Inst8Kind::BoolNot(s)) if s == r(10) => d,
        _ => panic!("expected BoolNot of r10"),
    };
    assert_eq!(
        b0.insts[1].kind,
        Inst8Kind::PutcharIf {
            val: im(0x5c),
            enable: neg_dst
        }
    );
}

#[test]
fn opt8_predicate_branch_putchar_skips_when_arm_has_extra_insts() {
    let mut prog = mk_prog(vec![
        bb(0, vec![], br(r(10), 1, 2)),
        bb(
            1,
            vec![
                i(20, Inst8Kind::Sub(r(11), r(12))),
                v(Inst8Kind::Putchar(r(20))),
            ],
            goto(2),
        ),
        bb(2, vec![], exit(None)),
    ]);
    assert!(!predicate_branch_putchar(&mut prog));
}

#[test]
fn opt8_unroll_printf_loop_rewrites_canonical_self_loop() {
    let p = w(r(8), r(9), r(10), r(11));
    let mut insts = vec![
        v(Inst8Kind::Putchar(r(16))),
        ld(20, 0, Addr::new(r(8), r(9)), 0),
        cp(16, r(20)),
    ];
    push_ptr_inc(&mut insts, p, [30, 31, 32, 33]);
    insts.push(i(40, Inst8Kind::Ne(r(20), im(0))));

    let mut prog = mk_prog(vec![
        bb(0, insts, br(r(40), 0, 1)),
        bb(1, vec![], exit(None)),
    ]);
    assert!(super::unroll_printf_loop(&mut prog));

    let body = &prog.func_blocks[0][0].insts;
    let count = |f: &dyn Fn(&Inst8) -> bool| body.iter().filter(|x| f(x)).count();
    assert_eq!(
        count(&|x| matches!(x.kind, Inst8Kind::Putchar(_))),
        1,
        "exactly 1 unconditional putchar"
    );
    assert_eq!(
        count(&|x| matches!(x.kind, Inst8Kind::PutcharIf { .. })),
        3,
        "3 conditional putchars"
    );
    assert_eq!(
        count(&|x| matches!(x.kind, Inst8Kind::LoadMem { .. })),
        4,
        "4 loads (one per byte of the 4-byte window)"
    );
    assert_eq!(
        count(
            &|x| matches!(x.kind, Inst8Kind::Add32Byte { rhs, .. } if rhs == Word::from_u32_imm(4))
        ),
        4,
        "counter increments by 4"
    );

    let load_dsts: Vec<Val8> = body
        .iter()
        .filter_map(|x| matches!(x.kind, Inst8Kind::LoadMem { .. }).then_some(x.dst?))
        .collect();
    assert_eq!(load_dsts.len(), 4);

    let load_start = body
        .iter()
        .position(|x| matches!(x.kind, Inst8Kind::LoadMem { .. }))
        .unwrap();
    let putchar_vals: Vec<(usize, Val8)> = body
        .iter()
        .enumerate()
        .filter_map(|(idx, x)| match x.kind {
            Inst8Kind::Putchar(val) | Inst8Kind::PutcharIf { val, .. } => Some((idx, val)),
            _ => None,
        })
        .collect();
    assert_eq!(
        putchar_vals.iter().map(|(_, val)| *val).collect::<Vec<_>>(),
        vec![r(16), load_dsts[0], load_dsts[1], load_dsts[2]]
    );
    assert!(putchar_vals[0].0 < load_start);
    assert!(putchar_vals[1..].iter().all(|(idx, _)| *idx > load_start));

    let carried_copy = body
        .iter()
        .find(|x| x.dst == Some(r(16)))
        .expect("loop-carried print value should be updated");
    assert_eq!(carried_copy.kind, Inst8Kind::Copy(load_dsts[3]));

    let Terminator8::Branch {
        cond: branch_cond, ..
    } = prog.func_blocks[0][0].terminator
    else {
        panic!("expected branch");
    };
    let branch_cond_def = body
        .iter()
        .find(|x| x.dst == Some(branch_cond))
        .expect("branch condition should be defined in the loop");
    assert!(matches!(branch_cond_def.kind, Inst8Kind::BoolAnd(_)));
}

#[test]
fn opt8_unroll_printf_loop_handles_direct_putchar_of_load_dst() {
    let p = w(r(8), r(9), r(10), r(11));
    let mut insts = vec![
        ld(20, 0, Addr::new(r(8), r(9)), 0),
        v(Inst8Kind::Putchar(r(20))),
    ];
    push_ptr_inc(&mut insts, p, [30, 31, 32, 33]);
    insts.push(i(40, Inst8Kind::Ne(r(20), im(0))));

    let mut prog = mk_prog(vec![
        bb(0, insts, br(r(40), 0, 1)),
        bb(1, vec![], exit(None)),
    ]);
    assert!(super::unroll_printf_loop(&mut prog));

    let body = &prog.func_blocks[0][0].insts;
    assert_eq!(
        body.iter()
            .filter(|x| matches!(x.kind, Inst8Kind::Putchar(_)))
            .count(),
        1
    );
    assert_eq!(
        body.iter()
            .filter(|x| matches!(x.kind, Inst8Kind::PutcharIf { .. }))
            .count(),
        3
    );
    assert_eq!(
        body.iter()
            .filter(|x| matches!(x.kind, Inst8Kind::LoadMem { .. }))
            .count(),
        4
    );
}

#[test]
fn opt8_unroll_printf_loop_handles_addr_with_static_offset() {
    let counter = w(r(12), r(13), r(14), r(15));
    let offset = w(im(0x64), im(0), im(0), im(0));
    let mut insts = vec![
        i(
            80,
            Inst8Kind::Add32Byte {
                lhs: counter,
                rhs: offset,
                lane: 0,
            },
        ),
        i(
            81,
            Inst8Kind::Add32Byte {
                lhs: counter,
                rhs: offset,
                lane: 1,
            },
        ),
        ld(84, 0, Addr::new(r(80), r(81)), 0),
        v(Inst8Kind::Putchar(r(84))),
    ];
    push_ptr_inc(&mut insts, counter, [91, 92, 93, 94]);
    insts.push(i(103, Inst8Kind::Ne(r(84), im(0))));

    let mut prog = mk_prog(vec![
        bb(0, insts, br(r(103), 0, 1)),
        bb(1, vec![], exit(None)),
    ]);
    assert!(super::unroll_printf_loop(&mut prog));

    let body = &prog.func_blocks[0][0].insts;
    let load_bases: Vec<u32> = body
        .iter()
        .filter_map(|x| match x.kind {
            Inst8Kind::LoadMem { base, .. } => Some(base),
            _ => None,
        })
        .collect();
    assert_eq!(load_bases, vec![0, 1, 2, 3]);
    assert_eq!(
        body.iter()
            .filter(|x| matches!(x.kind, Inst8Kind::PutcharIf { .. }))
            .count(),
        3
    );
}

#[test]
fn opt8_unroll_printf_loop_recognizes_putchar_if() {
    let p = w(r(8), r(9), r(10), r(11));
    let mut insts = vec![
        ld(20, 0, Addr::new(r(8), r(9)), 0),
        i(21, Inst8Kind::Ne(r(50), im(0))),
        v(Inst8Kind::PutcharIf {
            val: r(20),
            enable: r(21),
        }),
    ];
    push_ptr_inc(&mut insts, p, [30, 31, 32, 33]);
    insts.push(i(40, Inst8Kind::Ne(r(20), im(0))));

    let mut prog = mk_prog(vec![
        bb(0, insts, br(r(40), 0, 1)),
        bb(1, vec![], exit(None)),
    ]);
    assert!(super::unroll_printf_loop(&mut prog));

    let body = &prog.func_blocks[0][0].insts;
    assert_eq!(
        body.iter()
            .filter(|x| matches!(x.kind, Inst8Kind::Putchar(_)))
            .count(),
        0,
        "original PutcharIf should not become Putchar"
    );
    assert_eq!(
        body.iter()
            .filter(|x| matches!(x.kind, Inst8Kind::PutcharIf { .. }))
            .count(),
        4,
        "1 original + 3 unrolled PutcharIfs"
    );
    assert_eq!(
        body.iter()
            .filter(|x| matches!(x.kind, Inst8Kind::LoadMem { .. }))
            .count(),
        4
    );
    let first_pif = body
        .iter()
        .find(|x| matches!(x.kind, Inst8Kind::PutcharIf { .. }))
        .unwrap();
    assert!(matches!(
        first_pif.kind,
        Inst8Kind::PutcharIf { enable, .. } if enable == r(21)
    ));
}

#[test]
fn opt8_unroll_printf_loop_bounded_multi_putchar() {
    let counter = w(r(8), r(9), r(10), r(11));
    let mut insts = vec![
        ld(20, 0, Addr::new(r(8), r(9)), 0),
        i(21, Inst8Kind::Eq(r(20), r(16))),
        i(23, Inst8Kind::Eq(r(17), im(0))),
        i(24, Inst8Kind::Eq(r(18), im(0))),
        i(25, Inst8Kind::Eq(r(19), im(0))),
        i(22, b_and(&[r(21), r(23), r(24), r(25)])),
        v(Inst8Kind::PutcharIf {
            val: im(0x5c),
            enable: r(22),
        }),
        v(Inst8Kind::Putchar(r(20))),
    ];
    push_ptr_inc(&mut insts, counter, [30, 31, 32, 33]);
    insts.extend([
        i(40, Inst8Kind::LtU(r(11), r(15))),
        i(41, Inst8Kind::Eq(r(11), r(15))),
        i(42, Inst8Kind::LtU(r(10), r(14))),
        i(43, Inst8Kind::Eq(r(10), r(14))),
        i(44, Inst8Kind::LtU(r(9), r(13))),
        i(45, Inst8Kind::Eq(r(9), r(13))),
        i(46, Inst8Kind::LtU(r(8), r(12))),
        i(47, b_and(&[r(41), r(42)])),
        i(48, b_and(&[r(41), r(43)])),
        i(49, b_and(&[r(48), r(44)])),
        i(50, b_and(&[r(48), r(45), r(46)])),
        i(51, b_or(&[r(40), r(47), r(49), r(50)])),
    ]);

    let mut prog = mk_prog(vec![
        bb(0, insts, br(r(51), 0, 1)),
        bb(1, vec![], exit(None)),
    ]);
    assert!(super::unroll_printf_loop(&mut prog));

    let body = &prog.func_blocks[0][0].insts;
    assert_eq!(
        body.iter()
            .filter(|x| matches!(x.kind, Inst8Kind::LoadMem { .. }))
            .count(),
        4
    );
    assert_eq!(
        body.iter()
            .filter(|x| matches!(x.kind, Inst8Kind::Putchar(_)))
            .count(),
        1
    );
    assert_eq!(
        body.iter()
            .filter(|x| matches!(x.kind, Inst8Kind::PutcharIf { .. }))
            .count(),
        7
    );
    assert!(
        body.iter()
            .filter(|x| matches!(x.kind, Inst8Kind::Sub32Byte { .. }))
            .count()
            >= 2,
        "bounded alive uses Sub32Byte for remaining"
    );
    let Terminator8::Branch {
        cond: final_cond, ..
    } = prog.func_blocks[0][0].terminator
    else {
        panic!("expected branch");
    };
    assert_eq!(final_cond, r(51), "bounded loop keeps original branch cond");
}

/// `B0 -> B1 (store init; call) -> B2 -> B1 | B3`: `B1` stores a byte's initial
/// value with only `entry_insts` before it, then calls a function that may
/// change memory; the call continues at `B2`, which can loop back to `B1`.
fn initial_store_prog(entry_insts: Vec<Inst8>) -> Ir8Program {
    let mut prog = mk_prog(vec![
        bb(0, entry_insts, goto(1)),
        bb(
            1,
            vec![
                st(0, Addr::new(im(4), im(0)), 0, im(0)),
                v(Inst8Kind::CsStorePc {
                    offset: 0,
                    val: Pc::new(2),
                }),
            ],
            Terminator8::CallSetup {
                callee_entry: CallTarget::Pc(Pc::new(1000)),
                cont: Pc::new(2),
                args: vec![],
                callee_arg_vregs: vec![],
            },
        ),
        bb(2, vec![], br(r(8), 1, 3)),
        bb(3, vec![], exit(None)),
    ]);
    prog.memory_end = 64;
    prog.init_bytes = vec![0; 64];
    prog
}

fn has_store(bb: &BasicBlock8) -> bool {
    bb.insts
        .iter()
        .any(|i| matches!(i.kind, Inst8Kind::StoreMem { .. }))
}

#[test]
fn opt8_initial_store_after_call_is_kept() {
    let mut prog = initial_store_prog(vec![]);
    super::drop_initial_stores(&mut prog);
    assert!(has_store(&prog.func_blocks[0][1]));
}

#[test]
fn opt8_initial_store_before_any_write_is_dropped() {
    let mut prog = initial_store_prog(vec![st(0, Addr::new(im(8), im(0)), 0, im(0))]);
    super::drop_initial_stores(&mut prog);
    assert!(!has_store(&prog.func_blocks[0][0]));
    assert!(has_store(&prog.func_blocks[0][1]));
}
