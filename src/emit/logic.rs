use super::*;

/// A key is held (`--kb` is registered with `initial-value: -1`).
const KB_READY: &str = "--ne(var(--kb), -1)";
/// The held key's byte.
const KB_BYTE: &str = "mod(var(--kb), 256)";

#[derive(Clone, Copy)]
pub(super) enum BitwiseOp {
    And,
    Or,
    Xor,
}

struct MemSlotArms {
    cell: Vec<String>,
    par: Vec<String>,
    val: Vec<String>,
    ok: Vec<String>,
    addr: Vec<String>,
}

impl MemSlotArms {
    fn new(n: usize) -> Self {
        Self {
            cell: vec![String::new(); n],
            par: vec![String::new(); n],
            val: vec![String::new(); n],
            ok: vec![String::new(); n],
            addr: vec![String::new(); n],
        }
    }
}

impl<'a> Emitter<'a> {
    fn push_arm(buf: &mut String, pc: u16, val: impl std::fmt::Display) {
        let _ = write!(buf, "style(--_1pc: {pc}): {val}; ");
    }

    fn eval_pure_op(
        kind: &Inst8Kind,
        now: &HashMap<u16, String>,
        bools: &std::collections::HashSet<u16>,
    ) -> Option<(String, bool)> {
        let e = match kind {
            Inst8Kind::Copy(s) => {
                return Some((Self::val_expr(now, *s), Self::val_is_bool(bools, *s)));
            }
            Inst8Kind::Mul32Byte { lhs, rhs, lane } => {
                Self::mul32_byte_expr(now, *lhs, *rhs, *lane)
            }
            Inst8Kind::DivRem32ConstByte {
                lhs,
                denom,
                signed,
                rem,
                lane,
            } => Self::divrem32_const_byte_expr(now, *lhs, *denom, *signed, *rem, *lane),
            Inst8Kind::DivRem32Byte {
                lhs,
                rhs,
                signed,
                rem,
                lane,
            } => Self::divrem32_byte_expr(now, *lhs, *rhs, *signed, *rem, *lane),
            Inst8Kind::Add32Byte { lhs, rhs, lane } => {
                Self::add32_byte_expr(now, *lhs, *rhs, *lane)
            }
            Inst8Kind::Sub32Byte { lhs, rhs, lane } => {
                Self::sub32_byte_expr(now, *lhs, *rhs, *lane)
            }
            Inst8Kind::Cmp32 {
                op,
                lhs,
                rhs,
                signed,
            } => return Some((Self::cmp32_expr(now, *op, *lhs, *rhs, *signed), true)),
            Inst8Kind::Sub32Borrow { lhs, rhs } => {
                return Some((Self::sub32_borrow_expr(now, *lhs, *rhs), true));
            }
            Inst8Kind::Sub(l, r) => {
                let (lhs, rhs) = (Self::val_expr(now, *l), Self::val_expr(now, *r));
                if let (Ok(ln), Ok(rn)) = (lhs.parse::<i64>(), rhs.parse::<i64>()) {
                    (ln - rn).rem_euclid(256).to_string()
                } else {
                    let (lp, rp) = (Self::paren_if_needed(&lhs), Self::paren_if_needed(&rhs));
                    Self::fold_mod(&format!("calc({lp} - {rp} + 256)"), 256)
                }
            }
            Inst8Kind::MulLo(l, r) => Self::fold_mod(
                &Self::fold_mul(&Self::val_expr(now, *l), &Self::val_expr(now, *r)),
                256,
            ),
            Inst8Kind::MulHi(l, r) => {
                let lhs = Self::paren_if_needed(&Self::val_expr(now, *l));
                let rhs = Self::paren_if_needed(&Self::val_expr(now, *r));
                // Two byte operands give a product <= 65025, so
                // round-down by 256 already lies in 0..=254 and
                // the outer `mod(_, 256)` is redundant.
                format!("round(down, calc({lhs} * {rhs} / 256))")
            }
            Inst8Kind::And8(l, r) | Inst8Kind::Or8(l, r) | Inst8Kind::Xor8(l, r) => {
                let op = match kind {
                    Inst8Kind::And8(..) => BitwiseOp::And,
                    Inst8Kind::Or8(..) => BitwiseOp::Or,
                    _ => BitwiseOp::Xor,
                };
                Self::bitwise_expr(op, &Self::val_expr(now, *l), &Self::val_expr(now, *r))
            }
            Inst8Kind::Eq(l, r) => {
                return Some((
                    Self::eq_expr(&Self::val_expr(now, *l), &Self::val_expr(now, *r)),
                    true,
                ));
            }
            Inst8Kind::Ne(l, r) => {
                return Some((
                    Self::ne_expr(&Self::val_expr(now, *l), &Self::val_expr(now, *r)),
                    true,
                ));
            }
            Inst8Kind::LtU(l, r) => {
                return Some((
                    Self::lt_expr(&Self::val_expr(now, *l), &Self::val_expr(now, *r)),
                    true,
                ));
            }
            Inst8Kind::GeU(l, r) => {
                return Some((
                    format!(
                        "--ge({}, {})",
                        Self::val_expr(now, *l),
                        Self::val_expr(now, *r)
                    ),
                    true,
                ));
            }
            Inst8Kind::BoolAnd(b) | Inst8Kind::BoolOr(b) => {
                return Some((
                    Self::bool_nary_expr(now, b, matches!(kind, Inst8Kind::BoolAnd(_))),
                    true,
                ));
            }
            Inst8Kind::BoolNot(s) => {
                let inner = Self::val_expr(now, *s);
                let body = if Self::val_is_bool(bools, *s) {
                    inner
                } else {
                    format!("min(1, {inner})")
                };
                return Some((format!("calc(1 - {body})"), true));
            }
            Inst8Kind::Sel(c, l, r) => Self::sel_expr(
                &Self::val_expr(now, *c),
                &Self::val_expr(now, *l),
                &Self::val_expr(now, *r),
            ),
            Inst8Kind::GlobalGetByte { global_idx, lane } => format!(
                "var({})",
                Self::staged_global_lane_name(1, *global_idx, *lane)
            ),
            Inst8Kind::Getchar { blocking: false } => Self::sel_expr(KB_READY, KB_BYTE, "255"),
            Inst8Kind::RandomByte { lane } => {
                let (a, b, c) = (lane, (lane + 1) & 3, (lane + 2) & 3);
                format!(
                    "mod(calc(var(--rng{a}, 0) * var(--rng{b}, 0) + var(--rng{c}, 0) + 1), 256)"
                )
            }
            Inst8Kind::ExcFlagGet => "var(--_1exc_flag)".to_string(),
            Inst8Kind::ExcTagGet { lane } => format!("var(--_1exc_tag_{lane})"),
            Inst8Kind::ExcPayloadGet { lane } => format!("var(--_1exc_payload_{lane})"),
            _ => return None,
        };
        Some((e, false))
    }

    fn is_trivial_temp_expr(expr: &str) -> bool {
        let s = expr.trim();
        if s.parse::<i64>().is_ok() {
            return true;
        }
        if let Some(inner) = s.strip_prefix("var(").and_then(|r| r.strip_suffix(')')) {
            return !inner.contains('(') && !inner.contains(',');
        }
        false
    }

    pub(super) fn emit_logic(&self, out: &mut String) {
        let nr = self.program.num_vregs as usize;
        let mut r_arms = vec![String::new(); nr];
        let mut g_arms: BTreeMap<(u32, u8), String> = BTreeMap::new();
        let mut pc_arms = String::new();
        let mut wait_input_arms = String::new();
        let mut fb_arms = String::new();
        let mut ra_arms = String::new();
        let mut cop_op_arms = String::new();
        let mut cop_a_arms: [String; 4] = Default::default();
        let mut cop_b_arms: [String; 4] = Default::default();
        let mut cs_sp_arms = String::new();
        let mut exc_flag_arms = String::new();
        let mut exc_tag_arms: [String; 4] = Default::default();
        let mut exc_payload_arms: [String; 4] = Default::default();

        let mut ms_arms = [
            MemSlotArms::new(self.max_mem_store_slots),
            MemSlotArms::new(self.max_mem_store_slots),
        ];
        // Per callstack store slot, the cell whose low / high
        // byte it writes (or -1) and the byte values written there.
        let mut csw_lo_arms = vec![String::new(); self.max_cs_store_slots];
        let mut csw_hi_arms = vec![String::new(); self.max_cs_store_slots];
        let mut csw_lov_arms = vec![String::new(); self.max_cs_store_slots];
        let mut csw_hiv_arms = vec![String::new(); self.max_cs_store_slots];
        // MemInc32: per-PC first cell (-1 when idle), byte offset in it, delta.
        let mut mik_arms = String::new();
        let mut mio_arms = String::new();
        let mut mid_arms = String::new();
        let mut mr_idx_arms = vec![String::new(); self.max_mem_read_slots];
        let mut mr_ok_arms = vec![String::new(); self.max_mem_read_slots];

        let mut csw_idx_arms = vec![String::new(); self.max_cs_store_slots];
        let mut csw_par_arms = vec![String::new(); self.max_cs_store_slots];
        let mut csw_ok_arms = vec![String::new(); self.max_cs_store_slots];
        let mut csr_idx_arms = vec![String::new(); self.max_cs_read_slots];
        let mut csr_par_arms = vec![String::new(); self.max_cs_read_slots];
        let mut csr_ok_arms = vec![String::new(); self.max_cs_read_slots];
        let mut mb_arms = vec![String::new(); self.max_mem_addr_slots];
        let mut romv_arms = vec![String::new(); self.max_rom_slots];
        let mut t_arms = vec![String::new(); self.max_cycle_temps];
        let mut jml_n_arms = String::new();
        let mut jmla_arms = vec![String::new(); self.max_js_load_slots];
        let mut jms_n_arms = String::new();
        let mut jmsa_arms = vec![String::new(); self.max_js_store_slots];
        let mut jmsv_arms = vec![String::new(); self.max_js_store_slots];
        let mut jrom_n_arms = String::new();
        let mut jroma_arms = vec![String::new(); self.max_rom_slots];

        let global_bool_regs = Self::collect_bool_regs(self.program);

        for (cycle_idx, cycle) in self.program.cycles.iter().enumerate() {
            let pc = cycle.pc.index();
            if Some(pc) == self.skipped_entry {
                continue;
            }
            let mut reg_now = HashMap::new();
            let mut bool_regs = global_bool_regs.clone();
            let mut next_temp: usize = 0;
            let mut written_so_far: std::collections::HashSet<Val8> =
                std::collections::HashSet::new();
            let mut addr_counts: HashMap<crate::ir8::Addr, usize> = HashMap::new();
            for op in &cycle.ops {
                if let Inst8Kind::LoadMem { addr, .. } | Inst8Kind::StoreMem { addr, .. } = op.kind
                    && (!self.fast_pc
                        || (!written_so_far.contains(&addr.lo)
                            && !written_so_far.contains(&addr.hi)
                            && !written_so_far.contains(&addr.b2)))
                {
                    *addr_counts.entry(addr).or_insert(0) += 1;
                }
                if self.fast_pc
                    && let Some(dst) = op.dst
                {
                    written_so_far.insert(dst);
                }
            }
            let mut addr_slot: HashMap<crate::ir8::Addr, usize> = HashMap::new();
            let mut next_addr_slot: usize = 0;
            let mut rom_slot: HashMap<crate::ir8::Addr, usize> = HashMap::new();
            let mut next_rom_slot: usize = 0;
            let mut js_load_slot: HashMap<String, usize> = HashMap::new();
            let mut next_js_load_slot: usize = 0;
            let mut next_js_store_slot: usize = 0;
            let mut global_sets = HashMap::new();
            let mut mem_stores_raw = Vec::new();
            let mut mem_reads = Vec::new();
            let mut cs_stores = Vec::new();
            let mut cs_reads = Vec::new();
            let mut cs_sp_expr: Option<String> = None;
            let mut exc_flag_set_expr: Option<String> = None;
            let mut exc_tag_set_exprs: [Option<String>; 4] = Default::default();
            let mut exc_payload_set_exprs: [Option<String>; 4] = Default::default();
            let mut loaded_pc_expr: Option<String> = None;
            let mut trap_mem_parts = Vec::new();
            let mut trap_cs_parts = Vec::new();
            let mut putchars = Vec::new();
            let mut mem_inc: Option<(String, String, u32)> = None;
            let mut has_getchar = false;
            let mut getchar_ready = String::from("0");

            for op in &cycle.ops {
                if let Some(dst) = op.dst
                    && let Some((expr, is_bool)) =
                        Self::eval_pure_op(&op.kind, &reg_now, &bool_regs)
                {
                    let d = dst.expect_vreg();
                    reg_now.insert(d, expr);
                    if is_bool {
                        bool_regs.insert(d);
                    }
                    continue;
                }
                match &op.kind {
                    Inst8Kind::GlobalSetByte {
                        global_idx,
                        lane,
                        val,
                    } => {
                        global_sets.insert((*global_idx, *lane), Self::val_expr(&reg_now, *val));
                    }
                    Inst8Kind::LoadMem { base, addr, lane } => {
                        if self.js_memory {
                            if let Some(dst) = op.dst {
                                let slot = self.assign_addr_slot(
                                    addr,
                                    pc,
                                    &reg_now,
                                    &addr_counts,
                                    &mut addr_slot,
                                    &mut next_addr_slot,
                                    &mut mb_arms,
                                );
                                let (byte_addr, in_bounds) = self.mem_addr_bounds(
                                    &reg_now,
                                    addr,
                                    *base,
                                    *lane,
                                    slot,
                                    &mut trap_mem_parts,
                                );
                                let req = if self.mem_trap {
                                    Self::gated_index_expr(&in_bounds, &byte_addr)
                                } else {
                                    byte_addr
                                };
                                let ls = if let Some(&s) = js_load_slot.get(&req) {
                                    s
                                } else {
                                    let s = next_js_load_slot;
                                    next_js_load_slot += 1;
                                    js_load_slot.insert(req.clone(), s);
                                    Self::push_arm(&mut jmla_arms[s], pc, &req);
                                    s
                                };
                                let v = format!("var(--jmlv{ls})");
                                let e = if self.mem_trap {
                                    Self::sel_expr(
                                        &in_bounds,
                                        &v,
                                        &format!("var(--_1r{})", dst.expect_vreg()),
                                    )
                                } else {
                                    v
                                };
                                reg_now.insert(dst.expect_vreg(), e);
                            }
                        } else if let Some(dst) = op.dst
                            && let Some(at) = addr.imm_value().map(|a| a + *base + u32::from(*lane))
                            && let Some(byte) = self.const_load_expr(at)
                        {
                            // Fixed address: read the cell directly, no
                            // lookup and no bounds check.
                            mem_reads.push(MemRead {
                                byte: at.to_string(),
                                ok: "1".to_string(),
                            });
                            reg_now.insert(dst.expect_vreg(), byte);
                        } else if let Some(dst) = op.dst {
                            let slot = self.assign_addr_slot(
                                addr,
                                pc,
                                &reg_now,
                                &addr_counts,
                                &mut addr_slot,
                                &mut next_addr_slot,
                                &mut mb_arms,
                            );
                            let (addr, in_bounds) = self.mem_addr_bounds(
                                &reg_now,
                                addr,
                                *base,
                                *lane,
                                slot,
                                &mut trap_mem_parts,
                            );
                            mem_reads.push(MemRead {
                                byte: addr.clone(),
                                ok: in_bounds.clone(),
                            });
                            let e = Self::sel_expr(
                                &in_bounds,
                                &format!("--mload({addr})"),
                                &format!("var(--_1r{})", dst.expect_vreg()),
                            );
                            reg_now.insert(dst.expect_vreg(), e);
                        }
                    }
                    Inst8Kind::StoreMem {
                        base,
                        addr,
                        lane,
                        val,
                    } => {
                        let slot = self.assign_addr_slot(
                            addr,
                            pc,
                            &reg_now,
                            &addr_counts,
                            &mut addr_slot,
                            &mut next_addr_slot,
                            &mut mb_arms,
                        );
                        let (byte_addr, in_bounds) = self.mem_addr_bounds(
                            &reg_now,
                            addr,
                            *base,
                            *lane,
                            slot,
                            &mut trap_mem_parts,
                        );
                        let v = Self::fold_mod(&Self::val_expr(&reg_now, *val), 256);
                        if self.js_memory {
                            let ss = next_js_store_slot;
                            next_js_store_slot += 1;
                            let req = if self.mem_trap {
                                Self::gated_index_expr(&in_bounds, &byte_addr)
                            } else {
                                byte_addr
                            };
                            Self::push_arm(&mut jmsa_arms[ss], pc, &req);
                            Self::push_arm(&mut jmsv_arms[ss], pc, &v);
                        } else {
                            mem_stores_raw.push(MemStoreByte {
                                cell: format!("--mhalf({byte_addr})"),
                                parity: format!("--mpar({byte_addr})"),
                                addr: byte_addr,
                                val: v,
                                ok: in_bounds,
                            });
                        }
                    }
                    Inst8Kind::RomReadByte { idx, lane } => {
                        if let Some(dst) = op.dst {
                            let expr = if let Some(w) = idx.imm_value() {
                                let word =
                                    self.rom_words.get(w as usize).copied().unwrap_or(0) as u32;
                                ((word >> (8 * u32::from(*lane))) & 0xFF).to_string()
                            } else {
                                let rs = if let Some(&s) = rom_slot.get(idx) {
                                    s
                                } else {
                                    let s = next_rom_slot;
                                    next_rom_slot += 1;
                                    rom_slot.insert(*idx, s);
                                    let lo = Self::val_expr(&reg_now, idx.lo);
                                    let hi = Self::val_expr(&reg_now, idx.hi);
                                    let b2 = Self::val_expr(&reg_now, idx.b2);
                                    let idx_expr = Self::byte_addr_expr(&lo, &hi, &b2, 0);
                                    if self.js_memory {
                                        Self::push_arm(&mut jroma_arms[s], pc, idx_expr);
                                    } else {
                                        Self::push_arm(
                                            &mut romv_arms[s],
                                            pc,
                                            format!("--rom_read({idx_expr})"),
                                        );
                                    }
                                    s
                                };
                                if self.js_memory {
                                    format!("var(--jromv{rs}_{lane})")
                                } else {
                                    match lane {
                                        0 => format!("mod(var(--romv{rs}), 256)"),
                                        1 => format!(
                                            "mod(round(down, calc(var(--romv{rs}) / 256)), 256)"
                                        ),
                                        2 => format!(
                                            "mod(round(down, calc(var(--romv{rs}) / 65536)), 256)"
                                        ),
                                        3 => format!(
                                            "mod(round(down, calc(var(--romv{rs}) / 16777216)), 256)"
                                        ),
                                        _ => "0".to_string(),
                                    }
                                }
                            };
                            reg_now.insert(dst.expect_vreg(), expr);
                        }
                    }
                    Inst8Kind::MemInc32 { base, addr, delta } => {
                        let slot = self.assign_addr_slot(
                            addr,
                            pc,
                            &reg_now,
                            &addr_counts,
                            &mut addr_slot,
                            &mut next_addr_slot,
                            &mut mb_arms,
                        );
                        let (first, ok_first) = self.mem_addr_bounds(
                            &reg_now,
                            addr,
                            *base,
                            0,
                            slot,
                            &mut trap_mem_parts,
                        );
                        let (_, ok_last) = self.mem_addr_bounds(
                            &reg_now,
                            addr,
                            *base + 2,
                            1,
                            slot,
                            &mut trap_mem_parts,
                        );
                        mem_inc = Some((first, format!("calc({ok_first} * {ok_last})"), *delta));
                    }
                    Inst8Kind::Getchar { blocking: true } => {
                        if let Some(dst) = op.dst {
                            has_getchar = true;
                            // `--kb` is registered as `@property --kb`
                            // with `initial-value: -1` (see base.html),
                            // so `var(--kb)` is always defined; the
                            // earlier `var(--kb, -1)` fallback never
                            // fired.
                            getchar_ready = KB_READY.to_string();
                            reg_now.insert(
                                dst.expect_vreg(),
                                Self::sel_expr(
                                    &getchar_ready,
                                    KB_BYTE,
                                    &format!("var(--_1r{})", dst.expect_vreg()),
                                ),
                            );
                        }
                    }
                    Inst8Kind::Putchar(v) => {
                        putchars.push(format!(" --i2char({})", Self::val_expr(&reg_now, *v)));
                    }
                    Inst8Kind::PutcharIf { val, enable } => {
                        putchars.push(format!(
                            " --cond_char({}, {})",
                            Self::val_expr(&reg_now, *enable),
                            Self::val_expr(&reg_now, *val)
                        ));
                    }
                    Inst8Kind::CsStore { offset, val } => {
                        let idx = Self::var_with_offset("var(--_1cs_sp)", (*offset / 2) as i64);
                        let ok = self.cs_bounds_check(&idx, false, &mut trap_cs_parts);
                        cs_stores.push(CsStore {
                            idx,
                            parity: ((*offset) % 2).to_string(),
                            val: Self::fold_mod(&Self::val_expr(&reg_now, *val), 256),
                            ok,
                        });
                    }
                    Inst8Kind::CsLoad { offset } => {
                        if let Some(dst) = op.dst {
                            let idx = Self::var_with_offset("var(--_1cs_sp)", (*offset / 2) as i64);
                            let ok = self.cs_bounds_check(&idx, false, &mut trap_cs_parts);
                            let parity = (*offset) % 2;
                            cs_reads.push(CsRead {
                                idx: idx.clone(),
                                parity: parity.to_string(),
                                ok: ok.clone(),
                            });
                            let word = self.read_cs_call(&idx);
                            let load = if parity == 0 {
                                format!("--mlo({word})")
                            } else {
                                format!("--mhi({word})")
                            };
                            reg_now.insert(
                                dst.expect_vreg(),
                                Self::sel_expr(
                                    &ok,
                                    &load,
                                    &format!("var(--_1r{})", dst.expect_vreg()),
                                ),
                            );
                        }
                    }
                    Inst8Kind::CsStorePc { offset, val } => {
                        let idx = Self::var_with_offset("var(--_1cs_sp)", *offset as i64);
                        let ok = self.cs_bounds_check(&idx, false, &mut trap_cs_parts);
                        cs_stores.push(CsStore {
                            idx,
                            parity: "2".to_string(),
                            val: val.index().to_string(),
                            ok,
                        });
                    }
                    Inst8Kind::CsLoadPc { offset } => {
                        let idx = Self::var_with_offset("var(--_1cs_sp)", *offset as i64);
                        let ok = self.cs_bounds_check(&idx, false, &mut trap_cs_parts);
                        cs_reads.push(CsRead {
                            idx: idx.clone(),
                            parity: "2".to_string(),
                            ok: ok.clone(),
                        });
                        loaded_pc_expr =
                            Some(Self::sel_expr(&ok, &self.read_cs_call(&idx), "var(--_1pc)"));
                    }
                    Inst8Kind::CsAlloc(size) => {
                        let next_sp = Self::var_with_offset("var(--_1cs_sp)", *size as i64);
                        let ok = self.cs_bounds_check(&next_sp, true, &mut trap_cs_parts);
                        cs_sp_expr = Some(Self::sel_expr(&ok, &next_sp, "var(--_1cs_sp)"));
                    }
                    Inst8Kind::CsFree(size) => {
                        let next_sp = Self::var_with_offset("var(--_1cs_sp)", -(*size as i64));
                        let ok = self.cs_bounds_check(&next_sp, true, &mut trap_cs_parts);
                        cs_sp_expr = Some(Self::sel_expr(&ok, &next_sp, "var(--_1cs_sp)"));
                    }
                    Inst8Kind::ExcFlagSet { val } => {
                        exc_flag_set_expr = Some(Self::val_expr(&reg_now, *val));
                    }
                    Inst8Kind::ExcTagSet { lane, val } => {
                        exc_tag_set_exprs[*lane as usize] = Some(Self::val_expr(&reg_now, *val));
                    }
                    Inst8Kind::ExcPayloadSet { lane, val } => {
                        exc_payload_set_exprs[*lane as usize] =
                            Some(Self::val_expr(&reg_now, *val));
                    }
                    _ => {}
                }
                if self.fast_pc
                    && let Some(dst) = op.dst
                {
                    let r = dst.expect_vreg();
                    if let Some(expr) = reg_now.get(&r)
                        && !Self::is_trivial_temp_expr(expr)
                    {
                        let t = next_temp;
                        next_temp += 1;
                        Self::push_arm(&mut t_arms[t], pc, expr);
                        reg_now.insert(r, format!("var(--t{t})"));
                    }
                }
            }

            let cop_setup = match &cycle.terminator {
                Terminator8::CallSetup {
                    callee_entry: CallTarget::Builtin(builtin),
                    args,
                    ..
                } => self.coprocessor_setup_for_builtin_call(*builtin, args, &reg_now),
                _ => None,
            };

            let mut term = self.emit_terminator(cycle, &mut reg_now, loaded_pc_expr);

            let mut apply_trap = |enabled: bool, parts: &mut Vec<String>, code: TrapCode| {
                if !enabled {
                    return;
                }
                Self::dedupe_bounds_checks(parts);
                let trap = Self::clamp_sum_or_zero(parts);
                if trap != "0" {
                    term.pc_expr = Self::sel_expr(&trap, &code.pc().to_string(), &term.pc_expr);
                }
                term.trap_expr = match (term.trap_expr.as_str(), trap.as_str()) {
                    ("0", _) => trap,
                    (_, "0") => term.trap_expr.clone(),
                    _ => format!("min(1, calc(({}) + ({trap})))", term.trap_expr),
                };
            };
            apply_trap(
                self.mem_trap,
                &mut trap_mem_parts,
                TrapCode::InvalidMemoryAccess,
            );
            apply_trap(
                self.uses_callstack() && self.cs_trap,
                &mut trap_cs_parts,
                TrapCode::CallstackOverflow,
            );

            if has_getchar {
                term.pc_expr = Self::sel_expr(&getchar_ready, &term.pc_expr, &pc.to_string());
                Self::push_arm(&mut wait_input_arms, pc, "--eq(var(--kb), -1)");
            }

            let fallthrough_pc_expr = pc.saturating_add(1).to_string();
            if !(term.trap_expr == "0" && term.pc_expr == fallthrough_pc_expr) {
                Self::push_arm(&mut pc_arms, pc, &term.pc_expr);
            }
            if let Some(exit_code) = &term.exit_code_expr {
                Self::push_arm(&mut ra_arms, pc, exit_code);
            }

            if let Some(cop_setup) = cop_setup {
                Self::push_arm(&mut cop_op_arms, pc, cop_setup.op_code);
                for lane in 0..4usize {
                    Self::push_arm(&mut cop_a_arms[lane], pc, &cop_setup.lhs[lane]);
                    Self::push_arm(&mut cop_b_arms[lane], pc, &cop_setup.rhs[lane]);
                }
            }

            if !putchars.is_empty() {
                Self::push_arm(
                    &mut fb_arms,
                    pc,
                    format!("var(--_1fb){}", putchars.concat()),
                );
            }

            // A run-once entry executes when every register and global still
            // holds its initial value, so writing that value again is a no-op.
            let at_start = self.entry_runs_once && pc == self.entry_pc;
            for (r, expr) in reg_now {
                if self.fast_pc && !self.uses_exceptions && !self.live_out[cycle_idx].contains(&r) {
                    continue;
                }
                if at_start && expr.trim() == "0" {
                    continue;
                }
                if let Some(arms) = r_arms.get_mut(r as usize) {
                    Self::push_arm(arms, pc, &expr);
                }
            }

            for ((g, lane), expr) in global_sets {
                if at_start && expr.trim() == self.program.global_init_byte(g, lane).to_string() {
                    continue;
                }
                Self::push_arm(g_arms.entry((g, lane)).or_default(), pc, &expr);
            }

            let mem_stores = Self::pair_mem_stores(mem_stores_raw);
            for s in 0..self.max_mem_store_slots {
                if let Some(ms) = mem_stores.get(s) {
                    for (half, byte) in [(0, Some(&ms.first)), (1, ms.second.as_ref())] {
                        if let Some(b) = byte {
                            Self::push_arm(&mut ms_arms[half].cell[s], pc, &b.cell);
                            Self::push_arm(&mut ms_arms[half].par[s], pc, &b.parity);
                            Self::push_arm(&mut ms_arms[half].val[s], pc, &b.val);
                            Self::push_arm(&mut ms_arms[half].ok[s], pc, &b.ok);
                            Self::push_arm(
                                &mut ms_arms[half].addr[s],
                                pc,
                                Self::gated_index_expr(&b.ok, &b.addr),
                            );
                        }
                    }
                }
            }
            if let Some((first, ok, delta)) = &mem_inc {
                let cell = format!("round(down, {} / 2)", Self::paren_if_needed(first));
                Self::push_arm(&mut mik_arms, pc, Self::gated_index_expr(ok, &cell));
                Self::push_arm(
                    &mut mio_arms,
                    pc,
                    format!("mod({}, 2)", Self::calc_inner(first)),
                );
                Self::push_arm(&mut mid_arms, pc, *delta as i32);
            }
            for (s, mr) in mem_reads.iter().enumerate().take(self.max_mem_read_slots) {
                Self::push_arm(&mut mr_idx_arms[s], pc, &mr.byte);
                Self::push_arm(&mut mr_ok_arms[s], pc, &mr.ok);
            }
            if next_js_load_slot > 0 {
                Self::push_arm(&mut jml_n_arms, pc, next_js_load_slot);
            }
            if next_js_store_slot > 0 {
                Self::push_arm(&mut jms_n_arms, pc, next_js_store_slot);
            }
            if self.js_memory && next_rom_slot > 0 {
                Self::push_arm(&mut jrom_n_arms, pc, next_rom_slot);
            }

            if self.uses_callstack() {
                for (s, cs) in cs_stores.iter().enumerate().take(self.max_cs_store_slots) {
                    Self::push_arm(&mut csw_idx_arms[s], pc, &cs.idx);
                    Self::push_arm(&mut csw_par_arms[s], pc, &cs.parity);
                    Self::push_arm(&mut csw_ok_arms[s], pc, &cs.ok);
                    let target = Self::gated_index_expr(&cs.ok, &cs.idx);
                    let (lo_val, hi_val) = match cs.parity.as_str() {
                        "0" => (Some(cs.val.clone()), None),
                        "1" => (None, Some(cs.val.clone())),
                        _ => (
                            Some(Self::fold_mod(&cs.val, 256)),
                            Some(match cs.val.parse::<i64>() {
                                Ok(v) => v.div_euclid(256).rem_euclid(256).to_string(),
                                Err(_) => format!("--mhi({})", cs.val),
                            }),
                        ),
                    };
                    if let Some(v) = lo_val {
                        Self::push_arm(&mut csw_lo_arms[s], pc, &target);
                        Self::push_arm(&mut csw_lov_arms[s], pc, &v);
                    }
                    if let Some(v) = hi_val {
                        Self::push_arm(&mut csw_hi_arms[s], pc, &target);
                        Self::push_arm(&mut csw_hiv_arms[s], pc, &v);
                    }
                }
                for (s, cs) in cs_reads.iter().enumerate().take(self.max_cs_read_slots) {
                    Self::push_arm(&mut csr_idx_arms[s], pc, &cs.idx);
                    Self::push_arm(&mut csr_par_arms[s], pc, &cs.parity);
                    Self::push_arm(&mut csr_ok_arms[s], pc, &cs.ok);
                }
                if let Some(e) = cs_sp_expr {
                    Self::push_arm(&mut cs_sp_arms, pc, &e);
                }
            }

            if self.uses_exceptions {
                if let Some(e) = exc_flag_set_expr {
                    Self::push_arm(&mut exc_flag_arms, pc, &e);
                }
                for (lane, slot) in exc_tag_set_exprs.iter().enumerate() {
                    if let Some(e) = slot {
                        Self::push_arm(&mut exc_tag_arms[lane], pc, e);
                    }
                }
            }
            if self.uses_exc_payload {
                for (lane, slot) in exc_payload_set_exprs.iter().enumerate() {
                    if let Some(e) = slot {
                        Self::push_arm(&mut exc_payload_arms[lane], pc, e);
                    }
                }
            }
        }

        let _ = writeln!(out, " --_1pc: var(--_2pc, {});", self.entry_pc);
        Self::emit_chunked_prefixed(
            out,
            8,
            "",
            (0..self.program.num_vregs).map(|r| format!(" --_1r{r}: var(--_2r{r}, 0);")),
        );
        for g in 0..self.program.global_init.len() as u32 {
            let g_shadow_line: String = (0..4u8)
                .map(|lane| {
                    format!(
                        " {}: var({}, {});",
                        Self::staged_global_lane_name(1, g, lane),
                        Self::staged_global_lane_name(2, g, lane),
                        self.program.global_init_byte(g, lane)
                    )
                })
                .collect();
            let _ = writeln!(out, "{g_shadow_line}");
        }
        if self.uses_exc_payload {
            for lane in 0..4u8 {
                let _ = writeln!(
                    out,
                    " --_1exc_payload_{lane}: var(--_2exc_payload_{lane}, 0);"
                );
            }
        }
        if self.uses_exceptions {
            let _ = writeln!(out, " --_1exc_flag: var(--_2exc_flag, 0);");
            for lane in 0..4u8 {
                let _ = writeln!(out, " --_1exc_tag_{lane}: var(--_2exc_tag_{lane}, 0);");
            }
        }
        if self.uses_callstack() {
            let _ = writeln!(out, " --_1cs_sp: var(--_2cs_sp, 0);");
        }
        let _ = writeln!(out, " --_1fb: var(--_2fb, \"\");");
        let _ = writeln!(out, " --_1ra: var(--_2ra, \"0x00000000\");");

        let mut slot_consts = MemSlotConsts::default();
        slot_consts.ms_val.resize(self.max_mem_store_slots, None);
        slot_consts.ms_val_b.resize(self.max_mem_store_slots, None);
        for s in 0..self.max_mem_store_slots {
            // All slot indicators default to 0: their consumers gate on the
            // companion `--msoN` active bit, which is also 0 when the slot
            // is not driven this cycle.
            for (half, suf) in [(0, ""), (1, "b")] {
                for (p, arms) in [
                    ("msc", &ms_arms[half].cell[s]),
                    ("msp", &ms_arms[half].par[s]),
                    ("msv", &ms_arms[half].val[s]),
                    ("mso", &ms_arms[half].ok[s]),
                ] {
                    Self::emit_if_or_fallback(out, &format!("--{p}{s}{suf}"), arms, "0");
                }
            }
            slot_consts.ms_val[s] = Self::arms_active_constant(&ms_arms[0].val[s], "0");
            slot_consts.ms_val_b[s] = Self::arms_active_constant(&ms_arms[1].val[s], "0");
        }
        if self.max_mem_store_slots > 0 {
            let mut merge_fn = String::new();
            self.emit_mem_dispatch_merge_function(
                &mut merge_fn,
                &slot_consts,
                &ms_arms[0].addr,
                &ms_arms[1].addr,
            );
            let _ = self.mem_merge_fn.set(merge_fn);

            let page_bytes = 2 * MEM_DIRTY_PAGE_CELLS;
            let mut any = Vec::new();
            for s in 0..self.max_mem_store_slots {
                for (suffix, arms) in [("", &ms_arms[0].addr[s]), ("b", &ms_arms[1].addr[s])] {
                    if arms.is_empty() {
                        continue;
                    }
                    let j = format!("{s}{suffix}");
                    Self::emit_if_or_fallback(out, &format!("--mta{j}"), arms, "-1");
                    let _ = writeln!(out, " --mtp{j}: round(down, var(--mta{j}) / {page_bytes});");
                    any.push(j);
                }
            }
            if self.uses_mem_inc {
                Self::emit_if_or_fallback(out, "--mik", &mik_arms, "-1");
                Self::emit_if_or_fallback(out, "--mio", &mio_arms, "0");
                Self::emit_if_or_fallback(out, "--mid", &mid_arms, "0");
                self.emit_mem_inc_values(out);
                // The (up to) three cells span at most two pages.
                for j in [0, 2] {
                    let _ = writeln!(
                        out,
                        " --mtpi{j}: round(down, var(--mic{j}) / {page_bytes});"
                    );
                    any.push(format!("i{j}"));
                }
            }
            self.emit_dispatch_page_flags(out, "mwdp", "mtp", &any, self.page_count());
        }

        Self::emit_slot_with_cse(out, "mri", &mr_idx_arms, "0");
        Self::emit_slot_with_cse(out, "mro", &mr_ok_arms, "0");

        for (s, arms) in mb_arms.iter().enumerate() {
            Self::emit_if_or_fallback(out, &format!("--mb{s}"), arms, "0");
        }
        if !self.js_memory {
            for (s, arms) in romv_arms.iter().enumerate() {
                Self::emit_if_or_fallback(out, &format!("--romv{s}"), arms, "0");
            }
        }
        for (s, arms) in t_arms.iter().enumerate() {
            Self::emit_if_or_fallback(out, &format!("--t{s}"), arms, "0");
        }
        if self.js_memory {
            if self.max_js_load_slots > 0 {
                Self::emit_if_or_fallback(out, "--jml_n", &jml_n_arms, "0");
                for (s, arms) in jmla_arms.iter().enumerate() {
                    Self::emit_if_or_fallback(out, &format!("--jmla{s}"), arms, "-1");
                }
            }
            if self.max_js_store_slots > 0 {
                Self::emit_if_or_fallback(out, "--jms_n", &jms_n_arms, "0");
                for (s, arms) in jmsa_arms.iter().enumerate() {
                    Self::emit_if_or_fallback(out, &format!("--jmsa{s}"), arms, "-1");
                }
                for (s, arms) in jmsv_arms.iter().enumerate() {
                    Self::emit_if_or_fallback(out, &format!("--jmsv{s}"), arms, "0");
                }
            }
            if self.max_rom_slots > 0 {
                Self::emit_if_or_fallback(out, "--jrom_n", &jrom_n_arms, "0");
                for (s, arms) in jroma_arms.iter().enumerate() {
                    Self::emit_if_or_fallback(out, &format!("--jroma{s}"), arms, "-1");
                }
            }
        }

        if self.js_coprocessor {
            Self::emit_if_or_fallback(out, "--cop_op", &cop_op_arms, &COP_OP_NONE.to_string());
            for lane in 0..4usize {
                Self::emit_if_or_fallback(out, &format!("--cop_a{lane}"), &cop_a_arms[lane], "0");
                Self::emit_if_or_fallback(out, &format!("--cop_b{lane}"), &cop_b_arms[lane], "0");
            }
        }

        if self.uses_callstack() {
            Self::emit_slot_with_cse(out, "csi", &csw_idx_arms, "0");
            for (s, arms) in csw_par_arms.iter().enumerate() {
                Self::emit_if_or_fallback(out, &format!("--csp{s}"), arms, "0");
            }
            Self::emit_slot_with_cse(out, "cso", &csw_ok_arms, "0");
            if self.max_cs_store_slots > 0 {
                let mut any = Vec::new();
                for s in 0..self.max_cs_store_slots {
                    let j = s.to_string();
                    for (p, arms, fb) in [
                        ("ctl", &csw_lo_arms[s], "-1"),
                        ("cth", &csw_hi_arms[s], "-1"),
                        ("cvl", &csw_lov_arms[s], "0"),
                        ("cvh", &csw_hiv_arms[s], "0"),
                    ] {
                        Self::emit_if_or_fallback(out, &format!("--{p}{j}"), arms, fb);
                    }
                    let _ = writeln!(
                        out,
                        " --ctp{j}: round(down, max(var(--ctl{j}), var(--cth{j})) / {CALLSTACK_DIRTY_PAGE_CELLS});"
                    );
                    any.push(j);
                }
                self.emit_dispatch_page_flags(out, "cswdp", "ctp", &any, self.cs_page_count());
            }
            Self::emit_slot_with_cse(out, "cri", &csr_idx_arms, "0");
            for (s, arms) in csr_par_arms.iter().enumerate().take(self.max_cs_read_slots) {
                Self::emit_if_or_fallback(out, &format!("--crp{s}"), arms, "0");
            }
            Self::emit_slot_with_cse(out, "cro", &csr_ok_arms, "0");
        }

        let pc_fallback = "--sel(--lt(var(--_1pc), 0), var(--_1pc), calc(var(--_1pc) + 1))";
        Self::emit_if_or_fallback(out, "--pc", &pc_arms, pc_fallback);
        Self::emit_if_or_fallback(out, "--wait_input", &wait_input_arms, "0");
        if self.uses_callstack() {
            Self::emit_if_or_fallback(out, "--cs_sp", &cs_sp_arms, "var(--_1cs_sp)");
        }
        if self.uses_exceptions {
            Self::emit_if_or_fallback(out, "--exc_flag", &exc_flag_arms, "var(--_1exc_flag)");
            for lane in 0..4u8 {
                Self::emit_if_or_fallback(
                    out,
                    &format!("--exc_tag_{lane}"),
                    &exc_tag_arms[lane as usize],
                    &format!("var(--_1exc_tag_{lane})"),
                );
            }
        }
        if self.uses_exc_payload {
            for lane in 0..4u8 {
                Self::emit_if_or_fallback(
                    out,
                    &format!("--exc_payload_{lane}"),
                    &exc_payload_arms[lane as usize],
                    &format!("var(--_1exc_payload_{lane})"),
                );
            }
        }

        for (r, arms) in r_arms.iter().enumerate() {
            Self::emit_if_or_fallback(out, &format!("--r{r}"), arms, &format!("var(--_1r{r})"));
        }

        for g in 0..self.program.global_init.len() as u32 {
            let g_line: String = (0..4u8)
                .map(|lane| {
                    let arms = g_arms.get(&(g, lane)).map(String::as_str).unwrap_or("");
                    let global_lane = Self::global_lane_name(g, lane);
                    let fallback = format!("var({})", Self::staged_global_lane_name(1, g, lane));
                    Self::if_or_fallback_decl(&global_lane, arms, &fallback)
                })
                .collect();
            let _ = writeln!(out, "{g_line}");
        }

        Self::emit_if_or_fallback(out, "--fb", &fb_arms, "var(--_1fb)");
        Self::emit_if_or_fallback(out, "--ra", &ra_arms, "var(--_1ra)");
    }

    pub(super) fn emit_terminator(
        &self,
        cycle: &crate::ir8::Cycle,
        reg_now: &mut HashMap<u16, String>,
        loaded_pc_expr: Option<String>,
    ) -> TermResult {
        match &cycle.terminator {
            Terminator8::Goto(pc) => TermResult {
                pc_expr: format!("{}", pc.index()),
                trap_expr: "0".to_string(),
                exit_code_expr: None,
            },
            Terminator8::Branch {
                cond,
                if_true,
                if_false,
            } => {
                let c = Self::val_expr(reg_now, *cond);
                TermResult {
                    pc_expr: Self::sel_expr(
                        &c,
                        &format!("{}", if_true.index()),
                        &format!("{}", if_false.index()),
                    ),
                    trap_expr: "0".to_string(),
                    exit_code_expr: None,
                }
            }
            Terminator8::Switch {
                index,
                targets,
                default,
            } => {
                let idx = Self::val_expr(reg_now, *index);
                let mut expr = format!("{}", default.index());
                for (i, target) in targets.iter().enumerate().rev() {
                    expr = Self::sel_expr(
                        &Self::eq_expr(&idx, &i.to_string()),
                        &format!("{}", target.index()),
                        &expr,
                    );
                }
                TermResult {
                    pc_expr: expr,
                    trap_expr: "0".to_string(),
                    exit_code_expr: None,
                }
            }
            Terminator8::CallSetup {
                callee_entry,
                cont,
                args,
                callee_arg_vregs,
            } => match callee_entry {
                CallTarget::Builtin(builtin) => {
                    let (ret, trap) = self.eval_builtin(*builtin, args, reg_now);
                    for (i, expr) in ret.into_iter().enumerate() {
                        let gated = Self::sel_expr(&trap, &format!("var(--_1r{})", i), &expr);
                        reg_now.insert(i as u16, gated);
                    }
                    TermResult {
                        pc_expr: Self::sel_expr(
                            &trap,
                            &TrapCode::DivisionByZero.pc().to_string(),
                            &format!("{}", cont.index()),
                        ),
                        trap_expr: trap,
                        exit_code_expr: None,
                    }
                }
                CallTarget::Pc(callee_pc) => {
                    let copies: Vec<(u16, String)> = args
                        .iter()
                        .zip(callee_arg_vregs.iter())
                        .flat_map(|(src, dst)| {
                            [
                                (dst.b0.expect_vreg(), Self::val_expr(reg_now, src.b0)),
                                (dst.b1.expect_vreg(), Self::val_expr(reg_now, src.b1)),
                                (dst.b2.expect_vreg(), Self::val_expr(reg_now, src.b2)),
                                (dst.b3.expect_vreg(), Self::val_expr(reg_now, src.b3)),
                            ]
                        })
                        .collect();
                    for (d, expr) in copies {
                        reg_now.insert(d, expr);
                    }
                    TermResult {
                        pc_expr: format!("{}", callee_pc.index()),
                        trap_expr: "0".to_string(),
                        exit_code_expr: None,
                    }
                }
            },
            Terminator8::Return { val } => {
                let exit_code_expr = Self::emit_exit_value(reg_now, *val);
                let fallback_pc_expr = if self.uses_callstack() {
                    // Return may be in a later packed cycle than CsLoadPc; in that case,
                    // re-read RA from the current call-stack top.
                    let idx = "var(--_1cs_sp)";
                    let ok = Self::inrange_expr(idx, self.cs_names.len() as i64);
                    Self::sel_expr(&ok, &self.read_cs_call(idx), "var(--_1pc)")
                } else {
                    "var(--_1pc)".to_string()
                };
                TermResult {
                    pc_expr: loaded_pc_expr.unwrap_or(fallback_pc_expr),
                    trap_expr: "0".to_string(),
                    exit_code_expr,
                }
            }
            Terminator8::Exit { val } => {
                let exit_code_expr = Self::emit_exit_value(reg_now, *val);
                TermResult {
                    pc_expr: TrapCode::Exited.pc().to_string(),
                    trap_expr: "0".to_string(),
                    exit_code_expr,
                }
            }
            Terminator8::Trap(code) => TermResult {
                pc_expr: code.pc().to_string(),
                trap_expr: "0".to_string(),
                exit_code_expr: None,
            },
        }
    }

    pub(super) fn val_expr(now: &HashMap<u16, String>, r: Val8) -> String {
        if let Some(v) = r.imm_value() {
            return format!("{}", v);
        }
        now.get(&r.expect_vreg())
            .cloned()
            .unwrap_or_else(|| format!("var(--_1r{})", r.expect_vreg()))
    }

    /// Strip redundant `calc(…)` / `min(1, …)` wrappers in a truthy context.
    fn strip_truthy_wrappers(s: &str) -> String {
        let mut cur = s.trim().to_string();
        while let Some(next) = ["calc(", "min(1, "].into_iter().find_map(|pfx| {
            let inner = cur.strip_prefix(pfx)?.strip_suffix(')')?;
            (Self::balanced_parens(inner) && Self::is_atomic_css_value(inner.trim()))
                .then(|| inner.trim().to_string())
        }) {
            if next == cur {
                break;
            }
            cur = next;
        }
        cur
    }

    /// True when `s` is an atomic CSS value (literal, `var(…)`, or fn call).
    fn is_atomic_css_value(s: &str) -> bool {
        let t = s.trim();
        if t.is_empty() {
            return false;
        }
        // Numeric literal (optionally signed, may include decimal).
        if t.bytes()
            .all(|b| b.is_ascii_digit() || b == b'.' || b == b'-' || b == b'+')
        {
            return true;
        }
        // Function-call form: `<ident>(<balanced>)` covering the whole string.
        let bytes = t.as_bytes();
        let mut i = 0;
        if i < bytes.len() && bytes[i] == b'-' && i + 1 < bytes.len() && bytes[i + 1] == b'-' {
            i += 2;
        }
        while i < bytes.len()
            && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_' || bytes[i] == b'-')
        {
            i += 1;
        }
        if i == 0 || i >= bytes.len() || bytes[i] != b'(' {
            return false;
        }
        let mut depth = 0i32;
        for (j, b) in bytes.iter().enumerate().skip(i) {
            match b {
                b'(' => depth += 1,
                b')' => {
                    depth -= 1;
                    if depth == 0 {
                        return j == bytes.len() - 1;
                    }
                }
                _ => {}
            }
        }
        false
    }

    fn balanced_parens(s: &str) -> bool {
        let mut depth = 0i32;
        for b in s.bytes() {
            match b {
                b'(' => depth += 1,
                b')' => {
                    depth -= 1;
                    if depth < 0 {
                        return false;
                    }
                }
                _ => {}
            }
        }
        depth == 0
    }

    pub(super) fn val_is_bool(bool_regs: &std::collections::HashSet<u16>, v: Val8) -> bool {
        match v.imm_value() {
            Some(x) => x <= 1,
            None => bool_regs.contains(&v.expect_vreg()),
        }
    }

    fn collect_bool_regs(program: &crate::ir8::Ir8Program) -> std::collections::HashSet<u16> {
        let mut bool_regs: std::collections::HashSet<u16> = std::collections::HashSet::new();
        // Iterate to a fixed point so derived rules (And8 with bool, Copy-of-bool,
        // Sel between two bools, etc.) propagate.
        loop {
            let mut changed = false;
            let imm_bool = |v: Val8, set: &std::collections::HashSet<u16>| -> bool {
                match v.imm_value() {
                    Some(x) => x <= 1,
                    None => set.contains(&v.expect_vreg()),
                }
            };
            for cycle in &program.cycles {
                for op in &cycle.ops {
                    let Some(dst) = op.dst else { continue };
                    let dst_v = dst.expect_vreg();
                    if bool_regs.contains(&dst_v) {
                        continue;
                    }
                    let is_bool = match op.kind {
                        Inst8Kind::Eq(_, _)
                        | Inst8Kind::Ne(_, _)
                        | Inst8Kind::LtU(_, _)
                        | Inst8Kind::GeU(_, _)
                        | Inst8Kind::BoolAnd(_)
                        | Inst8Kind::BoolOr(_)
                        | Inst8Kind::BoolNot(_)
                        | Inst8Kind::Sub32Borrow { .. }
                        | Inst8Kind::Cmp32 { .. } => true,
                        Inst8Kind::Copy(s) => imm_bool(s, &bool_regs),
                        Inst8Kind::And8(a, b) => imm_bool(a, &bool_regs) || imm_bool(b, &bool_regs),
                        Inst8Kind::Or8(a, b) | Inst8Kind::Xor8(a, b) => {
                            imm_bool(a, &bool_regs) && imm_bool(b, &bool_regs)
                        }
                        Inst8Kind::Sel(_, t, f) => {
                            imm_bool(t, &bool_regs) && imm_bool(f, &bool_regs)
                        }
                        _ => false,
                    };
                    if is_bool && bool_regs.insert(dst_v) {
                        changed = true;
                    }
                }
            }
            if !changed {
                break;
            }
        }
        bool_regs
    }

    pub(super) fn eq_expr(l: &str, r: &str) -> String {
        // Constant-constant fold lives in `src/css/fold.rs::fold_eq_ne`
        // and runs unconditionally over the document. The shape choice
        // below (prefer `--eqz`/`--eq1` over the generic `--eq` for
        // zero/one comparisons) is a sizing preference, not a fold —
        // the doc-fold doesn't reverse it.
        match (l, r) {
            (a, "0") | ("0", a) => format!("--eqz({})", a),
            (a, "1") | ("1", a) => format!("--eq1({})", a),
            _ => format!("--eq({}, {})", l, r),
        }
    }

    pub(super) fn ne_expr(l: &str, r: &str) -> String {
        // Constant-constant fold lives in `src/css/fold.rs::fold_eq_ne`.
        match (l, r) {
            (a, "0") | ("0", a) => format!("--nez({})", a),
            _ => format!("--ne({}, {})", l, r),
        }
    }

    /// Format `var(name) + imm`, eliding `calc()` when offset is zero.
    pub(super) fn var_with_offset(var: &str, imm: i64) -> String {
        if imm == 0 {
            var.to_string()
        } else if imm > 0 {
            format!("calc({} + {})", var, imm)
        } else {
            format!("calc({} - {})", var, -imm)
        }
    }

    /// Split `calc(BASE ± N)` into (base, offset); bare exprs return offset 0.
    pub(super) fn try_split_calc_offset(s: &str) -> Option<(String, i64)> {
        let t = s.trim();
        let Some(inner) = t.strip_prefix("calc(").and_then(|x| x.strip_suffix(')')) else {
            return Some((t.to_string(), 0));
        };
        let bytes = inner.as_bytes();
        let mut depth: i32 = 0;
        let mut split: Option<(usize, bool)> = None;
        let mut i = 0;
        while i + 2 < bytes.len() {
            match bytes[i] {
                b'(' => depth += 1,
                b')' => depth -= 1,
                b' ' if depth == 0
                    && (bytes[i + 1] == b'+' || bytes[i + 1] == b'-')
                    && bytes[i + 2] == b' ' =>
                {
                    split = Some((i, bytes[i + 1] == b'-'));
                }
                _ => {}
            }
            i += 1;
        }
        let (pos, is_neg) = split?;
        let lhs = inner[..pos].trim();
        let rhs = inner[pos + 3..].trim();
        let n: i64 = rhs.parse().ok()?;
        // `calc(a + b + n)` leaves `a + b`: still a sum, so keep it wrapped
        // (a bare sum is not a valid function argument).
        let lhs = if Self::is_atomic_css_value(lhs) {
            lhs.to_string()
        } else {
            format!("calc({})", lhs)
        };
        Some((lhs, if is_neg { -n } else { n }))
    }

    /// Emit `--lt(l, r)` with constant-offset folding.
    pub(super) fn lt_expr(l: &str, r: &str) -> String {
        Self::cmp_expr(l, r, true)
    }

    /// Emit `--ge(l, r)` with constant-offset folding.
    pub(super) fn ge_expr(l: &str, r: &str) -> String {
        Self::cmp_expr(l, r, false)
    }

    fn cmp_expr(l: &str, r: &str, is_lt: bool) -> String {
        let (l, r) = (l.trim(), r.trim());
        let name = if is_lt { "lt" } else { "ge" };
        let b = |cond: bool| if cond == is_lt { "1" } else { "0" }.to_string();
        if let (Ok(a), Ok(c)) = (l.parse::<i64>(), r.parse::<i64>()) {
            return b(a < c);
        }
        // Fold a byte-valued var against an out-of-range bound to a constant.
        if let Ok(k) = r.parse::<i64>() {
            if Self::is_byte_valued_var(l) {
                if k <= 0 {
                    return b(false);
                }
                if k > 255 {
                    return b(true);
                }
            }
            if let Some((base, n)) = Self::try_split_calc_offset(l)
                && n != 0
            {
                return format!("--{name}({base}, {})", k - n);
            }
        }
        if let Ok(k) = l.parse::<i64>() {
            if Self::is_byte_valued_var(r) {
                if k < 0 {
                    return b(true);
                }
                if k >= 255 {
                    return b(false);
                }
            }
            if let Some((base, n)) = Self::try_split_calc_offset(r)
                && n != 0
            {
                return format!("--{name}({}, {base})", k - n);
            }
        }
        format!("--{name}({l}, {r})")
    }

    fn read_cs_call(&self, idx: &str) -> String {
        Self::read_call("--read_cs", self.cs_names.len(), idx, None)
    }

    /// Emit `0 <= idx < k` as `--inrange(base, -off, k - off)`, with a
    /// literal offset of `idx` moved into the bounds. Kept as a call (not
    /// inlined): CSS evaluates the argument once into a local, while the
    /// definition reads it twice.
    pub(super) fn inrange_expr(idx: &str, k: i64) -> String {
        let (base, off) = Self::try_split_calc_offset(idx).unwrap_or_else(|| (idx.to_string(), 0));
        format!("--inrange({}, {}, {})", base, -off, k - off)
    }

    pub(super) fn paren_if_needed(expr: &str) -> String {
        if Self::is_atomic_calc_term(expr) {
            expr.to_string()
        } else {
            format!("({})", expr)
        }
    }

    /// Boolean negation `1 - b`, folding literal 0/1.
    pub(super) fn flip_bool(b: &str) -> String {
        match b.trim() {
            "0" => "1".to_string(),
            "1" => "0".to_string(),
            other => format!("calc(1 - {})", Self::calc_inner(other)),
        }
    }

    pub(super) fn calc_inner(expr: &str) -> String {
        let t = expr.trim();
        if let Some(inner) = Self::peel_calc(t) {
            return format!("({})", inner);
        }
        Self::paren_if_needed(t)
    }

    pub(super) fn peel_calc(s: &str) -> Option<&str> {
        let inner = s.strip_prefix("calc(")?.strip_suffix(')')?;
        Self::balanced_parens(inner).then_some(inner)
    }

    pub(super) fn is_atomic_calc_term(expr: &str) -> bool {
        let t = expr.trim();
        let bytes = t.as_bytes();
        if bytes.is_empty() {
            return true;
        }
        {
            let mut i = 0;
            if bytes[0] == b'-' || bytes[0] == b'+' {
                i += 1;
            }
            let digit_start = i;
            while i < bytes.len() && bytes[i].is_ascii_digit() {
                i += 1;
            }
            if i < bytes.len() && bytes[i] == b'.' {
                i += 1;
                while i < bytes.len() && bytes[i].is_ascii_digit() {
                    i += 1;
                }
            }
            if i == bytes.len() && i > digit_start {
                return true;
            }
        }
        let mut i = 0;
        while i < bytes.len()
            && (bytes[i].is_ascii_alphabetic()
                || bytes[i] == b'-'
                || bytes[i] == b'_'
                || (i > 0 && bytes[i].is_ascii_digit()))
        {
            i += 1;
        }
        if i == 0 || i >= bytes.len() || bytes[i] != b'(' || *bytes.last().unwrap() != b')' {
            return false;
        }
        let mut depth: i32 = 0;
        for (idx, b) in bytes.iter().enumerate().skip(i) {
            if *b == b'(' {
                depth += 1;
            } else if *b == b')' {
                depth -= 1;
                if depth == 0 && idx != bytes.len() - 1 {
                    return false;
                }
            }
        }
        depth == 0
    }

    pub(super) fn bool_nary_expr(
        now: &HashMap<u16, String>,
        op: &crate::ir8::BoolNary8,
        and: bool,
    ) -> String {
        let terms: Vec<String> = op
            .as_slice()
            .iter()
            .map(|r| Self::val_expr(now, *r))
            .collect();
        if terms.is_empty() {
            return if and {
                "1".to_string()
            } else {
                "0".to_string()
            };
        }
        if terms.len() == 1 {
            return terms[0].clone();
        }
        let joined = terms
            .iter()
            .map(|term| Self::paren_if_needed(term))
            .collect::<Vec<_>>()
            .join(if and { " * " } else { " + " });
        if and {
            // Product of bools stays in {0, 1}; no clamp needed.
            format!("calc({joined})")
        } else {
            format!("calc(min(1, {joined}))")
        }
    }

    fn byte_addr_expr(lo: &str, hi: &str, b2: &str, imm: u32) -> String {
        if b2 == "0" {
            return Self::byte_pair_expr(lo, hi, imm);
        }
        let mut terms = Vec::with_capacity(4);
        if lo != "0" {
            terms.push(lo.to_string());
        }
        if hi != "0" {
            terms.push(format!("{} * 256", Self::paren_if_needed(hi)));
        }
        terms.push(format!("{} * 65536", Self::paren_if_needed(b2)));
        if imm != 0 {
            terms.push(imm.to_string());
        }
        Self::fold_add(terms)
    }

    fn mem_addr_bounds(
        &self,
        reg_now: &HashMap<u16, String>,
        addr: &crate::ir8::Addr,
        base: u32,
        lane: u8,
        slot: Option<usize>,
        trap_parts: &mut Vec<String>,
    ) -> (String, String) {
        let imm = base + (lane as u32);
        let lo = Self::val_expr(reg_now, addr.lo);
        let hi = Self::val_expr(reg_now, addr.hi);
        let b2 = Self::val_expr(reg_now, addr.b2);
        let byte_addr = match slot {
            Some(s) => Self::fold_add(vec![format!("var(--mb{})", s), imm.to_string()]),
            None => Self::byte_addr_expr(&lo, &hi, &b2, imm),
        };
        // `lo` is a byte, so `lo + 256 * hi + imm < end` reduces to a test on
        // `hi` alone whenever `b2 == 0` and `end - imm` is a multiple of 256.
        let end = self.memory_end;
        let (in_bounds, trap) = match end.checked_sub(imm) {
            Some(k) if addr.b2 == Val8::imm(0) && k % 256 == 0 => {
                let m = (k / 256).to_string();
                (Self::lt_expr(&hi, &m), Self::ge_expr(&hi, &m))
            }
            _ => {
                let end = end.to_string();
                (
                    Self::lt_expr(&byte_addr, &end),
                    Self::ge_expr(&byte_addr, &end),
                )
            }
        };
        trap_parts.push(trap);
        (byte_addr, in_bounds)
    }

    #[allow(clippy::too_many_arguments)]
    fn assign_addr_slot(
        &self,
        addr: &crate::ir8::Addr,
        pc: u16,
        reg_now: &HashMap<u16, String>,
        addr_counts: &HashMap<crate::ir8::Addr, usize>,
        addr_slot: &mut HashMap<crate::ir8::Addr, usize>,
        next_addr_slot: &mut usize,
        mb_arms: &mut [String],
    ) -> Option<usize> {
        if addr_counts.get(addr).copied().unwrap_or(0) < 2 {
            return None;
        }
        if let Some(&s) = addr_slot.get(addr) {
            return Some(s);
        }
        let s = *next_addr_slot;
        *next_addr_slot += 1;
        addr_slot.insert(*addr, s);
        let lo = Self::val_expr(reg_now, addr.lo);
        let hi = Self::val_expr(reg_now, addr.hi);
        let b2 = Self::val_expr(reg_now, addr.b2);
        Self::push_arm(&mut mb_arms[s], pc, Self::byte_addr_expr(&lo, &hi, &b2, 0));
        Some(s)
    }

    fn cs_bounds_check(&self, idx: &str, extend: bool, trap_parts: &mut Vec<String>) -> String {
        let limit = (self.cs_names.len() + usize::from(extend)) as i64;
        let ok = Self::inrange_expr(idx, limit);
        // out-of-range = (idx < 0) + (idx >= limit); both bools, sum stays in {0, 1}.
        trap_parts.push(Self::lt_expr(idx, "0"));
        trap_parts.push(Self::ge_expr(idx, &limit.to_string()));
        ok
    }

    pub(super) fn sel_expr(cond: &str, if_true: &str, if_false: &str) -> String {
        // --sel uses style(--c: 0)/else, so it only cares whether `cond` is
        // zero — any nonzero value selects the true branch. Strip a redundant
        // `min(1, …)` clamp around the condition (and surrounding calc()) when
        // we can identify it; the inner expression has the same truthiness.
        let cond_str = Self::strip_truthy_wrappers(cond.trim());
        let cond = cond_str.as_str();
        // Decide between the `--sel(...)` form and a hand-expanded
        // `c * t + (1 - c) * f` form. CSS `@function` bodies can't use
        // `--sel` inside themselves (the container query inside `--sel`'s
        // definition doesn't see the local `--c` binding), so when any
        // operand mentions a nested `--sel(` we expand here. The post-
        // emit AST fold (src/css/fold.rs) handles all literal / bool /
        // identical-branch / calc(1-bool)-flip simplifications, so we
        // don't repeat them here.
        if !cond.contains("--sel(") && !if_true.contains("--sel(") && !if_false.contains("--sel(") {
            return format!("--sel({}, {}, {})", cond, if_true, if_false);
        }
        let t = if_true.trim();
        let f = if_false.trim();
        // Drop dead multiplicands when either branch is literal `0`:
        //   sel(c, 0, f) → (1 - c) * f
        //   sel(c, t, 0) → c * t
        if t == "0" {
            return format!(
                "calc((1 - {}) * {})",
                Self::calc_inner(cond),
                Self::calc_inner(if_false),
            );
        }
        if f == "0" {
            return format!(
                "calc({} * {})",
                Self::calc_inner(cond),
                Self::calc_inner(if_true),
            );
        }
        format!(
            "calc({} * {} + (1 - {}) * {})",
            Self::calc_inner(cond),
            Self::calc_inner(if_true),
            Self::calc_inner(cond),
            Self::calc_inner(if_false),
        )
    }

    /// True if expression is known to be boolean (0 or 1).
    pub(super) fn is_bool_expr(s: &str) -> bool {
        let t = s.trim();
        if matches!(t, "0" | "1")
            || t.starts_with("--eq(")
            || t.starts_with("--eq1(")
            || t.starts_with("--eqz(")
            || t.starts_with("--ne(")
            || t.starts_with("--nez(")
            || t.starts_with("--lt(")
            || t.starts_with("--ge(")
            || t.starts_with("--inrange(")
            || t.starts_with("--mpar(")
        {
            return true;
        }
        // `mod(<inner>, 2)` is always 0 or 1.
        t.strip_prefix("mod(")
            .and_then(|r| r.strip_suffix(", 2)"))
            .is_some_and(Self::balanced_parens)
    }

    pub(super) fn word_bytes_expr(now: &HashMap<u16, String>, w: Word) -> [String; 4] {
        [
            Self::val_expr(now, w.b0),
            Self::val_expr(now, w.b1),
            Self::val_expr(now, w.b2),
            Self::val_expr(now, w.b3),
        ]
    }

    fn byte_add_total_expr(lhs: &str, rhs: &str, carry_in: &str) -> String {
        let mut const_sum: i64 = 0;
        let mut var_terms: Vec<String> = Vec::new();
        for t in [lhs.trim(), rhs.trim(), carry_in.trim()] {
            if t == "0" {
                continue;
            }
            if let Ok(n) = t.parse::<i64>() {
                const_sum += n;
            } else {
                var_terms.push(t.to_string());
            }
        }
        if var_terms.is_empty() {
            return const_sum.to_string();
        }
        if const_sum == 0 && var_terms.len() == 1 {
            return var_terms.into_iter().next().unwrap();
        }
        let mut parts: Vec<String> = var_terms.iter().map(|t| Self::calc_inner(t)).collect();
        if const_sum != 0 {
            parts.push(const_sum.to_string());
        }
        format!("calc({})", parts.join(" + "))
    }

    fn byte_sub_total_expr(lhs: &str, rhs: &str, borrow_in: &str) -> String {
        // Accumulate `lhs - rhs - borrow_in` while folding any literal terms.
        let mut const_sum: i64 = 0;
        let mut pos_terms: Vec<String> = Vec::new();
        let mut neg_terms: Vec<String> = Vec::new();
        if let Ok(n) = lhs.trim().parse::<i64>() {
            const_sum += n;
        } else if lhs.trim() != "0" {
            pos_terms.push(lhs.trim().to_string());
        }
        for t in [rhs.trim(), borrow_in.trim()] {
            if t == "0" {
                continue;
            }
            if let Ok(n) = t.parse::<i64>() {
                const_sum -= n;
            } else {
                neg_terms.push(t.to_string());
            }
        }
        if pos_terms.is_empty() && neg_terms.is_empty() {
            return const_sum.to_string();
        }
        if const_sum == 0 && neg_terms.is_empty() && pos_terms.len() == 1 {
            return pos_terms.into_iter().next().unwrap();
        }
        // CSS calc() rejects leading unary minus; emit `0 - x` when only
        // negative terms remain.
        let mut out = String::from("calc(");
        if !pos_terms.is_empty() {
            out.push_str(&Self::calc_inner(&pos_terms[0]));
            for t in &pos_terms[1..] {
                out.push_str(" + ");
                out.push_str(&Self::calc_inner(t));
            }
            if const_sum > 0 {
                out.push_str(" + ");
                out.push_str(&const_sum.to_string());
            } else if const_sum < 0 {
                out.push_str(" - ");
                out.push_str(&(-const_sum).to_string());
            }
        } else {
            out.push_str(&const_sum.to_string());
        }
        for t in &neg_terms {
            out.push_str(" - ");
            out.push_str(&Self::calc_inner(t));
        }
        out.push(')');
        out
    }

    /// `sum(sign * byte * 256^i)` over the low `lane` bytes of the given words:
    /// literal bytes fold into one constant, variable bytes stay as terms.
    fn weighted_prefix(
        now: &HashMap<u16, String>,
        words: &[(Word, i64)],
        lane: u8,
    ) -> (i64, Vec<(i64, String)>) {
        let mut constant = 0i64;
        let mut terms = Vec::new();
        for &(w, sign) in words {
            for idx in 0..lane {
                let weight = sign << (8 * u32::from(idx));
                let byte = Self::val_expr(now, w.byte(idx));
                match byte.trim().parse::<i64>() {
                    Ok(v) => constant += v * weight,
                    Err(_) => terms.push((weight, byte)),
                }
            }
        }
        (constant, terms)
    }

    /// `floor((constant + sum(weight * term)) / scale)` with literal folding.
    fn floor_div_expr(constant: i64, terms: &[(i64, String)], scale: i64) -> String {
        if terms.is_empty() {
            return constant.div_euclid(scale).to_string();
        }
        let mut out = String::new();
        for (k, (w, t)) in terms.iter().enumerate() {
            let t = Self::paren_if_needed(t);
            let mag = w.unsigned_abs();
            let factor = if mag == 1 {
                t
            } else {
                format!("{} * {}", t, mag)
            };
            match (k, *w < 0) {
                (0, false) => out.push_str(&factor),
                (0, true) => out.push_str(&format!("0 - {}", factor)),
                (_, false) => out.push_str(&format!(" + {}", factor)),
                (_, true) => out.push_str(&format!(" - {}", factor)),
            }
        }
        match constant.cmp(&0) {
            std::cmp::Ordering::Greater => out.push_str(&format!(" + {}", constant)),
            std::cmp::Ordering::Less => out.push_str(&format!(" - {}", -constant)),
            std::cmp::Ordering::Equal => {}
        }
        format!("round(down, calc(({}) / {}))", out, scale)
    }

    /// Carry into byte `lane` of `lhs + rhs`: `floor((L + R) / 256^lane)` with
    /// `L`, `R` the low `lane` bytes as words, in one flat expression (exact,
    /// below 2^33) instead of a nested per-byte carry chain.
    fn add32_carry_in_expr(now: &HashMap<u16, String>, lhs: Word, rhs: Word, lane: u8) -> String {
        if lane == 0 {
            return "0".to_string();
        }
        let (constant, terms) = Self::weighted_prefix(now, &[(lhs, 1), (rhs, 1)], lane);
        // A lone byte (no constant) can never reach `256^lane`.
        if constant == 0 && terms.len() == 1 && Self::is_byte_valued_var(&terms[0].1) {
            return "0".to_string();
        }
        Self::floor_div_expr(constant, &terms, 1i64 << (8 * u32::from(lane)))
    }

    /// Borrow into byte `lane` of `lhs - rhs`: `L < R` on the low `lane`
    /// bytes, as `floor((256^lane - 1 - L + R) / 256^lane)` in one expression.
    fn sub32_borrow_in_expr(now: &HashMap<u16, String>, lhs: Word, rhs: Word, lane: u8) -> String {
        if lane == 0 {
            return "0".to_string();
        }
        let scale = 1i64 << (8 * u32::from(lane));
        let (constant, terms) = Self::weighted_prefix(now, &[(rhs, 1), (lhs, -1)], lane);
        Self::floor_div_expr(constant + scale - 1, &terms, scale)
    }

    /// Exact value of a word (`< 2^32`, or `[-2^31, 2^31)` when `signed`) as one
    /// sum over its bytes.
    fn word_value_expr(now: &HashMap<u16, String>, w: Word, signed: bool) -> String {
        let mut b = Self::word_bytes_expr(now, w);
        if signed {
            // Two's complement: the top byte reads as `b3 - 256` when its
            // sign bit is set (the bit then weighs -2^31 instead of 2^31).
            b[3] = format!(
                "calc({} - 256 * {})",
                Self::paren_if_needed(&b[3]),
                Self::byte_bit_expr(&b[3], 7)
            );
        }
        Self::le_bytes_expr(&b)
    }

    /// `sum(bytes[i] * 256^i)`: the little-endian value of byte expressions.
    fn le_bytes_expr(bytes: &[String]) -> String {
        Self::fold_add(
            bytes
                .iter()
                .enumerate()
                .map(|(i, b)| Self::fold_mul_by_int(b, 1u32 << (8 * i)))
                .collect(),
        )
    }

    /// Word comparison as one expression (see [`Inst8Kind::Cmp32`]).
    pub(super) fn cmp32_expr(
        now: &HashMap<u16, String>,
        op: crate::ir8::Cmp32Op,
        lhs: Word,
        rhs: Word,
        signed: bool,
    ) -> String {
        use crate::ir8::Cmp32Op;
        let a = Self::paren_if_needed(&Self::word_value_expr(now, lhs, signed));
        let b = Self::paren_if_needed(&Self::word_value_expr(now, rhs, signed));
        match op {
            Cmp32Op::Eq => format!("calc(1 - abs(sign(calc({a} - {b}))))"),
            Cmp32Op::Ne => format!("abs(sign(calc({a} - {b})))"),
            Cmp32Op::Lt => format!("max(0, sign(calc({b} - {a})))"),
            Cmp32Op::Ge => format!("min(1, sign(calc({a} - {b})) + 1)"),
        }
    }

    /// Byte `lane` of the low 32 bits of `lhs * rhs` as one expression. With
    /// `X01 = x0 + 256 x1` and so on, every intermediate stays below 2^49,
    /// exact in the `double` math of a single `calc()`; the value is reduced
    /// to a byte before it reaches a register (registered properties keep
    /// only 6 significant digits).
    pub(super) fn mul32_byte_expr(
        now: &HashMap<u16, String>,
        lhs: Word,
        rhs: Word,
        lane: u8,
    ) -> String {
        let a = Self::word_bytes_expr(now, lhs);
        let b = Self::word_bytes_expr(now, rhs);
        let limbs = Self::le_bytes_expr;
        let p = |x: &str| Self::paren_if_needed(x);
        let product = |x: &str, y: &str| Self::fold_mul(x, y);
        match lane {
            0 => Self::fold_mod(&product(&a[0], &b[0]), 256),
            1 | 2 => {
                let n = usize::from(lane) + 1;
                let m = 1u64 << (8 * n);
                let low = Self::fold_mod(&product(&limbs(&a[..n]), &limbs(&b[..n])), m as i64);
                format!("round(down, calc({} / {}))", p(&low), 1u64 << (8 * (n - 1)))
            }
            _ => {
                let b01 = limbs(&b[..2]);
                let b23 = limbs(&b[2..]);
                let cross = Self::fold_mod(&product(&limbs(&a[..2]), &b23), 65536);
                let total = Self::fold_add(vec![
                    product(&limbs(&a), &b01),
                    Self::fold_mul_by_int(&cross, 65536),
                ]);
                let low = Self::fold_mod(&total, 4_294_967_296);
                format!("round(down, calc({} / 16777216))", p(&low))
            }
        }
    }

    /// Byte `lane` of a word divided by a constant (see
    /// [`Inst8Kind::DivRem32ConstByte`]). The integer result is formed first,
    /// in one `calc()` over the exact word value: a quotient below 2^32 is at
    /// least 2^-33 (relative) away from the next integer, far above the
    /// `double` rounding error, so `round()` of the division is exact.
    pub(super) fn divrem32_const_byte_expr(
        now: &HashMap<u16, String>,
        lhs: Word,
        denom: u32,
        signed: bool,
        rem: bool,
        lane: u8,
    ) -> String {
        let n = Self::word_value_expr(now, lhs, signed);
        let p = |x: &str| Self::paren_if_needed(x);
        // Upper bound on the unsigned result, to drop a redundant final `mod`.
        let max = crate::ir8::divrem32_const_max(denom, signed, rem);
        let value = if signed {
            // `trunc(n / d) = trunc(-n / |d|)`; `rem` takes the dividend's sign.
            let d = (denom as i32).unsigned_abs();
            if rem {
                format!("rem({}, {})", n, d)
            } else {
                let num = if (denom as i32) < 0 {
                    format!("(0 - {})", p(&n))
                } else {
                    p(&n)
                };
                format!("round(to-zero, calc({} / {}))", num, d)
            }
        } else if rem {
            format!("mod({}, {})", n, denom)
        } else {
            // The division by `256^lane` folds into the divisor: lanes whose
            // scaled divisor exceeds `u32::MAX` are zero and were folded away
            // at lowering, so the same exactness bound holds.
            let scaled = u64::from(denom) << (8 * u32::from(lane));
            let value = format!("round(down, calc({} / {}))", p(&n), scaled);
            return Self::fold_mod_if(value, (max >> (8 * u32::from(lane))) > 255);
        };
        let shifted = if lane == 0 {
            value
        } else {
            format!(
                "round(down, calc({} / {}))",
                p(&value),
                1u64 << (8 * u32::from(lane))
            )
        };
        Self::fold_mod_if(shifted, (max >> (8 * u32::from(lane))) > 255 || signed)
    }

    /// Byte `lane` of a word divided by a word known to be nonzero (see
    /// [`Inst8Kind::DivRem32Byte`]). Exact for the same reason as
    /// [`Self::divrem32_const_byte_expr`]: with `n, d < 2^32`, a quotient
    /// `n / d` short of an integer `k` is at least `1 / d` below it, and
    /// `d * k <= n + d < 2^33`, so the gap is far above the `double`
    /// rounding error. Upper quotient lanes divide by `d * 256^lane`
    /// directly: that divisor only reaches 2^53 when it is far above `n`,
    /// where the quotient is 0 with a gap close to 1.
    pub(super) fn divrem32_byte_expr(
        now: &HashMap<u16, String>,
        lhs: Word,
        rhs: Word,
        signed: bool,
        rem: bool,
        lane: u8,
    ) -> String {
        let n = Self::word_value_expr(now, lhs, signed);
        let d = Self::word_value_expr(now, rhs, signed);
        let p = |x: &str| Self::paren_if_needed(x);
        let scale = 1u64 << (8 * u32::from(lane));
        let value = match (signed, rem) {
            (false, false) => {
                let denom = if lane == 0 {
                    p(&d)
                } else {
                    format!("({} * {})", p(&d), scale)
                };
                let value = format!("round(down, calc({} / {}))", p(&n), denom);
                return Self::fold_mod_if(value, lane < 3);
            }
            (false, true) => format!("mod({}, {})", n, d),
            (true, false) => format!("round(to-zero, calc({} / {}))", p(&n), p(&d)),
            (true, true) => format!("rem({}, {})", n, d),
        };
        let shifted = if lane == 0 {
            value
        } else {
            format!("round(down, calc({} / {}))", p(&value), scale)
        };
        // A remainder is below the divisor, so its top byte needs no wrap.
        Self::fold_mod_if(shifted, signed || lane < 3)
    }

    fn fold_mod_if(value: String, wrap: bool) -> String {
        if wrap {
            Self::fold_mod(&value, 256)
        } else {
            value
        }
    }

    pub(super) fn add32_byte_expr(
        now: &HashMap<u16, String>,
        lhs: Word,
        rhs: Word,
        lane: u8,
    ) -> String {
        let lhs_byte = Self::val_expr(now, lhs.byte(lane));
        let rhs_byte = Self::val_expr(now, rhs.byte(lane));
        let carry_in = Self::add32_carry_in_expr(now, lhs, rhs, lane);
        let total = Self::byte_add_total_expr(&lhs_byte, &rhs_byte, &carry_in);
        Self::fold_mod(&total, 256)
    }

    pub(super) fn sub32_byte_expr(
        now: &HashMap<u16, String>,
        lhs: Word,
        rhs: Word,
        lane: u8,
    ) -> String {
        let lhs_byte = Self::val_expr(now, lhs.byte(lane));
        let rhs_byte = Self::val_expr(now, rhs.byte(lane));
        let borrow_in = Self::sub32_borrow_in_expr(now, lhs, rhs, lane);
        let total = Self::byte_sub_total_expr(&lhs_byte, &rhs_byte, &borrow_in);
        // CSS `mod(A, B)` for positive B returns a result in [0, B), regardless
        // of A's sign (Euclidean modulus), so we don't need a `+ 256` shift.
        Self::fold_mod(&total, 256)
    }

    /// Borrow out of `lhs - rhs`: the borrow into a fifth lane.
    pub(super) fn sub32_borrow_expr(now: &HashMap<u16, String>, lhs: Word, rhs: Word) -> String {
        Self::sub32_borrow_in_expr(now, lhs, rhs, 4)
    }

    pub(super) fn zero_word_expr() -> [String; 4] {
        [
            "0".to_string(),
            "0".to_string(),
            "0".to_string(),
            "0".to_string(),
        ]
    }

    pub(super) fn word_sel_expr(
        cond: &str,
        if_true: [String; 4],
        if_false: [String; 4],
    ) -> [String; 4] {
        [
            Self::sel_expr(cond, &if_true[0], &if_false[0]),
            Self::sel_expr(cond, &if_true[1], &if_false[1]),
            Self::sel_expr(cond, &if_true[2], &if_false[2]),
            Self::sel_expr(cond, &if_true[3], &if_false[3]),
        ]
    }

    pub(super) fn byte_bit_expr(byte: &str, bit: u8) -> String {
        let trimmed = byte.trim();
        // Constant-fold when the byte is a numeric literal — common when the
        // builder is selecting bits of an immediate shift/rotate count.
        if let Ok(v) = trimmed.parse::<i64>() {
            return ((v >> bit) & 1).to_string();
        }
        // When the input is already known to be in {0, 1}, every bit above
        // bit 0 is zero and bit 0 is the value itself.
        if Self::is_bool_expr(trimmed) {
            return if bit == 0 {
                trimmed.to_string()
            } else {
                "0".to_string()
            };
        }
        // The CSS fold drops the `mod` where the operand's range makes it
        // redundant (bit 7 of a register, say).
        let b = Self::paren_if_needed(byte);
        if bit == 0 {
            format!("mod({b}, 2)")
        } else {
            format!("mod(round(down, calc({b} / {})), 2)", 1u32 << bit)
        }
    }

    pub(super) fn byte_popcnt_expr(byte: &str) -> String {
        let mut bits = Vec::with_capacity(8);
        for k in 0..8u8 {
            bits.push(Self::byte_bit_expr(byte, k));
        }
        format!("calc({})", bits.join(" + "))
    }

    pub(super) fn byte_ctz_expr(byte: &str) -> String {
        if let Ok(v) = byte.trim().parse::<i64>()
            && (0..=255).contains(&v)
        {
            let b = v as u8;
            let r = if b == 0 { 8 } else { b.trailing_zeros() };
            return format!("{}", r);
        }
        Self::read_call("--byte_ctz", 256, &Self::sanitize_byte_arg(byte), None)
    }

    pub(super) fn byte_clz_expr(byte: &str) -> String {
        if let Ok(v) = byte.trim().parse::<i64>()
            && (0..=255).contains(&v)
        {
            let b = v as u8;
            let r = if b == 0 { 8 } else { b.leading_zeros() };
            return format!("{}", r);
        }
        Self::read_call("--byte_clz", 256, &Self::sanitize_byte_arg(byte), None)
    }

    fn is_known_byte_expr(trimmed: &str) -> bool {
        Self::is_byte_valued_var(trimmed)
            || trimmed.starts_with("mod(")
            || trimmed.parse::<i64>().is_ok_and(|n| (0..=255).contains(&n))
    }

    /// Normalize byte expr for table-lookup, eliding redundant mod-256 wrap.
    fn sanitize_byte_arg(byte: &str) -> String {
        let trimmed = byte.trim();
        if Self::is_known_byte_expr(trimmed) {
            return trimmed.to_string();
        }
        format!("mod(calc({} + 256), 256)", Self::paren_if_needed(byte))
    }

    pub(super) fn shl_stage_expr(word: &[String; 4], amount: u8) -> [String; 4] {
        match amount {
            0 => word.clone(),
            1 | 2 | 4 => {
                let p = 1u32 << amount;
                let q = 1u32 << (8 - amount);
                let lo = |x: &str| format!("mod(calc({} * {p}), 256)", Self::paren_if_needed(x));
                let carry =
                    |x: &str| format!("round(down, calc({} / {q}))", Self::paren_if_needed(x));
                let combine = |a: String, b: String| {
                    format!(
                        "mod(calc({} + {}), 256)",
                        Self::paren_if_needed(&a),
                        Self::paren_if_needed(&b)
                    )
                };
                [
                    lo(&word[0]),
                    combine(lo(&word[1]), carry(&word[0])),
                    combine(lo(&word[2]), carry(&word[1])),
                    combine(lo(&word[3]), carry(&word[2])),
                ]
            }
            8 => [
                "0".to_string(),
                word[0].clone(),
                word[1].clone(),
                word[2].clone(),
            ],
            16 => [
                "0".to_string(),
                "0".to_string(),
                word[0].clone(),
                word[1].clone(),
            ],
            _ => Self::zero_word_expr(),
        }
    }

    fn shr_byte_expr(byte: &str, carry: &str, p: u32) -> String {
        let b = Self::paren_if_needed(byte);
        let c = Self::paren_if_needed(carry);
        format!("mod(round(down, calc(({b} + 256 * {c}) / {p})), 256)")
    }

    pub(super) fn shr_u_stage_expr(word: &[String; 4], amount: u8) -> [String; 4] {
        match amount {
            0 => word.clone(),
            1 | 2 | 4 => {
                let p = 1u32 << amount;
                let carry = |x: &str| format!("mod({}, {p})", Self::paren_if_needed(x));
                [
                    Self::shr_byte_expr(&word[0], &carry(&word[1]), p),
                    Self::shr_byte_expr(&word[1], &carry(&word[2]), p),
                    Self::shr_byte_expr(&word[2], &carry(&word[3]), p),
                    format!(
                        "round(down, calc({} / {p}))",
                        Self::paren_if_needed(&word[3])
                    ),
                ]
            }
            8 => [
                word[1].clone(),
                word[2].clone(),
                word[3].clone(),
                "0".to_string(),
            ],
            16 => [
                word[2].clone(),
                word[3].clone(),
                "0".to_string(),
                "0".to_string(),
            ],
            _ => Self::zero_word_expr(),
        }
    }

    pub(super) fn shr_s_stage_expr(word: &[String; 4], amount: u8) -> [String; 4] {
        let sign = Self::byte_bit_expr(&word[3], 7);
        match amount {
            0 => word.clone(),
            1 | 2 | 4 => {
                let p = 1u32 << amount;
                let fill = format!("calc(({}) * {})", sign, p - 1);
                let carry = |x: &str| format!("mod(({}), {})", x, p);
                [
                    Self::shr_byte_expr(&word[0], &carry(&word[1]), p),
                    Self::shr_byte_expr(&word[1], &carry(&word[2]), p),
                    Self::shr_byte_expr(&word[2], &carry(&word[3]), p),
                    Self::shr_byte_expr(&word[3], &fill, p),
                ]
            }
            8 => {
                let fill = Self::sel_expr(&sign, "255", "0");
                [
                    word[1].clone(),
                    word[2].clone(),
                    word[3].clone(),
                    fill.clone(),
                ]
            }
            16 => {
                let fill = Self::sel_expr(&sign, "255", "0");
                [word[2].clone(), word[3].clone(), fill.clone(), fill]
            }
            _ => Self::zero_word_expr(),
        }
    }

    pub(super) fn rotl_stage_expr(word: &[String; 4], amount: u8) -> [String; 4] {
        match amount {
            0 => word.clone(),
            1 | 2 | 4 => {
                let p = 1u32 << amount;
                let q = 1u32 << (8 - amount);
                let lo = |x: &str| format!("mod(calc(({x}) * {p}), 256)");
                let carry = |x: &str| format!("round(down, calc(({x}) / {q}))");
                std::array::from_fn(|i| {
                    format!(
                        "mod(calc(({}) + ({})), 256)",
                        lo(&word[i]),
                        carry(&word[(i + 3) % 4])
                    )
                })
            }
            8 => [
                word[3].clone(),
                word[0].clone(),
                word[1].clone(),
                word[2].clone(),
            ],
            16 => [
                word[2].clone(),
                word[3].clone(),
                word[0].clone(),
                word[1].clone(),
            ],
            _ => Self::zero_word_expr(),
        }
    }

    pub(super) fn rotr_stage_expr(word: &[String; 4], amount: u8) -> [String; 4] {
        match amount {
            0 => word.clone(),
            1 | 2 | 4 => {
                let p = 1u32 << amount;
                let q = 1u32 << (8 - amount);
                let hi = |x: &str| format!("round(down, calc(({x}) / {p}))");
                let carry = |x: &str| format!("calc(mod(({x}), {p}) * {q})");
                std::array::from_fn(|i| {
                    format!(
                        "mod(calc(({}) + ({})), 256)",
                        hi(&word[i]),
                        carry(&word[(i + 1) % 4])
                    )
                })
            }
            8 => [
                word[1].clone(),
                word[2].clone(),
                word[3].clone(),
                word[0].clone(),
            ],
            16 => [
                word[2].clone(),
                word[3].clone(),
                word[0].clone(),
                word[1].clone(),
            ],
            _ => Self::zero_word_expr(),
        }
    }

    pub(super) fn byte_hex_expr(expr: &str) -> String {
        // The hex helper expects a byte in 0..=255. Byte-valued vars and
        // already-mod-256'd expressions skip the defensive `+ 256` wrap.
        let trimmed = expr.trim();
        let b = if Self::is_known_byte_expr(trimmed) {
            trimmed.to_string()
        } else {
            format!("mod(calc(({}) + 256), 256)", expr)
        };
        let hi = format!("round(down, calc(({}) / 16))", b);
        let lo = format!("mod(({}), 16)", b);
        format!("--hex({}) --hex({})", hi, lo)
    }

    fn word_hex_body_expr(now: &HashMap<u16, String>, w: Word) -> String {
        let b3 = Self::byte_hex_expr(&Self::val_expr(now, w.b3));
        let b2 = Self::byte_hex_expr(&Self::val_expr(now, w.b2));
        let b1 = Self::byte_hex_expr(&Self::val_expr(now, w.b1));
        let b0 = Self::byte_hex_expr(&Self::val_expr(now, w.b0));
        format!("{} {} {} {}", b3, b2, b1, b0)
    }

    pub(super) fn word_hex_expr(now: &HashMap<u16, String>, w: Word) -> String {
        format!("\"0x\" {}", Self::word_hex_body_expr(now, w))
    }

    fn emit_exit_value(
        reg_now: &mut HashMap<u16, String>,
        val: Option<crate::ir8::ValueWords>,
    ) -> Option<String> {
        let exit_code_expr = val.map(|w| Self::value_hex_expr(reg_now, w));
        if let Some(w) = val {
            for (i, expr) in Self::word_bytes_expr(reg_now, w.lo).into_iter().enumerate() {
                reg_now.insert(i as u16, expr);
            }
            if let Some(hi) = w.hi {
                for (i, expr) in Self::word_bytes_expr(reg_now, hi).into_iter().enumerate() {
                    reg_now.insert(4 + i as u16, expr);
                }
            }
        }
        exit_code_expr
    }

    pub(super) fn value_hex_expr(
        now: &HashMap<u16, String>,
        value: crate::ir8::ValueWords,
    ) -> String {
        if let Some(hi) = value.hi {
            format!(
                "\"0x\" {} {}",
                Self::word_hex_body_expr(now, hi),
                Self::word_hex_body_expr(now, value.lo)
            )
        } else {
            Self::word_hex_expr(now, value.lo)
        }
    }

    pub(super) fn coprocessor_setup_for_builtin_call(
        &self,
        builtin: crate::ir8::BuiltinId,
        args: &[Word],
        now: &HashMap<u16, String>,
    ) -> Option<JsCoprocessorSetup> {
        if !self.js_coprocessor {
            return None;
        }
        let op_code = builtin.coprocessor_opcode();
        let lhs = args
            .first()
            .map(|w| Self::word_bytes_expr(now, *w))
            .unwrap_or_else(Self::zero_word_expr);
        let rhs = args
            .get(1)
            .map(|w| Self::word_bytes_expr(now, *w))
            .unwrap_or_else(Self::zero_word_expr);
        Some(JsCoprocessorSetup { op_code, lhs, rhs })
    }

    pub(super) fn coprocessor_output_word_expr() -> [String; 4] {
        [
            "var(--cop_o0)".to_string(),
            "var(--cop_o1)".to_string(),
            "var(--cop_o2)".to_string(),
            "var(--cop_o3)".to_string(),
        ]
    }

    pub(super) fn coprocessor_trap_expr(builtin: crate::ir8::BuiltinId) -> String {
        match builtin {
            crate::ir8::BuiltinId::DivU32
            | crate::ir8::BuiltinId::RemU32
            | crate::ir8::BuiltinId::DivS32
            | crate::ir8::BuiltinId::RemS32 => "--lt(var(--cop_o0), 0)".to_string(),
            _ => "0".to_string(),
        }
    }

    pub(super) fn eval_builtin(
        &self,
        builtin: crate::ir8::BuiltinId,
        args: &[Word],
        now: &HashMap<u16, String>,
    ) -> ([String; 4], String) {
        if self.js_coprocessor {
            return (
                Self::coprocessor_output_word_expr(),
                Self::coprocessor_trap_expr(builtin),
            );
        }

        let lhs = args
            .first()
            .map(|w| Self::word_bytes_expr(now, *w))
            .unwrap_or_else(Self::zero_word_expr);
        let rhs = args
            .get(1)
            .map(|w| Self::word_bytes_expr(now, *w))
            .unwrap_or_else(Self::zero_word_expr);

        let s_bits = (0..5u8)
            .map(|k| Self::byte_bit_expr(&rhs[0], k))
            .collect::<Vec<_>>();

        let scan32 = |order: [usize; 4], byte_fn: fn(&str) -> String| {
            let c0 = byte_fn(&lhs[order[0]]);
            let c1 = format!("calc(8 + ({}))", byte_fn(&lhs[order[1]]));
            let c2 = format!("calc(16 + ({}))", byte_fn(&lhs[order[2]]));
            let c3 = format!("calc(24 + ({}))", byte_fn(&lhs[order[3]]));
            let nz0 = Self::ne_expr(&lhs[order[0]], "0");
            let nz1 = Self::ne_expr(&lhs[order[1]], "0");
            let nz2 = Self::ne_expr(&lhs[order[2]], "0");
            let z0 = Self::flip_bool(&nz0);
            let z1 = Self::flip_bool(&nz1);
            let z2 = Self::flip_bool(&nz2);
            let out0 = format!(
                "calc(({nz0}) * ({c0}) + (({z0}) * ({nz1})) * ({c1}) + (({z0}) * ({z1}) * ({nz2})) * ({c2}) + (({z0}) * ({z1}) * ({z2})) * ({c3}))"
            );
            (
                [out0, "0".to_string(), "0".to_string(), "0".to_string()],
                "0".to_string(),
            )
        };

        let (ret, trap) = match builtin {
            crate::ir8::BuiltinId::DivU32
            | crate::ir8::BuiltinId::RemU32
            | crate::ir8::BuiltinId::DivS32
            | crate::ir8::BuiltinId::RemS32 => {
                // Div/rem builtins are lowered to explicit IR8 microcode now.
                // If one reaches emit-time builtin dispatch, trap explicitly.
                (Self::zero_word_expr(), "1".to_string())
            }
            crate::ir8::BuiltinId::Shl32
            | crate::ir8::BuiltinId::ShrU32
            | crate::ir8::BuiltinId::ShrS32
            | crate::ir8::BuiltinId::Rotl32
            | crate::ir8::BuiltinId::Rotr32 => {
                let stage: fn(&[String; 4], u8) -> [String; 4] = match builtin {
                    crate::ir8::BuiltinId::Shl32 => Self::shl_stage_expr,
                    crate::ir8::BuiltinId::ShrU32 => Self::shr_u_stage_expr,
                    crate::ir8::BuiltinId::ShrS32 => Self::shr_s_stage_expr,
                    crate::ir8::BuiltinId::Rotl32 => Self::rotl_stage_expr,
                    _ => Self::rotr_stage_expr,
                };
                let mut out = lhs.clone();
                for (idx, amount) in [1u8, 2, 4, 8, 16].into_iter().enumerate() {
                    out = Self::word_sel_expr(&s_bits[idx], stage(&out, amount), out);
                }
                (out, "0".to_string())
            }
            crate::ir8::BuiltinId::Clz32 => scan32([3, 2, 1, 0], Self::byte_clz_expr),
            crate::ir8::BuiltinId::Ctz32 => scan32([0, 1, 2, 3], Self::byte_ctz_expr),
            crate::ir8::BuiltinId::Popcnt32 => {
                let out0 = format!(
                    "calc(({}) + ({}) + ({}) + ({}))",
                    Self::byte_popcnt_expr(&lhs[0]),
                    Self::byte_popcnt_expr(&lhs[1]),
                    Self::byte_popcnt_expr(&lhs[2]),
                    Self::byte_popcnt_expr(&lhs[3])
                );
                (
                    [out0, "0".to_string(), "0".to_string(), "0".to_string()],
                    "0".to_string(),
                )
            }
        };

        (ret, trap)
    }

    pub(super) fn bitwise_expr(op: BitwiseOp, l: &str, r: &str) -> String {
        let (lt, rt) = (l.trim(), r.trim());
        let konst = |s: &str| s.parse::<u8>().ok();
        if let (Some(a), Some(b)) = (konst(lt), konst(rt)) {
            return match op {
                BitwiseOp::And => a & b,
                BitwiseOp::Or => a | b,
                BitwiseOp::Xor => a ^ b,
            }
            .to_string();
        }
        // With one constant operand, OR and XOR reduce to AND with a mask:
        //   x | c = (x & !c) + c,   x ^ c = x + c - 2 (x & c)
        // and AND with a mask takes one term per run of set bits.
        if let Some((x, c)) = match (konst(lt), konst(rt)) {
            (Some(c), None) => Some((r, c)),
            (None, Some(c)) => Some((l, c)),
            _ => None,
        } {
            return match op {
                BitwiseOp::And => Self::and_mask_expr(x, c),
                BitwiseOp::Or => Self::fold_add(vec![Self::and_mask_expr(x, !c), c.to_string()]),
                BitwiseOp::Xor => {
                    let masked = Self::and_mask_expr(x, c);
                    if masked == "0" {
                        x.to_string()
                    } else {
                        format!(
                            "calc({} + {} - 2 * {})",
                            Self::paren_if_needed(x),
                            c,
                            Self::paren_if_needed(&masked)
                        )
                    }
                }
            };
        }
        // Two variables: only AND needs per-bit work.
        //   a | b = a + b - (a & b),   a ^ b = a + b - 2 (a & b)
        if !matches!(op, BitwiseOp::And) && !Self::is_bool_expr(lt) && !Self::is_bool_expr(rt) {
            let and = Self::bitwise_expr(BitwiseOp::And, l, r);
            let k = if matches!(op, BitwiseOp::Or) {
                ""
            } else {
                "2 * "
            };
            return format!(
                "calc({} + {} - {}{})",
                Self::paren_if_needed(l),
                Self::paren_if_needed(r),
                k,
                Self::paren_if_needed(&and)
            );
        }
        let mut terms = Vec::with_capacity(8);
        for k in 0..8u32 {
            let p2 = 1u32 << k;
            let lb = Self::byte_bit_expr(l, k as u8);
            let rb = Self::byte_bit_expr(r, k as u8);
            let bit = match op {
                BitwiseOp::And => Self::fold_mul(&lb, &rb),
                BitwiseOp::Or => Self::fold_or_bit(&lb, &rb),
                BitwiseOp::Xor => Self::fold_xor_bit(&lb, &rb),
            };
            terms.push(Self::fold_mul_by_int(&bit, p2));
        }
        Self::fold_add(terms)
    }

    /// `x & c` for a byte `x`: one term per run of set bits of `c`.
    fn and_mask_expr(x: &str, c: u8) -> String {
        let xp = Self::paren_if_needed(x);
        let mut terms = Vec::new();
        let mut k = 0u32;
        while k < 8 {
            if c & (1 << k) == 0 {
                k += 1;
                continue;
            }
            let start = k;
            while k < 8 && c & (1 << k) != 0 {
                k += 1;
            }
            // Bits start..k of x, kept in place.
            let term = match (start, k) {
                (0, 8) => x.to_string(),
                (0, end) => format!("mod({}, {})", xp, 1u32 << end),
                (start, 8) => format!("calc({} - mod({}, {}))", xp, xp, 1u32 << start),
                (start, end) => Self::fold_mul_by_int(
                    &format!(
                        "mod(round(down, calc({} / {})), {})",
                        xp,
                        1u32 << start,
                        1u32 << (end - start)
                    ),
                    1u32 << start,
                ),
            };
            terms.push(term);
        }
        Self::fold_add(terms)
    }

    fn fold_mul(a: &str, b: &str) -> String {
        let at = a.trim();
        let bt = b.trim();
        if at == "0" || bt == "0" {
            return "0".to_string();
        }
        if at == "1" {
            return b.to_string();
        }
        if bt == "1" {
            return a.to_string();
        }
        if let (Ok(an), Ok(bn)) = (at.parse::<i64>(), bt.parse::<i64>()) {
            return (an * bn).to_string();
        }
        format!(
            "calc({} * {})",
            Self::paren_if_needed(a),
            Self::paren_if_needed(b)
        )
    }

    fn fold_or_bit(a: &str, b: &str) -> String {
        match (a.trim(), b.trim()) {
            ("0", _) => b.to_string(),
            (_, "0") => a.to_string(),
            ("1", _) | (_, "1") => "1".to_string(),
            _ => format!(
                "min(1, calc({} + {}))",
                Self::paren_if_needed(a),
                Self::paren_if_needed(b)
            ),
        }
    }

    /// XOR on bit-valued expressions via `mod(a + b, 2)`.
    fn fold_xor_bit(a: &str, b: &str) -> String {
        match (a.trim(), b.trim()) {
            ("0", _) => b.to_string(),
            (_, "0") => a.to_string(),
            ("1", "1") => "0".to_string(),
            _ => format!(
                "mod(calc({} + {}), 2)",
                Self::paren_if_needed(a),
                Self::paren_if_needed(b)
            ),
        }
    }

    /// Multiply by integer constant, folding trivial cases.
    fn fold_mul_by_int(expr: &str, c: u32) -> String {
        if c == 0 || expr.trim() == "0" {
            return "0".to_string();
        }
        if c == 1 {
            return expr.to_string();
        }
        if expr.trim() == "1" {
            return c.to_string();
        }
        format!("calc({} * {c})", Self::paren_if_needed(expr))
    }

    /// The loaded byte for an in-bounds load of fixed byte address `at`: a
    /// direct read of the cell, at the same stage `--read_m16` reads.
    fn const_load_expr(&self, at: u32) -> Option<String> {
        if at >= self.memory_end || at as usize / 2 >= self.mem_names.len() {
            return None;
        }
        let cell = self.mem_prev_expr(at as usize / 2);
        Some(if at.is_multiple_of(2) {
            format!("mod({}, 256)", cell)
        } else {
            format!("round(down, {} / 256)", cell)
        })
    }

    /// `lo + 256 * hi + imm` for byte operands, with zero terms dropped.
    pub(super) fn byte_pair_expr(lo: &str, hi: &str, imm: u32) -> String {
        Self::fold_add(vec![
            lo.to_string(),
            Self::fold_mul_by_int(hi, 256),
            imm.to_string(),
        ])
    }

    /// Sums a list of expressions, dropping zero terms. If every term is
    /// zero, returns `"0"`. A single non-zero term is returned without the
    /// surrounding `calc(...)`.
    fn fold_add(terms: Vec<String>) -> String {
        let nz: Vec<String> = terms.into_iter().filter(|t| t.trim() != "0").collect();
        match nz.len() {
            0 => "0".to_string(),
            1 => nz.into_iter().next().unwrap(),
            _ => format!("calc({})", nz.join(" + ")),
        }
    }

    /// Returns Some(K) when every dispatch arm in `arms` has the same integer
    /// literal value K. Returns Some(fallback) if `arms` is empty (the slot
    /// is never written) and the fallback parses as an integer. Otherwise
    /// returns None. Only considers literal values — arms with calc/var
    /// expressions disqualify the slot.
    pub(super) fn arms_active_constant(arms: &str, fallback: &str) -> Option<String> {
        let parsed = Self::split_top_level_arms(arms);
        if parsed.is_empty() {
            let fb = fallback.trim();
            return fb.parse::<i64>().ok().map(|_| fb.to_string());
        }
        let mut common: Option<&str> = None;
        for arm in parsed {
            let val = arm[arm.rfind("): ")? + 3..].trim();
            if val.parse::<i64>().is_err() {
                return None;
            }
            match common {
                None => common = Some(val),
                Some(c) if c == val => {}
                _ => return None,
            }
        }
        common.map(str::to_string)
    }

    /// Folds `mod(value, modulus)` when both arguments are integer literals,
    /// and short-circuits `mod(0, _) -> 0`.
    pub(super) fn fold_mod(value: &str, modulus: i64) -> String {
        let v = value.trim();
        if v == "0" {
            return "0".to_string();
        }
        if let Ok(n) = v.parse::<i64>()
            && modulus > 0
        {
            return n.rem_euclid(modulus).to_string();
        }
        format!("mod({}, {})", value, modulus)
    }

    /// `var(<register>)`: a register always holds a byte.
    fn is_byte_valued_var(v: &str) -> bool {
        v.strip_prefix("var(")
            .and_then(|t| t.strip_suffix(')'))
            .is_some_and(|name| crate::css::is_register_name(name.trim()))
    }
}
