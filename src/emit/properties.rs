use super::*;

impl<'a> Emitter<'a> {
    fn prop(name: impl std::fmt::Display, init: impl std::fmt::Display) -> String {
        format!(
            "@property {name} {{ syntax: \"<integer>\"; initial-value: {init}; inherits: true; }}"
        )
    }

    fn prop_local(name: impl std::fmt::Display, init: impl std::fmt::Display) -> String {
        format!(
            "@property {name} {{ syntax: \"<integer>\"; initial-value: {init}; inherits: false; }}"
        )
    }

    pub(super) fn emit_properties(&self, out: &mut String) {
        let p = |out: &mut String, name: &str, init: i64| {
            let _ = writeln!(out, "{}", Self::prop(name, init));
        };
        let pl = |out: &mut String, name: &str, init: i64| {
            let _ = writeln!(out, "{}", Self::prop_local(name, init));
        };
        // Only properties read by descendant elements (.screen/.inds/.input-hint/.csvis)
        // need `inherits: true`; everything internal to `.terminal` uses `inherits: false`
        // so mutating them never triggers descendant style invalidation in Blink.
        p(out, "--pc", i64::from(self.entry_pc));
        p(out, "--wait_input", 0);
        if self.js_coprocessor {
            pl(out, "--cop_op", 0);
            for s in ["a", "b", "o"] {
                for l in 0..4u8 {
                    pl(out, &format!("--cop_{s}{l}"), 0);
                }
            }
        }

        Self::emit_chunked_prefixed(
            out,
            8,
            "",
            (0..self.program.num_vregs).map(|r| Self::prop_local(format!("--r{r}"), 0)),
        );

        for g in 0..self.program.global_init.len() as u32 {
            for l in 0..4u8 {
                let decl = if g == 0 {
                    Self::prop(
                        Self::global_lane_name(g, l),
                        self.program.global_init_byte(g, l),
                    )
                } else {
                    Self::prop_local(
                        Self::global_lane_name(g, l),
                        self.program.global_init_byte(g, l),
                    )
                };
                let _ = write!(out, "{decl}");
            }
            let _ = writeln!(out);
        }

        // Memory cells and pure-literal dirty-page flags (`--mwdp*`) stay
        // unregistered: every value they take is already an integer token, so
        // unregistered properties skip typed parse/serialize on both assignment
        // and `style()` comparison.
        let has_vis = self
            .features
            .intersects(TemplateFeatures::MEM_VISUALIZER | TemplateFeatures::CS_VISUALIZER);
        let pv = |name: String, init: i64| {
            if has_vis {
                Self::prop(name, init)
            } else {
                Self::prop_local(name, init)
            }
        };
        if self.max_mem_store_slots > 0 {
            if self.uses_mem_inc {
                for (n, v) in [("--mik", -1), ("--mio", 0), ("--mid", 0)] {
                    pl(out, n, v);
                }
                for j in 0..3 {
                    for (k, v) in [("mic", -1), ("mir", 0), ("miv", 0)] {
                        pl(out, &format!("--{k}{j}"), v);
                    }
                }
                pl(out, "--mtpi0", -1);
                pl(out, "--mtpi2", -1);
            }
            pl(out, "--mwdp_any", 0);
            Self::emit_chunked_prefixed(
                out,
                8,
                "",
                (0..self.max_mem_store_slots).flat_map(|s| {
                    ["", "b"].into_iter().flat_map(move |b| {
                        [
                            pv(format!("--mta{s}{b}"), -1),
                            pv(format!("--mtp{s}{b}"), -1),
                        ]
                    })
                }),
            );
        }

        if self.uses_callstack() {
            // Callstack cells and `--cswdp*` flags stay unregistered, like memory cells.
            p(out, "--cs_sp", 0);
            if self.max_cs_store_slots > 0 {
                pl(out, "--cswdp_any", 0);
                Self::emit_chunked_prefixed(
                    out,
                    8,
                    "",
                    (0..self.max_cs_store_slots).flat_map(|s| {
                        [
                            ("--ctl", -1, true),
                            ("--cth", -1, true),
                            ("--cvl", 0, false),
                            ("--cvh", 0, false),
                            ("--ctp", -1, true),
                        ]
                        .map(|(k, v, vis)| {
                            if vis {
                                pv(format!("{k}{s}"), v)
                            } else {
                                Self::prop_local(format!("{k}{s}"), v)
                            }
                        })
                    }),
                );
            }
        }

        if self.uses_exceptions {
            pl(out, "--exc_flag", 0);
            for l in 0..4u8 {
                pl(out, &format!("--exc_tag_{l}"), 0);
            }
        }
        if self.uses_exc_payload {
            for l in 0..4u8 {
                pl(out, &format!("--exc_payload_{l}"), 0);
            }
        }
        // `--romv*` stays unregistered so 32-bit ROM word literals from the
        // untyped `--rom_read` LUT are never truncated to 6 significant digits
        // by Blink's registered `<integer>` serialization.
        for t in 0..self.max_cycle_temps {
            pl(out, &format!("--t{t}"), 0);
        }
        if self.js_memory {
            if self.max_js_load_slots > 0 {
                pl(out, "--jml_n", 0);
                for s in 0..self.max_js_load_slots {
                    pl(out, &format!("--jmla{s}"), -1);
                    pl(out, &format!("--jmlv{s}"), 0);
                }
            }
            if self.max_js_store_slots > 0 {
                pl(out, "--jms_n", 0);
                for s in 0..self.max_js_store_slots {
                    pl(out, &format!("--jmsa{s}"), -1);
                    pl(out, &format!("--jmsv{s}"), 0);
                }
            }
            if self.max_rom_slots > 0 {
                pl(out, "--jrom_n", 0);
                for s in 0..self.max_rom_slots {
                    pl(out, &format!("--jroma{s}"), -1);
                    for lane in 0..4u8 {
                        pl(out, &format!("--jromv{s}_{lane}"), 0);
                    }
                }
            }
        }
    }
}
