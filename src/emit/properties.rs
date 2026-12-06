use super::*;

impl<'a> Emitter<'a> {
    fn prop(name: impl std::fmt::Display, init: impl std::fmt::Display) -> String {
        format!(
            "@property {name} {{ syntax: \"<integer>\"; initial-value: {init}; inherits: true; }}"
        )
    }

    pub(super) fn emit_properties(&self, out: &mut String) {
        let p = |out: &mut String, name: &str, init: i64| {
            let _ = writeln!(out, "{}", Self::prop(name, init));
        };
        p(out, "--pc", i64::from(self.entry_pc));
        p(out, "--wait_input", 0);
        if self.js_coprocessor {
            p(out, "--cop_op", 0);
            for s in ["a", "b", "o"] {
                for l in 0..4u8 {
                    p(out, &format!("--cop_{s}{l}"), 0);
                }
            }
        }

        Self::emit_chunked_prefixed(
            out,
            8,
            "",
            (0..self.program.num_vregs).map(|r| Self::prop(format!("--r{r}"), 0)),
        );

        for g in 0..self.program.global_init.len() as u32 {
            for l in 0..4u8 {
                let _ = write!(
                    out,
                    "{}",
                    Self::prop(
                        Self::global_lane_name(g, l),
                        self.program.global_init_byte(g, l)
                    )
                );
            }
            let _ = writeln!(out);
        }

        // Memory cells stay unregistered: every value they take is already
        // an integer token (the store snapshot, its initial literal, or an
        // `--mmerge16` result typed by the function), and an unregistered
        // property skips the per-recalc typed parse, ~1/3 of a cell's cost.
        if self.max_mem_store_slots > 0 {
            Self::emit_chunked_prefixed(
                out,
                8,
                "",
                (0..self.page_count()).map(|page| Self::prop(format!("--mwdp{page}"), 0)),
            );
            if self.uses_mem_inc {
                for (n, v) in [("--mik", -1), ("--mio", 0), ("--mid", 0)] {
                    p(out, n, v);
                }
                for j in 0..3 {
                    for (k, v) in [("mic", -1), ("mir", 0), ("miv", 0)] {
                        p(out, &format!("--{k}{j}"), v);
                    }
                }
                p(out, "--mtpi0", -1);
                p(out, "--mtpi2", -1);
            }
            p(out, "--mwdp_any", 0);
            Self::emit_chunked_prefixed(
                out,
                8,
                "",
                (0..self.max_mem_store_slots).flat_map(|s| {
                    ["", "b"].into_iter().flat_map(move |b| {
                        [
                            Self::prop(format!("--mta{s}{b}"), -1),
                            Self::prop(format!("--mtp{s}{b}"), -1),
                        ]
                    })
                }),
            );
        }

        if self.uses_callstack() {
            // Callstack cells stay unregistered, like memory cells.
            p(out, "--cs_sp", 0);
            if self.max_cs_store_slots > 0 {
                Self::emit_chunked_prefixed(
                    out,
                    8,
                    "",
                    (0..self.cs_page_count()).map(|page| Self::prop(format!("--cswdp{page}"), 0)),
                );
                p(out, "--cswdp_any", 0);
                Self::emit_chunked_prefixed(
                    out,
                    8,
                    "",
                    (0..self.max_cs_store_slots).flat_map(|s| {
                        [
                            ("--ctl", -1),
                            ("--cth", -1),
                            ("--cvl", 0),
                            ("--cvh", 0),
                            ("--ctp", -1),
                        ]
                        .map(|(k, v)| Self::prop(format!("{k}{s}"), v))
                    }),
                );
            }
        }

        if self.uses_exceptions {
            p(out, "--exc_flag", 0);
            for l in 0..4u8 {
                p(out, &format!("--exc_tag_{l}"), 0);
            }
        }
        if self.uses_exc_payload {
            for l in 0..4u8 {
                p(out, &format!("--exc_payload_{l}"), 0);
            }
        }
    }
}
