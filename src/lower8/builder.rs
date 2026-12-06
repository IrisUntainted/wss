use super::*;
use crate::ir8::{RET_HI, RET_LO, ValueWords};
use wasmparser::ValType;

pub(super) struct FuncAlloc {
    pub(super) local_vregs: Vec<ValueWords>,
}

pub(super) fn prealloc_locals(module: &IrModule) -> (Vec<FuncAlloc>, u16) {
    let mut counter = VREG_START;
    let allocs = module
        .bodies()
        .iter()
        .map(|body| {
            let local_vregs = body
                .as_ref()
                .map(|b| {
                    b.locals()
                        .iter()
                        .copied()
                        .map(|ty| alloc_value_for_type(&mut counter, ty))
                        .collect()
                })
                .unwrap_or_default();
            FuncAlloc { local_vregs }
        })
        .collect();
    (allocs, counter)
}

fn alloc_word_from_counter(counter: &mut u16) -> Word {
    let word = Word::new(
        Val8::reg(*counter),
        Val8::reg(*counter + 1),
        Val8::reg(*counter + 2),
        Val8::reg(*counter + 3),
    );
    *counter += 4;
    word
}

fn alloc_value_for_type(counter: &mut u16, ty: ValType) -> ValueWords {
    let lo = alloc_word_from_counter(counter);
    match ty {
        ValType::I32 => ValueWords::one(lo),
        ValType::I64 => ValueWords::two(lo, alloc_word_from_counter(counter)),
        other => unreachable!("unsupported local type {:?}", other),
    }
}

pub(super) struct FuncBuilder {
    pub(super) func_id: u32,
    pub(super) is_entry: bool,
    pub(super) vreg_counter: u16,
    pub(super) local_vregs: Vec<ValueWords>,
    pub(super) inst_map: HashMap<IrNode, ValueWords>,
    pub(super) block_pc_map: HashMap<BlockId, Pc>,
    pub(super) curr_blk: Pc,
    pub(super) curr_insts: Vec<Inst8>,
    pub(super) blocks: Vec<BasicBlock8>,
    pub(super) allocated_entry: bool,
    pub(super) next_blk_pc: u32,
}

impl FuncBuilder {
    pub(super) fn new(
        func_id: u32,
        is_entry: bool,
        vreg_counter: u16,
        local_vregs: Vec<ValueWords>,
        next_blk_pc: u32,
    ) -> Self {
        Self {
            func_id,
            is_entry,
            vreg_counter,
            local_vregs,
            inst_map: HashMap::new(),
            block_pc_map: HashMap::new(),
            curr_blk: Pc::new(0),
            curr_insts: Vec::new(),
            blocks: Vec::new(),
            allocated_entry: false,
            next_blk_pc,
        }
    }

    pub(super) fn alloc_reg(&mut self) -> Val8 {
        let v = Val8::reg(self.vreg_counter);
        self.vreg_counter += 1;
        v
    }

    pub(super) fn alloc_word(&mut self) -> Word {
        alloc_word_from_counter(&mut self.vreg_counter)
    }

    pub(super) fn alloc_value(&mut self, ty: ValType) -> ValueWords {
        alloc_value_for_type(&mut self.vreg_counter, ty)
    }

    pub(super) fn alloc_block(&mut self) -> Pc {
        if !self.allocated_entry {
            self.allocated_entry = true;
            return Pc::new(self.func_id as u16);
        }
        let pc_value = self.next_blk_pc;
        assert!(
            pc_value <= u32::from(u16::MAX),
            "function {} ran out of block PCs (block {} would exceed u16 range)",
            self.func_id,
            pc_value,
        );
        self.next_blk_pc += 1;
        Pc::new(pc_value as u16)
    }

    pub(super) fn switch_to(&mut self, pc: Pc) {
        debug_assert!(self.curr_insts.is_empty(), "previous block not finished");
        self.curr_blk = pc;
    }

    pub(super) fn emit(&mut self, inst: Inst8) {
        self.curr_insts.push(inst);
    }

    pub(super) fn finish(&mut self, term: Terminator8) {
        self.blocks.push(BasicBlock8 {
            id: self.curr_blk,
            insts: std::mem::take(&mut self.curr_insts),
            terminator: term,
        });
    }

    pub(super) fn get_value(&self, iref: IrNode) -> ValueWords {
        self.inst_map[&iref]
    }

    pub(super) fn get_word(&self, iref: IrNode) -> Word {
        self.get_value(iref).lo
    }

    pub(super) fn set_value(&mut self, iref: IrNode, value: ValueWords) {
        self.inst_map.insert(iref, value);
    }

    pub(super) fn set_word(&mut self, iref: IrNode, word: Word) {
        self.set_value(iref, ValueWords::one(word));
    }

    pub(super) fn copy_word(&mut self, dst: Word, src: Word) {
        for (dst_lane, src_lane) in dst.bytes().into_iter().zip(src.bytes()) {
            self.emit(Inst8::with_dst(dst_lane, Inst8Kind::Copy(src_lane)));
        }
    }

    pub(super) fn copy_value(&mut self, dst: ValueWords, src: ValueWords) {
        self.copy_word(dst.lo, src.lo);
        match (dst.hi, src.hi) {
            (Some(dst_hi), Some(src_hi)) => self.copy_word(dst_hi, src_hi),
            (None, None) => {}
            _ => unreachable!("mismatched value widths in copy_value"),
        }
    }

    pub(super) fn copy_ret_to_value(&mut self, dst: ValueWords) {
        self.copy_word(dst.lo, RET_LO);
        if let Some(dst_hi) = dst.hi {
            self.copy_word(dst_hi, RET_HI);
        }
    }

    pub(super) fn copy_ret_to_word(&mut self, dst: Word) {
        self.copy_word(dst, RET_LO);
    }

    pub(super) fn set_ret_from_byte(&mut self, src: Val8) {
        self.set_ret_from_word(Word::narrow(src));
    }

    pub(super) fn set_ret_from_word(&mut self, src: Word) {
        self.copy_word(RET_LO, src);
        self.copy_word(RET_HI, Word::from_u32_imm(0));
    }

    /// Key read widened to i32. A non-blocking read yields -1 (all lanes
    /// 0xff) when no key is held; keys are ASCII, so a 0xff low byte is
    /// unambiguous.
    pub(super) fn emit_getchar(&mut self, blocking: bool) -> Word {
        let ch = self.alloc_reg();
        self.emit(Inst8::with_dst(ch, Inst8Kind::Getchar { blocking }));
        if blocking {
            return Word::narrow(ch);
        }
        let none = self.alloc_reg();
        self.emit(Inst8::with_dst(none, Inst8Kind::Eq(ch, Val8::imm(0xff))));
        let hi = self.alloc_reg();
        self.emit(Inst8::with_dst(
            hi,
            Inst8Kind::Sel(none, Val8::imm(0xff), Val8::imm(0)),
        ));
        Word::new(ch, hi, hi, hi)
    }

    pub(super) fn emit_word_lanes(&mut self, mut make_kind: impl FnMut(u8) -> Inst8Kind) -> Word {
        let dst = self.alloc_word();
        for (lane, dst_lane) in dst.bytes().into_iter().enumerate() {
            self.emit(Inst8::with_dst(dst_lane, make_kind(lane as u8)));
        }
        dst
    }

    pub(super) fn emit_word_sink(
        &mut self,
        word: Word,
        mut make_kind: impl FnMut(u8, Val8) -> Inst8Kind,
    ) {
        for (lane, src) in word.bytes().into_iter().enumerate() {
            self.emit(Inst8::no_dst(make_kind(lane as u8, src)));
        }
    }

    pub(super) fn load_global_word(&mut self, global_idx: u32) -> Word {
        self.emit_word_lanes(|lane| Inst8Kind::GlobalGetByte { global_idx, lane })
    }

    pub(super) fn store_global_word(&mut self, global_idx: u32, val: Word) {
        self.emit_word_sink(val, |lane, val| Inst8Kind::GlobalSetByte {
            global_idx,
            lane,
            val,
        });
    }

    pub(super) fn local_get(&mut self, local_index: u32) -> ValueWords {
        let src = self.local_vregs[local_index as usize];
        let dst = self.alloc_value(src.val_type());
        self.copy_value(dst, src);
        dst
    }

    pub(super) fn local_set(&mut self, local_index: u32, val: ValueWords) {
        let dst = self.local_vregs[local_index as usize];
        self.copy_value(dst, val);
    }

    pub(super) fn pc_of(&self, ir_block: BlockId) -> Pc {
        self.block_pc_map[&ir_block]
    }

    /// Save (`cont = Some(pc)`) or restore (`cont = None`) live locals, spill
    /// words, and RA on the slot-indexed call stack.
    fn emit_cs_frame(&mut self, cont: Option<Pc>, live_locals: &[u32], spill_words: &[Word]) {
        let words: Vec<Word> = live_locals
            .iter()
            .flat_map(|&i| {
                let v = self.local_vregs[i as usize];
                std::iter::once(v.lo).chain(v.hi)
            })
            .chain(spill_words.iter().copied())
            .collect();
        let frame_slots = (words.len() as u16) * 2;
        if cont.is_none() {
            self.emit(Inst8::no_dst(Inst8Kind::CsFree(frame_slots)));
        }
        for (word_idx, word) in words.into_iter().enumerate() {
            let base = (word_idx as u16) * 4;
            for (lane, byte) in word.bytes().into_iter().enumerate() {
                let offset = base + lane as u16;
                let inst = if cont.is_some() {
                    Inst8::no_dst(Inst8Kind::CsStore { offset, val: byte })
                } else {
                    Inst8::with_dst(byte, Inst8Kind::CsLoad { offset })
                };
                self.emit(inst);
            }
        }
        if let Some(val) = cont {
            self.emit(Inst8::no_dst(Inst8Kind::CsStorePc {
                offset: frame_slots,
                val,
            }));
            self.emit(Inst8::no_dst(Inst8Kind::CsAlloc(frame_slots + 1)));
        }
    }

    pub(super) fn emit_cs_save(&mut self, cont: Pc, live_locals: &[u32], spill_words: &[Word]) {
        self.emit_cs_frame(Some(cont), live_locals, spill_words);
    }

    pub(super) fn emit_cs_restore(&mut self, live_locals: &[u32], spill_words: &[Word]) {
        self.emit_cs_frame(None, live_locals, spill_words);
    }
}
