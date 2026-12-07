#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Val8 {
    VReg(u16),
    Imm(u8),
}

impl Val8 {
    pub const fn reg(value: u16) -> Self {
        Self::VReg(value)
    }
    pub const fn imm(value: u8) -> Self {
        Self::Imm(value)
    }
    pub const fn is_imm(self) -> bool {
        matches!(self, Self::Imm(_))
    }
    pub const fn imm_value(self) -> Option<u8> {
        match self {
            Self::Imm(v) => Some(v),
            _ => None,
        }
    }
    pub const fn reg_index(self) -> Option<u16> {
        match self {
            Self::VReg(i) => Some(i),
            _ => None,
        }
    }

    #[track_caller]
    pub fn expect_vreg(self) -> u16 {
        match self {
            Self::VReg(i) => i,
            Self::Imm(v) => panic!("expected vreg, found immediate {v:#04x}"),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Pc(u16);

impl Pc {
    pub const fn new(value: u16) -> Self {
        Self(value)
    }
    pub const fn index(self) -> u16 {
        self.0
    }
}

#[derive(Debug, Clone, Copy, Hash, PartialEq, Eq)]
pub struct Word {
    pub b0: Val8,
    pub b1: Val8,
    pub b2: Val8,
    pub b3: Val8,
}

impl Word {
    pub fn new(b0: Val8, b1: Val8, b2: Val8, b3: Val8) -> Self {
        Self { b0, b1, b2, b3 }
    }
    pub const fn from_u32_imm(value: u32) -> Self {
        let [b0, b1, b2, b3] = value.to_le_bytes();
        Self {
            b0: Val8::imm(b0),
            b1: Val8::imm(b1),
            b2: Val8::imm(b2),
            b3: Val8::imm(b3),
        }
    }

    // Zero-extend a single byte into a Word. b1..b3 are immediate zero, so
    // downstream ops materialize the zeros as literals instead of vreg fills.
    pub const fn narrow(b0: Val8) -> Self {
        Self::with_fill(b0, Val8::imm(0))
    }

    // Build a Word with `b0` as the low byte and a shared `fill` byte
    // replicated into b1..b3. Useful for sign-extension where all high
    // lanes share the same computed fill value.
    pub const fn with_fill(b0: Val8, fill: Val8) -> Self {
        Self {
            b0,
            b1: fill,
            b2: fill,
            b3: fill,
        }
    }
    pub fn bytes(self) -> [Val8; 4] {
        [self.b0, self.b1, self.b2, self.b3]
    }
    pub fn byte(self, lane: u8) -> Val8 {
        self.bytes()[usize::from(lane)]
    }
    pub fn uses_through_lane(self, lane: u8) -> Vec<Val8> {
        vregs(&self.bytes()[..(usize::from(lane) + 1).min(4)])
    }
    /// Value of bytes `0..=lane` when they are all immediates.
    pub fn imm_prefix(self, lane: u8) -> Option<u32> {
        self.bytes()[..(usize::from(lane) + 1).min(4)]
            .iter()
            .enumerate()
            .try_fold(0u32, |acc, (idx, byte)| {
                Some(acc | (u32::from(byte.imm_value()?) << (8 * idx)))
            })
    }
    pub fn lo16(self) -> Addr {
        Addr::new(self.b0, self.b1)
    }
    pub fn lo24(self) -> Addr {
        Addr::new24(self.b0, self.b1, self.b2)
    }
}

#[derive(Debug, Clone, Copy, Hash, PartialEq, Eq)]
pub struct ValueWords {
    pub lo: Word,
    pub hi: Option<Word>,
}

impl ValueWords {
    pub const fn one(lo: Word) -> Self {
        Self { lo, hi: None }
    }

    pub const fn two(lo: Word, hi: Word) -> Self {
        Self { lo, hi: Some(hi) }
    }

    pub const fn word_count(self) -> u8 {
        if self.hi.is_some() { 2 } else { 1 }
    }

    pub const fn val_type(self) -> wasmparser::ValType {
        if self.hi.is_some() {
            wasmparser::ValType::I64
        } else {
            wasmparser::ValType::I32
        }
    }

    pub const fn from_i64_imm(value: i64) -> Self {
        let v = value as u64;
        Self::two(
            Word::from_u32_imm(v as u32),
            Word::from_u32_imm((v >> 32) as u32),
        )
    }

    fn words(self) -> impl Iterator<Item = Word> {
        std::iter::once(self.lo).chain(self.hi)
    }
}

#[derive(Debug, Clone, Copy, Hash, PartialEq, Eq)]
pub struct Addr {
    pub lo: Val8,
    pub hi: Val8,
    pub b2: Val8,
}

impl Addr {
    pub fn new(lo: Val8, hi: Val8) -> Self {
        Self {
            lo,
            hi,
            b2: Val8::imm(0),
        }
    }

    pub fn new24(lo: Val8, hi: Val8, b2: Val8) -> Self {
        Self { lo, hi, b2 }
    }

    pub fn uses(self) -> Vec<Val8> {
        vregs(&[self.lo, self.hi, self.b2])
    }

    /// The address when all address bytes are immediates.
    pub fn imm_value(self) -> Option<u32> {
        Some(
            u32::from(self.lo.imm_value()?)
                + 256 * u32::from(self.hi.imm_value()?)
                + 65536 * u32::from(self.b2.imm_value()?),
        )
    }
}

pub const RET_B0: Val8 = Val8::reg(0);
pub const RET_B1: Val8 = Val8::reg(1);
pub const RET_B2: Val8 = Val8::reg(2);
pub const RET_B3: Val8 = Val8::reg(3);
pub const RET_LO: Word = Word {
    b0: RET_B0,
    b1: RET_B1,
    b2: RET_B2,
    b3: RET_B3,
};
pub const RET_B4: Val8 = Val8::reg(4);
pub const RET_B5: Val8 = Val8::reg(5);
pub const RET_B6: Val8 = Val8::reg(6);
pub const RET_B7: Val8 = Val8::reg(7);
pub const RET_HI: Word = Word {
    b0: RET_B4,
    b1: RET_B5,
    b2: RET_B6,
    b3: RET_B7,
};
pub const RET_I64: ValueWords = ValueWords::two(RET_LO, RET_HI);

pub const VREG_START: u16 = 8;

#[repr(u8)]
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum BuiltinId {
    DivU32 = 1,
    RemU32 = 2,
    DivS32 = 3,
    RemS32 = 4,
    Shl32 = 5,
    ShrU32 = 6,
    ShrS32 = 7,
    Rotl32 = 8,
    Rotr32 = 9,
    Clz32 = 10,
    Ctz32 = 11,
    Popcnt32 = 12,
}

impl BuiltinId {
    pub const fn name(self) -> &'static str {
        match self {
            Self::DivU32 => "builtin.div_u32",
            Self::RemU32 => "builtin.rem_u32",
            Self::DivS32 => "builtin.div_s32",
            Self::RemS32 => "builtin.rem_s32",
            Self::Shl32 => "builtin.shl_32",
            Self::ShrU32 => "builtin.shr_u32",
            Self::ShrS32 => "builtin.shr_s32",
            Self::Rotl32 => "builtin.rotl_32",
            Self::Rotr32 => "builtin.rotr_32",
            Self::Clz32 => "builtin.clz_32",
            Self::Ctz32 => "builtin.ctz_32",
            Self::Popcnt32 => "builtin.popcnt_32",
        }
    }

    pub const fn coprocessor_opcode(self) -> u8 {
        self as u8
    }
}

/// Reference semantics of [`Inst8Kind::DivRem32ConstByte`]. `denom` is
/// nonzero, and a signed `i32::MIN / -1` (a wasm trap) is never formed.
pub fn divrem32_const_byte(lhs: u32, denom: u32, signed: bool, rem: bool, lane: u8) -> u8 {
    let out = match (signed, rem) {
        (false, false) => lhs / denom,
        (false, true) => lhs % denom,
        (true, false) => (lhs as i32).wrapping_div(denom as i32) as u32,
        (true, true) => (lhs as i32).wrapping_rem(denom as i32) as u32,
    };
    (out >> (8 * u32::from(lane))) as u8
}

/// Reference semantics of [`Inst8Kind::DivRem32Byte`]: `None` for a zero
/// divisor, which traps before the instruction runs. `i32::MIN / -1` wraps.
pub fn divrem32_byte(lhs: u32, rhs: u32, signed: bool, rem: bool, lane: u8) -> Option<u8> {
    (rhs != 0).then(|| divrem32_const_byte(lhs, rhs, signed, rem, lane))
}

/// Upper bound on the unsigned bit pattern of a constant div/rem result.
pub fn divrem32_const_max(denom: u32, signed: bool, rem: bool) -> u32 {
    match (signed, rem) {
        (true, _) => u32::MAX,
        (false, true) => denom - 1,
        (false, false) => u32::MAX / denom,
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Cmp32Op {
    Eq,
    Ne,
    /// `lhs < rhs`
    Lt,
    /// `lhs >= rhs`
    Ge,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum CallTarget {
    Pc(Pc),
    Builtin(BuiltinId),
}

pub const BOOL_NARY_MAX_INPUTS: usize = 16;

#[derive(Debug, Clone, Copy, Hash, PartialEq, Eq)]
pub struct BoolNary8 {
    pub len: u8,
    pub vals: [Val8; BOOL_NARY_MAX_INPUTS],
}

impl BoolNary8 {
    pub fn from_vals(vals: &[Val8]) -> Option<Self> {
        if vals.is_empty() || vals.len() > BOOL_NARY_MAX_INPUTS {
            return None;
        }

        let mut out = Self {
            len: vals.len() as u8,
            vals: [Val8::imm(0); BOOL_NARY_MAX_INPUTS],
        };
        out.vals[..vals.len()].copy_from_slice(vals);
        Some(out)
    }

    pub fn as_slice(&self) -> &[Val8] {
        &self.vals[..usize::from(self.len)]
    }

    pub fn regs(self) -> Vec<Val8> {
        vregs(self.as_slice())
    }

    pub fn map_vals(self, mut f: impl FnMut(Val8) -> Val8) -> Self {
        let mut out = self;
        for val in &mut out.vals[..usize::from(out.len)] {
            *val = f(*val);
        }
        out
    }

    pub fn try_map_vals<E>(self, mut f: impl FnMut(Val8) -> Result<Val8, E>) -> Result<Self, E> {
        let mut out = self;
        for val in &mut out.vals[..usize::from(out.len)] {
            *val = f(*val)?;
        }
        Ok(out)
    }
}

#[derive(Debug, Clone, Hash, PartialEq, Eq)]
pub struct Inst8 {
    pub dst: Option<Val8>,
    pub kind: Inst8Kind,
}

fn vregs(vals: &[Val8]) -> Vec<Val8> {
    vals.iter().copied().filter(|r| !r.is_imm()).collect()
}

fn vregs_from_words(words: impl Iterator<Item = Word>) -> Vec<Val8> {
    words
        .flat_map(Word::bytes)
        .filter(|r| !r.is_imm())
        .collect()
}

fn word_pair_uses(lhs: Word, rhs: Word, lane: u8) -> Vec<Val8> {
    let mut out = lhs.uses_through_lane(lane);
    out.extend(rhs.uses_through_lane(lane));
    out
}

impl Inst8 {
    pub fn with_dst(dst: Val8, kind: Inst8Kind) -> Self {
        Self {
            dst: Some(dst),
            kind,
        }
    }
    pub fn no_dst(kind: Inst8Kind) -> Self {
        Self { dst: None, kind }
    }

    pub fn uses(&self) -> Vec<Val8> {
        match &self.kind {
            Inst8Kind::Getchar { .. }
            | Inst8Kind::RandomByte { .. }
            | Inst8Kind::GlobalGetByte { .. }
            | Inst8Kind::CsLoad { .. }
            | Inst8Kind::CsStorePc { .. }
            | Inst8Kind::CsLoadPc { .. }
            | Inst8Kind::CsAlloc(_)
            | Inst8Kind::CsFree(_)
            | Inst8Kind::ExcFlagGet
            | Inst8Kind::ExcTagGet { .. }
            | Inst8Kind::ExcPayloadGet { .. } => vec![],
            Inst8Kind::Copy(s)
            | Inst8Kind::BoolNot(s)
            | Inst8Kind::Putchar(s)
            | Inst8Kind::GlobalSetByte { val: s, .. }
            | Inst8Kind::CsStore { val: s, .. }
            | Inst8Kind::ExcFlagSet { val: s }
            | Inst8Kind::ExcTagSet { val: s, .. }
            | Inst8Kind::ExcPayloadSet { val: s, .. } => vregs(&[*s]),
            Inst8Kind::PutcharIf { val: l, enable: r }
            | Inst8Kind::Sub(l, r)
            | Inst8Kind::MulLo(l, r)
            | Inst8Kind::MulHi(l, r)
            | Inst8Kind::And8(l, r)
            | Inst8Kind::Or8(l, r)
            | Inst8Kind::Xor8(l, r)
            | Inst8Kind::Eq(l, r)
            | Inst8Kind::Ne(l, r)
            | Inst8Kind::LtU(l, r)
            | Inst8Kind::GeU(l, r) => vregs(&[*l, *r]),
            Inst8Kind::Add32Byte { lhs, rhs, lane }
            | Inst8Kind::Sub32Byte { lhs, rhs, lane }
            | Inst8Kind::Mul32Byte { lhs, rhs, lane } => word_pair_uses(*lhs, *rhs, *lane),
            Inst8Kind::DivRem32ConstByte { lhs, .. } => lhs.uses_through_lane(3),
            Inst8Kind::DivRem32Byte { lhs, rhs, .. }
            | Inst8Kind::Cmp32 { lhs, rhs, .. }
            | Inst8Kind::Sub32Borrow { lhs, rhs } => word_pair_uses(*lhs, *rhs, 3),
            Inst8Kind::BoolAnd(op) | Inst8Kind::BoolOr(op) => op.regs(),
            Inst8Kind::Sel(c, l, r) => vregs(&[*l, *r, *c]),
            Inst8Kind::LoadMem { addr, .. }
            | Inst8Kind::MemInc32 { addr, .. }
            | Inst8Kind::RomReadByte { idx: addr, .. } => addr.uses(),
            Inst8Kind::StoreMem { addr, val, .. } => vregs(&[addr.lo, addr.hi, addr.b2, *val]),
        }
    }
    pub fn defs(&self) -> Vec<Val8> {
        self.dst.into_iter().collect()
    }
}

#[derive(Debug, Clone, Copy, Hash, PartialEq, Eq)]
pub enum Inst8Kind {
    Copy(Val8),

    /// Whole-word comparison producing 0/1, computed as one expression over
    /// the (exact, below 2^32) word values instead of a byte compare chain.
    /// `signed` compares as two's complement.
    Cmp32 {
        op: Cmp32Op,
        lhs: Word,
        rhs: Word,
        signed: bool,
    },
    /// Byte `lane` of the 32-bit product `lhs * rhs`, computed in one
    /// expression (wide intermediates stay inside one `calc()`, exact up to
    /// 2^53; only registered values are rounded).
    Mul32Byte {
        lhs: Word,
        rhs: Word,
        lane: u8,
    },
    /// Byte `lane` of `lhs / denom` (or `lhs % denom` when `rem`) for a
    /// constant nonzero `denom`, with wasm `div`/`rem` semantics (`signed`
    /// truncates toward zero). One exact expression over the word value
    /// instead of a call into the unrolled division helper.
    DivRem32ConstByte {
        lhs: Word,
        denom: u32,
        signed: bool,
        rem: bool,
        lane: u8,
    },
    /// Byte `lane` of `lhs / rhs` (or `lhs % rhs` when `rem`) for a divisor
    /// known nonzero at run time (a zero check precedes it), with wasm
    /// `div`/`rem` semantics. Like [`Inst8Kind::DivRem32ConstByte`], one
    /// exact expression over the word values.
    DivRem32Byte {
        lhs: Word,
        rhs: Word,
        signed: bool,
        rem: bool,
        lane: u8,
    },
    Add32Byte {
        lhs: Word,
        rhs: Word,
        lane: u8,
    },
    Sub32Byte {
        lhs: Word,
        rhs: Word,
        lane: u8,
    },
    Sub32Borrow {
        lhs: Word,
        rhs: Word,
    },
    Sub(Val8, Val8), // (l - r) & 0xff

    MulLo(Val8, Val8), // (l * r) & 0xff
    MulHi(Val8, Val8), // (l * r) >> 8

    And8(Val8, Val8),
    Or8(Val8, Val8),
    Xor8(Val8, Val8),

    Eq(Val8, Val8),
    Ne(Val8, Val8),
    LtU(Val8, Val8),
    GeU(Val8, Val8),

    BoolAnd(BoolNary8),
    BoolOr(BoolNary8),
    BoolNot(Val8),

    Sel(Val8, Val8, Val8), // cond ? if_true : if_false

    GlobalGetByte {
        global_idx: u32,
        lane: u8,
    },
    GlobalSetByte {
        global_idx: u32,
        lane: u8,
        val: Val8,
    },

    LoadMem {
        base: u32,
        addr: Addr,
        lane: u8,
    },
    StoreMem {
        base: u32,
        addr: Addr,
        lane: u8,
        val: Val8,
    },
    /// Fused `load32; add32 delta; store32` of bytes `base..base + 4` of
    /// `addr`: the new value is computed from the memory cells themselves,
    /// so no load lookup or intermediate registers are needed.
    MemInc32 {
        base: u32,
        addr: Addr,
        delta: u32,
    },

    /// Read byte `lane` (0..4) of 32-bit ROM word `idx` from the CSS ROM LUT.
    RomReadByte {
        idx: Addr,
        lane: u8,
    },
    /// Key read: the held key's byte. When none is held, a blocking read
    /// stalls the cycle; a non-blocking one yields 0xff.
    Getchar {
        blocking: bool,
    },
    Putchar(Val8),
    /// Append `val` to the framebuffer only when `enable` is non-zero.
    /// Created by opt8 when speculatively hoisting a one-putchar arm of a
    /// conditional branch into its predecessor.
    PutcharIf {
        val: Val8,
        enable: Val8,
    },
    /// Read one byte lane from the animation-driven rand device.
    RandomByte {
        lane: u8,
    },

    // ─── Call stack (flat CSS memory with --cs_sp pointer) ──────────────
    //
    // Each call stack slot is a 16-bit CSS property (`--cs{N}`).
    // `cs_sp` counts slots, not bytes.
    //
    // Frame layout pushed by the caller before a call (N = num_locals):
    //   cs[cs_sp + 0]          = saved_local_0.b0 | (saved_local_0.b1 << 8)
    //   cs[cs_sp + 1]          = saved_local_0.b2 | (saved_local_0.b3 << 8)
    //   ...
    //   cs[cs_sp + 2*N - 1]    = saved_local_{N-1}.b2 | (saved_local_{N-1}.b3 << 8)
    //   cs[cs_sp + 2*N]        = RA  (continuation Pc, fits in one 16-bit slot)
    //
    // RA is at the top so the callee can pop it with CsFree(1) +
    // CsLoadPc(0) regardless of the caller's local count.
    //
    // CsAlloc advances cs_sp by 2*N + 1 (full frame in slots).
    // On return: callee CsFree(1) pops RA, caller CsFree(2*N) pops locals.
    /// Store an 8-bit VReg value to a byte lane in the call stack frame.
    /// `offset` is byte-addressed from the current `cs_sp` base:
    /// cell = cs_sp + floor(offset / 2), lane = offset % 2.
    CsStore {
        offset: u16,
        val: Val8,
    },
    /// Load an 8-bit value from a byte lane in the current call stack frame.
    /// `offset` uses the same byte-addressed mapping as CsStore.
    CsLoad {
        offset: u16,
    },
    /// Store a 16-bit Pc to call stack slot cs[cs_sp + offset] (one slot).
    /// `offset` is slot-indexed.
    CsStorePc {
        offset: u16,
        val: Pc,
    },
    /// Load a 16-bit Pc from call stack slot cs[cs_sp + offset] (one slot).
    /// `offset` is slot-indexed.
    /// Used by Return to load the RA. Result is used by the terminator, not
    /// stored in a VReg — the emitter reads this to know where to jump.
    CsLoadPc {
        offset: u16,
    },
    /// Advance cs_sp by `size` slots (after storing a frame).
    CsAlloc(u16),
    /// Retreat cs_sp by `size` slots (before loading a frame).
    CsFree(u16),

    // ─── Exception handling state ───────────────────────────────────────
    //
    // Exception state uses dedicated channels:
    //   - a single-byte flag (0 = clear, 1 = pending)
    //   - a four-byte tag index (lanes 0..=3)
    //   - an optional four-byte payload word (lanes 0..=3) for single-i32 tags
    // These live in dedicated CSS properties that are independent of user
    // globals, so they do not collide with module global indices.
    /// Write the exception flag byte.
    ExcFlagSet {
        val: Val8,
    },
    /// Read the exception flag byte.
    ExcFlagGet,
    /// Write one byte lane of the exception tag index.
    ExcTagSet {
        lane: u8,
        val: Val8,
    },
    /// Read one byte lane of the exception tag index.
    ExcTagGet {
        lane: u8,
    },
    /// Write one byte lane of the exception payload word.
    ExcPayloadSet {
        lane: u8,
        val: Val8,
    },
    /// Read one byte lane of the exception payload word.
    ExcPayloadGet {
        lane: u8,
    },
}

#[derive(Debug, Clone, Hash, PartialEq, Eq)]
pub enum Terminator8 {
    Goto(Pc),
    Branch {
        cond: Val8,
        if_true: Pc,
        if_false: Pc,
    },
    Switch {
        index: Val8,
        targets: Vec<Pc>,
        default: Pc,
    },

    /// Call another function.
    ///
    /// The caller is responsible for saving/restoring its own locals using
    /// explicit CsStore/CsLoad/CsAlloc/CsFree instructions around this
    /// terminator.
    ///
    /// Emitter expands CallSetup to:
    ///   1. Copy `args` → `callee_arg_vregs` (parallel, equal-length).
    ///   2. Jump to `callee_entry`, or evaluate a builtin operation.
    ///
    /// The RA (`cont`) is saved by the caller as part of its call
    /// stack frame (via CsStore before CsAlloc), and loaded by the callee's
    /// Return terminator (via CsLoad after CsFree).
    CallSetup {
        callee_entry: CallTarget,
        cont: Pc,
        args: Vec<Word>,
        callee_arg_vregs: Vec<Word>,
    },

    /// Non-main return: copy `val` to RET, load RA from the call stack
    /// (via CsFree + CsLoadPc emitted before this terminator), jump to it.
    Return {
        val: Option<ValueWords>,
    },
    /// Main exit: halt the CSS clock.
    Exit {
        val: Option<ValueWords>,
    },

    Trap(TrapCode),
}

impl Terminator8 {
    pub fn uses(&self) -> Vec<Val8> {
        match self {
            Self::Goto(_) | Self::Trap(_) => vec![],
            Self::Branch { cond: r, .. } | Self::Switch { index: r, .. } => vregs(&[*r]),
            Self::CallSetup { args, .. } => vregs_from_words(args.iter().copied()),
            Self::Return { val } | Self::Exit { val } => {
                val.map_or_else(Vec::new, |v| vregs_from_words(v.words()))
            }
        }
    }

    pub fn defs(&self) -> Vec<Val8> {
        match self {
            Self::CallSetup {
                callee_arg_vregs, ..
            } => RET_I64
                .words()
                .chain(callee_arg_vregs.iter().copied())
                .flat_map(Word::bytes)
                .collect(),
            _ => vec![],
        }
    }

    pub fn successors(&self) -> Vec<Pc> {
        match self {
            Self::Goto(pc) | Self::CallSetup { cont: pc, .. } => vec![*pc],
            Self::Branch {
                if_true, if_false, ..
            } => vec![*if_true, *if_false],
            Self::Switch {
                targets, default, ..
            } => targets
                .iter()
                .copied()
                .chain(std::iter::once(*default))
                .collect(),
            Self::Return { .. } | Self::Exit { .. } | Self::Trap(_) => vec![],
        }
    }
}

#[derive(Debug, Clone, Copy, Hash, PartialEq, Eq)]
pub enum TrapCode {
    UncaughtException = -6,
    CallstackOverflow = -5,
    Exited = -1,
    Unreachable = -2,
    InvalidMemoryAccess = -3,
    DivisionByZero = -4,
}

impl TrapCode {
    pub const TERMINAL: [Self; 6] = [
        Self::Exited,
        Self::Unreachable,
        Self::InvalidMemoryAccess,
        Self::DivisionByZero,
        Self::CallstackOverflow,
        Self::UncaughtException,
    ];

    pub const fn pc(self) -> i32 {
        self as i32
    }

    pub const fn screen_label(self) -> Option<&'static str> {
        match self {
            Self::Exited => None,
            Self::Unreachable => Some("Trap: unreachable"),
            Self::InvalidMemoryAccess => Some("Trap: invalid memory access"),
            Self::DivisionByZero => Some("Trap: division by zero"),
            Self::CallstackOverflow => Some("Trap: callstack overflow"),
            Self::UncaughtException => Some("Trap: uncaught exception"),
        }
    }
}

#[derive(Debug, Clone, Hash, PartialEq, Eq)]
pub struct BasicBlock8 {
    pub id: Pc,
    pub insts: Vec<Inst8>,
    pub terminator: Terminator8,
}

#[derive(Clone)]
pub struct Cycle {
    pub pc: Pc,
    pub ops: Vec<Inst8>,
    pub terminator: Terminator8,
}

#[derive(Clone)]
pub struct Ir8Program {
    pub entry_func: u32,
    pub num_vregs: u16,
    pub func_blocks: Vec<Vec<BasicBlock8>>,
    pub func_entries: Vec<Pc>,     // set by lower8
    pub func_num_locals: Vec<u32>, // includes parameters
    pub cycles: Vec<Cycle>,
    pub memory_end: u32,
    pub init_bytes: Vec<u8>,
    pub global_init: Vec<u32>,
}

impl Ir8Program {
    /// Byte `lane` of global `global_idx`'s initial value.
    pub fn global_init_byte(&self, global_idx: u32, lane: u8) -> u32 {
        let init = self
            .global_init
            .get(global_idx as usize)
            .copied()
            .unwrap_or(0);
        (init >> (8 * u32::from(lane))) & 0xff
    }
}
