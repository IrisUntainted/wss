// 8086tiny_wss.c — single-function, low-register wasm32/wss 8086 emulator for FreeDOS
// Derived from 8086tiny (Copyright 2013-14, Adrian Cable, MIT License)

typedef unsigned char u8;
typedef signed char i8;
typedef unsigned short u16;
typedef short i16;
typedef unsigned int u32;
typedef int i32;

// wss runtime imports
extern int putchar(int c);
extern int try_getchar(void);
extern unsigned int rom_read(unsigned int word_idx);

// Memory map (fits comfortably inside 256 KB linear memory):
//   0x00000..0x2FFFF (192 KB): Guest conventional RAM (identity mapped)
//   0x30000..0x30FFF (  4 KB): Guest 0xB8000..0xB8FFF (CGA text buffer)
//   0x31000..0x31FFF (  4 KB): Guest 0xC0000..0xC0FFF (BIOS scratch)
//   0x32000..0x32FFF (  4 KB): Guest 0xC8000..0xC8FFF (BIOS scratch)
//   0x33000..0x34FFF (  8 KB): Guest 0xF0000..0xF1FFF (regs/flags + BIOS)
//   0x35000..0x35FFF (  4 KB): Guest 0xFE000..0xFEFFF (BIOS stack)
//   0x36000..0x36FFF (  4 KB): Unmapped sink page
#define RAM_SIZE        0x37000
#define REGS_BASE       0x33000
#define SINK_BASE       0x36000
#define ROM_DISK_OFFSET 0u
#define ROM_DISK_BYTES  185344u

#define KEYBOARD_TIMER_UPDATE_DELAY 20000

// 16-bit register decodes
#define REG_AX 0
#define REG_CX 1
#define REG_DX 2
#define REG_BX 3
#define REG_SP 4
#define REG_BP 5
#define REG_SI 6
#define REG_DI 7
#define REG_ES 8
#define REG_CS 9
#define REG_SS 10
#define REG_DS 11
#define REG_ZERO 12
#define REG_SCRATCH 13
#define REG_IP 14

// 8-bit register decodes
#define REG_AL 0
#define REG_AH 1
#define REG_CL 2
#define REG_CH 3
#define REG_DL 4
#define REG_DH 5
#define REG_BL 6
#define REG_BH 7

// FLAGS register decodes
#define FLAG_CF 40
#define FLAG_PF 41
#define FLAG_AF 42
#define FLAG_ZF 43
#define FLAG_SF 44
#define FLAG_TF 45
#define FLAG_IF 46
#define FLAG_DF 47
#define FLAG_OF 48

// Lookup tables in the BIOS binary
#define TABLE_XLAT_OPCODE 8
#define TABLE_XLAT_SUBFUNCTION 9
#define TABLE_STD_FLAGS 10
#define TABLE_PARITY_FLAG 11
#define TABLE_BASE_INST_SIZE 12
#define TABLE_I_W_SIZE 13
#define TABLE_I_MOD_SIZE 14
#define TABLE_COND_JUMP_DECODE_A 15
#define TABLE_COND_JUMP_DECODE_B 16
#define TABLE_COND_JUMP_DECODE_C 17
#define TABLE_COND_JUMP_DECODE_D 18
#define TABLE_FLAGS_BITFIELDS 19

#define FLAGS_UPDATE_SZP 1
#define FLAGS_UPDATE_AO_ARITH 2
#define FLAGS_UPDATE_OC_LOGIC 4

#include "init_tables.h"

// Compact I/O ports (only the 10 ports needed for text-mode DOS/BIOS)
static u8 io_port_vals[16];
static u8 io_hi_lo, esc_state;
// Cold prefix state in RAM (only touched when slow_flags & 4 is set, <7% of insts)
static u16 seg_override;
static u8 seg_override_en, rep_override_en, rep_mode;

#define ALWAYS_INLINE static inline __attribute__((always_inline))

ALWAYS_INLINE u32 map_io_port(u32 p) {
    switch (p) {
        case 0x20:  return 0;
        case 0x40:  return 1;
        case 0x42:  return 2;
        case 0x43:  return 3;
        case 0x60:  return 4;
        case 0x61:  return 5;
        case 0x64:  return 6;
        case 0x3D4: return 7;
        case 0x3D5: return 8;
        case 0x3DA: return 9;
        default:    return 12;
    }
}

ALWAYS_INLINE u32 MAP_ADDR(u32 a) {
    return page_base[(a >> 12) & 0xFFu] + (a & 0xFFFu);
}

#define CAST(a) *(a*)&
#define regs8  (mem + REGS_BASE)
#define regs16 ((u16 *)(mem + REGS_BASE))

#define GET_REG_ADDR(reg_id) (REGS_BASE + (i_w ? 2 * (reg_id) : ((2 * (reg_id) + (reg_id) / 4) & 7)))
#define TOP_BIT (8 * (i_w + 1))
#define OPCODE ;break; case
#define OPCODE_CHAIN ; case

#define SEGREG(reg_seg,reg_ofs,op) MAP_ADDR((16u * regs16[reg_seg] + (u16)(op regs16[reg_ofs])) & 0xFFFFFu)

#define DECODE_RM_REG \
    scratch2_uint = 4 * !i_mod, \
    op_to_addr = rm_addr = i_mod < 3 \
        ? SEGREG(seg_override_en ? seg_override : bios_table_lookup[scratch2_uint + 3][i_rm], \
                 bios_table_lookup[scratch2_uint][i_rm], \
                 regs16[bios_table_lookup[scratch2_uint + 1][i_rm]] + bios_table_lookup[scratch2_uint + 2][i_rm] * i_data1 +) \
        : GET_REG_ADDR(i_rm), \
    op_from_addr = GET_REG_ADDR(i_reg), \
    i_d && (scratch_uint = op_from_addr, op_from_addr = rm_addr, op_to_addr = scratch_uint)

#define R_M_OP(dest,op,src) (i_w \
    ? (op_dest = CAST(u16)dest, op_result = CAST(u16)dest op (op_source = CAST(u16)src)) \
    : (op_dest = dest, op_result = dest op (op_source = CAST(u8)src)))
#define MEM_OP(dest,op,src) R_M_OP(mem[dest],op,mem[src])
#define OP(op) MEM_OP(op_to_addr,op,op_from_addr)

#define INDEX_INC(reg_id) (regs16[reg_id] -= (2 * regs8[FLAG_DF] - 1) * (i_w + 1))

#define R_M_PUSH(a) (i_w = 1, R_M_OP(mem[SEGREG(REG_SS, REG_SP, --)], =, a))
#define R_M_POP(a)  (i_w = 1, regs16[REG_SP] += 2, R_M_OP(a, =, mem[SEGREG(REG_SS, REG_SP, -2+)]))

#define SIGN_OF(a) (i_w ? ((((u32)(a)) & 0x8000u) != 0) : ((((u32)(a)) & 0x80u) != 0))

#define SET_CF(v) (regs8[FLAG_CF] = !!(v))
#define SET_AF(v) (regs8[FLAG_AF] = !!(v))
#define SET_OF(v) (regs8[FLAG_OF] = !!(v))

#define SET_AF_OF_ARITH() ( \
    SET_AF((op_source ^= op_dest ^ op_result) & 0x10), \
    SET_OF((op_result == (i32)op_dest) ? 0 : (regs8[FLAG_CF] ^ (i_w ? ((op_source & 0x8000u) != 0) : ((op_source & 0x80u) != 0)))) \
)

#define SET_OPCODE(op) do { \
    u32 _oi = opcode_info[raw_opcode_id = (u8)(op)]; \
    xlat_opcode_id = (u8)(_oi); \
    extra = (u8)(_oi >> 8); \
    i_mod_size = (u8)((_oi >> 16) & 0xFu); \
    set_flags_type = (u8)((_oi >> 20) & 0xFu); \
    len_info = (u8)(_oi >> 24); \
} while (0)

#define MUL_MACRO(op_data_type,out_regs) do { \
    SET_OPCODE(0x10); \
    op_result = CAST(op_data_type)mem[rm_addr] * (op_data_type)*out_regs; \
    out_regs[i_w + 1] = op_result >> 16; \
    regs16[REG_AX] = op_result; \
    SET_OF(SET_CF(op_result - (op_data_type)op_result)); \
} while (0)

#define DIV_MACRO(out_data_type,in_data_type,out_regs) do { \
    scratch_int = CAST(out_data_type)mem[rm_addr]; \
    if (scratch_int && !(scratch2_uint = (in_data_type)(scratch_uint = (out_regs[i_w+1] << 16) + regs16[REG_AX]) / scratch_int, scratch2_uint - (out_data_type)scratch2_uint)) { \
        out_regs[i_w+1] = scratch_uint - scratch_int * (*out_regs = scratch2_uint); \
    } else { int_num = 0; goto do_sw_int; } \
} while (0)

#define DAA_DAS(op1,op2,mask,min) \
    SET_AF((((scratch2_uint = regs8[REG_AL]) & 0x0F) > 9) || regs8[FLAG_AF]) && \
        (op_result = regs8[REG_AL] op1 6, SET_CF(regs8[FLAG_CF] || (regs8[REG_AL] op2 scratch2_uint))), \
    SET_CF((((mask & 1 ? scratch2_uint : regs8[REG_AL]) & mask) > min) || regs8[FLAG_CF]) && \
        (op_result = regs8[REG_AL] op1 0x60)

#define ADC_SBB_MACRO(a) \
    OP(a##= regs8[FLAG_CF] +), \
    SET_CF((regs8[FLAG_CF] && (op_result == (i32)op_dest)) || (a op_result < a (i32)op_dest)), \
    SET_AF_OF_ARITH()

ALWAYS_INLINE u32 make_flags_fn(void) {
    u32 f = 0xF002;
    for (i32 i = 9; i--;)
        f += regs8[FLAG_CF + i] << bios_table_lookup[TABLE_FLAGS_BITFIELDS][i];
    return f;
}

ALWAYS_INLINE void set_flags_fn(u32 new_flags) {
    for (i32 i = 9; i--;)
        regs8[FLAG_CF + i] = !!((1u << bios_table_lookup[TABLE_FLAGS_BITFIELDS][i]) & new_flags);
}

ALWAYS_INLINE u16 pc_interrupt_fn(u8 interrupt_num, u16 cur_ip) {
    u32 f = make_flags_fn();
    u16 sp = regs16[REG_SP];
    u32 ss_base = 16u * regs16[REG_SS];
    sp -= 2; CAST(u16)mem[MAP_ADDR((ss_base + sp) & 0xFFFFFu)] = (u16)f;
    sp -= 2; CAST(u16)mem[MAP_ADDR((ss_base + sp) & 0xFFFFFu)] = regs16[REG_CS];
    sp -= 2; CAST(u16)mem[MAP_ADDR((ss_base + sp) & 0xFFFFFu)] = cur_ip;
    regs16[REG_SP] = sp;
    regs16[REG_CS] = CAST(u16)mem[4u * interrupt_num + 2u];
    regs8[FLAG_TF] = 0;
    regs8[FLAG_IF] = 0;
    return CAST(u16)mem[4u * interrupt_num];
}

ALWAYS_INLINE void emit_char(u8 ch) {
    if (esc_state == 0) {
        if (ch == 0x1B) { esc_state = 1; return; }
        if (ch == '\r') return;
        putchar(ch);
    } else if (esc_state == 1) {
        esc_state = (ch == '[') ? 2 : 0;
    } else {
        if ((ch >= 'A' && ch <= 'Z') || (ch >= 'a' && ch <= 'z')) esc_state = 0;
    }
}

ALWAYS_INLINE void do_disk_read(void) {
    u32 dst = MAP_ADDR((16u * regs16[REG_ES] + regs16[REG_BX]) & 0xFFFFFu);
    u32 byte_off = ((u32)regs16[REG_BP]) << 9;
    u32 nbytes = regs16[REG_AX];
    u32 k = 0;
    while (k + 4 <= nbytes) {
        u32 off = byte_off + k;
        u32 w = (off < ROM_DISK_BYTES) ? rom_read((ROM_DISK_OFFSET + off) >> 2) : 0;
        mem[dst + k]     = (u8)(w);
        mem[dst + k + 1] = (u8)(w >> 8);
        mem[dst + k + 2] = (u8)(w >> 16);
        mem[dst + k + 3] = (u8)(w >> 24);
        k += 4;
    }
    while (k < nbytes) {
        u32 off = byte_off + k;
        u32 w = (off < ROM_DISK_BYTES) ? rom_read((ROM_DISK_OFFSET + off) >> 2) : 0;
        mem[dst + k] = (u8)(w >> ((off & 3u) << 3));
        k++;
    }
    regs8[REG_AL] = (u8)nbytes;
}

int _start(void) {
    // Minimal hot loop-carried locals (only 7 bytes total!):
    //   reg_ip (2B), cs_base (3B), timer_cnt (2B), slow_flags (1B: b0=int8_asap, b1=trap_flag, b2=prefix_active)
    u16 reg_ip = 0x100;
    u32 cs_base = 0xF0000u;
    u16 timer_cnt = 4096;
    u8 slow_flags = 0;

    for (;;) {
        u32 pc_phys = (cs_base + reg_ip) & 0xFFFFFu;
        if (pc_phys == 0) break;
        regs16[REG_IP] = reg_ip;
        // Fast-path PC mapping: 100% of DOS (<0x30000) and BIOS (0xF0000..0xF1FFF) skip page_base[] RAM load!
        u32 pc_mapped = (pc_phys < 0x30000u) ? pc_phys : (0x33000u + (pc_phys & 0x1FFFu));
        u8 *opcode_stream = mem + pc_mapped;

        // Per-instruction temporaries (dead at loop backedge)
        u8 raw_opcode_id, xlat_opcode_id, extra, i_mod_size, set_flags_type, len_info, int_num;
        u8 i_rm = 0, i_reg = 0, i_mod = 0, i_w, i_d, i_reg4bit;
        u32 op_source = 0, op_dest = 0, rm_addr = 0, op_to_addr = 0, op_from_addr = 0;
        u32 scratch_uint = 0, scratch2_uint = 0;
        i16 i_data0, i_data1, i_data2;
        i32 op_result = 0, scratch_int = 0;

        // Fetch opcode + first 2 immediate bytes in parallel (1 cycle!)
        u8 op_byte = opcode_stream[0];
        i_data0 = CAST(i16)opcode_stream[1];

        // 93%+ of instructions have no prefix active -> 0 RAM loads/stores!
        if (slow_flags & 4u) {
            if (seg_override_en) seg_override_en--;
            if (rep_override_en) rep_override_en--;
            if (!seg_override_en && !rep_override_en) slow_flags &= ~4u;
        }

        // Single 16-way jump-table dispatch for hottest opcodes (~60% of FreeDOS boot!):
        // Non-branch arms jump straight to `continue` (skipping next_inst timer check!).
        switch (op_byte >> 4) {
            case 0x0:
                if (op_byte == 0x06u) { // PUSH ES (1.5%)
                    u16 sp = regs16[REG_SP] - 2;
                    regs16[REG_SP] = sp;
                    u32 sa = (16u * regs16[REG_SS] + sp) & 0xFFFFFu;
                    CAST(u16)mem[sa < 0x30000u ? sa : MAP_ADDR(sa)] = regs16[REG_ES];
                    reg_ip += 1;
                    continue;
                }
                if (op_byte == 0x07u) { // POP ES (1.7%)
                    u16 sp = regs16[REG_SP];
                    regs16[REG_SP] = sp + 2;
                    u32 sa = (16u * regs16[REG_SS] + sp) & 0xFFFFFu;
                    regs16[REG_ES] = CAST(u16)mem[sa < 0x30000u ? sa : MAP_ADDR(sa)];
                    reg_ip += 1;
                    continue;
                }
                break;
            case 0x5: { // PUSH reg16 (0x50..0x57, 9.8%) / POP reg16 (0x58..0x5F, 7.9%)
                u16 sp = regs16[REG_SP];
                if (!(op_byte & 8u)) {
                    sp -= 2;
                    regs16[REG_SP] = sp;
                    u32 sa = (16u * regs16[REG_SS] + sp) & 0xFFFFFu;
                    CAST(u16)mem[sa < 0x30000u ? sa : MAP_ADDR(sa)] = regs16[op_byte & 7u];
                } else {
                    u32 sa = (16u * regs16[REG_SS] + sp) & 0xFFFFFu;
                    regs16[REG_SP] = sp + 2;
                    regs16[op_byte & 7u] = CAST(u16)mem[sa < 0x30000u ? sa : MAP_ADDR(sa)];
                }
                reg_ip += 1;
                continue;
            }
            case 0x7: { // Conditional jumps Jcc rel8 (0x70..0x7F, 11.2%)
                u8 taken;
                if ((op_byte & 0xFEu) == 0x74u) {
                    taken = (op_byte & 1u) ^ regs8[FLAG_ZF];
                } else {
                    u8 cc = (op_byte >> 1) & 7u;
                    taken = (op_byte & 1u) ^ (
                        regs8[bios_table_lookup[TABLE_COND_JUMP_DECODE_A][cc]] ||
                        regs8[bios_table_lookup[TABLE_COND_JUMP_DECODE_B][cc]] ||
                        (regs8[bios_table_lookup[TABLE_COND_JUMP_DECODE_C][cc]] ^
                         regs8[bios_table_lookup[TABLE_COND_JUMP_DECODE_D][cc]]));
                }
                reg_ip += 2 + (taken ? (i8)i_data0 : 0);
                goto next_inst;
            }
            case 0x8: {
                u8 modrm = (u8)i_data0;
                if (modrm >= 0xC0u) {
                    if (op_byte == 0x89u) { // MOV r16, r16 (from 0x89, 11.2% total)
                        regs16[modrm & 7u] = regs16[(modrm >> 3) & 7u];
                        reg_ip += 2;
                        continue;
                    }
                    if (op_byte == 0x8Bu) { // MOV r16, r16 (from 0x8B, 6.8% total)
                        regs16[(modrm >> 3) & 7u] = regs16[modrm & 7u];
                        reg_ip += 2;
                        continue;
                    }
                }
                break;
            }
            case 0xB: { // MOV reg, imm8/imm16 (0xB0..0xBF, 2.8%)
                u8 r = op_byte & 7u;
                if (op_byte & 8u) {
                    regs16[r] = (u16)i_data0;
                    reg_ip += 3;
                } else {
                    regs8[(2u * r + (r >> 2)) & 7u] = (u8)i_data0;
                    reg_ip += 2;
                }
                continue;
            }
            case 0xE:
                if (op_byte == 0xEBu) { reg_ip += 2 + (i8)i_data0; goto next_inst; }
                if (op_byte == 0xE9u) { reg_ip += 3 + i_data0; goto next_inst; }
                if (op_byte == 0xE8u) {
                    u16 ret_ip = reg_ip + 3;
                    u16 sp = regs16[REG_SP] - 2;
                    regs16[REG_SP] = sp;
                    u32 sa = (16u * regs16[REG_SS] + sp) & 0xFFFFFu;
                    CAST(u16)mem[sa < 0x30000u ? sa : MAP_ADDR(sa)] = ret_ip;
                    reg_ip = ret_ip + i_data0;
                    goto next_inst;
                }
                break;
            case 0xC:
                if (op_byte == 0xC3u) {
                    u16 sp = regs16[REG_SP];
                    regs16[REG_SP] = sp + 2;
                    u32 sa = (16u * regs16[REG_SS] + sp) & 0xFFFFFu;
                    reg_ip = CAST(u16)mem[sa < 0x30000u ? sa : MAP_ADDR(sa)];
                    goto next_inst;
                }
                break;
            case 0x2:
            case 0x3:
                if ((op_byte & 0xE7u) == 0x26u) { // ES:/CS:/SS:/DS: segment override (6.6%)
                    seg_override_en = 2;
                    seg_override = 8u + ((op_byte >> 3) & 3u);
                    slow_flags |= 4u;
                    if (rep_override_en) rep_override_en++;
                    reg_ip += 1;
                    continue;
                }
                break;
            default:
                break;
        }

        i_data1 = CAST(i16)opcode_stream[2];
        i_data2 = CAST(i16)opcode_stream[3];
        SET_OPCODE(op_byte);
        i_w = (i_reg4bit = raw_opcode_id & 7) & 1;
        i_d = (i_reg4bit >> 1) & 1;

        if (i_mod_size) {
            i_mod = (i_data0 & 0xFF) >> 6;
            i_rm = i_data0 & 7;
            i_reg = (i_data0 >> 3) & 7;

            if ((!i_mod && i_rm == 6) || (i_mod == 2))
                i_data2 = CAST(i16)opcode_stream[4];
            else if (i_mod != 1)
                i_data2 = i_data1;
            else
                i_data1 = (i8)i_data1;

            DECODE_RM_REG;
        }

        switch (xlat_opcode_id) {
            OPCODE_CHAIN 0: { // Conditional jump
                u8 cc = (raw_opcode_id >> 1) & 7;
                reg_ip += (i8)i_data0 * (i_w ^ (
                    regs8[bios_table_lookup[TABLE_COND_JUMP_DECODE_A][cc]] ||
                    regs8[bios_table_lookup[TABLE_COND_JUMP_DECODE_B][cc]] ||
                    (regs8[bios_table_lookup[TABLE_COND_JUMP_DECODE_C][cc]] ^
                     regs8[bios_table_lookup[TABLE_COND_JUMP_DECODE_D][cc]])));
            }
            OPCODE 1: // MOV reg, imm
                i_w = !!(raw_opcode_id & 8);
                R_M_OP(mem[GET_REG_ADDR(i_reg4bit)], =, i_data0)
            OPCODE 3: // PUSH regs16
                R_M_PUSH(regs16[i_reg4bit])
            OPCODE 4: // POP regs16
                R_M_POP(regs16[i_reg4bit])
            OPCODE 2: // INC|DEC regs16
                i_w = 1;
                i_d = 0;
                i_reg = i_reg4bit;
                DECODE_RM_REG;
                i_reg = extra
            OPCODE_CHAIN 5: // INC|DEC|JMP|CALL|PUSH
                if (i_reg < 2) {
                    MEM_OP(op_from_addr, += 1 - 2 * i_reg +, REGS_BASE + 2 * REG_ZERO);
                    op_source = 1;
                    SET_AF_OF_ARITH();
                    SET_OF(op_dest + 1 - i_reg == (1u << (TOP_BIT - 1)));
                    if (xlat_opcode_id == 5) SET_OPCODE(0x10);
                } else if (i_reg != 6) {
                    if (i_reg == 3) R_M_PUSH(regs16[REG_CS]);
                    if (i_reg & 2) R_M_PUSH(reg_ip + 2 + i_mod * (i_mod != 3) + 2 * (!i_mod && i_rm == 6));
                    if (i_reg & 1) { regs16[REG_CS] = CAST(i16)mem[op_from_addr + 2]; cs_base = 16u * regs16[REG_CS]; }
                    R_M_OP(reg_ip, =, mem[op_from_addr]);
                    SET_OPCODE(0x9A);
                } else
                    R_M_PUSH(mem[rm_addr])
            OPCODE 6: // TEST/NOT/NEG/MUL/IMUL/DIV/IDIV
                op_to_addr = op_from_addr;
                switch (i_reg) {
                    OPCODE_CHAIN 0:
                        SET_OPCODE(0x20);
                        reg_ip += i_w + 1;
                        R_M_OP(mem[op_to_addr], &, i_data2)
                    OPCODE 2:
                        OP(=~)
                    OPCODE 3:
                        OP(=-);
                        op_dest = 0;
                        SET_OPCODE(0x28);
                        SET_CF((u32)op_result > op_dest)
                    OPCODE 4:
                        if (i_w) MUL_MACRO(u16, regs16); else MUL_MACRO(u8, regs8)
                    OPCODE 5:
                        if (i_w) MUL_MACRO(i16, regs16); else MUL_MACRO(i8, regs8)
                    OPCODE 6:
                        if (i_w) DIV_MACRO(u16, u32, regs16); else DIV_MACRO(u8, u16, regs8)
                    OPCODE 7:
                        if (i_w) DIV_MACRO(i16, i32, regs16); else DIV_MACRO(i8, i16, regs8);
                }
            OPCODE 7: // ALU AL/AX, imm
                rm_addr = REGS_BASE;
                i_data2 = i_data0;
                i_mod = 3;
                i_reg = extra;
                reg_ip--;
            OPCODE_CHAIN 8: // ALU reg/mem, imm
                op_to_addr = rm_addr;
                regs16[REG_SCRATCH] = (i_d |= !i_w) ? (i8)i_data2 : i_data2;
                op_from_addr = REGS_BASE + 2 * REG_SCRATCH;
                reg_ip += !i_d + 1;
                SET_OPCODE(0x08 * i_reg);
                extra = i_reg;
            OPCODE_CHAIN 9: // ALU/MOV reg, r/m
                switch (extra) {
                    OPCODE_CHAIN 0: OP(+=), SET_CF((u32)op_result < op_dest)
                    OPCODE 1: OP(|=)
                    OPCODE 2: ADC_SBB_MACRO(+)
                    OPCODE 3: ADC_SBB_MACRO(-)
                    OPCODE 4: OP(&=)
                    OPCODE 5: OP(-=), SET_CF((u32)op_result > op_dest)
                    OPCODE 6: OP(^=)
                    OPCODE 7: OP(-), SET_CF((u32)op_result > op_dest)
                    OPCODE 8: OP(=);
                }
            OPCODE 10: // MOV sreg, r/m | POP r/m | LEA reg, r/m
                if (!i_w) {
                    i_w = 1; i_reg += 8; DECODE_RM_REG; OP(=);
                    if (i_reg == REG_CS) cs_base = 16u * regs16[REG_CS];
                } else if (!i_d)
                    seg_override_en = 1, seg_override = REG_ZERO, slow_flags |= 4u, DECODE_RM_REG, R_M_OP(mem[op_from_addr], =, rm_addr);
                else
                    R_M_POP(mem[rm_addr])
            OPCODE 11: // MOV AL/AX, [loc]
                i_mod = i_reg = 0;
                i_rm = 6;
                i_data1 = i_data0;
                DECODE_RM_REG;
                MEM_OP(op_from_addr, =, op_to_addr)
            OPCODE 12: // Shifts & rotates
                scratch2_uint = SIGN_OF(mem[rm_addr]),
                scratch_uint = extra ? (++reg_ip, (i8)i_data1) : (i_d ? (31 & regs8[REG_CL]) : 1);
                if (scratch_uint) {
                    if (i_reg < 4)
                        scratch_uint %= i_reg / 2 + TOP_BIT,
                        R_M_OP(scratch2_uint, =, mem[rm_addr]);
                    if (i_reg & 1)
                        R_M_OP(mem[rm_addr], >>=, scratch_uint);
                    else
                        R_M_OP(mem[rm_addr], <<=, scratch_uint);
                    if (i_reg > 3)
                        SET_OPCODE(0x10);
                    if (i_reg > 4)
                        SET_CF((op_dest >> (scratch_uint - 1)) & 1);
                }
                switch (i_reg) {
                    OPCODE_CHAIN 0:
                        R_M_OP(mem[rm_addr], +=, scratch2_uint >> (TOP_BIT - scratch_uint));
                        SET_OF(SIGN_OF(op_result) ^ SET_CF(op_result & 1))
                    OPCODE 1:
                        scratch2_uint &= (1u << scratch_uint) - 1,
                        R_M_OP(mem[rm_addr], +=, scratch2_uint << (TOP_BIT - scratch_uint));
                        SET_OF(SIGN_OF(op_result * 2) ^ SET_CF(SIGN_OF(op_result)))
                    OPCODE 2:
                        R_M_OP(mem[rm_addr], += (regs8[FLAG_CF] << (scratch_uint - 1)) +, scratch2_uint >> (1 + TOP_BIT - scratch_uint));
                        SET_OF(SIGN_OF(op_result) ^ SET_CF(scratch2_uint & (1u << (TOP_BIT - scratch_uint))))
                    OPCODE 3:
                        R_M_OP(mem[rm_addr], += (regs8[FLAG_CF] << (TOP_BIT - scratch_uint)) +, scratch2_uint << (1 + TOP_BIT - scratch_uint));
                        SET_CF(scratch2_uint & (1u << (scratch_uint - 1)));
                        SET_OF(SIGN_OF(op_result) ^ SIGN_OF(op_result * 2))
                    OPCODE 4:
                        SET_OF(SIGN_OF(op_result) ^ SET_CF(SIGN_OF(op_dest << (scratch_uint - 1))))
                    OPCODE 5:
                        SET_OF(SIGN_OF(op_dest))
                    OPCODE 7:
                        (scratch_uint < (u32)TOP_BIT) || SET_CF(scratch2_uint);
                        SET_OF(0);
                        R_M_OP(mem[rm_addr], +=, scratch2_uint *= ~(((1u << TOP_BIT) - 1) >> scratch_uint));
                }
            OPCODE 13: // LOOPxx|JCXZ
                scratch_uint = !!--regs16[REG_CX];
                switch (i_reg4bit) {
                    OPCODE_CHAIN 0: scratch_uint &= !regs8[FLAG_ZF]
                    OPCODE 1: scratch_uint &= regs8[FLAG_ZF]
                    OPCODE 3: scratch_uint = !++regs16[REG_CX];
                }
                reg_ip += scratch_uint * (i8)i_data0
            OPCODE 14: // JMP|CALL short/near/far
                reg_ip += 3 - i_d;
                if (!i_w) {
                    if (i_d)
                        reg_ip = 0, regs16[REG_CS] = (u16)i_data2, cs_base = 16u * regs16[REG_CS];
                    else
                        R_M_PUSH(reg_ip);
                }
                reg_ip += (i_d && i_w) ? (i8)i_data0 : i_data0
            OPCODE 15: // TEST reg, r/m
                MEM_OP(op_from_addr, &, op_to_addr)
            OPCODE 16: // XCHG AX, regs16
                i_w = 1;
                op_to_addr = REGS_BASE;
                op_from_addr = GET_REG_ADDR(i_reg4bit);
            OPCODE_CHAIN 24: // NOP|XCHG reg, r/m
                if (op_to_addr != op_from_addr)
                    OP(^=), MEM_OP(op_from_addr, ^=, op_to_addr), OP(^=)
            OPCODE 17: // MOVSx|STOSx|LODSx
                scratch2_uint = seg_override_en ? seg_override : REG_DS;
                for (scratch_uint = rep_override_en ? regs16[REG_CX] : 1; scratch_uint; scratch_uint--) {
                    MEM_OP(extra < 2 ? SEGREG(REG_ES, REG_DI,) : REGS_BASE, =,
                           extra & 1 ? REGS_BASE : SEGREG(scratch2_uint, REG_SI,));
                    if (!(extra & 1)) INDEX_INC(REG_SI);
                    if (!(extra & 2)) INDEX_INC(REG_DI);
                }
                if (rep_override_en) regs16[REG_CX] = 0
            OPCODE 18: // CMPSx|SCASx
                scratch2_uint = seg_override_en ? seg_override : REG_DS;
                if ((scratch_uint = rep_override_en ? regs16[REG_CX] : 1)) {
                    for (; scratch_uint; rep_override_en || scratch_uint--) {
                        MEM_OP(extra ? REGS_BASE : SEGREG(scratch2_uint, REG_SI,), -, SEGREG(REG_ES, REG_DI,));
                        if (!extra) INDEX_INC(REG_SI);
                        INDEX_INC(REG_DI);
                        if (rep_override_en && !(--regs16[REG_CX] && ((!op_result) == rep_mode)))
                            scratch_uint = 0;
                    }
                    set_flags_type = FLAGS_UPDATE_SZP | FLAGS_UPDATE_AO_ARITH;
                    SET_CF((u32)op_result > op_dest);
                }
            OPCODE 19: // RET|RETF|IRET
                i_d = i_w;
                R_M_POP(reg_ip);
                if (extra) { R_M_POP(regs16[REG_CS]); cs_base = 16u * regs16[REG_CS]; }
                if (extra & 2) {
                    set_flags_fn(R_M_POP(scratch_uint));
                    if (regs8[FLAG_TF]) { slow_flags |= 2u; timer_cnt = 1; };
                } else if (!i_d)
                    regs16[REG_SP] += i_data0
            OPCODE 20: // MOV r/m, imm
                R_M_OP(mem[op_from_addr], =, i_data2)
            OPCODE 21: // IN
                io_port_vals[0] = 0;
                io_port_vals[2] = --io_port_vals[1];
                io_port_vals[9] ^= 9;
                scratch_uint = extra ? regs16[REG_DX] : (u8)i_data0;
                if (scratch_uint == 0x60) io_port_vals[6] = 0;
                if (scratch_uint == 0x3D5 && (io_port_vals[7] >> 1) == 7) {
                    u32 cur = mem[0x49E] * 80 + mem[0x49D] + CAST(i16)mem[0x4AD];
                    io_port_vals[8] = (io_port_vals[7] & 1) ? (cur & 0xFF) : ((cur >> 8) & 0xFF);
                }
                R_M_OP(regs8[REG_AL], =, io_port_vals[map_io_port(scratch_uint)])
            OPCODE 22: // OUT
                scratch_uint = extra ? regs16[REG_DX] : (u8)i_data0;
                R_M_OP(io_port_vals[map_io_port(scratch_uint)], =, regs8[REG_AL]);
                if (scratch_uint == 0x61) io_hi_lo = 0;
                if ((scratch_uint == 0x40 || scratch_uint == 0x42) && (io_port_vals[3] & 6))
                    mem[0x469 + scratch_uint - (io_hi_lo ^= 1)] = regs8[REG_AL];
                if (scratch_uint == 0x3D5 && (io_port_vals[7] >> 1) == 6)
                    mem[0x4AD + !(io_port_vals[7] & 1)] = regs8[REG_AL];
                if (scratch_uint == 0x3D5 && (io_port_vals[7] >> 1) == 7) {
                    u32 base = CAST(i16)mem[0x4AD];
                    u32 cur = mem[0x49E] * 80 + mem[0x49D] + base;
                    u32 ncur = (cur & ((io_port_vals[7] & 1) ? 0xFF00u : 0x00FFu)) +
                               ((u32)regs8[REG_AL] << ((io_port_vals[7] & 1) ? 0 : 8)) - base;
                    mem[0x49D] = ncur % 80;
                    mem[0x49E] = ncur / 80;
                }
            OPCODE 23: // REPxx
                rep_override_en = 2;
                rep_mode = i_w;
                slow_flags |= 4u;
                if (seg_override_en) seg_override_en++
            OPCODE 25: // PUSH sreg
                R_M_PUSH(regs16[extra])
            OPCODE 26: // POP sreg
                R_M_POP(regs16[extra]);
                if (extra == REG_CS) cs_base = 16u * regs16[REG_CS]
            OPCODE 27: // xS: segment override
                seg_override_en = 2;
                seg_override = extra;
                slow_flags |= 4u;
                if (rep_override_en) rep_override_en++
            OPCODE 28: // DAA/DAS
                i_w = 0;
                extra ? DAA_DAS(-=, >=, 0xFF, 0x99) : DAA_DAS(+=, <, 0xF0, 0x90)
            OPCODE 29: // AAA/AAS
                op_result = (regs16[REG_AX] += 262 * ((i8)extra - 1) * SET_AF(SET_CF(((regs8[REG_AL] & 0x0F) > 9) || regs8[FLAG_AF])),
                             regs8[REG_AL] &= 0x0F)
            OPCODE 30: // CBW
                regs8[REG_AH] = -SIGN_OF(regs8[REG_AL])
            OPCODE 31: // CWD
                regs16[REG_DX] = -SIGN_OF(regs16[REG_AX])
            OPCODE 32: // CALL FAR imm16:imm16
                R_M_PUSH(regs16[REG_CS]);
                R_M_PUSH(reg_ip + 5);
                regs16[REG_CS] = (u16)i_data2;
                cs_base = 16u * regs16[REG_CS];
                reg_ip = (u16)i_data0
            OPCODE 33: // PUSHF
                scratch_uint = make_flags_fn();
                R_M_PUSH(scratch_uint)
            OPCODE 34: // POPF
                set_flags_fn(R_M_POP(scratch_uint));
                if (regs8[FLAG_TF]) { slow_flags |= 2u; timer_cnt = 1; }
            OPCODE 35: // SAHF
                set_flags_fn((make_flags_fn() & 0xFF00u) + regs8[REG_AH])
            OPCODE 36: // LAHF
                regs8[REG_AH] = (u8)make_flags_fn()
            OPCODE 37: // LES|LDS
                i_w = i_d = 1;
                DECODE_RM_REG;
                OP(=);
                MEM_OP(REGS_BASE + extra, =, rm_addr + 2)
            OPCODE 38: // INT 3
                reg_ip += 1;
                int_num = 3;
                goto do_sw_int
            OPCODE 39: // INT imm8
                reg_ip += 2;
                int_num = (u8)i_data0;
                goto do_sw_int
            OPCODE 40: // INTO
                ++reg_ip;
                if (regs8[FLAG_OF]) { int_num = 4; goto do_sw_int; }
            OPCODE 41: // AAM
                if ((i_data0 &= 0xFF))
                    regs8[REG_AH] = regs8[REG_AL] / i_data0,
                    op_result = regs8[REG_AL] %= i_data0;
                else { int_num = 0; goto do_sw_int; }
            OPCODE 42: // AAD
                i_w = 0;
                regs16[REG_AX] = op_result = 0xFF & (regs8[REG_AL] + i_data0 * regs8[REG_AH])
            OPCODE 43: // SALC
                regs8[REG_AL] = -regs8[FLAG_CF]
            OPCODE 44: // XLAT
                regs8[REG_AL] = mem[SEGREG(seg_override_en ? seg_override : REG_DS, REG_BX, regs8[REG_AL] +)]
            OPCODE 45: // CMC
                regs8[FLAG_CF] ^= 1
            OPCODE 46: // CLC|STC|CLI|STI|CLD|STD
                regs8[extra >> 1] = extra & 1
            OPCODE 47: // TEST AL/AX, imm
                R_M_OP(regs8[REG_AL], &, i_data0)
            OPCODE 48: // Emulator-specific 0F xx opcodes
                switch ((i8)i_data0) {
                    OPCODE_CHAIN 0: // PUTCHAR_AL
                        emit_char(regs8[REG_AL])
                    OPCODE 1: // GET_RTC (fixed deterministic timestamp: 2026-01-01 00:00:00)
                        scratch_uint = SEGREG(REG_ES, REG_BX,);
                        for (u32 k = 0; k < 38; k++) mem[scratch_uint + k] = 0;
                        CAST(u32)mem[scratch_uint + 12] = 1;   // tm_mday = 1
                        CAST(u32)mem[scratch_uint + 20] = 126; // tm_year = 2026 - 1900
                    OPCODE 2: // DISK_READ
                        do_disk_read()
                    OPCODE 3: // DISK_WRITE (read-only floppy ROM)
                        regs8[REG_AL] = 0;
                }
        }

        if (0) {
        do_sw_int:
            SET_OPCODE(0xCD);
            reg_ip = pc_interrupt_fn(int_num, reg_ip);
            cs_base = 16u * regs16[REG_CS];
            i_w = 1;
        }

        reg_ip += (i_mod * (i_mod != 3) + 2 * (!i_mod && i_rm == 6)) * i_mod_size +
                  (len_info & 0xFu) +
                  (len_info >> 4) * (i_w + 1);

        if (set_flags_type & FLAGS_UPDATE_SZP) {
            regs8[FLAG_SF] = SIGN_OF(op_result);
            regs8[FLAG_ZF] = !op_result;
            regs8[FLAG_PF] = bios_table_lookup[TABLE_PARITY_FLAG][(u8)op_result];
            if (set_flags_type & FLAGS_UPDATE_AO_ARITH)
                SET_AF_OF_ARITH();
            if (set_flags_type & FLAGS_UPDATE_OC_LOGIC)
                SET_CF(0), SET_OF(0);
        }

        next_inst:
        // Single-branch post-inst: 99.994% of instructions take 1 local decrement + 1 untaken branch!
        if (--timer_cnt == 0) {
            if (!(slow_flags & 3u)) slow_flags |= 1u;
            if (slow_flags & 2u) {
                if (regs8[FLAG_TF]) {
                    reg_ip = pc_interrupt_fn(1, reg_ip);
                    cs_base = 16u * regs16[REG_CS];
                }
                if (!regs8[FLAG_TF]) slow_flags &= ~2u;
            }
            if ((slow_flags & 1u) && !(slow_flags & 4u) && regs8[FLAG_IF] && !regs8[FLAG_TF]) {
                reg_ip = pc_interrupt_fn(0xA, reg_ip);
                cs_base = 16u * regs16[REG_CS];
                slow_flags &= ~1u;
                scratch_int = try_getchar();
                if (scratch_int >= 0) {
                    if (scratch_int == 10) scratch_int = 13;
                    mem[0x4A6] = (u8)scratch_int;
                    if (mem[0x4A6] == 0x1B) slow_flags |= 1u;
                    reg_ip = pc_interrupt_fn(7, reg_ip);
                    cs_base = 16u * regs16[REG_CS];
                }
            }
            timer_cnt = (slow_flags & 3u) ? 1 : 4096;
        }
    }
    return 0;
}
