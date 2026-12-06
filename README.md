# wss

`wss` is an _optimizing_ WebAssembly-to-CSS transpiler and HTML/CSS runtime.

Compiled programs can run in pure HTML and CSS, with optional JavaScript modes for faster clock stepping, arithmetic acceleration, and step-by-step debugging.

## Examples

Prebuilt outputs live in [`examples/`](examples/) and are mirrored online:

- [Hanoi 4 (JS clock)](https://bucket.svc.moe/uploads/wss/hanoi4_js.html)
- [Hanoi 4 (CSS clock)](https://bucket.svc.moe/uploads/wss/hanoi4_nojs.html)
- [Horsle (JS debugger)](https://bucket.svc.moe/uploads/wss/horsle_js_step.html)
- [RPG (JS clock)](https://bucket.svc.moe/uploads/wss/rpg_js.html)
- [Game of Life (JS clock)](https://bucket.svc.moe/uploads/wss/life.html)
- [Game of Life (CSS clock)](https://bucket.svc.moe/uploads/wss/life_nojs.html)
- [MT19937 (JS clock)](https://bucket.svc.moe/uploads/wss/mt19937.html)
- [Quine, WAT (JS clock)](https://bucket.svc.moe/uploads/wss/quine.html)
- [Quine, Rust (JS clock)](https://bucket.svc.moe/uploads/wss/quine_rs.html)
- [`rand()` (JS debugger)](https://bucket.svc.moe/uploads/wss/rand.html)

## Prerequisites

- A Rust toolchain
- A compiler that targets WebAssembly, such as `clang`
- A recent Chromium-based browser to run the generated HTML

## Usage

1. Compile a source file to WebAssembly:

```c
// source.c
extern int putchar(int c);
extern int getchar(void);

int _start(void) {
    putchar('H');
    putchar('e');
    putchar('l');
    putchar('l');
    putchar('o');
    putchar('\n');
    return 0;
}
```

Any compiler targeting WebAssembly works. Export `_start` as the entry point, and optionally import `putchar`, `getchar`, `try_getchar`, or `rand` for console I/O and random numbers. `try_getchar` (`int try_getchar(void)`) is a non-blocking variant of `getchar` that returns the currently held key, or `-1` when no key is pressed.

```sh
clang \
  --target=wasm32 -Os \
  -nostdlib \
  -mno-simd128 \
  -fno-exceptions \
  -mno-bulk-memory \
  -mno-multivalue \
  -Wfloat-conversion \
  -Wl,--gc-sections \
  -Wl,--no-stack-first \
  -Wl,--allow-undefined \
  -Wl,-z,stack-size=512 \
  -Wl,--compress-relocations \
  -Wl,--strip-all \
  -Wl,--global-base=4 \
  -Wl,--export=_start \
  -o a.wasm source.c
```

2. Transpile the WebAssembly module to HTML:

```sh
cargo run --release -- a.wasm -o a.html
```

### CLI options

- `-o, --output <PATH>`: Output HTML path (default: `a.html`).
- `--memory-bytes <N>`: Linear-memory limit in bytes (default: `1024`).
- `--stack-slots <N>`: Call-stack capacity in 16-bit slots (default: `256`).
- `--js-clock`: Drive clock ticks from JavaScript (enabled by default).
- `--no-js-clock`: Drive clock ticks in pure CSS without JavaScript.
- `--js-coprocessor`: Offload 32-bit `div`/`rem` and bitwise builtins to JavaScript. Conflicts with `--no-js-clock`.
- `--js-clock-debugger`: Include the JavaScript debugger popup with speed and single-step controls. Conflicts with `--no-js-clock`.
- `--no-visualizers`: Omit the linear-memory and call-stack visualizers.
- `--no-indicators`: Omit the PC / SP / G0 status panel.
- `--no-memory-trap`: Skip linear-memory bounds checks. Out-of-bounds reads return `0` and out-of-bounds writes are ignored.
- `--no-callstack-trap`: Skip call-stack overflow checks. Out-of-bounds reads return `0` and out-of-bounds writes are ignored.
- `--max-phys-regs <N>`: Maximum physical registers after register allocation, including reserved `r0`-`r3` (default: `256`).
- `--no-embed-compile-command`: Omit the `<!-- compile command: ... -->` and `<!-- seeds: ... -->` header comments from the generated HTML.
- `--dump-ast`, `--dump-ir`, `--dump-ir8`, `--dump-ir8-opt`, `--dump-program`, `--dump-all`: Print intermediate compiler stages to stdout.

### Obfuscation passes

Optional post-scheduling and post-emission rewrites. Every pass below conflicts with `--js-clock-debugger`. Seeded flags accept either a bare flag (random seed) or `--flag=<SEED>` for reproducible builds; active seeds are recorded in a `<!-- seeds: ... -->` comment unless `--no-embed-compile-command` is set.

Program-counter relabeling (mutually exclusive):

- `--randomize-pc[=SEED]`: Shuffle PC labels across `1..=N`.
- `--sparse-pc[=SEED]`: Sample PC labels uniformly from the 16-bit space, hiding the total cycle count.

CSS and script rewrites:

- `--minify-vars[=SEED]`: Rename custom properties to minimal identifiers, sort declarations, shuffle `@property` descriptors, strip comments, and collapse `<style>` whitespace.
- `--split-pc[=SEED]`: Split PC-keyed `if()` chains across `--__{N}` helper properties.
- `--shuffle-arms[=SEED]`: Reorder mutually exclusive `if()` branches in lookup tables.
- `--shuffle-ops[=SEED]`: Reorder operands in commutative CSS expressions (`Sum`, `Product`, `min`/`max`/`hypot`, and `or` chains).
- `--shuffle-at-rules[=SEED]`: Reorder `@property` and `@function` rules.
- `--decoy-fallbacks[=SEED]`: Add unreachable integer fallbacks to `var()` reads of registered `@property` custom properties.
- `--decoy-arms[=SEED]`: Insert unreachable branches into `<integer>` lookup-table `@function` definitions.
- `--minify-js`: Strip comments and collapse whitespace inside `<script>` blocks.

## Testing

Run the unit tests:

```sh
cargo test
```

Run the end-to-end blackbox suite (requires `clang`, `wat2wasm`, and Chrome/Chromium, or `WSS_CHROME` set to the browser binary):

```sh
cargo run --release --manifest-path tests/blackbox-runner/Cargo.toml --
```

When `WSS_BIN` is unset, the blackbox runner rebuilds `target/release/wss` automatically so tests always exercise the current source tree. Test cases run with the JS clock enabled by default unless a case sets `"js_clock": false`.

## Supported features

- **`i32` arithmetic**: `add`, `sub`, `mul`, `div`, `rem`, `and`, `or`, `xor`, `shl`, `shr`, `rotl`, `rotr`, `clz`, `ctz`, `popcnt`, and `eqz`
- **`i32` comparisons**: signed and unsigned `eq`, `ne`, `lt`, `gt`, `le`, and `ge`
- **Partial `i64` integers**: constants, 8/16/32/64-bit loads and stores, locals, globals, function parameters and returns, `add`, `sub`, `and`, `or`, `xor`, `eqz`, `eq`, `ne`, unsigned comparisons, `i32.wrap_i64`, and sign/zero extensions
- **Linear memory**: 8-, 16-, 32-, and 64-bit loads and stores (signed and unsigned), plus `memory.fill` and `memory.copy` lowered to loops
- **Control flow**: `block`, `loop`, `if`/`else`, `br`, `br_if`, `br_table`, `return`, and `unreachable`
- **Calls and tail calls**: `call`, `call_indirect`, `return_call`, and `return_call_indirect`
- **Locals, globals, and `select`**: `local.get`, `local.set`, `local.tee`, `global.get`, `global.set`, and typed or untyped `select`
- **`rand()`**: pseudo-random 32-bit values mixed from coprime CSS keyframe animations
- **Exception handling**: legacy `try`, `catch`, `catch_all`, `delegate`, `throw`, and `rethrow` on tags with no payload or a single `i32` payload (`try_table`, `throw_ref`, non-zero `delegate`/`rethrow` depths, `rethrow` inside `catch_all`, and multi-value or non-`i32` payloads are not supported)

## In progress

- Remaining `i64` arithmetic, shifts, bit-counting operations, and signed comparisons
- Broader exception-handling support

## Out of scope

- **Floating-point (`f32` / `f64`)**
- **SIMD (`v128`)**
- **Threads and atomics**
- **Wasm GC**
- **`memory.grow`**: CSS custom properties must be declared statically, so linear memory cannot grow at runtime without JavaScript

## Credits

This project was inspired by [x86CSS](https://lyra.horse/x86css/).
