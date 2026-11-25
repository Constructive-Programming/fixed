# Compilation targets

Fixed emits LLVM IR with no target triple, so one program builds for any target the toolchain's
LLVM supports. `fixed ship` picks the target: the host by default, or any triple with
`--target`. WebAssembly through WASI is built and run by the test suite.

## What the IR assumes

- A value travels in one 64-bit slot, on 32-bit targets too (`spec/compilation_model.md` Rule
  CM3.3). A data cell therefore has the same layout everywhere: a 16-byte header, then one 8-byte
  slot per field.
- Code pointers are not slots. A closure's payload slot 0 points to a static pair of `ptr`-wide
  entries (the exclusive entry, then the shared one), slot 1 is reserved, and captures start at
  slot 2; a capability table is an array of such pairs (`spec/memory_management.md` Rules PR3.1
  and PR5.6).
- The runtime walks a cell's references with the fixed 8-byte slot stride, so the reference map
  means the same thing on every target (`slot_at` in `fixed_rt.c`).
- Everything else the emitter uses is portable: opaque pointers, scalar integers and floats,
  `ptrtoint`/`inttoptr`, `getelementptr`, `phi`, `switch`, globals and calls. No inline assembly,
  target intrinsics, vector types or address spaces.

The slot design costs four unused bytes in every reference field on a 32-bit target, accepted in
`docs/decisions/P2-baseline-and-clones.md`; code pointers do not pay it.

## Native

```sh
fixed ship hello.fixed -o hello
```

`clang` compiles `hello.ll` and the runtime's bitcode together (`-mlink-bitcode-file`), so the
runtime's fast paths inline into the program. `--stats` builds the counters in.

## WebAssembly and WASI

```sh
WASI_SDK_PATH=/opt/wasi-sdk fixed ship hello.fixed -o hello.wasm --target=wasm32-wasip1
wasmtime hello.wasm          # or Node's node:wasi
```

- The triple goes to both clang runs, and the runtime is compiled for the same target, so the
  bitcode link produces one module.
- A WASI build needs a sysroot. `WASI_SDK_PATH` gives both the sysroot (`share/wasi-sysroot`) and
  the clang (`bin/clang`); `--sysroot=<dir>` and `--clang=<path>` override them, and
  `WASI_SYSROOT` gives the sysroot alone. A missing sysroot is `error[B004]`.
- The runtime's peak-memory figure is the size of the linear memory; WASI exposes no resident set.
- `wasm32-unknown-unknown` (a browser module without WASI) has no libc, so it needs a shim for the
  WASI imports or a freestanding runtime; it is not a `ship` target yet.

## Tested targets

`WasmSuite` builds and runs examples `01`, `03`, `04` and `05` for `wasm32-wasip1` under
`wasmtime` or Node and compares their golden output; it is skipped when no wasi-sdk and runner are
configured. The native suites run on the host. The emitted IR also compiles to objects for
`x86-64`, `i386`, `aarch64`, `riscv64`, `s390x`, `ppc64`, `wasm32` and `wasm64`; only the host and
`wasm32-wasip1` are executed by the test suite.

16-bit targets (`avr`, `msp430`) and GPU/BPF targets are out of scope: the 64-bit slot and the
16-byte cell header do not fit the first, and there is no host libc or runtime model for the
second.
