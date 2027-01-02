# Compilation targets

Fixed emits LLVM IR with no target triple, so one program builds for any target the toolchain's
LLVM supports. `fixed ship` picks the target: the host by default, or any triple with
`--target`. WebAssembly through WASI is built and run by the test suite; an AMD GPU through HIP
is built, with device tests that are off by default (see [Tested targets](#tested-targets)).

## The processor

A native build runs on every processor of its architecture. `--cpu=<name>` lets it use the
instructions of a newer one, the runtime included:

```sh
fixed ship scan.fixed -o scan --cpu=x86-64-v3   # AVX2, x86 processors since about 2013
fixed ship scan.fixed -o scan --cpu=native      # the processor of this machine
```

- The names are those of `clang`: `-march` on x86, `-mcpu` elsewhere (`clang --print-supported-cpus`).
  An unknown name is `error[B004]`.
- The program stops with an illegal instruction on a processor that lacks what `--cpu` names.
- A product and a sum are never fused into one rounding, so a program prints the same digits with
  every `--cpu`.
- `--dev` compiles the program without optimisation, for every target but a GPU, where it is
  `error[B004]`.
- With `--target`, the name is one of the target's processors. A GPU target takes `--gpu-arch`, and
  `--cpu` is `error[B004]` there.

What it gains depends on the program, so measure it. The
[imaging kernels](../benchmarks.md#imaging-kernels), in million user cycles on a Ryzen AI MAX+ 395
(least of 5 interleaved runs, 2026-12-24):

| Program | default | `x86-64-v3` | `native` |
|---|---:|---:|---:|
| `components` | 116 | 113 | 116 |
| `filter_chain` | 57 | 69 | 54 |
| `lodopab_fbp` | 2281 | 2200 | 1726 |
| `median_filter` | 339 | 352 | 361 |
| `phantom_cone` | 976 | 895 | 715 |
| `phantom_fbp` | 833 | 784 | 553 |
| `sirt` | 1141 | 1074 | 770 |
| `walnut_fdk` | 5917 | 5721 | 5108 |

## What the IR assumes

- A value of one word travels in one 64-bit slot, on 32-bit targets too
  (`spec/compilation_model.md` Rule CM3.3); a value of up to eight words is its words or their
  address (Rule CM3.9). A data cell therefore has the same layout everywhere: a 16-byte header,
  then the 8-byte words of its fields.
- A pointer in a slot is its address zero-extended to 64 bits: emitted code stores it with
  `ptrtoint` to `i64`, both runtimes as a 64-bit integer, so a slot's upper half is zero on a 32-bit
  target. Emitted code reads a pointer back by a pointer-width load of the slot's low bytes, right
  on the little-endian targets supported here; a big-endian 32-bit target would need an explicit
  64-bit load.
- A closure has no code pointer: it is a cell of its captures, whose tag says which closure it is,
  and a call branches on the tag, between the closures that can reach it
  (`spec/memory_management.md` Rule PR5.6.a). In a package the tag
  is a symbol, `fx.tag.<closure>`, and a call goes to `fx.fn.<kinds>`; `fixed link` gives the tags
  numbers and writes these functions once, in a module of their own (`spec/compilation_model.md` Rule CM8.8.a). A capability table is an array of `ptr` pairs. A value witness is the record
  `{i64, ptr, ptr, ptr, i64, ptr, [6 x i64]}` (`kind`, `dup`, `drop`, `copy`, `width`, the printer
  and the numbers of the size), which the runtime's C struct matches on every target.
- Emitted code reaches a table entry or a witness field by its index, never by a byte offset, so
  the target's layout of `ptr` decides where each is. Byte offsets appear only in a cell's header
  and 8-byte slot grid, which are the same on every target.
- The runtime walks a cell's references with the fixed 8-byte slot stride, so the reference map
  means the same thing on every target (`slot_at` in `fixed_rt.c` and `fixed_rt_gpu.cpp`).
- The IR names the runtime's globals it reads (`fx_frame_a`, the witnesses `fx_w_imm1` to
  `fx_w_imm8` and `fx_w_ref`) without an address space. On a GPU the device runtime defines them
  in device address spaces and `llvm-link` casts the IR's references, so the IR is the same text.
- Everything else the emitter uses is portable: opaque pointers, scalar integers and floats,
  `ptrtoint`/`inttoptr`, `getelementptr`, `phi`, `switch`, globals and calls. No inline assembly,
  target intrinsics, vector types or address spaces in the program's IR.

The slot design costs four unused bytes in every reference field on a 32-bit target, accepted in
`docs/decisions/P2-baseline-and-clones.md`. A record or a variant of up to eight slots
is its slots and no cell, with the same words on every target (`spec/compilation_model.md` Rule CM3.9).

## Native

```sh
fixed ship hello.fixed -o hello
```

`clang` compiles the program's IR and the runtime's bitcode together (`-mlink-builtin-bitcode`),
so the runtime's fast paths inline into the program, and only the runtime functions it needs are in it. `--stats` builds the counters in.

## WebAssembly and WASI

```sh
WASI_SDK_PATH=/opt/wasi-sdk fixed ship hello.fixed -o hello.wasm --target=wasm32-wasip1
wasmtime hello.wasm
node examples/wasi.mjs hello.wasm
```

- The triple goes to both clang runs, and the runtime is compiled for the same target, so the
  bitcode link produces one module.
- A WASI build needs a sysroot. `WASI_SDK_PATH` gives both the sysroot (`share/wasi-sysroot`) and
  the clang (`bin/clang`); `--sysroot=<dir>` and `--clang=<path>` override them, and
  `WASI_SYSROOT` gives the sysroot alone. A missing sysroot is `error[B004]`.
- The runtime's peak-memory figure is the size of the linear memory; WASI exposes no resident set.
- `wasm32-unknown-unknown` (a browser module without WASI) has no libc, so it needs a shim for the
  WASI imports or a freestanding runtime; it is not a `ship` target yet.

## Stack depth on WebAssembly

A WebAssembly module's calls run on the engine's stack, not on the stack in linear memory, so the
depth of a non-tail recursion is the runner's limit. Under Node's default (`--stack-size` of about
984 KiB) a non-tail `sum` over a list runs at 9,500 cells and not at 10,000 (Node 24.19; the limit
moves with its version). At 100,000 it runs natively, in the
host's 16 MiB stack (`spec/memory_management.md` Rule MM6.5).

Where the stack ends, the engine throws an error that the module cannot catch. So the module exports
a function for its host, `fixed_stack_overflow`. It writes what the program printed, then
`fixed: stack overflow` on the standard error, and returns the exit status, 102, as in a native build.
[`examples/wasi.mjs`](https://github.com/Constructive-Programming/fixed/blob/main/examples/wasi.mjs) runs a module in Node and calls it:

```js
try {
  status = wasi.start(instance);
} catch (e) {
  if (!(e instanceof RangeError)) throw e;
  status = instance.exports.fixed_stack_overflow();
}
```

- `node --stack-size=<KiB>` sets the size. Raise the system's limit too (`ulimit -s`), or Node itself crashes.
- `wasmtime` calls no such function. It ends the program with its own message, and `-W max-wasm-stack=<bytes>`
  sets the size.

The linker's `-z stack-size` sizes only the stack in linear
memory, which wasm-ld places after the static data and makes 64 KiB by default; the runtime's C
functions use a few dozen bytes of it, inlined into Fixed functions too, and a Fixed recursion
adds nothing to it (the data stack of frame cells is in heap chunks).
The library's own builders and folds run as loops (`spec/memory_management.md` Rule PR7.3), so
only a recursion the program writes meets this limit.

## AMD GPU (amdgcn)

```sh
fixed ship hello.fixed -o hello.gpu --target=amdgcn --gpu-arch=gfx1151
./hello.gpu
```

- The program IR and the device runtime (`runtime/fixed_rt_gpu.cpp`) are compiled to device IR
  with `clang++ -x hip --cuda-device-only -fgpu-rdc`, linked with `llvm-link`, optimised as one
  module by `opt` (`-O2`, so a self tail call runs as a loop), lowered by
  `llc -march=amdgcn -mcpu=<arch>` to an AMDGPU object, and linked into a code object with
  `ld.lld`. A host launcher embeds the code object and is built with `hipcc`.
- `--gpu-arch` names the ISA; without it the first `gfx` target `rocminfo` reports is used.
  `--clang` overrides the device compiler and `--hipcc` the host compiler.
- The program runs as one work item with a 64 MiB arena in device memory and a 64 KiB native
  stack, which bounds a non-tail recursion the program writes to a few thousand frames; a deeper
  one stops with `fixed: stack overflow` and status 102.
  `Console.printLine` and `Console.writeByte` append to a device buffer (64 MiB) that the host writes to standard output
  after the kernel; `Console.readLine` reads standard input, which the host copied to the device.
  Writes keep their order.
- The device runtime (`runtime/fixed_rt_gpu.cpp`) defines every function the host runtime
  exports but those of `std.io.FileSystem`: the device has no file system, and a program that reads or
  writes a file is refused with `error[B004]`. Every other program that builds natively builds here and
  prints the same. Numbers are read
  and shown by the prelude, in Fixed, on every target. A panic prints the output so far, then
  `fixed: panic: arithmetic overflow at <file>:<line>:<column>`, and exits with status 101, as
  natively. `--stats` and checked builds are refused with `error[B004]`.
- What the two runtimes do alike is one file that both include, `runtime/fixed_rt_shared.h`: counts, witnesses
  and the sizes of types, capability tables, failures, strings and arrays. A build writes it beside
  `fixed_rt.c` or `fixed_rt_gpu.cpp`, so the output directory still rebuilds the runtime by hand.
- Parallel lanes (`spec/quantities.md` Rule Q5.13) are built for the CPU only; a build for the GPU
  is one with `--no-parallel` and runs the sequential program, and so does WebAssembly (`docs/plans/parallel-lanes.md`).
- A build needs ROCm (`clang++ -x hip`, `llvm-link`, `opt`, `llc`, `ld.lld`, `hipcc`) and a GPU.

## Tested targets

`WasmSuite` builds and runs examples `01`, `03`, `04` and `05` for `wasm32-wasip1` under
`wasmtime` or Node and compares their golden output. It also builds float parsing, float maths
and conversions, `trim` and `trimAscii`, a `map` and an `unfold` that abort while they build, a
parameterised immediate and a guarded reuse in baseline versions (`--no-specialise`), and a
non-tail recursion 5,000 deep, for both the host and `wasm32-wasip1`, and requires the same exit
code, standard output and standard error from both. A checked build for `wasm32-wasip1` frees a list of strings whose cells reuse the
blocks of a list of large numbers; the checked runtime stops on a reference slot whose upper half
is not zero, so the test fails if a pointer is stored into a slot without zero extension. Each test is skipped, saying what is missing, when no wasi-sdk or runner is
configured; CI installs both and sets `FIXED_REQUIRE_WASM`, under which a missing tool fails.
`bench/programs/run.sh` with `WASM=1` (the default when `WASI_SDK_PATH` names a wasi-sdk) checks
that every benchmark built for `wasm32-wasip1` counts the same allocations, frees, reuses, `dup`s,
`drop`s, witness calls and frame cells as its native build. The native suites run on the host. The emitted IR also compiles to objects for
`x86-64`, `i386`, `aarch64`, `riscv64`, `s390x`, `ppc64`, `wasm32` and `wasm64`; only the host and
`wasm32-wasip1` are executed by the test suite. For `amdgcn`, `GpuSuite` holds device tests that
are off by default (`FIXED_GPU_TESTS=1` enables them) and have passed on a `gfx1151`: they build and run examples `01`, `03`, `04` and `05` against their golden output, and
integer and float parsing, conversions, `f64` show, `writeByte`, `trim` and `trimAscii`, function
values reading current handlers, parameterised immediates and a guarded reuse in baseline
versions, holes that abort part way and total ones, a table built at run time, the overflow and
division panics, the arena limit (status 102, device only) and a non-tail recursion 2,000 deep for
both the host and `amdgcn`, requiring the same exit code, standard output and standard error. Enabled, they skip, saying what is missing, without ROCm or a GPU, and fail
instead under `FIXED_REQUIRE_GPU`; a run that has not ended after 120 s is killed and fails its
test, saying the device did not answer and may still hold the kernel. A kernel that does not end
cannot be stopped from the host and may need a reset of the GPU, so each program runs on the host
first, on the same input. CI does not run them. A test that needs no GPU checks that the device
runtime defines every function the host runtime exports.

16-bit targets (`avr`, `msp430`) and BPF targets are out of scope: the 64-bit slot and the
16-byte cell header do not fit the first, and there is no host libc or runtime model for the
second. GPU is a target (above).
