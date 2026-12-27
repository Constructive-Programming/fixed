#!/usr/bin/env bash
# Repeats runs of the Lean runtime model against the C runtime: a checked build as the test suite
# uses, a plain one as `fixed ship` uses, and one cell per `malloc` under AddressSanitizer. Then
# against the device runtime, compiled for the host: the device instruction that ends the wave on an error
# becomes a trap, and the stack check, which nothing calls here, reads no stack pointer.
# First the sizes of types (Layouts.lean): the list the compiler's tests read has to be the model's, and both runtimes
# have to compute it.
# CC names the C compiler (clang by default, as the compiler uses), CXX the C++ one.
set -euo pipefail
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
runtime=$PWD/../compiler/src/main/resources/runtime
out=$PWD/.lake/build/conformance
mkdir -p "$out"
lake build conformance layouts
.lake/build/bin/conformance > "$out/runs.txt"
types=$PWD/../compiler/src/test/fixed/layouts.txt
.lake/build/bin/layouts | diff - "$types" > "$out/layouts.diff" || {
  echo "layouts.txt is not what the model gives: formal/.lake/build/bin/layouts > compiler/src/test/fixed/layouts.txt" >&2
  exit 1
}
"${CC:-clang}" -std=c11 -O1 -Wall -Wextra -fsanitize=address,undefined -fno-sanitize-recover=all \
  -DRUNTIME='"fixed_rt.c"' -I"$runtime" conformance/layouts.c -lm -o "$out/layouts"
echo -n "sizes: "
"$out/layouts" < "$types"

replay() {
  local name=$1; shift
  "${CC:-clang}" -std=c11 -O2 -Wall -Wextra -DRUNTIME='"fixed_rt.c"' -I"$runtime" -DFX_STATS "$@" \
    conformance/replay.c -lm -o "$out/$name"
  echo -n "$name: "
  "$out/$name" < "$out/runs.txt"
}
replay checked -DFX_CHECK_FREE -DFX_CHECK_EXCL -DFX_CHECK_FRAME
replay plain
replay sanitized -DFX_MALLOC -DFX_CHECK_FREE -DFX_CHECK_EXCL -fsanitize=address,undefined -fno-sanitize-recover=all

mkdir -p "$out/gpu"
sed -e 's/asm volatile("s_waitcnt.*;/__builtin_trap();/' -e 's/asm volatile("s_mov_b32.*;/top = 0;/' \
  "$runtime/fixed_rt_gpu.cpp" > "$out/gpu/fixed_rt_gpu.cpp"
"${CXX:-clang++}" -x c++ -std=c++17 -O2 -w -DREPLAY_GPU -D'__builtin_amdgcn_wavefrontsize()=1' -DRUNTIME='"fixed_rt_gpu.cpp"' -I"$out/gpu" -I"$runtime" \
  conformance/replay.c -o "$out/device"
echo -n "device: "
"$out/device" < "$out/runs.txt"
"${CXX:-clang++}" -x c++ -std=c++17 -O1 -w -DREPLAY_GPU -D'__builtin_amdgcn_wavefrontsize()=1' -DRUNTIME='"fixed_rt_gpu.cpp"' -I"$out/gpu" -I"$runtime" \
  conformance/layouts.c -o "$out/device-layouts"
echo -n "device sizes: "
"$out/device-layouts" < "$types"
