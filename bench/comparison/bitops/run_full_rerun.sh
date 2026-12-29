#!/usr/bin/env bash
# Reproduce the full five-language comparison rerun + new bit-manipulation benchmarks
# without modifying any prior baseline files under bench/comparison/continuations/integrated/.
# Runs all timed sweeps and Blood builds sequentially under /tmp/fixed-specificity-tT3sXumU/timings.lock.
set -euo pipefail

REPO="$(cd "$(dirname "$0")/../../.." && pwd)"
cd "$REPO"

export BEND=/tmp/cont.ZMauFTtY/bend2
export BLOOD_HOME=/tmp/fxcmp/bhome
export GOOSE_STDLIB=/tmp/fxcmp/goose/stdlib
export PATH="/tmp/fxcmp/gbuild:/tmp/fxcmp/bhome/bin:$HOME/.elan/bin:$PATH"
LOCK=/tmp/fixed-specificity-tT3sXumU/timings.lock
mkdir -p "$(dirname "$LOCK")"

if [ -z "${FIXED_CP:-}" ]; then
  export FIXED_CP="$(sbt -Dsbt.supershell=false 'export compiler/Compile/fullClasspath' | tail -1)"
fi

DEST="$REPO/bench/comparison/bitops/rerun"
mkdir -p "$DEST"

run_locked() {
  echo "=== [$(date +%H:%M:%S)] $* ===" >&2
  flock "$LOCK" "$@"
}

restore_baselines() {
  cd "$REPO"
  git checkout -- \
    bench/comparison/results.csv \
    bench/comparison/samples.csv \
    bench/comparison/scale/ \
    bench/comparison/memory/ \
    bench/comparison/multicore/ \
    bench/comparison/folds/ \
    bench/comparison/continuations/
  rm -rf \
    bench/comparison/__pycache__ \
    bench/comparison/continuations/extended/native-lanes.csv \
    bench/comparison/continuations/styles/par-handlers-samples.csv \
    bench/comparison/folds/memory \
    bench/comparison/folds/scale
}

trap restore_baselines EXIT

SKIP_BITOPS=0
if [ "${1:-}" = "--skip-bitops" ]; then
  SKIP_BITOPS=1
fi

# Phase 1: New bit-manipulation benchmarks (histogram 4-way, N=13 Queens, isolated foldSetBits)
cd "$REPO/bench/comparison"
if [ "$SKIP_BITOPS" = 0 ]; then
  run_locked python3 bitops/bench_fold_bits.py
  run_locked python3 bitops/bench_histogram.py
  run_locked python3 bitops/bench_queens.py
fi

# Phase 2: Full five-language rerun (same sequence as continuations/integrated/README.md)
run_locked python3 integrated.py core
run_locked python3 integrated.py ext
run_locked python3 integrated.py native
cp continuations/integrated/native-samples.csv "$DEST/native-samples-first.csv"
cp continuations/integrated/native-results.csv "$DEST/native-results-first.csv"
run_locked python3 inline_pair.py

for suite in run scale format_probe memory_stats recursion_probe recursion_expand recursion_folds style_fusion continuation_stats; do
  run_locked python3 "$suite.py"
done

# Offline SHA-pinned upstream wrappers for memory, multicore, verify_histogram, bend_sustained
run_locked python3 /tmp/fixed-bench.J5tgUmcf/peers.py memory
run_locked python3 /tmp/fixed-bench.J5tgUmcf/peers.py multicore
run_locked python3 /tmp/fixed-bench.J5tgUmcf/verifyhist.py
run_locked python3 /tmp/fixed-bench.J5tgUmcf/sustained.py

run_locked python3 continuation_stats.py --styles
run_locked python3 continuation_styles.py par
run_locked python3 continuation_styles.py par-handlers
run_locked python3 continuation_extra.py --fixed-lanes
run_locked python3 fold_comparison.py scale
run_locked python3 fold_comparison.py memory
python3 integrated.py collect

# Snapshot entire collected integrated results into bench/comparison/bitops/rerun/
cp -a continuations/integrated/. "$DEST/"
rm -f "$DEST/README.md" "$DEST/RESULTS.md" "$DEST/runtime.md" "$DEST/imaging.md"
rm -rf "$DEST/repeat"

# Independent native repeat after all other suites finish
run_locked python3 integrated.py native
mkdir -p "$DEST/repeat"
cp continuations/integrated/native-samples.csv "$DEST/repeat/native-samples.csv"
cp continuations/integrated/native-results.csv "$DEST/repeat/native-results.csv"
cp "$DEST/native-samples-first.csv" "$DEST/native-samples.csv"
cp "$DEST/native-results-first.csv" "$DEST/native-results.csv"
rm -f "$DEST/native-samples-first.csv" "$DEST/native-results-first.csv"

# Restore all pre-existing tracked baseline files before runtime/imaging
restore_baselines

# Phase 3: Runtime and imaging vs C (best of 5)
cd "$REPO"
for suite in runtime imaging; do
  run_locked env SUITE="$suite" MODES=default NAME=bitops REPORT_DIR=bench/comparison/bitops/rerun bash bench/runtime/run.sh 5
done

echo "=== ALL BENCHMARK SUITES COMPLETE ===" >&2
