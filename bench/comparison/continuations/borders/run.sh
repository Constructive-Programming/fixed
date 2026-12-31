#!/usr/bin/env bash
# Measure bench/comparison/continuations/borders: for each shape, the instructions, time and heap
# cells of one operation, less those of a run without operations. Medians of five runs.
# FIXED, if set, is the compiler's command (default: through sbt). OUT is the build directory.
# Needs clang and perf. Usage: [FIXED=...] [OUT=...] bench/comparison/continuations/borders/run.sh
set -euo pipefail
cd "$(dirname "$0")/../../../.."
src=bench/comparison/continuations/borders
out=${OUT:-target/bench-borders}
mkdir -p "$out"
export FIXED_RT_LANES=1

cmds=()
for p in plain borders; do
  for stats in "" --stats; do
    if [ -n "${FIXED:-}" ]; then $FIXED ship $stats "$src/$p.fixed" -o "$out/$p$stats" >&2
    else cmds+=("compiler/runMain fixed.Main ship $stats $src/$p.fixed -o $out/$p$stats"); fi
  done
done
[ ${#cmds[@]} -eq 0 ] || sbt "${cmds[@]}" >&2

ops=1000000
median() { sort -n | sed -n 3p; }
# `count <event> <program> <shape> <operations of a run> <runs>`
count() {
  for _ in 1 2 3 4 5; do
    printf '%s\n' "$3" "$4" "$5" | perf stat -x, -e "$1" -o "$out/perf" "$out/$2" > "$out/answer"
    grep "$1" "$out/perf" | cut -d, -f1
  done | median
}
cells() {
  printf '%s\n' "$2" "$3" "$4" | FIXED_RT_STATS=1 "$out/$1--stats" 2>&1 > /dev/null | grep -o '"allocs":[0-9]*' | cut -d: -f2
}
echo "| Program | Shape | Operations of a run | Instructions | Time | Cells |"
echo "|---|---:|---:|---:|---:|---:|"
for row in "plain 0" "borders 0" "borders 1" "plain 2" "borders 2" "borders 3"; do
  read -r p s <<< "$row"
  for n in 1 100 10000; do
    runs=$((ops / n))
    i=$(($(count instructions:u "$p" "$s" "$n" "$runs") - $(count instructions:u "$p" "$s" "$n" 0)))
    t=$(count task-clock:u "$p" "$s" "$n" "$runs")
    # A `work` adds up its positions, and 4 for each operation.
    [ "$(cat "$out/answer")" = $((runs * (n * (n - 1) / 2 + 4 * n))) ] || { echo "wrong answer: $row $n" >&2; exit 1; }
    t0=$(count task-clock:u "$p" "$s" "$n" 0)
    c=$(($(cells "$p" "$s" "$n" "$runs") - $(cells "$p" "$s" "$n" 0)))
    awk -v p="$p" -v s="$s" -v n="$n" -v i="$i" -v t="$t" -v t0="$t0" -v c="$c" -v ops="$ops" \
      'BEGIN { printf "| `%s` | %d | %d | %.0f | %.1f ns | %.2f |\n", p, s, n, i / ops, (t - t0) * 1e6 / ops, c / ops }'
  done
done
