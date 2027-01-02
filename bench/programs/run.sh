#!/usr/bin/env bash
# Build the programs of bench/programs/<category> that have a C version beside them (<program>.fixed and
# <program>.c), run each with its sizes on standard input (<program>.input), check each result against
# <program>.expected, and write the report target/bench-<category>/<category>-<date>-<name>.md
# (docs/plans/phase-4.0-backend-slice.md §4.9).
# CATEGORY names one directory of bench/programs (docs/plans/benchmark-suite.md); without it, all are measured and
# <category> is "programs" above.
# REPORT_DIR, if set, replaces target/bench-<category> (relative to the repository root).
# REPORT_DIR=docs/baselines keeps the report as a milestone baseline.
# Each Fixed program is built twice per mode: plain (`fixed ship`, what is timed and counted) and
# with `--stats` (the runtime's counters, run once: they are deterministic).
# MODES lists the build modes (spec/compilation_model.md Rule CM5.7), default "default no-specialise";
# a mode is default, no-specialise or no-ownership-clones (`--no-ownership-clones`).
# B, if set, is the clone budget of Rule CM5.3 (`--budget B`); the mode names then end in -B<n>.
# NAME, if set, ends the report's name (default: the modes); NOTE, if set, is its description.
# Instructions and cycles (user space, the whole process) come from `perf stat` when it works, else
# from the counting tool at $PC (default /var/tmp/fixed-hdr/tools/pc) when it is there; without
# either, those columns are left out.
# WASM=1 adds a lane for wasm32-wasip1, counters only: each program is also built with `--stats`
# for that target and run once under node, and its allocations, frees, reuses, dups, drops,
# witness calls and frame cells must equal the native build's; a difference fails the run, naming the program and
# the counter. WASM is on by default when WASI_SDK_PATH names a directory; WASM=0 turns it off.
# A result of the category arrays (docs/plans/phase-5.1-numeric-arrays.md §6) may differ from the expected one by
# 1e-9 of it, since the C maths library is not the same everywhere.
# A program without a <program>.input reads what <program>.gen.c writes. One with neither reads measured data,
# $DATA/<program>.input (default /var/tmp/fixed-imaging, never committed); without that file it is left out.
# LANES is the number of threads a Fixed program may use (`FIXED_RT_LANES`), default 1: the C versions
# are sequential, and so were the programs of the earlier reports.
# Usage: [LANES=...] [CATEGORY=...] [DATA=...] [MODES=...] [B=...] [NAME=...] [NOTE=...] [REPORT_DIR=...] [WASM=0|1] bench/programs/run.sh [RUNS]
# (RUNS: default 5).
# Needs sbt, clang and bc on PATH; the wasm lane also wasi-sdk (WASI_SDK_PATH) and node.
set -euo pipefail
cd "$(dirname "$0")/../.."

export FIXED_RT_LANES=${LANES:-1}
runs=${1:-5}
[[ $runs =~ ^[1-9][0-9]*$ ]] || { echo "RUNS must be a positive integer" >&2; exit 2; }
suite=${CATEGORY:-programs}
[ -d "bench/programs/${CATEGORY:-}" ] || { echo "CATEGORY must name a directory of bench/programs" >&2; exit 2; }
out=target/bench-$suite
mkdir -p "$out"
progs=()
declare -A at # the path of each program, without its extension
data=${DATA:-/var/tmp/fixed-imaging}
for f in bench/programs/${CATEGORY:-*}/*.expected; do
  p=$(basename "$f" .expected)
  at[$p]=${f%.expected}
  if [ -f "${at[$p]}.input" ] || [ -f "${at[$p]}.gen.c" ] || [ -f "$data/$p.input" ]; then progs+=("$p")
  else echo "left out: $p, no $data/$p.input" >&2; fi
done
read -ra modes <<< "${MODES:-default no-specialise}"
[ ${#modes[@]} -gt 0 ] || { echo "MODES is empty" >&2; exit 2; }
suffix=""
if [ -n "${B:-}" ]; then
  [[ $B =~ ^[0-9]+$ ]] || { echo "B must be a non-negative integer" >&2; exit 2; }
  suffix="-B$B"
fi
flags() {
  case $1 in
    default) echo "${B:+--budget $B}" ;;
    no-specialise) echo "--no-specialise${B:+ --budget $B}" ;;
    no-ownership-clones) echo "--no-ownership-clones${B:+ --budget $B}" ;;
    *) echo "a mode is default, no-specialise or no-ownership-clones" >&2; exit 2 ;;
  esac
}

wasm=${WASM:-$([ -d "${WASI_SDK_PATH:-}" ] && echo 1 || echo 0)}
[[ $wasm =~ ^[01]$ ]] || { echo "WASM must be 0 or 1" >&2; exit 2; }
if [ "$wasm" = 1 ]; then
  [ -d "${WASI_SDK_PATH:-}" ] || { echo "WASM=1 needs WASI_SDK_PATH to name a wasi-sdk" >&2; exit 2; }
  command -v node > /dev/null || { echo "WASM=1 needs node on PATH" >&2; exit 2; }
fi

cmds=()
for m in "${modes[@]}"; do
  f=$(flags "$m")
  for p in "${progs[@]}"; do
    cmds+=("compiler/runMain fixed.Main ship $f ${at[$p]}.fixed -o $out/$p-$m$suffix")
    cmds+=("compiler/runMain fixed.Main ship --stats $f ${at[$p]}.fixed -o $out/$p-$m$suffix-stats")
    if [ "$wasm" = 1 ]; then
      cmds+=("compiler/runMain fixed.Main ship --stats --target=wasm32-wasip1 $f ${at[$p]}.fixed -o $out/$p-$m$suffix-stats.wasm")
    fi
  done
done
sbt -warn "${cmds[@]}"
# The input of program `$1`: committed, written below by its generator, or measured data.
input() {
  if [ -f "${at[$1]}.input" ]; then echo "${at[$1]}.input"
  elif [ -f "${at[$1]}.gen.c" ]; then echo "$out/$1.input"
  else echo "$data/$1.input"; fi
}
for p in "${progs[@]}"; do
  clang -O2 -std=c11 -o "$out/$p-c" "${at[$p]}.c" -lm
  if [ -f "${at[$p]}.gen.c" ]; then
    clang -O2 -std=c11 -o "$out/$p-gen" "${at[$p]}.gen.c"
    "$out/$p-gen" > "$out/$p.input"
  fi
done

# Whether output file `$1` is the expected result of program `$2`.
expected() {
  cmp -s "$1" "${at[$2]}.expected" && return
  [[ ${at[$2]} = bench/programs/arrays/* ]] || return 1
  awk 'NR == FNR { want = $1; next } { d = $1 - want; if (d < 0) d = -d; m = want < 0 ? -want : want; ok = FNR == 1 && d <= 1e-9 * m }
       END { exit !ok }' "${at[$2]}.expected" "$1"
}
shown_input() { if [ -f "${at[$1]}.input" ]; then paste -sd' ' "${at[$1]}.input"; else echo "$(stat -c %s "$(input "$1")") bytes"; fi; }

pc=${PC:-/var/tmp/fixed-hdr/tools/pc}
if perf stat -x, -e instructions:u,cycles:u true >/dev/null 2>&1; then counter=perf
elif [ -x "$pc" ]; then counter=pc
else counter=""
fi

field() { sed -n "s/.*\"$1\":\([0-9]*\).*/\1/p"; }

# Run `$1` RUNS times on the input of program `$2`; check its output each time; set wall (best, ns),
# rss (KiB, of that run), ins and cyc (the least of the runs; empty without a counter).
measure() {
  local bin=$1 p=$2 w i c
  wall=""; ins=""; cyc=""
  for _ in $(seq "$runs"); do
    case $counter in
      perf) FIXED_RT_STATS=1 perf stat -x, -o "$bin.perf" -e instructions:u,cycles:u "$bin" \
              < "$(input "$p")" > "$bin.out" 2> "$bin.err" || { echo "$bin failed" >&2; exit 1; }
            i=$(awk -F, '$3 ~ /^instructions/ {print $1}' "$bin.perf")
            c=$(awk -F, '$3 ~ /^cycles/ {print $1}' "$bin.perf") ;;
      pc) FIXED_RT_STATS=1 "$pc" "$bin" < "$(input "$p")" > "$bin.out" 2> "$bin.err" \
            || { echo "$bin failed" >&2; exit 1; }
          i=$(awk '$1 == "instructions" {print $2}' "$bin.err")
          c=$(awk '$1 == "cycles" {print $2}' "$bin.err") ;;
      *) FIXED_RT_STATS=1 "$bin" < "$(input "$p")" > "$bin.out" 2> "$bin.err" \
           || { echo "$bin failed" >&2; exit 1; }
         i=""; c="" ;;
    esac
    expected "$bin.out" "$p" || { echo "$bin: result differs from ${at[$p]}.expected" >&2; exit 1; }
    [[ $i =~ ^[0-9]+$ && $c =~ ^[0-9]+$ ]] || [ -z "$counter" ] || { echo "$bin: $counter counted nothing" >&2; exit 1; }
    w=$(field wall_ns < "$bin.err")
    [ -n "$w" ] || { echo "$bin: no wall_ns on standard error" >&2; exit 1; }
    if [ -z "$wall" ] || [ "$w" -lt "$wall" ]; then wall=$w; rss=$(field peak_rss_kb < "$bin.err"); fi
    if [ -n "$i" ] && { [ -z "$ins" ] || [ "$i" -lt "$ins" ]; }; then ins=$i; fi
    if [ -n "$c" ] && { [ -z "$cyc" ] || [ "$c" -lt "$cyc" ]; }; then cyc=$c; fi
  done
}

cat > "$out/wasi.mjs" <<'JS'
import { WASI } from 'node:wasi';
import { readFileSync } from 'node:fs';
const wasi = new WASI({ version: 'preview1', args: [], env: { FIXED_RT_STATS: '1' }, returnOnExit: true });
const module = await WebAssembly.compile(readFileSync(process.argv[2]));
process.exit(wasi.start(await WebAssembly.instantiate(module, wasi.getImportObject())));
JS

# Run the wasm32 `--stats` build `$1.wasm` of program `$2` under node; its result must be the
# expected one and each counter the one the native build printed in `$1.err`.
wasm_counters() {
  local bin=$1 p=$2 c
  node --no-warnings "$out/wasi.mjs" "$bin.wasm" < "$(input "$p")" > "$bin.wasm.out" 2> "$bin.wasm.err" \
    || { echo "$bin.wasm failed" >&2; exit 1; }
  expected "$bin.wasm.out" "$p" || { echo "$bin.wasm: result differs from ${at[$p]}.expected" >&2; exit 1; }
  for c in allocs frees reuse_excl reuse_test_pass reuse_test_fail dups drops wops frame_allocs frame_frees; do
    [ "$(field "$c" < "$bin.wasm.err")" = "$(field "$c" < "$bin.err")" ] \
      || { echo "$p ($bin): wasm32 counts $c $(field "$c" < "$bin.wasm.err"), native $(field "$c" < "$bin.err")" >&2; exit 1; }
  done
}

ms() { printf '%.1f' "$(echo "scale=3; $1 / 1000000" | bc)"; }
ratio() { printf '%.2f' "$(echo "scale=3; $1 / $2" | bc)"; }

declare -A cwall cins ccyc crss
for p in "${progs[@]}"; do measure "$out/$p-c" "$p"; cwall[$p]=$wall; cins[$p]=$ins; ccyc[$p]=$cyc; crss[$p]=$rss; done

name=${NAME:-$(IFS=+; echo "${modes[*]}")$suffix}
report=${REPORT_DIR:-$out}/$suite-$(date +%F)-$name.md
mkdir -p "$(dirname "$report")"
{
  echo "# ${suite^} baseline, $(date +%F), $name"
  echo
  echo "${NOTE:-The programs of \`bench/programs${CATEGORY:+/$CATEGORY}\` in each build mode, and the same algorithms in C.}"
  echo
  echo "- Commit: \`$(git rev-parse --short HEAD)\`$([ -z "$(git status --porcelain -- compiler bench)" ] || echo ' (with local changes)')"
  echo "- Machine: $(uname -srm), $(grep -m1 'model name' /proc/cpuinfo | cut -d: -f2 | sed 's/^ *//')"
  echo "- Toolchain: $(clang --version | head -1), \`clang -O2\` for the Fixed programs and for the C ones"
  echo "- Input: each program reads its sizes (\`<program>.input\`, one number a line) or its generated data from standard input, shown in the Input column."
  echo "- Wall time: best of $runs runs of the plain build (\`fixed ship\`, no counters), measured from \`main\` start to end (no process start-up; reading the input is included). The C programs time \`run\` the same way (\`bench/programs/bench.h\`)."
  if [ -n "$counter" ]; then
    echo "- Instructions and cycles: user space, the whole process (start-up, about 0.19 M instructions, included), the least of $runs runs, by \`$counter\`. ×C is the Fixed number over the C one."
  fi
  echo "- Counts are from the \`--stats\` build, run once: every run gives the same allocations, reuses, \`dup\`s and \`drop\`s."
  echo "- Reuses: without a test (exclusive) / \`rc == 1\` test passed / test failed (the cell is dropped, a fresh one allocated)."
  if [ "$wasm" = 1 ]; then echo "- wasm32-wasip1: every program's \`--stats\` build for that target, run under \`$(node --version)\`, counts the same allocations, frees, reuses, \`dup\`s, \`drop\`s, witness calls and frame cells as the native one (no times)."; fi
  echo
  echo "## C"
  echo
  if [ -n "$counter" ]; then
    echo "| Program | Input | Result | Wall (ms) | Peak RSS (KiB) | Instructions (M) | Cycles (M) |"
    echo "|---|---|---|---:|---:|---:|---:|"
  else
    echo "| Program | Input | Result | Wall (ms) | Peak RSS (KiB) |"
    echo "|---|---|---|---:|---:|"
  fi
  for p in "${progs[@]}"; do
    row="| \`$p\` | $(shown_input "$p") | $(cat "${at[$p]}.expected") | $(ms "${cwall[$p]}") | ${crss[$p]}"
    [ -n "$counter" ] && row="$row | $(ms "${cins[$p]}") | $(ms "${ccyc[$p]}")"
    echo "$row |"
  done
  for m in "${modes[@]}"; do
    echo
    echo "## Mode \`$m$suffix\`"
    echo
    if [ -n "$counter" ]; then
      echo "| Program | Wall (ms) | ×C | Instructions (M) | ×C | Cycles (M) | ×C | Peak RSS (KiB) | Allocations | Reuses (excl / pass / fail) | Frees | dups | drops | Witness calls |"
      echo "|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|"
    else
      echo "| Program | Wall (ms) | ×C | Peak RSS (KiB) | Allocations | Reuses (excl / pass / fail) | Frees | dups | drops | Witness calls |"
      echo "|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|"
    fi
    for p in "${progs[@]}"; do
      bin="$out/$p-$m$suffix"
      FIXED_RT_STATS=1 "$bin-stats" < "$(input "$p")" > "$bin-stats.out" 2> "$bin-stats.err" \
        || { echo "$bin-stats failed" >&2; exit 1; }
      expected "$bin-stats.out" "$p" || { echo "$bin-stats: result differs from ${at[$p]}.expected" >&2; exit 1; }
      s=$(cat "$bin-stats.err")
      [ -n "$(echo "$s" | field allocs)" ] || { echo "$bin-stats: no counters on standard error" >&2; exit 1; }
      if [ "$wasm" = 1 ]; then wasm_counters "$bin-stats" "$p"; fi
      measure "$bin" "$p"
      row="| \`$p\` | $(ms "$wall") | $(ratio "$wall" "${cwall[$p]}")"
      [ -n "$counter" ] && row="$row | $(ms "$ins") | $(ratio "$ins" "${cins[$p]}") | $(ms "$cyc") | $(ratio "$cyc" "${ccyc[$p]}")"
      echo "$row | $rss | $(echo "$s" | field allocs)" \
        "| $(echo "$s" | field reuse_excl) / $(echo "$s" | field reuse_test_pass) / $(echo "$s" | field reuse_test_fail)" \
        "| $(echo "$s" | field frees) | $(echo "$s" | field dups) | $(echo "$s" | field drops) | $(echo "$s" | field wops) |"
    done
  done
} > "$out/report.md"
mv "$out/report.md" "$report"
echo "wrote $report"
