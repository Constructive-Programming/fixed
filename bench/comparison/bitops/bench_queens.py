"""Controlled N=13 Queens comparison: arithmetic control vs mask-only vs lowest-set-bit enumeration
across direct, plain unfold, multi-shot handlers, automatic tabulation and explicit par (1/2/4/8 CPUs),
plus Rust peer control, small-board validation, search-node/choice counts, runtime counters and IR/fusion notes.
"""
import csv
import json
import os
from pathlib import Path
import random
from statistics import median
import subprocess
import sys
import tempfile

COMP = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(COMP))

import continuations as core
import continuation_styles as styles
from continuation_idioms import configure
from run import ROOT, classpath, compile_native

OUT_DIR = Path(__file__).resolve().parent / "queens"
WIDTHS = (1, 2, 4, 8)
TRIALS = 5
EXPECTED_N13 = 73712
SMALL_EXPECTED = {4: 2, 5: 10, 6: 4, 7: 40, 8: 92}

COMMON_HEADER = """use std.io.Console

type Words = RandomAccess of (u32, u64) + Updating of (u32, u64)

fn indices(n: u64) -> List of u64 =
    List.unfold(0, (i, build) ->
        if i >= n: List.Nil else: List.Cons(i, build(i + 1))
    )

fn clearBit(x: W is Bits, mask: W) -> W = x.and(mask.not())

fn freeMask(full: W is Bits, cols: W, left: W, right: W) -> W =
    clearBit(full, cols.or(left).or(right))

data Branches:
    Answer(value: u32)
    Split(left: Branches, right: Branches)

data Moves:
    Done(count: u32)
    Forced(next: Moves)
    Either(take: Moves, pass: Moves)

multishot effect Choice:
    fn choose -> bool
"""

MASK_BOARD = """
data MBoard:
    State(rows: u32, cols: u32, left: u32, right: u32, bit: u32)

fn mAvailable(s: MBoard) -> bool =
    s.bit.and(s.cols.or(s.left).or(s.right)) == 0

fn mPlace(s: MBoard, nextRows: u32) -> MBoard =
    MBoard.State(nextRows, s.cols.or(s.bit), s.left.or(s.bit).shiftLeft(1), s.right.or(s.bit).shiftRightLogical(1), 1)

fn mSkip(s: MBoard) -> MBoard =
    MBoard.State(s.rows, s.cols, s.left, s.right, s.bit.shiftLeft(1))
"""

MASK_DIRECT = MASK_BOARD + """
rec fn queensMask(fuel: u32, rows: u32, cols: u32, l: u32, r: u32, b: u32) -> u32 with Overflow =
    if rows == 0: 1
    else:
        if b == 8192 || fuel == 0: 0
        else:
            let avail = b.and(cols.or(l).or(r)) == 0
            let placed = if avail: queensMask(fuel - 1, rows - 1, cols.or(b), l.or(b).shiftLeft(1), r.or(b).shiftRightLogical(1), 1) else: 0
            placed + queensMask(fuel - 1, rows, cols, l, r, b.shiftLeft(1))

fn queens(rows: u32, cols: u32, left: u32, right: u32) -> u32 with Overflow =
    queensMask(170, rows, cols, left, right, 1)
"""

MASK_PLAIN = MASK_BOARD + """
fn queens(rows: u32, cols: u32, left: u32, right: u32) -> u32 with Overflow =
    Moves.unfoldN(171, MBoard.State(rows, cols, left, right, 1), Moves.Done(0), (s, build) ->
        if s.rows == 0: Moves.Done(1)
        else:
            if s.bit == 8192: Moves.Done(0)
            else:
                if mAvailable(s): Moves.Either(build(mPlace(s, s.rows - 1)), build(mSkip(s)))
                else: Moves.Forced(build(mSkip(s)))
    ).fold((v) -> v, (v) -> v, (a, b) -> a + b)
"""

MASK_HANDLERS = MASK_BOARD + """
fn chooseBoard(start: MBoard) -> u32 with Overflow + Choice =
    Branches.unfoldN(171, start, Branches.Answer(0), (s, build) ->
        if s.rows == 0: Branches.Answer(1)
        else:
            if s.bit == 8192: Branches.Answer(0)
            else:
                if mAvailable(s) && Choice.choose(): build(mPlace(s, s.rows - 1))
                else: build(mSkip(s))
    ).fold((v) -> v, (a, b) -> a + b)

fn queens(rows: u32, cols: u32, left: u32, right: u32) -> u32 with Overflow =
    handle chooseBoard(MBoard.State(rows, cols, left, right, 1)):
        Choice.choose() => resume(true) + resume(false)
"""

LOWBIT_BOARD = """
data LBoard:
    State(rows: u32, cols: u32, left: u32, right: u32, free: u32)

fn lAdvance(full: u32, nextRows: u32, cols: u32, left: u32, right: u32, bit: u32) -> LBoard =
    let nc = cols.or(bit)
    let nl = left.or(bit).shiftLeft(1)
    let nr = right.or(bit).shiftRightLogical(1)
    LBoard.State(nextRows, nc, nl, nr, freeMask(full, nc, nl, nr))
"""

LOWBIT_DIRECT = LOWBIT_BOARD + """
rec fn solveRow(fuel: u32, full: u32, rows: u32, cols: u32, left: u32, right: u32, free: u32) -> u32 with Overflow =
    if rows == 0: 1
    else:
        if free == 0 || fuel == 0: 0
        else:
            let bit = free.and(free.wrappingNegate())
            let rem = free.xor(bit)
            let nc = cols.or(bit)
            let nl = left.or(bit).shiftLeft(1)
            let nr = right.or(bit).shiftRightLogical(1)
            let nf = freeMask(full, nc, nl, nr)
            let taken = solveRow(fuel - 1, full, rows - 1, nc, nl, nr, nf)
            if rem == 0: taken
            else: taken + solveRow(fuel - 1, full, rows, cols, left, right, rem)

fn queens(rows: u32, cols: u32, left: u32, right: u32) -> u32 with Overflow =
    let full = 8191 is u32
    solveRow(170, full, rows, cols, left, right, freeMask(full, cols, left, right))
"""

LOWBIT_FOLDSETBITS_DIRECT = """
rec fn solveBits(full: u32, rows: u32, cols: u32, left: u32, right: u32) -> u32 with Overflow =
    if rows == 0: 1
    else:
        let free = freeMask(full, cols, left, right)
        free.foldSetBits(0 is u32, (total, bit) ->
            total + solveBits(full, rows - 1, cols.or(bit), left.or(bit).shiftLeft(1), right.or(bit).shiftRightLogical(1))
        )

fn queens(rows: u32, cols: u32, left: u32, right: u32) -> u32 with Overflow =
    solveBits(8191 is u32, rows, cols, left, right)
"""

LOWBIT_PLAIN = LOWBIT_BOARD + """
fn queens(rows: u32, cols: u32, left: u32, right: u32) -> u32 with Overflow =
    let full = 8191 is u32
    let start = LBoard.State(rows, cols, left, right, freeMask(full, cols, left, right))
    Moves.unfoldN(171, start, Moves.Done(0), (s, build) ->
        if s.rows == 0: Moves.Done(1)
        else:
            if s.free == 0: Moves.Done(0)
            else:
                let bit = s.free.and(s.free.wrappingNegate())
                let rem = s.free.xor(bit)
                let next = lAdvance(full, s.rows - 1, s.cols, s.left, s.right, bit)
                if rem == 0: Moves.Forced(build(next))
                else: Moves.Either(build(next), build(LBoard.State(s.rows, s.cols, s.left, s.right, rem)))
    ).fold((v) -> v, (v) -> v, (a, b) -> a + b)
"""

LOWBIT_HANDLERS = LOWBIT_BOARD + """
fn chooseLow(full: u32, start: LBoard) -> u32 with Overflow + Choice =
    Branches.unfoldN(171, start, Branches.Answer(0), (s, build) ->
        if s.rows == 0: Branches.Answer(1)
        else:
            if s.free == 0: Branches.Answer(0)
            else:
                let bit = s.free.and(s.free.wrappingNegate())
                let rem = s.free.xor(bit)
                let next = lAdvance(full, s.rows - 1, s.cols, s.left, s.right, bit)
                if rem == 0: build(next)
                else:
                    if Choice.choose(): build(next)
                    else: build(LBoard.State(s.rows, s.cols, s.left, s.right, rem))
    ).fold((v) -> v, (a, b) -> a + b)

fn queens(rows: u32, cols: u32, left: u32, right: u32) -> u32 with Overflow =
    let full = 8191 is u32
    let start = LBoard.State(rows, cols, left, right, freeMask(full, cols, left, right))
    handle chooseLow(full, start):
        Choice.choose() => resume(true) + resume(false)
"""

TABULATE_MAIN = """
fn prefix(slot: u64) -> u32 with Overflow =
    let id = (slot.wrappingMul(137)).and(255)
    let i = id.shiftRightLogical(4)
    let j = id.and(15)
    if i >= 13 || j >= 13: 0
    else:
        let a = (1 is u32).shiftLeft(i)
        let b = (1 is u32).shiftLeft(j)
        if b.and(a.or(a.shiftLeft(1)).or(a.shiftRightLogical(1))) != 0: 0
        else: queens(11, a.or(b), a.shiftLeft(1).or(b).shiftLeft(1), a.shiftRightLogical(1).or(b).shiftRightLogical(1))

fn boards() -> Words with Overflow =
    Updating.tabulate(256, (id) -> prefix(id))

fn main() -> () with Console + Overflow + OutOfBounds =
    let counts = boards()
    let total = indices(counts.size()).fold(0 is u32, (sum, i) -> sum + counts.at(i))
    Console.printLine(total.show())
"""

PAR_MAIN = """
fn column(b: u32) -> u32 with Overflow =
    queens(12, b, b.shiftLeft(1), b.shiftRightLogical(1))

fn sum6(a: u32, b: u32, c: u32, d: u32, e: u32, f: u32) -> u32 with Overflow =
    a + b + c + d + e + f

fn sum7(a: u32, b: u32, c: u32, d: u32, e: u32, f: u32, g: u32) -> u32 with Overflow =
    a + b + c + d + e + f + g

fn evenColumns() -> u32 with Overflow =
    par sum7(column(1), column(4), column(16), column(64), column(256), column(1024), column(4096))

fn oddColumns() -> u32 with Overflow =
    par sum6(column(2), column(8), column(32), column(128), column(512), column(2048))

fn combine(a: u32, b: u32) -> u32 with Overflow = a + b

fn main() -> () with Console + Overflow =
    let count = par combine(evenColumns(), oddColumns())
    Console.printLine(count.show())
"""

VERIFY_SRC = COMMON_HEADER + LOWBIT_BOARD + """
data Metrics:
    Metrics(sols: u32, nodes: u64, choices: u64, maxDepth: u64)

fn addM(a: Metrics, b: Metrics) -> Metrics with Overflow =
    let md = if a.maxDepth > b.maxDepth: a.maxDepth else: b.maxDepth
    Metrics.Metrics(a.sols + b.sols, a.nodes.wrappingAdd(b.nodes), a.choices.wrappingAdd(b.choices), md)

rec fn maskMetrics(fuel: u32, fullEnd: u32, rows: u32, cols: u32, l: u32, r: u32, b: u32, depth: u64) -> Metrics with Overflow =
    if rows == 0: Metrics.Metrics(1, 1, 0, depth)
    else:
        if b == fullEnd || fuel == 0: Metrics.Metrics(0, 1, 0, depth)
        else:
            let avail = b.and(cols.or(l).or(r)) == 0
            if avail:
                let t = maskMetrics(fuel - 1, fullEnd, rows - 1, cols.or(b), l.or(b).shiftLeft(1), r.or(b).shiftRightLogical(1), 1, depth.wrappingAdd(1))
                let s = maskMetrics(fuel - 1, fullEnd, rows, cols, l, r, b.shiftLeft(1), depth.wrappingAdd(1))
                let c = addM(t, s)
                Metrics.Metrics(c.sols, c.nodes.wrappingAdd(1), c.choices.wrappingAdd(1), c.maxDepth)
            else:
                let s = maskMetrics(fuel - 1, fullEnd, rows, cols, l, r, b.shiftLeft(1), depth.wrappingAdd(1))
                Metrics.Metrics(s.sols, s.nodes.wrappingAdd(1), s.choices, s.maxDepth)

rec fn lowMetrics(fuel: u32, full: u32, rows: u32, cols: u32, l: u32, r: u32, free: u32, depth: u64) -> Metrics with Overflow =
    if rows == 0: Metrics.Metrics(1, 1, 0, depth)
    else:
        if free == 0 || fuel == 0: Metrics.Metrics(0, 1, 0, depth)
        else:
            let bit = free.and(free.wrappingNegate())
            let rem = free.xor(bit)
            let nc = cols.or(bit)
            let nl = l.or(bit).shiftLeft(1)
            let nr = r.or(bit).shiftRightLogical(1)
            let t = lowMetrics(fuel - 1, full, rows - 1, nc, nl, nr, freeMask(full, nc, nl, nr), depth.wrappingAdd(1))
            if rem == 0: Metrics.Metrics(t.sols, t.nodes.wrappingAdd(1), t.choices, t.maxDepth)
            else:
                let s = lowMetrics(fuel - 1, full, rows, cols, l, r, rem, depth.wrappingAdd(1))
                let c = addM(t, s)
                Metrics.Metrics(c.sols, c.nodes.wrappingAdd(1), c.choices.wrappingAdd(1), c.maxDepth)

fn main() -> () with Console + Overflow =
    let ns = [4 is u32, 5, 6, 7, 8, 13]
    let _ = ns.fold((), (_, n) ->
        let fullEnd = (1 is u32).shiftLeft(n.toU64())
        let full = fullEnd - 1
        let mm = maskMetrics(200, fullEnd, n, 0, 0, 0, 1, 0)
        let lm = lowMetrics(200, full, n, 0, 0, 0, full, 0)
        Console.printLine(n.show().concat(" mask ").concat(mm.sols.show()).concat(" ")
            .concat(mm.nodes.show()).concat(" ").concat(mm.choices.show()).concat(" ").concat(mm.maxDepth.show()))
        Console.printLine(n.show().concat(" lowbit ").concat(lm.sols.show()).concat(" ")
            .concat(lm.nodes.show()).concat(" ").concat(lm.choices.show()).concat(" ").concat(lm.maxDepth.show()))
    )
"""


def variant_sources():
    out = {}
    for style_name in ("direct", "plain", "handlers"):
        out[("tabulate", f"arith_{style_name}")] = styles.source("native", style_name)
        out[("par", f"arith_{style_name}")] = styles.source("par", style_name)
    for style_name, body in (("direct", MASK_DIRECT), ("plain", MASK_PLAIN), ("handlers", MASK_HANDLERS)):
        out[("tabulate", f"mask_{style_name}")] = COMMON_HEADER + body + TABULATE_MAIN
        out[("par", f"mask_{style_name}")] = COMMON_HEADER + body + PAR_MAIN
    for style_name, body in (
        ("direct", LOWBIT_DIRECT),
        ("foldsetbits", LOWBIT_FOLDSETBITS_DIRECT),
        ("plain", LOWBIT_PLAIN),
        ("handlers", LOWBIT_HANDLERS),
    ):
        out[("tabulate", f"lowbit_{style_name}")] = COMMON_HEADER + body + TABULATE_MAIN
        out[("par", f"lowbit_{style_name}")] = COMMON_HEADER + body + PAR_MAIN
    return out


def build_and_verify(out):
    cp = classpath()
    OUT_DIR.mkdir(parents=True, exist_ok=True)
    (OUT_DIR / "queens_lowbit_plain_tabulate.fixed").write_text(COMMON_HEADER + LOWBIT_PLAIN + TABULATE_MAIN)
    (OUT_DIR / "queens_lowbit_handlers_tabulate.fixed").write_text(COMMON_HEADER + LOWBIT_HANDLERS + TABULATE_MAIN)
    (OUT_DIR / "queens_lowbit_foldsetbits_tabulate.fixed").write_text(COMMON_HEADER + LOWBIT_FOLDSETBITS_DIRECT + TABULATE_MAIN)
    (OUT_DIR / "queens_mask_plain_tabulate.fixed").write_text(COMMON_HEADER + MASK_PLAIN + TABULATE_MAIN)

    vpath = out / "verify.fixed"
    vpath.write_text(VERIFY_SRC)
    compile_native("fixed", vpath, "queens", out / "verify", cp)
    vp = subprocess.run([out / "verify"], capture_output=True, text=True, check=True)
    metrics = {}
    for line in vp.stdout.strip().splitlines():
        n, strategy, sols, nodes, choices, max_depth = line.split()
        n_i, sols_i = int(n), int(sols)
        expected = EXPECTED_N13 if n_i == 13 else SMALL_EXPECTED[n_i]
        if sols_i != expected:
            raise AssertionError(f"Queens N={n_i} {strategy}: got {sols_i}, expected {expected}")
        if int(max_depth) >= 171:
            raise AssertionError(f"Queens N={n_i} {strategy} reached fallback depth {max_depth}")
        metrics.setdefault(str(n_i), {})[strategy] = {
            "solutions": sols_i,
            "nodes": int(nodes),
            "choices": int(choices),
            "max_depth": int(max_depth),
        }
    (OUT_DIR / "search_metrics.json").write_text(json.dumps(metrics, indent=2, sort_keys=True) + "\n")
    print("Small boards and N=13 search metrics verified", flush=True)

    sources = variant_sources()
    bins = {}
    counters = {}
    explain = {}
    for (part, name), src in sources.items():
        key = f"{part}_{name}"
        sp = out / f"{key}.fixed"
        sp.write_text(src)
        exe = out / key
        compile_native("fixed", sp, "queens", exe, cp)
        bins[(part, name)] = exe

        s_exe = out / f"{key}_stats"
        subprocess.run(["java", "-cp", cp, "fixed.Main", "ship", "--stats", str(sp), "-o", str(s_exe)],
                       cwd=ROOT, check=True)
        inp = out / "in13"
        inp.write_text("13\n")
        with inp.open() as st:
            rp = subprocess.run([s_exe], stdin=st, capture_output=True, text=True, check=True,
                                env=dict(os.environ, FIXED_RT_LANES="1", FIXED_RT_STATS="1"))
        if int(rp.stdout.strip()) != EXPECTED_N13:
            raise AssertionError(f"{key} returned {rp.stdout}")
        d = json.loads(rp.stderr)
        d.pop("wall_ns", None)
        d.pop("peak_rss_kb", None)
        counters[key] = d

        if part == "tabulate" and name in ("arith_plain", "mask_plain", "lowbit_plain", "lowbit_handlers", "lowbit_foldsetbits"):
            mp = subprocess.run(["java", "-cp", cp, "fixed.Main", "compile", "--explain-memory", "--format", "json", str(sp)],
                                cwd=ROOT, capture_output=True, text=True)
            (OUT_DIR / f"explain_{name}.json").write_text(mp.stdout)
            try:
                mj = json.loads(mp.stdout)
                unfused = [
                    {"function": fn["function"], "unfused": fn["unfused"]}
                    for fn in mj.get("functions", []) if fn.get("unfused")
                ]
                explain[name] = {
                    "unfused_sites": unfused,
                    "heap_allocs_1lane": d.get("allocs"),
                    "frame_allocs_1lane": d.get("frame_allocs"),
                }
            except Exception as e:
                explain[name] = {"parse_error": str(e)}

    native_dir = COMP / "continuations" / "idiomatic"
    subprocess.run(["cargo", "build", "--release", "--locked", "--target-dir", str(out / "cargo_target")],
                   cwd=native_dir, check=True)
    bins[("tabulate", "rust")] = out / "cargo_target" / "release" / "queens"

    (OUT_DIR / "counters.json").write_text(json.dumps(counters, indent=2, sort_keys=True) + "\n")
    (OUT_DIR / "fusion_summary.json").write_text(json.dumps(explain, indent=2, sort_keys=True) + "\n")
    return bins


def measure(out, bins):
    cpus = sorted(os.sched_getaffinity(0))
    widths = [w for w in WIDTHS if w <= len(cpus)]
    jobs = [(part, name, w) for (part, name) in sorted(bins) for w in widths]
    rng = random.Random(47043)
    inp = out / "input"
    inp.write_text("13\n")
    rows = []
    for r in range(-1, TRIALS):
        rng.shuffle(jobs)
        for part, name, w in jobs:
            configure(cpus, w)
            rss, wall, cpu = core.trial(bins[(part, name)], inp, EXPECTED_N13)
            if r >= 0:
                rows.append((part, name, w, r, EXPECTED_N13, cpu, wall, rss))
        print("queens round", r, "done", flush=True)
    return rows


def summarize(rows):
    base = {}
    out = []
    for key in sorted({r[:3] for r in rows}):
        batch = [r for r in rows if r[:3] == key]
        cpu = median(r[5] for r in batch)
        wall = median(r[6] for r in batch)
        rss = median(r[7] for r in batch)
        mad = median(abs(r[6] - wall) for r in batch)
        if key[2] == 1:
            base[key[:2]] = wall
        sp = base[key[:2]] / wall if key[:2] in base else 1.0
        out.append((*key, round(wall / 1e6, 3), round(mad / 1e6, 3), round(cpu / 1000, 3),
                    round(sp, 3), round(rss / 1024, 3)))
    return out


def save(rows):
    core.write(OUT_DIR / "samples.csv",
               "partition variant workers round answer cpu_us wall_ns rss_kib", rows)
    core.write(OUT_DIR / "results.csv",
               "partition variant workers wall_ms mad_ms cpu_ms speedup peak_mib", summarize(rows))


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        bins = build_and_verify(Path(tmp))
        save(measure(Path(tmp), bins))
