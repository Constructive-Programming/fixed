"""Isolated sparse vs dense u64 microbenchmark comparing BitComposition.foldSetBits
against an explicit recursion-free bounded lowest-bit loop and a direct recursive lowest-bit loop.
Collects wall/CPU medians, peak RSS, runtime counters (--stats) and IR/fusion notes.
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
from run import ROOT, classpath, compile_native

OUT_DIR = Path(__file__).resolve().parent / "fold_set_bits"
TRIALS = 9

COMMON = """use std.io.Console

fn nextWord(s: N is Bits) -> N =
    let a = s.xor(s.shiftLeft(13))
    let b = a.xor(a.shiftRightLogical(7))
    b.xor(b.shiftLeft(17))

fn sparseWord(s: u64) -> u64 =
    let p1 = s.and(63)
    let p2 = s.shiftRightLogical(6).and(63)
    let p3 = s.shiftRightLogical(12).and(63)
    (1 is u64).shiftLeft(p1).or((1 is u64).shiftLeft(p2)).or((1 is u64).shiftLeft(p3))

fn denseWord(s: u64) -> u64 =
    u64.max.xor(sparseWord(s))

fn indices(n: u64) -> List of u64 =
    List.unfold(0, (i, build) ->
        if i >= n: List.Nil else: List.Cons(i, build(i + 1))
    )
"""

VARIANT_FOLD = COMMON + """
fn foldWord(x: N is BitComposition) -> u64 =
    x.foldSetBits(0 is u64, (acc, bit) ->
        acc.wrappingMul(31).wrappingAdd(bit.trailingZeros()).wrappingAdd(1)
    )

fn run(mode: u64, n: u64) -> u64 =
    let (_, digest) = indices(n).fold((2463534242 is u64, 0 is u64), (st, _) ->
        let (seed, h) = st
        let s = nextWord(seed)
        let w = if mode == 0: sparseWord(s) else: denseWord(s)
        (s, h.wrappingAdd(foldWord(w)))
    )
    digest

fn main() -> () with Console + Decode =
    let inp = u64.parse(Console.readLine()).fold((v) -> v, (_) -> 0)
    Console.printLine(run(inp % 10, inp / 10).show())
"""

VARIANT_BOUNDED_LOOP = COMMON + """
fn explicitBounded(x: u64) -> u64 =
    List.unfoldN(64, x, List.Nil, (rem, build) ->
        if rem == 0: List.Nil
        else:
            let bit = rem.and(rem.wrappingNegate())
            List.Cons(bit, build(rem.xor(bit)))
    ).fold(0 is u64, (acc, bit) ->
        acc.wrappingMul(31).wrappingAdd(bit.trailingZeros()).wrappingAdd(1)
    )

fn run(mode: u64, n: u64) -> u64 =
    let (_, digest) = indices(n).fold((2463534242 is u64, 0 is u64), (st, _) ->
        let (seed, h) = st
        let s = nextWord(seed)
        let w = if mode == 0: sparseWord(s) else: denseWord(s)
        (s, h.wrappingAdd(explicitBounded(w)))
    )
    digest

fn main() -> () with Console + Decode =
    let inp = u64.parse(Console.readLine()).fold((v) -> v, (_) -> 0)
    Console.printLine(run(inp % 10, inp / 10).show())
"""

VARIANT_DIRECT_LOOP = COMMON + """
rec fn explicitRec(fuel: u64, rem: u64, acc: u64) -> u64 =
    if rem == 0 || fuel == 0: acc
    else:
        let bit = rem.and(rem.wrappingNegate())
        let next = acc.wrappingMul(31).wrappingAdd(bit.trailingZeros()).wrappingAdd(1)
        explicitRec(fuel - 1, rem.xor(bit), next)

fn run(mode: u64, n: u64) -> u64 =
    let (_, digest) = indices(n).fold((2463534242 is u64, 0 is u64), (st, _) ->
        let (seed, h) = st
        let s = nextWord(seed)
        let w = if mode == 0: sparseWord(s) else: denseWord(s)
        (s, h.wrappingAdd(explicitRec(64, w, 0)))
    )
    digest

fn main() -> () with Console + Decode =
    let inp = u64.parse(Console.readLine()).fold((v) -> v, (_) -> 0)
    Console.printLine(run(inp % 10, inp / 10).show())
"""

CASES = [("sparse", 0, 20_000_000), ("dense", 1, 2_000_000)]
VARIANTS = [
    ("foldSetBits", VARIANT_FOLD),
    ("explicit_bounded", VARIANT_BOUNDED_LOOP),
    ("explicit_direct", VARIANT_DIRECT_LOOP),
]


def oracle(mode, n):
    mask = (1 << 64) - 1
    s = 2463534242
    h = 0
    for _ in range(n):
        s = (s ^ ((s << 13) & mask)) & mask
        s = (s ^ (s >> 7)) & mask
        s = (s ^ ((s << 17) & mask)) & mask
        sp = (1 << (s & 63)) | (1 << ((s >> 6) & 63)) | (1 << ((s >> 12) & 63))
        w = sp if mode == 0 else (mask ^ sp)
        acc = 0
        rem = w
        while rem:
            bit = rem & (-rem & mask)
            tz = (bit & -bit).bit_length() - 1
            acc = (acc * 31 + tz + 1) & mask
            rem ^= bit
        h = (h + acc) & mask
    return h


def build(out):
    cp = classpath()
    OUT_DIR.mkdir(parents=True, exist_ok=True)
    bins = {}
    counters = {}
    ir_notes = {}

    small_oracle = {name: oracle(mode, 2000) for name, mode, _ in CASES}
    full_answers = {}

    for vname, src in VARIANTS:
        sp = OUT_DIR / f"{vname}.fixed"
        sp.write_text(src)
        exe = out / vname
        compile_native("fixed", sp, "fold_bits", exe, cp, "--save-temps")
        bins[vname] = exe

        ll = (out / f"{vname}.ll").read_text()
        ir_notes[vname] = {
            "cttz_i64_count": ll.count("llvm.cttz.i64"),
            "fx_alloc_calls": ll.count("@fx_alloc("),
            "fx_kframe_alloc_calls": ll.count("@fx_kframe_alloc("),
            "has_table_call": "fx_t_" in ll,
        }
        if vname == "foldSetBits":
            (OUT_DIR / "foldSetBits.ll").write_text(ll)

        mp = subprocess.run(["java", "-cp", cp, "fixed.Main", "compile", "--explain-memory", "--format", "json", str(sp)],
                            cwd=ROOT, capture_output=True, text=True)
        (OUT_DIR / f"explain_{vname}.json").write_text(mp.stdout)

        s_exe = out / f"{vname}_stats"
        subprocess.run(["java", "-cp", cp, "fixed.Main", "ship", "--stats", str(sp), "-o", str(s_exe)],
                       cwd=ROOT, check=True)

        for cname, mode, n in CASES:
            p_small = subprocess.run([exe], input=f"{2000 * 10 + mode}\n", text=True, capture_output=True, check=True)
            if int(p_small.stdout.strip()) != small_oracle[cname]:
                raise AssertionError((vname, cname, p_small.stdout, small_oracle[cname]))

            p_full = subprocess.run([s_exe], input=f"{n * 10 + mode}\n", text=True, capture_output=True, check=True,
                                    env=dict(os.environ, FIXED_RT_LANES="1", FIXED_RT_STATS="1"))
            ans = int(p_full.stdout.strip())
            if cname in full_answers:
                if ans != full_answers[cname]:
                    raise AssertionError(f"Mismatch on {cname}: {vname} got {ans} vs {full_answers[cname]}")
            else:
                full_answers[cname] = ans
            st = json.loads(p_full.stderr)
            st.pop("wall_ns", None)
            st.pop("peak_rss_kb", None)
            counters.setdefault(cname, {})[vname] = st

    (OUT_DIR / "counters.json").write_text(json.dumps(counters, indent=2, sort_keys=True) + "\n")
    (OUT_DIR / "ir_notes.json").write_text(json.dumps(ir_notes, indent=2, sort_keys=True) + "\n")
    return bins, full_answers


def measure(out, bins, answers):
    cpus = sorted(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpus[0]})
    os.environ["FIXED_RT_LANES"] = "1"
    jobs = [(cname, mode, n, vname) for cname, mode, n in CASES for vname, _ in VARIANTS]
    rng = random.Random(47044)
    rows = []
    for r in range(-1, TRIALS):
        rng.shuffle(jobs)
        for cname, mode, n, vname in jobs:
            inp = out / f"in_{cname}"
            inp.write_text(f"{n * 10 + mode}\n")
            rss, wall, cpu = core.trial(bins[vname], inp, answers[cname])
            if r >= 0:
                rows.append((cname, vname, n, r, answers[cname], cpu, wall, rss))
        print("foldSetBits round", r, "done", flush=True)
    return rows


def summarize(rows):
    out = []
    for key in sorted({r[:3] for r in rows}):
        batch = [r for r in rows if r[:3] == key]
        cpu = median(r[5] for r in batch)
        wall = median(r[6] for r in batch)
        rss = median(r[7] for r in batch)
        mad = median(abs(r[6] - wall) for r in batch)
        ns_per_word = wall / key[2]
        out.append((*key, round(wall / 1e6, 3), round(mad / 1e6, 3), round(cpu / 1000, 3),
                    round(ns_per_word, 3), round(rss / 1024, 3)))
    return out


def save(rows):
    core.write(OUT_DIR / "samples.csv", "case variant words round answer cpu_us wall_ns rss_kib", rows)
    core.write(OUT_DIR / "results.csv", "case variant words wall_ms mad_ms cpu_ms ns_per_word peak_mib", summarize(rows))


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        bins, answers = build(Path(tmp))
        save(measure(Path(tmp), bins, answers))
