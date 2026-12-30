"""Controlled 4-way Fixed histogram comparison (arithmetic, native xor-only, full native shifts,
temporary LLVM probe) alongside Bend, serial Bend and C on 2^22 and 2^24 keys across 1/2/4/8/16 CPUs.
"""
import csv
import hashlib
import json
import os
from pathlib import Path
import random
import re
from statistics import median
import subprocess
import sys
import tempfile

COMP = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(COMP))

import memory
import multicore
from run import ROOT, classpath, compile_native

OUT_DIR = Path(__file__).resolve().parent / "histogram"
SIZES = (22, 24)
ANSWERS = {22: 2193965948, 24: 3619189904}
WIDTHS = (1, 2, 4, 8, 16)
TRIALS = 9

XOR_ONLY_SRC = """use std.io.Console

type Words = RandomAccess of (u32, u64) + Updating of (u32, u64)

fn xorWord(a: N is Bits, b: N) -> N = a.xor(b)

fn prng(x: u32) -> u32 =
    let a = xorWord(x, x.wrappingMul(8192))
    let b = xorWord(a, a / 131072)
    xorWord(b, b.wrappingMul(32))

fn key(i: u32) -> u32 =
    prng(prng(i.wrappingAdd(1).wrappingMul(2654435761).wrappingAdd(7))) % 256

fn generate(n: u64) -> Words with Overflow =
    Updating.tabulate(n, (i) -> key(i.toU32()))

fn zeros() -> Words = Updating.tabulate(256, (_) -> 0)

rec fn count(keys: is RandomAccess of (u32, u64), bins: Words, n: u64) -> Words with Overflow + OutOfBounds =
    if n == 0: bins
    else:
        let k = keys.at(keys.size() - n).toU64()
        let next = bins.at(k).wrappingAdd(1)
        count(keys, bins.set(k, next), n - 1)

rec fn digest(bins: is RandomAccess of (u32, u64), n: u64, h: u32) -> u32 with Overflow + OutOfBounds =
    if n == 0: h
    else: digest(bins, n - 1, xorWord(h.wrappingMul(2654435761), bins.at(256 - n)))

fn main() -> () with Console + Overflow + OutOfBounds =
    let keys = generate(4194304)
    let bins = count(keys, zeros(), keys.size())
    Console.printLine(digest(bins, 256, 0).show())
"""

NATIVE_SHIFTS_SRC = """use std.io.Console

type Words = RandomAccess of (u32, u64) + Updating of (u32, u64)

fn mix(x: N is Bits) -> N =
    let a = x.xor(x.shiftLeft(13))
    let b = a.xor(a.shiftRightLogical(17))
    b.xor(b.shiftLeft(5))

fn indices(n: u64) -> List of u64 =
    List.unfold(0, (i, build) ->
        if i >= n: List.Nil else: List.Cons(i, build(i + 1))
    )

fn key(i: u32) -> u32 =
    mix(mix(i.wrappingAdd(1).wrappingMul(2654435761).wrappingAdd(7))).and(255)

fn generate(n: u64) -> Words with Overflow =
    Updating.tabulate(n, (i) -> key(i.toU32()))

fn zeros() -> Words = Updating.tabulate(256, (_) -> 0)

fn count(keys: is RandomAccess of (u32, u64)) -> Words with OutOfBounds =
    indices(keys.size()).fold(zeros(), (bins, i) ->
        let k = keys.at(i).toU64()
        bins.set(k, bins.at(k).wrappingAdd(1))
    )

fn digest(bins: is RandomAccess of (u32, u64)) -> u32 with OutOfBounds =
    indices(256).fold(0 is u32, (h, i) ->
        h.wrappingMul(2654435761).xor(bins.at(i))
    )

fn main() -> () with Console + Overflow + OutOfBounds =
    let keys = generate(4194304)
    let bins = count(keys)
    Console.printLine(digest(bins).show())
"""


def pinned(path):
    org, repo, rev, filename = path.split("/", 3)
    p = Path("/tmp/fxcmp") / ("Bend" if repo == "bend" else repo) / filename
    if repo == "rust":
        p = Path("/tmp/fxcmp/vec.rs")
    content = p.read_bytes()
    if hashlib.sha256(content).hexdigest() != memory.PINS[path]:
        raise ValueError(path)
    return content.decode()


memory.upstream = pinned


def build(out):
    cp = classpath()
    OUT_DIR.mkdir(parents=True, exist_ok=True)
    (OUT_DIR / "histogram_xor_only.fixed").write_text(XOR_ONLY_SRC)
    (OUT_DIR / "histogram_native.fixed").write_text(NATIVE_SHIFTS_SRC)
    subprocess.run(["cc", "-O2", memory.DIR / "measure.c", "-o", out / "measure"], check=True)
    bend = memory.upstream(memory.BEND + "histogram/main.bend")
    twin = out / "twin.c"
    twin.write_text(memory.upstream(multicore.C_SOURCE))
    arith_src = (memory.DIR / "histogram.fixed").read_text()

    counters = {}
    ir_summary = {}

    for d in SIZES:
        n = 1 << d
        for name, template in (("arith", arith_src), ("xor_only", XOR_ONLY_SRC), ("native", NATIVE_SHIFTS_SRC)):
            path = out / f"{name}{d}.fixed"
            path.write_text(memory.replace_once(template, "generate(4194304)", f"generate({n})"))
            compile_native("fixed", path, "", out / f"{name}{d}", cp, "--save-temps")
            if name == "arith":
                multicore.native_probe(out, f"arith{d}", f"probe{d}")

        if d == 22:
            for name in ("arith", "xor_only", "native"):
                src_path = out / f"{name}22.fixed"
                stats_bin = out / f"{name}22_stats"
                subprocess.run(["java", "-cp", cp, "fixed.Main", "ship", "--stats", str(src_path),
                                "-o", str(stats_bin)], cwd=ROOT, check=True)
                p = subprocess.run([str(stats_bin)], capture_output=True, text=True, check=True,
                                   env=dict(os.environ, FIXED_RT_LANES="1", FIXED_RT_STATS="1"))
                if int(p.stdout.strip()) != ANSWERS[22]:
                    raise RuntimeError((name, p.stdout))
                st = json.loads(p.stderr)
                st.pop("wall_ns", None)
                st.pop("peak_rss_kb", None)
                counters[name] = st

                ll_text = (out / f"{name}22.ll").read_text()
                ir_summary[name] = {
                    "xor_i32_count": len(re.findall(r"\bxor i32\b", ll_text)),
                    "shl_i32_count": len(re.findall(r"\bshl i32\b", ll_text)),
                    "lshr_i32_count": len(re.findall(r"\blshr i32\b", ll_text)),
                    "and_i32_count": len(re.findall(r"\band i32\b", ll_text)),
                    "has_mix_u32": "mix[u32]" in ll_text or "fx_u_mix" in ll_text,
                    "has_table_call": "fx_t_" in ll_text,
                }
                mem = subprocess.run(["java", "-cp", cp, "fixed.Main", "compile", "--explain-memory", "--format", "json",
                                      str(src_path)], cwd=ROOT, capture_output=True, text=True)
                (OUT_DIR / f"explain_{name}.json").write_text(mem.stdout)
                if name == "native":
                    (OUT_DIR / "native22.ll").write_text(ll_text)

        for b in (0, 11):
            src = bend
            for knob, old, new in (("size", 24, d), ("depth", 11, b), ("rounds", 128, 1)):
                prefix = f"def {knob}() -> Nat:\n  "
                src = memory.replace_once(src, prefix + str(old) + "n", prefix + str(new) + "n")
            path = out / f"hist{d}_{b}.bend"
            path.write_text(src)
            name = "bend" if b else "serial"
            compile_native("bend", path, "", out / f"{name}{d}", cp)
        subprocess.run(["clang", "-O3", f"-DD={d}", "-DB=0", "-DR=1", twin,
                        "-o", out / f"c{d}"], check=True)

    (OUT_DIR / "counters.json").write_text(json.dumps(counters, indent=2, sort_keys=True) + "\n")
    (OUT_DIR / "ir_summary.json").write_text(json.dumps(ir_summary, indent=2, sort_keys=True) + "\n")


def measure(out, parallel_names=("arith", "xor_only", "native", "probe", "bend"), serial_names=("serial", "c")):
    cpus = sorted(os.sched_getaffinity(0))
    if len(cpus) < max(WIDTHS):
        raise RuntimeError("Need 16 available logical CPUs")
    cpus = cpus[8:] + cpus[:8]
    jobs = [(d, name, n) for d in SIZES for name in (*parallel_names, *serial_names)
            for n in (WIDTHS if name in parallel_names else (1,))]
    rng = random.Random(47040)
    rows = []
    try:
        for i in range(-1, TRIALS):
            rng.shuffle(jobs)
            for d, name, n in jobs:
                os.sched_setaffinity(0, cpus[:n])
                env = dict(os.environ, FIXED_RT_LANES=str(n), BENDRTS=f"--threads {n} --gpu off")
                p = subprocess.run([out / "measure", out / f"{name}{d}"], env=env, capture_output=True)
                if p.returncode or p.stdout != f"{ANSWERS[d]}\n".encode():
                    raise RuntimeError((name, d, n, p.stdout, p.stderr))
                label, cpu, wall, rss, _, _ = p.stderr.split()
                if label != b"usage":
                    raise ValueError(p.stderr)
                if i >= 0:
                    rows.append((d, name, n, i, int(wall), int(cpu), int(rss), ANSWERS[d]))
            print("histogram round", i, "done", flush=True)
    finally:
        os.sched_setaffinity(0, cpus)
    return rows


def summary(rows):
    baseline = {}
    for key in sorted({r[:3] for r in rows}):
        batch = [r for r in rows if r[:3] == key]
        wall, cpu, rss = [median(c) for c in list(zip(*batch))[4:7]]
        mad = median(abs(r[4] - wall) for r in batch)
        if key[2] == 1:
            baseline[key[:2]] = wall
        occupancy = median(r[5] * 1000 / r[4] for r in batch)
        yield (*key, round(wall / 1e6, 3), round(mad / 1e6, 3), round(cpu / 1000, 3),
               round(occupancy, 3), round(baseline[key[:2]] / wall, 3), round(rss / 1024, 3))


def save(rows, destination=OUT_DIR):
    for name, header, data in (
        ("samples", "log2_keys program workers round wall_ns cpu_us rss_kib checksum", rows),
        ("results", "log2_keys program workers wall_ms mad_ms cpu_ms cpu_equivalents speedup peak_mib",
         summary(rows)),
    ):
        with (destination / (name + ".csv")).open("w") as f:
            writer = csv.writer(f, lineterminator="\n")
            writer.writerow(header.split())
            writer.writerows(data)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        build(Path(tmp))
        save(measure(Path(tmp)))
