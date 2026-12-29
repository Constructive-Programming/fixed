"""Linux benchmark runner. Use --with-fixed only after operation support lands."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from functools import lru_cache
import math
import os
import random
from statistics import median
import subprocess
import tempfile
import time
from pathlib import Path

from continuations import DIR, MOD, step, trial, write
from run import HERE, child_us, classpath, compile_native

OUT = DIR / "extended"
PEERS = {"rust": OUT / "main.rs", "goose": OUT / "main.goose",
         "bend": OUT / "main.bend", "blood": HERE / "blood/src/extended.blood"}
CASES = {
    1: ("fib", (37,)), 2: ("abort", (2000000,)), 3: ("generator", (200000,)),
    4: ("depth", (1, 32, 128, 512)), 5: ("repeated", (2000000,)),
    6: ("nested", (200000,)), 7: ("bst", (16,)), 8: ("queens", (1,)),
    9: ("immutable", (20, 22)), 10: ("mutable", (20, 22)),
}
ROUNDS = 5


@lru_cache(maxsize=1)
def columns():
    """Independent bitset solver, enumerating only available squares."""
    mask = (1 << 13) - 1

    def solve(c, l, r):
        if c == mask:
            return 1
        available = mask & ~(c | l | r)
        total = 0
        while available:
            b = available & -available
            available -= b
            total += solve(c | b, (l | b) << 1, (r | b) >> 1)
        return total

    result = tuple(solve(1 << j, 2 << j, (1 << j) >> 1) for j in range(13))
    assert sum(result) == 73712
    return result


def scalar(mode, n, x):
    if mode == 2:
        for _ in range(16):
            x = step(x)
    elif mode == 3:
        total = 0
        for _ in range(128):
            total += x
            x = step(x)
        x = (total + x) % MOD
    elif mode == 4:
        saved = []
        for _ in range(n):
            saved.append(x)
            x = step(x)
        x = step(x)
        for v in reversed(saved):
            x = (step(x) + v) % MOD
        x = step(x)
    elif mode == 5:
        x = sum(step((x+i) % MOD) for i in range(8)) % MOD
    elif mode == 6:
        for _ in range(64):
            x = step((step(x)+1) % MOD)
    else:
        raise ValueError(mode)
    return x


@lru_cache(maxsize=None)
def reference(mode, n):
    if mode == 1:
        a, b = 0, 1
        for _ in range(n):
            a, b = b, a+b
        return a
    if mode == 7:
        return math.comb(2*n, n) // (n+1)
    if mode == 8:
        return sum(columns()[n//100::n%100])
    if mode in (9, 10):
        # The digest is affine. Compute the common hash once, then account
        # for the seed and the contribution of the single changed element.
        size = 1 << n
        h = 0
        for i in range(size):
            h = (step(h) + step(i % MOD)) % MOD
        total = 0
        for k in range(1, 5):
            index = size//2+k
            delta = k-step(index % MOD) if mode == 10 else 0
            total += (h + k*pow(25173, size, MOD)
                      + delta*pow(25173, size-index-1, MOD)) % MOD
        return total
    b = scalar(mode, n, 0)
    a = (scalar(mode, n, 1)-b) % MOD
    x = 17
    for i in range(1, (32768 if mode == 4 else n)+1):
        x = (a*x + b + i) % MOD
    return x


def parallel(exe, paths, cpus):
    # Each worker runs an independent first-column stripe. All output is
    # checked by stripe so duplicate and missing columns cannot cancel.
    def worker(job):
        i, cpu = job
        stats = exe.parent / f"usage-{i}"
        with paths[i].open("rb") as stream:
            result = subprocess.run(["taskset", "-c", str(cpu), "/usr/bin/time",
                                     "-o", stats, "-f", "%M", exe], stdin=stream,
                                    stdout=subprocess.PIPE, check=True, timeout=120)
        return result.stdout, int(stats.read_text().strip())

    before = child_us()
    start = time.perf_counter_ns()
    with ThreadPoolExecutor(max_workers=len(cpus)) as pool:
        results = list(pool.map(worker, enumerate(cpus)))
    wall = time.perf_counter_ns()-start
    cpu_us = child_us()-before
    for i, (stdout, _) in enumerate(results):
        if stdout != f"{reference(8, i*100+len(cpus))}\n".encode():
            raise ValueError((exe, i, stdout))
    return max(rss for _, rss in results), wall, cpu_us


def measure(out, sources, cpus, rounds=ROUNDS):
    rng = random.Random(47041)
    rows, summary = [], []
    for mode, (case, sizes) in CASES.items():
        jobs = []
        for n in sizes:
            path = out / f"{mode}-{n}.in"
            path.write_text(f"{100*n+mode}\n")
            expected = reference(mode, n)
            jobs.extend((lang, n, 1, path, expected) for lang in sources)
        if mode == 8:
            for count in (1, 2, 4, 8):
                if count > len(cpus):
                    break
                paths = []
                for i in range(count):
                    path = out / f"queens-{count}-{i}.in"
                    path.write_text(f"{(i*100+count)*100+8}\n")
                    paths.append(path)
                jobs.extend((lang, 13, count, paths, sum(columns())) for lang in sources)
        for r in range(-1, rounds):
            rng.shuffle(jobs)
            for lang, n, workers, path, expected in jobs:
                if isinstance(path, list):
                    os.sched_setaffinity(0, cpus[:workers])
                    result = parallel(out / lang, path, cpus[:workers])
                    label = "parallel_queens"
                else:
                    os.sched_setaffinity(0, cpus[:1])
                    result = trial(out / lang, path, expected)
                    label = case
                if r >= 0:
                    rss, wall, cpu = result
                    rows.append((label, lang, n, workers, r, expected, cpu, wall, rss))
        print(case, "validated", flush=True)
    for key in sorted({s[:4] for s in rows}):
        group = [s for s in rows if s[:4] == key]
        cpu, wall, rss = [median(row[i] for row in group) for i in (6, 7, 8)]
        mad = median(abs(row[7]-wall) for row in group)
        summary.append((*key, cpu, wall, rss, mad))
    return rows, summary


def run(include_fixed, direct_only=False):
    sources = PEERS.copy()
    if include_fixed:
        sources.update(direct=OUT / "direct.fixed", effects=OUT / "effects.fixed")
    if direct_only:
        sources = {"direct": OUT / "direct.fixed"}
    cp = classpath() if include_fixed or direct_only else None
    cpus = sorted(os.sched_getaffinity(0))
    with tempfile.TemporaryDirectory() as tmp:
        out = Path(tmp)
        for lang, src in sources.items():
            compile_native("fixed" if src.suffix == ".fixed" else lang,
                           src, "extended", out / lang, cp)
        os.environ.update(BENDRTS="--threads 1 --gpu off", FIXED_RT_LANES="1")
        try:
            rows, summary = measure(out, sources, cpus)
        finally:
            os.sched_setaffinity(0, cpus)
    prefix = "baseline-" if direct_only else ("combined-" if include_fixed else "")
    write(OUT / (prefix+"samples.csv"),
          "case language parameter workers round answer cpu_us wall_ns max_worker_kib", rows)
    write(OUT / (prefix+"results.csv"),
          "case language parameter workers cpu_us wall_ns max_worker_kib wall_mad_ns", summary)


def native_lanes(variant):
    """One process per trial, with Fixed's own scheduler and 13 independent columns."""
    cp = classpath()
    cpus = sorted(os.sched_getaffinity(0))
    rows = []
    rng = random.Random(47041)
    with tempfile.TemporaryDirectory() as tmp:
        out = Path(tmp)
        empty = out / "empty.in"
        empty.touch()
        jobs = []
        for lang in (("direct", "effects") if variant == "both" else (variant,)):
            src = out / f"{lang}.fixed"
            body = (OUT / src.name).read_text().split("fn main()", 1)[0]
            src.write_text(body + (OUT / "lanes.fixed.inc").read_text())
            compile_native("fixed", src, "extended", out / lang, cp)
            jobs.extend((lang, n) for n in (1, 2, 4, 8) if n <= len(cpus))
        try:
            for r in range(-1, ROUNDS):
                rng.shuffle(jobs)
                for lang, n in jobs:
                    os.sched_setaffinity(0, cpus[:n])
                    os.environ["FIXED_RT_LANES"] = str(n)
                    rss, wall, cpu = trial(out / lang, empty, 73712)
                    if r >= 0:
                        rows.append((lang, n, r, cpu, wall, rss))
        finally:
            os.sched_setaffinity(0, cpus)
    filename = "native-lanes.csv" if variant == "both" else f"native-lanes-{variant}.csv"
    write(OUT / filename, "language lanes round cpu_us wall_ns rss_kib", rows)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--with-fixed", action="store_true")
    group.add_argument("--direct-only", action="store_true")
    group.add_argument("--fixed-lanes", nargs="?", const="both", choices=("both", "direct", "effects"))
    args = parser.parse_args()
    if args.fixed_lanes:
        native_lanes(args.fixed_lanes)
    else:
        run(args.with_fixed, args.direct_only)
