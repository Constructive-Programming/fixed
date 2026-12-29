"""Checked, single-core continuation workloads. Fixed is explicitly opt-in."""
import argparse
import csv
import os
import random
import statistics
import subprocess
import tempfile
import time
from functools import lru_cache
from pathlib import Path

from run import child_us, HERE, classpath, compile_native

DIR = HERE / "continuations"
PEERS = {"rust": DIR / "main.rs", "goose": DIR / "main.goose",
         "bend": DIR / "main.bend", "blood": HERE / "blood/src/continuations.blood"}
CASES = {1: ("linear", 200000), 2: ("affine", 300000),
         3: ("fork", 12000), 4: ("prune", 48000), 5: ("replay", 150000)}
MOD = 65521


def step(x):
    return (25173 * x + 13849) % MOD


def reference(mode, sizes):
    """Use affine map composition, an explicit stack and cached subtree sums."""
    @lru_cache(maxsize=900000)
    def tree(depth, x):
        if not depth:
            return x
        if mode == 4 and x % 7 == 0:
            return 0
        y = step(x)
        return (tree(depth-1, y) + tree(depth-1, (y+1) % MOD)) % MOD

    a, b = 25173, 13849
    for _ in range(8):
        a, b = a*a % MOD, (a+1)*b % MOD
    answers = {0: 17}
    x = 17
    for i in range(1, max(sizes)+1):
        if mode == 1:
            x = (a*x + b) % MOD
        elif mode in (2, 5):
            stack = []
            for _ in range(64 if mode == 2 else 128):
                stack.append(x)
                x = step(x)

            def resume(value):
                for saved in reversed(stack):
                    value = (step(value) + saved) % MOD
                return value

            if mode == 2:
                x = step(resume(step(x)))
            else:
                x = (resume(x) + 3*resume((x+1) % MOD)) % MOD
        else:
            x = tree(12, x)
        x = (x+i) % MOD
        if i in sizes:
            answers[i] = x
    tree.cache_clear()
    return answers


def trial(exe, path, expected):
    # GNU time reports the executable's peak RSS without the Python parent's heap.
    stats = exe.parent / "usage"
    with path.open("rb") as stream:
        before = child_us()
        start = time.perf_counter_ns()
        result = subprocess.run(["/usr/bin/time", "-f", "%M %e", "-o", stats, exe],
                                stdin=stream, stdout=subprocess.PIPE, check=True, timeout=120)
        elapsed = time.perf_counter_ns()-start
        cpu_us = child_us()-before
    if result.stdout != f"{expected}\n".encode():
        raise ValueError(f"{exe.name} on {path.name}: wanted {expected}, got {result.stdout!r}")
    return int(stats.read_text().split()[0]), elapsed, cpu_us


def write(path, fields, rows):
    with path.open("w", newline="") as f:
        writer = csv.writer(f, lineterminator="\n")
        writer.writerow(fields.split())
        writer.writerows(rows)


def run(out, include_fixed, *, variants=None, destination=DIR):
    sources = PEERS.copy() if variants is None else variants.copy()
    if include_fixed and variants is None:
        sources.update(direct=DIR / "direct.fixed", effects=DIR / "effects.fixed")
    cp = classpath() if include_fixed else None
    for lang, src in sources.items():
        compile_native("fixed" if src.suffix == ".fixed" else lang, src,
                       "continuations", out / lang, cp)
    cpu = int(os.getenv("BENCH_CPU", min(os.sched_getaffinity(0))))
    os.sched_setaffinity(0, {cpu})
    os.environ.update(BENDRTS="--threads 1 --gpu off", FIXED_RT_LANES="1")
    rng = random.Random(47040)
    samples, summary = [], []
    for mode, (case, n) in CASES.items():
        sizes = {0, 1, 2, 17, n//4, n}
        answers = reference(mode, sizes)
        for count in sorted(sizes):
            path = out / f"{case}-{count}"
            path.write_text(f"{10*count+mode}\n")
            for lang in sources:
                trial(out / lang, path, answers[count])
        print(case, "validated", flush=True)
        jobs = [(lang, count) for lang in sources for count in (n//4, n)]
        for r in range(7):
            rng.shuffle(jobs)
            for lang, count in jobs:
                path = out / f"{case}-{count}"
                rss, elapsed, cpu_us = trial(out / lang, path, answers[count])
                samples.append((case, lang, count, r, answers[count], cpu_us, elapsed, rss, cpu))
        for lang, count in sorted(jobs):
            group = [s for s in samples if s[:3] == (case, lang, count)]
            med = [statistics.median(s[j] for s in group) for j in (5, 6, 7)]
            mad = statistics.median(abs(s[5]-med[0]) for s in group)
            summary.append((case, lang, count, *med, mad, round(med[0]*1000/count, 2)))
    prefix = "core-" if variants is not None else ("combined-" if include_fixed else "")
    write(destination / (prefix+"samples.csv"), "case language batches round answer cpu_us wall_ns rss_kib cpu", samples)
    write(destination / (prefix+"results.csv"), "case language batches cpu_us wall_ns rss_kib cpu_mad_us ns_per_batch", summary)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--with-fixed", action="store_true")
    with tempfile.TemporaryDirectory() as tmp:
        run(Path(tmp), parser.parse_args().with_fixed)
