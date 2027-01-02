"""Linux single-core scaling experiment. Run from any working directory."""
import csv
import math
import os
import random
import statistics
import subprocess
import tempfile
import time
from pathlib import Path

from run import HERE, PROGRAMS, child_us, classpath, compile_native

DIR = HERE / "scale"
SOURCES = {name: PROGRAMS / f"scalar/scale.{ext}" for name, ext in (
    ("fixed", "fixed"), ("rust", "rs"), ("bend", "bend"), ("goose", "goose")
)}
SOURCES["blood"] = HERE / "blood/src/scale.blood"
CASES = {1: ("recurrence", 16_000_000), 2: ("gcd", 1_000_000), 3: ("decimal", 2_000_000)}
ROUNDS = 7


def reference(mode, sizes):
    """Compute each prefix once, independently of the native toolchains."""
    x, total, previous = 17, 0, 0
    answers = {}
    for n in sorted(sizes):
        for _ in range(previous, n):
            y = (25173 * x + 13849) % 65521
            if mode == 2:
                total += math.gcd(x, y)
            elif mode == 3:
                total += int(f"1{y}")
            x = y
        answers[n] = x if mode == 1 else total % 1_000_000_007
        previous = n
    return answers


def trial(exe, stream, expected):
    stream.seek(0)
    before = child_us()
    start = time.perf_counter_ns()
    result = subprocess.run([exe], stdin=stream, stdout=subprocess.PIPE, check=True)
    wall_ns = time.perf_counter_ns() - start
    cpu_us = child_us() - before
    if result.stdout != f"{expected}\n".encode():
        raise ValueError(f"{exe} on {stream.name}: expected {expected}, got {result.stdout!r}")
    return cpu_us, wall_ns


def measure(out, rounds=ROUNDS):
    rng = random.Random(47040)
    rows = []
    for mode, (name, unit) in CASES.items():
        sizes = [0, unit, 2 * unit, 4 * unit]
        answers = reference(mode, [*sizes, 1, 23, 65521])
        for n, expected in answers.items():
            path = out / f"{name}-{n}.in"
            path.write_text(f"{10 * n + mode}\n")
            with path.open("rb") as stream:
                for lang in SOURCES:
                    trial(out / lang, stream, expected)
        print(f"{name}: all checks and warmups passed", flush=True)
        jobs = [(lang, n) for lang in SOURCES for n in sizes]
        for i in range(rounds):
            rng.shuffle(jobs)
            for lang, n in jobs:
                with (out / f"{name}-{n}.in").open("rb") as stream:
                    cpu, wall = trial(out / lang, stream, answers[n])
                rows.append((name, lang, n, i, answers[n], cpu, wall))
    return rows


def summarize(rows):
    for name, unit in CASES.values():
        sizes = [0, unit, 2 * unit, 4 * unit]
        for lang in SOURCES:
            group = [r for r in rows if r[:2] == (name, lang)]
            def medians(index):
                return [statistics.median(r[index] for r in group if r[2] == n) for n in sizes]
            cpu, wall = medians(5), medians(6)
            slope, intercept = statistics.linear_regression(sizes, cpu)
            wall_slope = statistics.linear_regression(sizes, wall).slope
            mad = statistics.median(abs(r[5] - cpu[-1]) for r in group if r[2] == sizes[-1])
            yield (name, lang, sizes[-1], round(slope * 1000, 3), round(wall_slope, 3),
                   round(intercept, 1), *cpu, mad, round(wall[-1] / 1e6, 3))


def write_results(rows):
    with (DIR / "samples.csv").open("w") as f:
        writer = csv.writer(f, lineterminator="\n")
        writer.writerow("kernel language count round checksum cpu_us wall_ns".split())
        writer.writerows(rows)
    with (DIR / "results.csv").open("w") as f:
        writer = csv.writer(f, lineterminator="\n")
        writer.writerow(("kernel language max_count cpu_ns_per_item wall_ns_per_item "
                         "intercept_us cpu_zero_us cpu_quarter_us cpu_half_us cpu_full_us "
                         "cpu_full_mad_us wall_full_ms").split())
        writer.writerows(summarize(rows))


def main():
    with tempfile.TemporaryDirectory() as tmp:
        out = Path(tmp)
        cp = classpath()
        for lang, src in SOURCES.items():
            compile_native(lang, src, "scale", out / lang, cp)
        cpu = int(os.getenv("BENCH_CPU", min(os.sched_getaffinity(0))))
        os.sched_setaffinity(0, {cpu})
        print(f"Running on CPU {cpu}", flush=True)
        write_results(measure(out))


if __name__ == "__main__":
    main()
