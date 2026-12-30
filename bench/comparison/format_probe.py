"""Isolate unsigned formatting using temporary builds of the same Fixed IR."""
import csv
import os
from pathlib import Path
import random
import subprocess
import tempfile

from run import classpath, compile_native
from scale import DIR, SOURCES, reference, trial

OLD = '    return str_of(buf, snprintf(buf, sizeof buf, "%" PRIu64, v));'
NEW = """    char *end = buf + sizeof buf;
    char *p = end;
    do {
        *--p = (char)('0' + v % 10);
        v /= 10;
    } while (v);
    return str_of(p, end - p);"""


def probe(out):
    compile_native("fixed", SOURCES["fixed"], "scale", out / "fixed", classpath(), "--save-temps")
    runtime = (out / "fixed_rt.c").read_text()
    if runtime.count(OLD) != 1:
        raise RuntimeError("Review the current fx_show_u64 implementation before running this probe")
    variants = ["snprintf", "digits"]
    for variant in variants:
        src = out / (variant + ".c")
        src.write_text(runtime if variant == "snprintf" else runtime.replace(OLD, NEW))
        bc = src.with_suffix(".bc")
        subprocess.run(["clang", "-O2", "-std=c11", "-c", "-emit-llvm", src, "-o", bc], check=True)
        subprocess.run(["clang", "-O2", "-Wno-override-module", "-o", out / variant,
                        out / "fixed.ll", "-Xclang", "-mlink-builtin-bitcode", "-Xclang", bc,
                        "-lm"], check=True)
    os.sched_setaffinity(0, {int(os.getenv("BENCH_CPU", min(os.sched_getaffinity(0))))})
    rng = random.Random(47040)
    rows = []
    for n, expected in reference(3, [0, 1, 32760, 8_000_000]).items():
        path = out / "input"
        path.write_text(f"{10 * n + 3}\n")
        with path.open("rb") as stream:
            for i in range(-1, 9 if n == 8_000_000 else 0):
                rng.shuffle(variants)
                for variant in variants:
                    cpu, wall = trial(out / variant, stream, expected)
                    if i >= 0:
                        rows.append((variant, n, i, expected, cpu, wall))
    with (DIR / "format_probe.csv").open("w") as f:
        writer = csv.writer(f, lineterminator="\n")
        writer.writerow("variant count round checksum cpu_us wall_ns".split())
        writer.writerows(rows)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        probe(Path(tmp))
