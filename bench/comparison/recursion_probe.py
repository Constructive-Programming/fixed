"""Isolate Goose base-case inlining, GCC recursion and Fixed source equivalents."""
import os
from pathlib import Path
import random
import re
from statistics import median
import subprocess
import tempfile

from continuation_extra import OUT, reference
from continuations import trial, write
from run import classpath, compile_native

DEST = OUT.parent / "recursion"


def fixed_program(fuel, peel, wrap):
    s = (OUT / "direct.fixed").read_text()
    if not fuel:
        s = s.replace("trees(fuel: u32, ", "trees(").replace(" || fuel == 0: 0\n        else: trees", ": 0\n        else: trees")
        s = s.replace("trees(fuel - 1, ", "trees(").replace("trees(34, n, 1)", "trees(n, 1)")
    if peel:
        s = s.replace("else: fib(n - 1).wrappingAdd(fib(n - 2))", """else:
        let a = if n < 3: n - 1 else: fib(n - 1)
        let b = if n < 4: n - 2 else: fib(n - 2)
        a.wrappingAdd(b)""")
        prefix = "fuel - 1, " if fuel else ""
        left = f"trees({prefix}keys - 1, slots + 1)"
        right = f"trees({prefix}keys, slots - 1)"
        s = s.replace(f"else: {left} + {right}", f"""else:
            let next = slots + 1
            let a = if keys == 1: 1 else: trees({prefix}keys - 1, next)
            let b = if slots == 1: 0 else: {right}
            a + b""")
    if wrap:
        s = s.replace("let next = slots + 1", "let next = slots.wrappingAdd(1)").replace("            a + b\n", "            a.wrappingAdd(b)\n")
    return s


def build(out):
    src = OUT / "main.goose"
    subprocess.run(["goose", "--emit-runtime", "runtime.c"], check=True, cwd=out)
    subprocess.run(["goose", src, "-o", "goose.c"], check=True, cwd=out)
    text = (out / "goose.c").read_text()
    # Undo only the four leaf shortcuts in this pinned compiler's generated C.
    pattern = r"        if [^\n]+ \{\n            (t\d+) = [^;]+;\n        \} else \{\n            (t\d+) = ((?:fib|trees)_g\([^;]+\));\n            \1 = \2;\n        \}"
    bare, count = re.subn(pattern, r"        \1 = \3;", text)
    if count != 4:
        raise ValueError(f"expected four Goose shortcuts, found {count}")
    (out / "bare.c").write_text(bare)
    names = []
    for compiler in ("gcc", "clang"):
        subprocess.run([compiler, "-O2", "-c", "runtime.c", "-o", compiler + ".o"], check=True, cwd=out)
        for variant in ("goose", "bare"):
            for depth in (("default", "zero") if compiler == "gcc" else ("default",)):
                flags = [] if depth == "default" else ["--param=max-inline-recursive-depth-auto=0",
                                                       "--param=max-inline-recursive-depth=0"]
                name = f"{variant}-{compiler}-{depth}"
                subprocess.run([compiler, "-O2", *flags, variant + ".c", compiler + ".o",
                                "-lm", "-pthread", "-ldl", "-o", name], check=True, cwd=out)
                names.append(name)
    cp = classpath()
    for name, options in (("direct", (True, False, False)), ("leaf", (True, True, False)),
                          ("nofuel", (False, False, False)), ("both", (False, True, False)),
                          ("wrapping", (False, True, True))):
        path = out / (name + ".fixed")
        path.write_text(fixed_program(*options))
        compile_native("fixed", path, "extended", out / name, cp)
        names.append(name)
    return names


def measure(out, names, prefix=""):
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    os.environ.update(FIXED_RT_LANES="1", GOOSE_THREADS="1")
    rng = random.Random(1317)
    rows = []
    for mode, case, sizes in ((1, "fib", (0, 1, 2, 3, 10, 35, 37)), (7, "bst", (0, 1, 2, 3, 8, 15, 16))):
        for size in sizes:
            data = out / "input"
            data.write_text(f"{100*size+mode}\n")
            expected = reference(mode, size)
            jobs = [v for v in names if case != "fib" or v not in ("both", "nofuel", "wrapping")]
            for r in range(-1, 9 if size in sizes[-2:] else 0):
                rng.shuffle(jobs)
                for name in jobs:
                    rss, wall, us = trial(out / name, data, expected)
                    if r >= 0:
                        rows.append((case, size, name, r, expected, us, wall, rss, cpu))
            print(case, size, "validated", flush=True)
    DEST.mkdir(exist_ok=True)
    write(DEST / (prefix + "samples.csv"), "case size variant round answer cpu_us wall_ns rss_kib cpu", rows)
    results = []
    for key in sorted({r[:3] for r in rows}):
        times = [r[5] for r in rows if r[:3] == key]
        m = median(times)
        results.append((*key, m, median(abs(t-m) for t in times)))
    write(DEST / (prefix + "results.csv"), "case size variant cpu_us mad_us", results)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        folder = Path(tmp)
        measure(folder, build(folder))
