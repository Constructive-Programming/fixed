"""Rebuild paired Fixed implementations from shared, readable source fragments."""
import argparse
import os
from pathlib import Path
import random
import tempfile

import continuations as core
import continuation_extra as extra
from continuation_idioms import configure, fixed_source
from run import compile_native, classpath

STYLES = core.DIR / "styles"
VARIANTS = ("direct", "plain", "handlers")


def native(out, cpus, variants=VARIANTS, label="native_queens"):
    jobs = [(lang, width) for lang in variants for width in (1, 2, 4, 8) if width <= len(cpus)]
    rng = random.Random(47042)
    rows = []
    data = out / "input"
    data.write_text("13\n")
    for r in range(-1, 3):
        rng.shuffle(jobs)
        for lang, width in jobs:
            configure(cpus, width)
            rss, wall, cpu = core.trial(out / lang, data, 73712)
            if r >= 0:
                rows.append((label, lang, 13, width, r, 73712, cpu, wall, rss))
        print("native", r, "validated", flush=True)
    return rows


def source(suite, variant):
    if suite == "par":
        body = source("ext", variant).split("fn main()", 1)[0]
        return body + (extra.OUT / "lanes.fixed.inc").read_text()
    if variant == "direct":
        if suite == "native":
            return fixed_source("direct")
        folder = core.DIR if suite == "core" else extra.OUT
        return (folder / "direct.fixed").read_text()
    name = "ext" if suite == "native" else suite
    parts = ("common", f"{name}-{variant}", f"{name}-main")
    body = "\n".join((STYLES / f"{part}.fixed.inc").read_text() for part in parts)
    if suite == "native":
        body = body.split("fn main()", 1)[0] + (STYLES / "native.fixed.inc").read_text()
    return body


def run(suite, out, variants=VARIANTS):
    sources = {}
    for variant in variants:
        path = out / f"{variant}.fixed"
        path.write_text(source(suite, variant))
        sources[variant] = path
    if suite == "core":
        core.run(out, True, variants=sources, destination=STYLES)
        return
    cp = classpath()
    for lang, path in sources.items():
        compile_native("fixed", path, suite, out / lang, cp)
    cpus = sorted(os.sched_getaffinity(0))
    if suite == "ext":
        os.environ["FIXED_RT_LANES"] = "1"
        rows, _ = extra.measure(out, sources, cpus, rounds=3)
    else:
        rows = native(out, cpus, variants, suite + "_queens")
    prefix = "par-handlers" if variants == ("handlers",) else suite
    core.write(STYLES / (prefix + "-samples.csv"),
               "case language parameter workers round answer cpu_us wall_ns max_worker_kib", rows)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("suite", choices=["core", "ext", "native", "par", "par-handlers"])
    parser.add_argument("--emit", choices=VARIANTS, help="print a standalone Fixed program and exit")
    args = parser.parse_args()
    suite = args.suite
    if args.emit:
        print(source("par" if suite == "par-handlers" else suite, args.emit), end="")
        raise SystemExit
    with tempfile.TemporaryDirectory() as tmp:
        if suite == "par-handlers":
            run("par", Path(tmp), ("handlers",))
        elif suite == "par":
            run(suite, Path(tmp), ("direct", "plain"))
        else:
            run(suite, Path(tmp))
