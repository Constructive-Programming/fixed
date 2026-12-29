"""Interleaved language-native alternatives to the extended controls."""
import argparse
import os
import random
from statistics import median
import subprocess
import tempfile
from pathlib import Path

from continuation_extra import CASES, OUT, PEERS, reference
from continuations import DIR, trial, write
from run import HERE, classpath, compile_native

NATIVE = DIR / "idiomatic"
ROUNDS = 7
FLOW = {"rust": (2, 3, 9, 10), "goose": (2, 3), "bend": (2, 3), "blood": (2, 3, 6)}
BOARDS = {8: 92, 12: 14200, 13: 73712}


def fixed_source(lang):
    body = (OUT / f"{lang}.fixed").read_text().split("fn main()", 1)[0]
    solve = "queens(170, 11, cols, left, right, 1)"
    if lang == "effects":
        solve = f"handle {solve}:\n        Choice.choose() => resume(true) + resume(false)"
    return (body + "fn solvePrefix(cols: u32, left: u32, right: u32) -> u32 with Arithmetic =\n"
            + "    " + solve + "\n\n" + (NATIVE / "queens.fixed.inc").read_text())


def build(out, include_fixed):
    programs = {}
    for lang, src in PEERS.items():
        for variant in ("control", "flow", "queens"):
            exe = out / f"{lang}-{variant}"
            if variant == "queens" and lang == "rust":
                subprocess.run(["cargo", "build", "--release", "--locked", "--target-dir", out],
                               cwd=NATIVE, check=True)
                exe = out / "release/queens"
            else:
                path = src if variant == "control" else NATIVE / (variant + src.suffix)
                module = "extended" if variant == "control" else variant
                if lang == "blood":
                    path = HERE / f"blood/src/{module}.blood"
                compile_native(lang, path, module, exe, None)
            programs[lang, variant] = exe
    if include_fixed:
        cp = classpath()
        for lang in ("direct", "effects"):
            path = out / f"{lang}.fixed"
            path.write_text(fixed_source(lang))
            programs[lang, "queens"] = out / lang
            compile_native("fixed", path, "queens", out / lang, cp)
    return programs


def jobs(languages, widths):
    for lang in languages:
        for workers in widths:
            yield ("queens", lang, "queens", 13, workers, 13, 73712)
        if lang not in FLOW:
            continue
        yield ("queens", lang, "control", 13, 1, 108, 73712)
        for mode in FLOW[lang]:
            case, sizes = CASES[mode]
            n = sizes[-1]
            for variant in ("control", "flow"):
                # Bend already uses a structural producer/consumer loop.
                if (lang, mode, variant) == ("bend", 3, "flow"):
                    continue
                yield (case, lang, variant, n, 1, n*100+mode, reference(mode, n))


def summarize(rows):
    for key in sorted({r[:5] for r in rows}):
        group = [r for r in rows if r[:5] == key]
        cpu, wall, rss = [median(r[j] for r in group) for j in (7, 8, 9)]
        yield (*key, cpu, wall, rss, median(abs(r[8]-wall) for r in group))


def configure(cpus, width):
    os.sched_setaffinity(0, cpus[:width])
    os.environ.update(RAYON_NUM_THREADS=str(width), GOOSE_THREADS=str(width),
                      BLOOD_THREADS=str(width), FIXED_RT_LANES=str(width),
                      BENDRTS=f"--threads {width} --gpu off")


def run(out, include_fixed, *, styles=False, destination=NATIVE):
    programs = build(out, include_fixed)
    if styles:
        from continuation_styles import source
        cp = classpath()
        for name in ("plain", "handlers"):
            path = out / f"{name}.fixed"
            path.write_text(source("native", name))
            programs[name, "queens"] = out / name
            compile_native("fixed", path, "queens", out / name, cp)
    cpus = sorted(os.sched_getaffinity(0))
    languages = list(dict.fromkeys(lang for lang, _ in programs))
    schedule = list(jobs(languages, [n for n in (1, 2, 4, 8) if n <= len(cpus)]))
    rng = random.Random(47042)
    rows = []
    data = out / "input"
    try:
        configure(cpus, 1)
        for size, expected in BOARDS.items():
            data.write_text(f"{size}\n")
            for lang in PEERS:
                trial(programs[lang, "queens"], data, expected)
        # Small non-round inputs catch dispatch and state mistakes that
        # can disappear in a long final checksum.
        for lang, modes in FLOW.items():
            for mode in modes:
                if lang == "bend" and mode == 3:
                    continue
                for n in ((5, 10) if mode in (9, 10) else (0, 1, 17)):
                    data.write_text(f"{n*100+mode}\n")
                    trial(programs[lang, "flow"], data, reference(mode, n))
        for r in range(-1, ROUNDS):
            rng.shuffle(schedule)
            for case, lang, variant, n, width, value, answer in schedule:
                configure(cpus, width)
                data.write_text(f"{value}\n")
                rss, wall, cpu = trial(programs[lang, variant], data, answer)
                if r >= 0:
                    rows.append((case, lang, variant, n, width, r, answer, cpu, wall, rss))
            print("warmup" if r < 0 else f"round {r+1}", "validated", flush=True)
    finally:
        os.sched_setaffinity(0, cpus)
    prefix = "native-" if styles else ("combined-" if include_fixed else "")
    fields = "case language variant parameter cpus "
    write(destination / (prefix+"samples.csv"), fields+"round answer cpu_us wall_ns rss_kib", rows)
    write(destination / (prefix+"results.csv"), fields+"cpu_us wall_ns rss_kib wall_mad_ns", summarize(rows))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--with-fixed", action="store_true")
    with tempfile.TemporaryDirectory() as tmp:
        run(Path(tmp), parser.parse_args().with_fixed)
