"""Measure signature changes on one compiler. Run from a full git checkout."""
from concurrent.futures import ThreadPoolExecutor
import csv
import json
import math
import os
from pathlib import Path
import random
from statistics import median
import subprocess
import sys
import tempfile

DEST = Path(__file__).resolve().parent
sys.path.insert(0, str(DEST.parent))
import continuation_extra as extra
import continuation_idioms as native
from run import ROOT, classpath

BASE = "29f2b66f"
MODES = ("default", "no-specialise")
SIDES = ("before", "after")


def prepare(out):
    cases = {}
    sources = {}
    for entry in csv.DictReader((DEST / "w119-counts.csv").read_text().splitlines()):
        if entry["patched"] != "yes":
            continue
        path = Path(entry["file"])
        if path.suffix != ".fixed":
            continue
        name = path.relative_to("bench").with_suffix("").as_posix().removeprefix("comparison/")
        sources[name] = path
        if name.startswith(("imaging/", "runtime/")):
            cases[name] = (name, path.with_suffix(".input").read_bytes(), path.with_suffix(".expected").read_bytes())
        elif name == "fixed/04":
            golden = ROOT / "examples/golden/04_json"
            cases[name] = (name, golden.with_suffix(".in").read_bytes(), golden.with_suffix(".out").read_bytes())
        elif name.startswith("memory/"):
            answer = 2193965948 if name == "memory/histogram" else 4000000 * 3999999 // 2
            cases[name] = name, b"", f"{answer}\n".encode()
        else:
            lang = path.stem
            for mode in (9, 10):
                answer = extra.reference(mode, 22)
                cases[f"{lang}/{extra.CASES[mode][0]}"] = name, f"{2200 + mode}\n".encode(), f"{answer}\n".encode()
            cases[f"queens/{lang}"] = f"queens/{lang}", b"13\n", b"73712\n"
    for side in SIDES:
        folder = out / side
        folder.mkdir(parents=True, exist_ok=True)
        for name, path in sources.items():
            src = (subprocess.check_output(["git", "show", f"{BASE}:{path}"]) if side == "before"
                   else path.read_bytes())
            (folder / (name.replace("/", "_") + ".fixed")).write_bytes(src)
        for lang in ("direct", "effects"):
            if side == "before":
                inc = native.NATIVE / "queens.fixed.inc"
                old = subprocess.check_output(["git", "show", f"{BASE}:{inc.relative_to(ROOT)}"], text=True)
                body = (folder / f"continuations_extended_{lang}.fixed").read_text().split("fn main()", 1)[0]
                prefix = native.fixed_source(lang).split("fn solvePrefix(", 1)[1]
                src = body + "fn solvePrefix(" + prefix.removesuffix(inc.read_text()) + old
            else:
                src = native.fixed_source(lang)
            (folder / f"queens_{lang}.fixed").write_text(src)
    return cases


def build(out, cases):
    cp = classpath()
    subprocess.run(["cc", "-O2", DEST.parent / "memory/measure.c", "-o", out / "measure"], check=True)

    def ship(job):
        side, mode, name, suffix = job
        src = out / side / (name.replace("/", "_") + ".fixed")
        target = out / side / (src.stem + "-" + mode + suffix)
        flags = (["--stats"] if suffix else []) + ([] if mode == "default" else ["--no-specialise"])
        subprocess.run(["java", "-XX:TieredStopAtLevel=1", "-cp", cp, "fixed.Main", "ship",
                        *flags, src, "-o", target], check=True)

    jobs = [(side, mode, name, suffix) for name in sorted({v[0] for v in cases.values()})
            for side in SIDES for mode in MODES for suffix in ("", "-stats")]
    with ThreadPoolExecutor(max_workers=4) as pool:
        list(pool.map(ship, jobs))


def measure(out, cases):
    rng = random.Random(119)
    os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})
    env = dict(os.environ, FIXED_RT_LANES="1")
    env.pop("FIXED_RT_STATS", None)
    stats = {}
    samples, summary = [], []
    for case, (name, data, expected) in cases.items():
        for mode in MODES:
            times = {side: [] for side in SIDES}
            counts = {}
            for r in range(-2, 5):
                for side in rng.sample(SIDES, 2):
                    exe = out / side / (name.replace("/", "_") + "-" + mode)
                    if r == -2:
                        cmd = [str(exe) + "-stats"]
                        settings = dict(env, FIXED_RT_STATS="1")
                    else:
                        cmd, settings = [out / "measure", exe], env
                    p = subprocess.run(cmd, input=data, capture_output=True, check=True, env=settings)
                    if p.stdout != expected and not (case.startswith("imaging/") and
                                                     math.isclose(float(p.stdout), float(expected), rel_tol=1e-9)):
                        raise ValueError((case, mode, side, expected[:100], p.stdout[:100]))
                    if r == -2:
                        st = json.loads(p.stderr)
                        for field in ("wall_ns", "peak_rss_kb"):
                            st.pop(field, None)
                        if st["allocs"] != st["frees"] or st["frame_allocs"] != st["frame_frees"]:
                            raise ValueError((case, mode, side, st))
                        counts[side] = st
                    elif r >= 0:
                        label, cpu, wall, rss, _, _ = p.stderr.split()
                        if label != b"usage":
                            raise ValueError(p.stderr)
                        samples.append((case, mode, side, r, int(cpu), int(wall), int(rss)))
                        times[side].append(int(cpu))
            stats.setdefault(case, {})[mode] = counts
            summary.append((case, mode, *(median(times[s]) for s in SIDES), counts["before"] == counts["after"]))
            print(summary[-1], flush=True)
    (DEST / "counters.json").write_text(json.dumps(stats, indent=2, sort_keys=True) + "\n")
    for filename, fields, rows in (
        ("samples", "case mode side round cpu_us wall_ns rss_kib", samples),
        ("results", "case mode before_cpu_us after_cpu_us counters_equal", summary),
    ):
        with (DEST / f"{filename}.csv").open("w") as stream:
            writer = csv.writer(stream, lineterminator="\n")
            writer.writerow(fields.split())
            writer.writerows(rows)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        folder = Path(tmp)
        inputs = prepare(folder)
        build(folder, inputs)
        measure(folder, inputs)
