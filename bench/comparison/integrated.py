"""Interleave all Fixed styles with the same four peer builds on the same CPUs."""
import argparse
import os
import shutil
import tempfile
from pathlib import Path

import continuation_extra as extra
import continuation_idioms as native
from continuation_styles import source
import continuations as core
from run import HERE, classpath, compile_native

DEST = core.DIR / "integrated"


def collect():
    """Snapshot the supporting experiments after running their individual drivers."""
    pair = "samples.csv results.csv"
    files = [
        (".", "examples", pair),
        ("scale", "scale", pair + " format_probe.csv"),
        ("memory", "memory", pair + " counters.json"),
        ("multicore", "multicore", pair + " verification.csv sustained.csv"),
        ("folds/scale", "folds/scale", pair),
        ("folds/memory", "folds/memory", pair),
        ("continuations", ".", "counters.json"),
        ("continuations/extended", ".", "native-lanes.csv"),
        ("continuations/styles", "styles", "par-samples.csv par-handlers-samples.csv fusion-samples.csv counters.json"),
        ("continuations/recursion", "recursion", pair + " expand-samples.csv expand-results.csv fold-samples.csv fold-results.csv"),
    ]
    paths = [(HERE / src / name, DEST / dst / name)
             for src, dst, names in files for name in names.split()]
    for src, _ in paths:
        if not src.is_file():
            raise FileNotFoundError(src)
    for src, dst in paths:
        dst.parent.mkdir(exist_ok=True, parents=True)
        shutil.copyfile(src, dst)


def run(out, suite):
    DEST.mkdir(exist_ok=True)
    if suite == "collect":
        collect()
        return
    if suite == "native":
        native.run(out, True, styles=True, destination=DEST)
        return
    inputs = (core.PEERS if suite == "core" else extra.PEERS).copy()
    folder = core.DIR if suite == "core" else extra.OUT
    for name in ("direct", "effects"):
        inputs[name] = folder / f"{name}.fixed"
    for name in ("plain", "handlers"):
        path = out / f"{name}.fixed"
        path.write_text(source(suite, name))
        inputs[name] = path
    if suite == "core":
        core.run(out, True, variants=inputs, destination=DEST)
        return
    cp = classpath()
    for lang, path in inputs.items():
        compile_native("fixed" if path.suffix == ".fixed" else lang, path, "extended", out / lang, cp)
    cpus = sorted(os.sched_getaffinity(0))
    os.environ.update(BENDRTS="--threads 1 --gpu off", FIXED_RT_LANES="1")
    rows, summary = extra.measure(out, inputs, cpus)
    fields = "case language parameter workers "
    core.write(DEST / "ext-samples.csv", fields + "round answer cpu_us wall_ns max_worker_kib", rows)
    core.write(DEST / "ext-results.csv", fields + "cpu_us wall_ns max_worker_kib wall_mad_ns", summary)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("suite", choices=["core", "ext", "native", "collect"])
    with tempfile.TemporaryDirectory() as tmp:
        run(Path(tmp), parser.parse_args().suite)
