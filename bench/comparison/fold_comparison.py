"""Measure recursion-free versions of the scale and upstream memory kernels."""
import argparse
import os
from pathlib import Path
import subprocess
import tempfile

import memory
import scale
from run import HERE, classpath, compile_native

FOLDS = HERE / "folds"


def program(name):
    prefix = (FOLDS / "indices.fixed.inc").read_text() + "\n"
    if name in ("histogram", "simple"):
        kernel = (memory.DIR / "histogram.fixed").read_text().split("rec fn count(", 1)[0]
        if name == "simple":
            kernel = memory.replace_once(kernel, "prng(prng(i.wrappingAdd(1).wrappingMul(2654435761).wrappingAdd(7)))",
                                         "i.wrappingAdd(1).wrappingMul(2654435761).wrappingAdd(7)")
        prefix += kernel.split("\n", 1)[1]
        name = "histogram"
    return prefix + (FOLDS / (name + ".fixed.inc")).read_text()


def run(suite, out):
    cp = classpath()
    dest = FOLDS / suite
    dest.mkdir(exist_ok=True)
    if suite == "scale":
        path = out / "scale.fixed"
        path.write_text(program("scale"))
        compile_native("fixed", path, "", out / "fold", cp)
        scale.SOURCES = {"fold": path}
        scale.DIR = dest
        os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})
        scale.write_results(scale.measure(out))
    else:
        subprocess.run(["cc", "-O2", memory.DIR / "measure.c", "-o", out / "measure"], check=True)
        jobs = [job for job in memory.cases() if job[1].startswith("fixed_")]
        for _, name, _ in jobs:
            path = out / (name + ".fixed")
            path.write_text(program(name.removeprefix("fixed_")))
            compile_native("fixed", path, "", out / name, cp)
        memory.DIR = dest
        memory.save(memory.measure(out, jobs))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("suite", choices=["scale", "memory"])
    with tempfile.TemporaryDirectory() as tmp:
        run(parser.parse_args().suite, Path(tmp))
