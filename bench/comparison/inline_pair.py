"""Measure unchanged recursion-free Fixed source with one optimizer switch."""
import os
from pathlib import Path
import random
import subprocess
import tempfile

from continuation_extra import reference
from continuation_styles import source
from continuations import trial, write
from integrated import DEST
from run import ROOT, classpath


def run(out):
    cp = classpath()
    src = out / "folds.fixed"
    src.write_text(source("ext", "plain"))
    for name in ("default", "off"):
        flags = ["--no-recursive-inline"] if name == "off" else []
        subprocess.run(["java", "-cp", cp, "fixed.Main", "ship", *flags, src, "-o", out / name],
                       check=True, cwd=ROOT)
    os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})
    os.environ["FIXED_RT_LANES"] = "1"
    rng = random.Random(1248)
    rows = []
    data = out / "input"
    for case, mode, size in (("fib", 1, 37), ("bst", 7, 16)):
        expected = reference(mode, size)
        data.write_text(f"{size*100+mode}\n")
        for r in range(-1, 9):
            for name in rng.sample(["default", "off"], 2):
                rss, wall, cpu = trial(out / name, data, expected)
                if r >= 0:
                    rows.append((case, size, name, r, expected, cpu, wall, rss))
    DEST.mkdir(exist_ok=True)
    write(DEST / "inline-pair.csv", "case size variant round answer cpu_us wall_ns rss_kib", rows)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as work:
        run(Path(work))
