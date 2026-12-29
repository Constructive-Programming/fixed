"""Measure Bend's original 128-round CPU preset separately from the one-round sweep."""
import csv
import os
from pathlib import Path
import random
import subprocess
import tempfile

import memory
from multicore import DIR, WIDTHS
from run import compile_native


def main(out):
    src = out / "hist.bend"
    src.write_text(memory.upstream(memory.BEND + "histogram/main.bend"))
    compile_native("bend", src, "", out / "preset", "")
    subprocess.run(["cc", "-O2", memory.DIR / "measure.c", "-o", out / "measure"], check=True)
    cpus = sorted(os.sched_getaffinity(0))
    if len(cpus) < max(WIDTHS):
        raise RuntimeError("The recorded sweep needs 16 available logical CPUs")
    cpus = cpus[8:] + cpus[:8]
    rows = []
    rng = random.Random(47040)
    widths = list(WIDTHS)
    for i in range(3):
        rng.shuffle(widths)
        for n in widths:
            os.sched_setaffinity(0, cpus[:n])
            p = subprocess.run([out / "measure", out / "preset"], capture_output=True,
                               env=dict(os.environ, BENDRTS=f"--threads {n} --gpu off"))
            if p.returncode or p.stdout != b"122845198\n":
                raise RuntimeError((p.stdout, p.stderr))
            _, cpu, wall, rss, _, _ = p.stderr.split()
            rows.append((n, i, int(wall), int(cpu), int(rss), 122845198))
            print(rows[-1], flush=True)
    with (DIR / "sustained.csv").open("w") as f:
        writer = csv.writer(f, lineterminator="\n")
        writer.writerow("workers trial wall_ns cpu_us rss_kib checksum".split())
        writer.writerows(rows)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        main(Path(tmp))
