"""Single- and multicore histogram comparison on Linux."""
import csv
import os
from pathlib import Path
import random
import re
from statistics import median
import subprocess
import tempfile

import memory
from run import HERE, classpath, compile_native

DIR = HERE / "multicore"
SIZES = (22, 24)
ANSWERS = {22: 2193965948, 24: 3619189904}
WIDTHS = (1, 2, 4, 8, 16)
TRIALS = 9
C_SOURCE = memory.BEND + "histogram/main.c"
memory.PINS[C_SOURCE] = "0c4a41d94f03e773964562a2b90be503ca72ab599d38aed4cb088f341e03ad68"


def native_probe(out, original, target):
    # Replace only the named helper in disposable IR; retain all runtime and lane code.
    ll = (out / (original + ".ll")).read_text()
    pattern = r'define internal i32 @"fx_u_xor32"\(i32 (%[\w.]+), i32 (%[\w.]+)\)[^{]*\{[^}]*\}'
    replacement = ('define internal i32 @"fx_u_xor32"(i32 %a, i32 %b) alwaysinline {\n'
                   '  %result = xor i32 %a, %b\n  ret i32 %result\n}')
    text, changed = re.subn(pattern, replacement, ll)
    if changed != 1:
        raise ValueError("Check generated IR before replacing xor32")
    path = out / (target + ".ll")
    path.write_text(text)
    subprocess.run(["clang", "-O2", "-Wno-override-module", "-o", out / target, path,
                    "-Xclang", "-mlink-builtin-bitcode", "-Xclang", out / (original + ".rt.bc"),
                    "-lm"], check=True)


def build(out):
    cp = classpath()
    subprocess.run(["cc", "-O2", memory.DIR / "measure.c", "-o", out / "measure"], check=True)
    bend = memory.upstream(memory.BEND + "histogram/main.bend")
    twin = out / "twin.c"
    twin.write_text(memory.upstream(C_SOURCE))
    fixed = (memory.DIR / "histogram.fixed").read_text()
    for d in SIZES:
        path = out / f"hist{d}.fixed"
        path.write_text(memory.replace_once(fixed, "generate(4194304)", f"generate({1 << d})"))
        compile_native("fixed", path, "", out / f"fixed{d}", cp, "--save-temps")
        native_probe(out, f"fixed{d}", f"probe{d}")
        for b in (0, 11):
            src = bend
            for knob, old, new in (("size", 24, d), ("depth", 11, b), ("rounds", 128, 1)):
                prefix = f"def {knob}() -> Nat:\n  "
                src = memory.replace_once(src, prefix + str(old) + "n", prefix + str(new) + "n")
            path = out / f"hist{d}_{b}.bend"
            path.write_text(src)
            name = "bend" if b else "serial"
            compile_native("bend", path, "", out / f"{name}{d}", cp)
        subprocess.run(["clang", "-O3", f"-DD={d}", "-DB=0", "-DR=1", twin,
                        "-o", out / f"c{d}"], check=True)


def measure(out):
    cpus = sorted(os.sched_getaffinity(0))
    if len(cpus) < max(WIDTHS):
        raise RuntimeError("The recorded sweep needs 16 available logical CPUs")
    cpus = cpus[8:] + cpus[:8]
    jobs = [(d, name, n) for d in SIZES for name in ("fixed", "probe", "bend", "serial", "c")
            for n in (WIDTHS if name in ("fixed", "probe", "bend") else (1,))]
    rng = random.Random(47040)
    rows = []
    try:
        for i in range(-1, TRIALS):
            rng.shuffle(jobs)
            for d, name, n in jobs:
                os.sched_setaffinity(0, cpus[:n])
                env = dict(os.environ, FIXED_RT_LANES=str(n), BENDRTS=f"--threads {n} --gpu off")
                p = subprocess.run([out / "measure", out / f"{name}{d}"], env=env, capture_output=True)
                if p.returncode or p.stdout != f"{ANSWERS[d]}\n".encode():
                    raise RuntimeError((name, d, n, p.stdout, p.stderr))
                label, cpu, wall, rss, _, _ = p.stderr.split()
                if label != b"usage":
                    raise ValueError(p.stderr)
                if i >= 0:
                    rows.append((d, name, n, i, int(wall), int(cpu), int(rss), ANSWERS[d]))
            print("Passed round", i, flush=True)
    finally:
        os.sched_setaffinity(0, cpus)
    return rows


def summary(rows):
    baseline = {}
    for key in sorted({r[:3] for r in rows}):
        batch = [r for r in rows if r[:3] == key]
        wall, cpu, rss = [median(c) for c in list(zip(*batch))[4:7]]
        mad = median(abs(r[4] - wall) for r in batch)
        if key[2] == 1:
            baseline[key[:2]] = wall
        occupancy = median(r[5] * 1000 / r[4] for r in batch)
        yield (*key, round(wall / 1e6, 3), round(mad / 1e6, 3), cpu / 1000,
               round(occupancy, 3), round(baseline[key[:2]] / wall, 3), round(rss / 1024, 3))


def save(rows):
    for name, header, data in (
        ("samples", "log2_keys program workers round wall_ns cpu_us rss_kib checksum", rows),
        ("results", "log2_keys program workers wall_ms mad_ms cpu_ms cpu_equivalents speedup peak_mib",
         summary(rows)),
    ):
        with (DIR / (name + ".csv")).open("w") as f:
            writer = csv.writer(f, lineterminator="\n")
            writer.writerow(header.split())
            writer.writerows(data)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        build(Path(tmp))
        save(measure(Path(tmp)))
