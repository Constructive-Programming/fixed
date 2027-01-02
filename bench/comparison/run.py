"""Build the native programs, validate stdout and measure warm launches on Linux."""
import csv
import math
import os
from pathlib import Path
import random
import re
import resource
import subprocess
import tempfile
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PROGRAMS = ROOT / "bench/programs"
CASES = {"01": "basics", "03": "result", "04": "document", "05": "units"}
ROUNDS = 101


def validate(key, actual, expected):
    if actual == expected:
        return
    if key == "bend05":
        # Only relax the numeric tokens on the four quantity lines.
        pattern = rb"(?m)^(Speed|Total distance|Weight|Distance traveled): ([0-9.]+) "
        def normalize(data):
            return re.sub(pattern, rb"\1: # ", data), re.findall(pattern, data)
        a, nums = normalize(actual)
        b, refs = normalize(expected)
        if a == b and len(nums) == len(refs) == 4 and all(
            math.isclose(float(x), float(y), rel_tol=1e-6)
            for (_, x), (_, y) in zip(nums, refs)
        ):
            return
    raise ValueError(f"{key}: expected {expected!r}, received {actual!r}")


def exported_classpath(log):
    # sbt can end its output with an ANSI erase sequence on hosted runners.
    for line in reversed(re.sub(r"\x1b\[[0-?]*[ -/]*[@-~]", "", log).splitlines()):
        line = line.strip()
        if line.startswith("/") and any((Path(entry) / "fixed/Main.class").is_file()
                                        for entry in line.split(os.pathsep)):
            return line
    raise RuntimeError("sbt did not export a compiler classpath containing fixed/Main.class")


def compiled_classpath(root):
    return exported_classpath(subprocess.check_output(
        ["sbt", "-Dsbt.supershell=false", "-Dsbt.log.noformat=true", "compiler/compile",
         "export compiler/Compile/fullClasspath"], cwd=root, text=True
    ))


def classpath():
    return os.getenv("FIXED_CP") or compiled_classpath(ROOT)


def compile_native(lang, source, module, exe, cp, *flags):
    if lang in ("original", "fixed"):
        cmd = ["java", "-cp", cp, "fixed.Main", "ship", source]
    elif lang == "rust":
        cmd = ["rustc", "--edition=2021", "-O", "-C", "overflow-checks=yes", source]
    elif lang == "goose":
        cmd = ["goose", "build", source]
    elif lang == "bend":
        cmd = [os.getenv("BEND", "bend"), source]
    else:
        cmd = ["blood", "build", f"suite.{module}.main", "--release"]
    cwd = HERE / "blood" if lang == "blood" else ROOT
    subprocess.run([*cmd, *flags, "-o", exe], cwd=cwd, check=True)


def build(out):
    cp = classpath()
    programs = {}
    for case, module in CASES.items():
        original, = (ROOT / "examples").glob(case + "_*.fixed")
        fixture = original.parent / "golden" / original.stem
        sources = {
            "original": original, "fixed": HERE / f"fixed/{case}.fixed",
            "rust": HERE / f"rust/{case}.rs", "goose": HERE / f"goose/{case}.goose",
            "bend": HERE / f"bend/{case}.bend", "blood": HERE / f"blood/src/{module}.blood",
        }
        for lang, source in sources.items():
            key = lang + case
            exe = out / key
            compile_native(lang, source, module, exe, cp)
            lines = source.read_text().splitlines()
            loc = sum(bool(line.split("//")[0].strip()) for line in lines)
            programs[key] = (exe, fixture.with_suffix(".in"), fixture.with_suffix(".out").read_bytes(), loc)
    return programs


def child_us():
    usage = resource.getrusage(resource.RUSAGE_CHILDREN)
    return round((usage.ru_utime + usage.ru_stime) * 1_000_000)


def benchmark(programs):
    rng = random.Random(47040)
    order = list(programs)
    samples = {key: [] for key in order}
    cpu = {key: [] for key in order}
    for i in range(-5, ROUNDS):
        rng.shuffle(order)
        for key in order:
            exe, stdin, expected, _ = programs[key]
            with stdin.open("rb") as stream:
                before = child_us()
                start = time.perf_counter_ns()
                result = subprocess.run([exe], stdin=stream, stdout=subprocess.PIPE, check=True)
                ns = time.perf_counter_ns() - start
                used = child_us() - before
            validate(key, result.stdout, expected)
            if i >= 0:
                samples[key].append(ns)
                cpu[key].append(used)
    with (HERE / "samples.csv").open("w") as f:
        writer = csv.writer(f, lineterminator="\n")
        writer.writerow([*programs, *(k + "_cpu_us" for k in programs)])
        writer.writerows(zip(*samples.values(), *cpu.values()))
    with (HERE / "results.csv").open("w") as f:
        writer = csv.writer(f, lineterminator="\n")
        writer.writerow(["program", "loc", "bytes", "p10_us", "median_us", "p90_us", "cpu_p10_us", "cpu_median_us", "cpu_p90_us"])
        for key, times in samples.items():
            exe, _, _, loc = programs[key]
            row = [key, loc, exe.stat().st_size, *(round(sorted(times)[i] / 1000, 1) for i in (10, 50, 90))]
            row.extend(sorted(cpu[key])[i] for i in (10, 50, 90))
            writer.writerow(row)
            print(*row)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        benchmark(build(Path(tmp)))
