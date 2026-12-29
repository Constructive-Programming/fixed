"""Rebuild the one-worker Bend timing sweep and check the independent C oracle."""
import os
from pathlib import Path
import random
import subprocess
import tempfile

import memory
from continuations import write
from multicore import DIR
from run import compile_native


def run(out):
    src = memory.upstream(memory.BEND + "histogram/main.bend")
    subprocess.run(["cc", "-O2", DIR / "oracle.c", "-o", out / "oracle"], check=True)
    subprocess.run(["cc", "-O2", memory.DIR / "measure.c", "-o", out / "measure"], check=True)
    oracle = subprocess.check_output([out / "oracle"], text=True).splitlines()
    answers = {"hist" + line.split()[0]: int(line.split()[-1]) for line in oracle[:-1]}
    answers.update(rounds8=int(oracle[-1].split()[-1]), bend_hist=answers["hist22"], bend_simple=369098752)
    for name in answers:
        code = src
        size = int(name[4:]) if name.startswith("hist") else 22
        for knob, old, new in (("size", 24, size), ("depth", 11, 0), ("rounds", 128, 8 if name == "rounds8" else 1)):
            prefix = f"def {knob}() -> Nat:\n  "
            code = memory.replace_once(code, prefix + str(old) + "n", prefix + str(new) + "n")
        if name == "bend_simple":
            code = memory.replace_once(code, "U32.mod(prng(prng(((j + 1) * 2654435761 + s : U32))), 256)",
                                       "U32.mod(((j + 1) * 2654435761 + s : U32), 256)")
        path = out / (name + ".bend")
        path.write_text(code)
        compile_native("bend", path, "", out / name, None)
    os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})
    os.environ["BENDRTS"] = "--threads 1 --gpu off"
    rows = []
    rng = random.Random(47041)
    names = list(answers)
    for i in range(-1, 11):
        rng.shuffle(names)
        for name in names:
            result = subprocess.run([out / "measure", out / name], check=True, capture_output=True)
            usage, *metrics = result.stderr.split()
            if usage != b"usage" or int(result.stdout) != answers[name]:
                raise ValueError((name, result.stdout, result.stderr))
            if i >= 0:
                rows.append((name, i, answers[name], *map(int, metrics)))
    write(DIR / "verification.csv", "program round checksum cpu_us wall_ns rss_kib minor_faults major_faults", rows)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        run(Path(tmp))
