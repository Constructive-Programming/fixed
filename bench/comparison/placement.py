"""Count heap and frame allocations for two reads of a local list."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

from run import PROGRAMS, classpath, compile_native


def measure(exe, data, expected):
    env = dict(os.environ, FIXED_RT_LANES="1", FIXED_RT_STATS="1")
    run = subprocess.run([exe], input=data, capture_output=True, env=env, check=True)
    if run.stdout != f"{expected}\n".encode():
        raise ValueError(f"{exe.name} on {data!r} gave {run.stdout!r}, expected {expected}")
    counts = json.loads(run.stderr)
    for prefix in ("", "frame_"):
        if counts[prefix + "allocs"] != counts[prefix + "frees"]:
            raise ValueError(f"{exe.name} on {data!r} leaked cells: {counts}")
    return counts


def main():
    cp = classpath()
    print("program   input       result        heap      frames        dups")
    with tempfile.TemporaryDirectory() as work:
        for path in ("placement/rint", "recursion/pint", "placement/rstr", "recursion/pstr"):
            src = shutil.copy(PROGRAMS / f"{path}.fixed", work)
            name = Path(path).name
            exe = Path(work) / name
            compile_native("fixed", src, None, exe, cp, "--stats")
            tests = [("integer", b"", 333294)] if name.endswith("int") else [
                ("nonempty", b"hello\n", 333312), ("empty", b"\n", 333318)
            ]
            for label, data, expected in tests:
                counts = measure(exe, data, expected)
                print(f"{name:9} {label:9} {expected:8} {counts['allocs']:11,} "
                      f"{counts['frame_allocs']:11,} {counts['dups']:11,}")


if __name__ == "__main__":
    main()
