"""Isolate the effect of a redundant slot bound on tree fusion."""
import os
from pathlib import Path
import tempfile

import continuation_styles as styles
from continuations import trial, write
from run import compile_native, classpath


def measure(out):
    cp = classpath()
    plain = styles.source("ext", "plain")
    assert plain.count("if slots == 0:") == 1
    # From one slot, each occupied slot adds one, at most 16 times.
    bounded = plain.replace("if slots == 0:", "if slots == 0 || slots > 34:")
    for name, program in (("plain", plain), ("bounded", bounded)):
        path = out / (name + ".fixed")
        path.write_text(program)
        compile_native("fixed", path, "ext", out / name, cp)
    os.environ["FIXED_RT_LANES"] = "1"
    os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})
    data = out / "input"
    data.write_text("1607\n")
    rows = []
    answer = styles.extra.reference(7, 16)
    for r in range(-1, 5):
        for name in (("bounded", "plain") if r % 2 else ("plain", "bounded")):
            rss, wall, cpu = trial(out / name, data, answer)
            if r >= 0:
                rows.append((name, r, answer, cpu, wall, rss))
    write(styles.STYLES / "fusion-samples.csv", "variant round answer cpu_us wall_ns rss_kib", rows)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        measure(Path(tmp))
