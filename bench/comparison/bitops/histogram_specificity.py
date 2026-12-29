"""Pair the original bit-operation histograms with their read-only signatures."""
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import subprocess
import tempfile

import bench_histogram as hist

BASE = "e35ed7c0"
DEST = hist.OUT_DIR / "specificity"


def compare(out):
    cp = hist.classpath()
    subprocess.run(["cc", "-O2", hist.memory.DIR / "measure.c", "-o", out / "measure"], check=True)
    programs = {}
    for variant, updated in (("native", hist.NATIVE_SHIFTS_SRC), ("xor_only", hist.XOR_ONLY_SRC)):
        path = hist.OUT_DIR / f"histogram_{variant}.fixed"
        if path.read_text() != updated:
            raise ValueError(f"{path} differs from its generator")
        previous = subprocess.check_output(
            ["git", "show", f"{BASE}:{path.relative_to(hist.ROOT)}"], cwd=hist.ROOT, text=True)
        for label, src in (("before", previous), ("after", updated)):
            for mode in ("default", "unspecialised"):
                programs[f"{variant}_{label}_{mode}"] = (src, mode)

    def build(job):
        name, size = job
        src, mode = programs[name]
        path = out / f"{name}{size}.fixed"
        path.write_text(hist.memory.replace_once(src, "generate(4194304)", f"generate({1 << size})"))
        cmd = ["java", "-cp", cp, "fixed.Main", "ship"]
        if mode == "unspecialised":
            cmd.append("--no-specialise")
        subprocess.run([*cmd, path, "-o", path.with_suffix("")], cwd=hist.ROOT, check=True)
        if size == 22:
            stats = out / f"{name}_stats"
            subprocess.run([*cmd, "--stats", path, "-o", stats], cwd=hist.ROOT, check=True)
            result = subprocess.run([stats], capture_output=True, text=True, check=True,
                                    env=dict(os.environ, FIXED_RT_LANES="1", FIXED_RT_STATS="1"))
            if int(result.stdout) != hist.ANSWERS[size]:
                raise ValueError((name, result.stdout))
            counts = json.loads(result.stderr)
            for field in ("wall_ns", "peak_rss_kb"):
                counts.pop(field, None)
            return name, counts

    with ThreadPoolExecutor(max_workers=4) as pool:
        counters = dict(filter(None, pool.map(build, [(k, d) for k in programs for d in hist.SIZES])))
    rows = hist.measure(out, tuple(programs), ())
    DEST.mkdir(exist_ok=True)
    hist.save(rows, DEST)
    (DEST / "counters.json").write_text(json.dumps(counters, sort_keys=True, indent=2) + "\n")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        compare(Path(tmp))
