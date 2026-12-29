"""Collect Fixed allocation counters in separate instrumented builds."""
import json
import os
from pathlib import Path
import subprocess
import tempfile

from memory import DIR, cases
from run import ROOT, classpath


def save(out):
    stats = {}
    for _, name, expected in cases():
        if not name.startswith("fixed_") or name == "fixed_simple":
            continue
        key = name.removeprefix("fixed_")
        if (out / f"{key}.out").read_bytes() != expected:
            raise ValueError(f"{name} produced incorrect instrumented output")
        counters = json.loads((out / f"{key}.stats").read_text())
        # Instrumented time and RSS are deliberately excluded.
        del counters["wall_ns"], counters["peak_rss_kb"]
        stats[key] = counters
    (DIR / "counters.json").write_text(json.dumps(stats, indent=2, sort_keys=True) + "\n")


def main():
    cp = classpath()
    with tempfile.TemporaryDirectory() as tmp:
        out = Path(tmp)
        for key in ("stack", "packed", "range", "trees", "histogram"):
            subprocess.run(["java", "-cp", cp, "fixed.Main", "ship", DIR / f"{key}.fixed",
                            "--stats", "-o", out / key], check=True, cwd=ROOT)
            p = subprocess.run([out / key], check=True, capture_output=True, timeout=60,
                               env=dict(os.environ, FIXED_RT_LANES="1", FIXED_RT_STATS="1"))
            (out / f"{key}.out").write_bytes(p.stdout)
            (out / f"{key}.stats").write_bytes(p.stderr)
        save(out)


if __name__ == "__main__":
    main()
