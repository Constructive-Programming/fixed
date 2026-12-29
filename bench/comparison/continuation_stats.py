"""Measure runtime counters separately from the timed continuation runs."""
import argparse
import csv
import json
import os
from pathlib import Path
import subprocess
import tempfile

import continuation_extra
import continuations
from run import ROOT, classpath


def main(styles=False):
    directory = Path(__file__).resolve().parent / "continuations"
    cp = classpath()
    counters = {}
    for folder, cases, scale in [(directory, continuations.CASES, 10),
                                 (directory / "extended", continuation_extra.CASES, 100)]:
        with (folder / "combined-samples.csv").open() as stream:
            answers = {(r["case"], int(r.get("parameter") or r["batches"])): int(r["answer"])
                       for r in csv.DictReader(stream)}
        languages = ("direct", "plain", "handlers") if styles else ("direct", "effects")
        for language in languages:
            with tempfile.TemporaryDirectory() as tmp:
                exe = Path(tmp) / language
                src = folder / f"{language}.fixed"
                if styles:
                    from continuation_styles import source
                    src = exe.with_suffix(".fixed")
                    src.write_text(source("core" if scale == 10 else "ext", language))
                subprocess.run(["java", "-cp", cp, "fixed.Main", "ship", src,
                                "--stats", "-o", exe], cwd=ROOT, check=True)
                for mode, (case, sizes) in cases.items():
                    size = sizes if isinstance(sizes, int) else max(sizes)
                    fixture = Path(tmp) / "stdin"
                    fixture.write_text(f"{size * scale + mode}\n")
                    with fixture.open() as stream:
                        result = subprocess.run([exe], stdin=stream, capture_output=True, check=True,
                                                timeout=120, env=dict(os.environ, FIXED_RT_LANES="1",
                                                                     FIXED_RT_STATS="1"))
                    if int(result.stdout) != answers[case, size]:
                        raise ValueError((case, language, result.stdout))
                    stats = json.loads(result.stderr)
                    del stats["wall_ns"], stats["peak_rss_kb"]
                    counters.setdefault(case, {})[language] = stats
    if styles:
        directory = directory / "styles"
    (directory / "counters.json").write_text(json.dumps(counters, indent=2, sort_keys=True) + "\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--styles", action="store_true")
    main(parser.parse_args().styles)
