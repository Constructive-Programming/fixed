"""Checks that the programs of bench/programs still guard what they say; it runs on any Linux machine with valgrind.

A line `// guards: frames, fusion` in a program names the optimizations that it needs: built with `--no-frames`, or
with `--no-fusion`, it runs more instructions. `guards.py OUT` builds each program with each of its switches, writes
OUT/summary.md and exits with 1 if a switch costs a program no more than the limit of the performance gate. Such a
program would not notice the loss of that optimization.
"""
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

import ci
import gate
from run import classpath


def guarded(text):
    line = re.search(r"(?m)^// guards: (.+)$", text)
    return line[1].split(", ") if line else []


def measured(compiler, cases, out):
    """({(case, switch): instructions}, {(case, switch): error}); the switch "" is the default build."""
    jobs, results, errors = [], {}, {}
    for case in cases:
        for switch in ("", *guarded(case.build.source.read_text())):
            folder = out / gate.label(case) / (switch or "default")
            folder.mkdir(parents=True)
            source = folder / "program.fixed"
            source.write_text(gate.text(case, gate.ROOT))
            try:
                compiler.ship(source, folder / "plain", *([f"--no-{switch}"] if switch else []))
                jobs.append((case, switch, folder))
            except ci.Failed as e:
                errors[case, switch] = e

    def one(job):
        case, switch, folder = job
        try:
            stdin = folder / "in"
            stdin.write_bytes(ci.value(case.stdin))
            results[case, switch] = gate.instructions(folder / "plain", stdin, case, ci.value(case.expected))
        except (ci.Failed, OSError, subprocess.SubprocessError) as e:
            errors[case, switch] = e
    with ThreadPoolExecutor(len(os.sched_getaffinity(0))) as pool:
        list(pool.map(one, jobs))
    return results, errors


def report(results, errors):
    """(Markdown, whether every guard holds). Of cases that share a source, as those of scalar/scale.fixed, one has to
    need the switch."""
    best = {}
    for (case, switch), count in results.items():
        if switch and (case, "") in results:
            ratio = count / results[case, ""]
            key = case.build.source, switch
            best[key] = max(best.get(key, (0, "")), (ratio, gate.label(case)))
    lost = {key for key, (ratio, _) in best.items() if ratio <= 1 + gate.COUNT_LIMIT}
    lines = ["## What the programs guard", "", "| Program | Without | Instructions | |", "|---|---|---:|---|"]
    lines += [f"| `{program}` | {switch} | {ratio - 1:+.1%} | {'**no guard any more**' if (source, switch) in lost else ''} |"
              for (source, switch), (ratio, program) in sorted(best.items(), key=lambda row: (row[0][1], -row[1][0]))]
    lines += ["", *(f"- `{gate.label(case)}` without `{switch}` fails: {e}" if switch else f"- `{gate.label(case)}` fails: {e}"
                    for (case, switch), e in errors.items())]
    return "\n".join(lines) + "\n", bool(best) and not lost and not errors


def main():
    out = Path(sys.argv[1])
    out.mkdir(parents=True, exist_ok=True)
    cases = [c for c in ci.all_cases() if isinstance(c.build, ci.Fixed) and guarded(c.build.source.read_text())]
    compiler = gate.Compiler(classpath(), out / "compiler.log")
    try:
        with tempfile.TemporaryDirectory() as tmp:
            summary, holds = report(*measured(compiler, cases, Path(tmp)))
    finally:
        compiler.close()
    (out / "summary.md").write_text(summary)
    print(summary)
    return 0 if holds else 1


if __name__ == "__main__":
    sys.exit(main())
