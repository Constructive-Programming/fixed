"""The performance gate of .github/workflows/performance.yml; it also runs on any Linux machine.

`gate.py counts BASE OUT` compares what two compilers count: instructions and cells of the programs they
build, and the memory they allocate to build them. `gate.py times BASE OUT` compares run time and build
time. BASE is a checkout of the commit to compare with. Both compilers build the programs of this
checkout, on this machine, so neither its CPU nor its clang can make the difference.
The exit status is 1 if something got worse by more than its limit and no commit since BASE accepts it.
README.md, "The performance gate", says what the limits are and how to accept a loss.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
from fnmatch import fnmatchcase
import os
from pathlib import Path
import re
import shutil
from statistics import median
import subprocess
import sys
import tempfile
import time
from typing import NamedTuple

import ci
import memory
from run import HERE, ROOT, classpath, compiled_classpath

COUNT_LIMIT = 0.01
MEMORY_LIMIT = 0.05
TIME_LIMIT = 0.20
DRIFT = 3  # --drift: the limits of counts and memory are this many times as wide, for the changes of a week
SLACK = 1000  # cells and counts: a loss below this many is start-up, or nothing that a loop does
ROUNDS = 11
WARM_UPS = 4
# What is timed as it builds: each part of the compiler, on programs of ordinary size.
BUILT = ("scalar/strings", "recursion/rbset", "generic/generic_sum", "arrays/filter_chain",
         "recursion/subset-sum-effects", "recursion/queens-13")
COLD = "scalar/strings"
COLD_ROUNDS = 7
SIDES = ("base", "head")


class Change(NamedTuple):
    program: str
    measure: str
    base: float
    head: float
    limit: float
    slack: float = 0

    @property
    def ratio(self):
        return self.head / self.base if self.base else (float("inf") if self.head else 1.0)

    @property
    def worse(self):
        return self.head - self.base > max(self.slack, self.limit * self.base)


def accepted(log):
    """{pattern: reason} of the lines `Bench-accept: <pattern> <reason>`. One without a reason accepts nothing."""
    return dict(re.findall(r"(?m)^Bench-accept:[ \t]+(\S+)[ \t]+(\S.*)$", log))


def acceptance(program, reasons):
    return next((pattern for pattern in reasons if fnmatchcase(program, pattern)), None)


def label(case):
    return f"{case.suite}/{case.name}" + case.impl.removeprefix("fixed")


def jvm(cp):
    return ["java", "-Xss16m", "-Xmx4g", "-cp", cp]


class Compiler:
    """One compiler in one JVM, which stays warm."""

    def __init__(self, cp, log):
        self.log = log
        with log.open("w") as stderr:
            self.process = subprocess.Popen([*jvm(cp), HERE / "Ship.java"], cwd=ROOT, text=True,
                                            stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=stderr)

    def ship(self, source, exe, *flags):
        """(nanoseconds, bytes allocated)"""
        self.process.stdin.write("\t".join(["ship", *flags, str(source), "-o", str(exe)]) + "\n")
        self.process.stdin.flush()
        for line in self.process.stdout:
            if line.startswith("SHIPPED "):
                status, *cost = map(int, line.split()[1:])
                if status:
                    raise ci.Failed(f"does not build: {self.errors() or f'exit status {status}'}")
                return cost
        raise ci.Failed(f"does not build: the compiler's JVM ended: {self.log.read_text()[-500:]}")

    def errors(self):
        return " ".join([line for line in self.log.read_text().splitlines() if ": error" in line][-1:])

    def close(self):
        self.process.stdin.close()
        self.process.wait()


def text(case, root):
    source = (root / case.build.source.relative_to(ROOT)).read_text()
    return memory.replace_once(source, *case.build.edit) if case.build.edit else source


def build(compiler, case, folder, roots, stats):
    """Build `plain`, and `stats` if asked, in folder; the bytes that `plain` allocated. A program that this compiler
    does not take, since the language changed, is built from the source in its own checkout."""
    folder.mkdir(parents=True)
    source = folder / "program.fixed"
    for root in roots:
        try:
            source.write_text(text(case, root))
            _, allocated = compiler.ship(source, folder / "plain")
            if stats:
                compiler.ship(source, folder / "stats", "--stats")
            return allocated
        except (ci.Failed, OSError, ValueError) as e:
            error = e
    raise ci.Failed(str(error))


def instructions(exe, stdin, case, expected):
    """What valgrind counts, as hosted runners have no hardware counters."""
    with stdin.open("rb") as stream:
        p = subprocess.run(["valgrind", "--tool=cachegrind", "--cache-sim=no", "--cachegrind-out-file=/dev/null", exe],
                           stdin=stream, capture_output=True, timeout=600, env=dict(os.environ, FIXED_RT_LANES="1"))
    found = re.search(rb"I\s+refs:\s+([\d,]+)", p.stderr)
    if p.returncode or not found or not ci.correct(p.stdout, expected, case.tolerance):
        raise ci.Failed(f"under valgrind, exit status {p.returncode}, answer {p.stdout[:200]!r}: {p.stderr[-300:]!r}")
    return int(found[1].replace(b",", b""))


def prepared(compilers, base, cases, out, stats):
    """({side: {case: bytes allocated by its build}}, {side: {case: error}})"""
    def side(name):
        allocated, errors = {}, {}
        for case in cases:
            try:
                allocated[case] = build(compilers[name], case, out / name / label(case),
                                        (ROOT,) if name == "head" else (ROOT, base), stats)
            except ci.Failed as e:
                errors[case] = e
        return allocated, errors
    with ThreadPoolExecutor() as pool:
        found = dict(zip(SIDES, pool.map(side, SIDES)))
    return {s: found[s][0] for s in SIDES}, {s: found[s][1] for s in SIDES}


def measured(case, folder):
    stdin, expected = folder.parent / f"{folder.name}.in", ci.value(case.expected)
    stdin.write_bytes(ci.value(case.stdin))
    return instructions(folder / "plain", stdin, case, expected), ci.counters(folder / "stats", stdin, case, expected)


def count_changes(program, base, head):
    """The changes between two (instructions, runtime counters)."""
    yield Change(program, "instructions", base[0], head[0], COUNT_LIMIT, SLACK)
    for measure, names in (("heap cells", ("allocs",)), ("heap and frame cells", ("allocs", "frame_allocs")),
                           ("dups and drops", ("dups", "drops")), ("witness calls", ("wops",))):
        yield Change(program, measure, *(sum(side[1].get(n, 0) for n in names) for side in (base, head)),
                     COUNT_LIMIT, SLACK)


def counts(compilers, base, cases, out):
    # The first build of a JVM also pays for what the compiler keeps, such as the typed prelude.
    first, _ = prepared(compilers, base, cases[:1], out / "first", stats=False)
    allocated, errors = prepared(compilers, base, cases, out, stats=True)

    def one(job):
        side, case = job
        try:
            return measured(case, out / side / label(case))
        except (ci.Failed, OSError, ValueError, subprocess.SubprocessError) as e:
            errors[side][case] = e
    jobs = [(side, case) for side in SIDES for case in allocated[side]]
    with ThreadPoolExecutor(len(os.sched_getaffinity(0))) as pool:
        results = dict(zip(jobs, pool.map(one, jobs)))
    changes = [Change("build/first", "memory", *(first[s][case] for s in SIDES), MEMORY_LIMIT)
               for case in cases[:1] if all(case in first[s] for s in SIDES)]
    for case in cases:
        if not any(case in errors[side] for side in SIDES):
            changes += count_changes(label(case), results["base", case], results["head", case])
            changes.append(Change(f"build/{label(case)}", "memory", *(allocated[s][case] for s in SIDES), MEMORY_LIMIT))
    return changes, errors


def timed_case(case, side, out):
    exe = out / side / label(case) / "plain"
    return case._replace(name=label(case).split("/", 1)[1], impl=side, reference=side == "base",
                         build=lambda target: shutil.copy(exe, target))


def run_times(cases, rounds, out):
    """(changes, errors of head). The ratio is the median of the ratios of the rounds."""
    with tempfile.TemporaryDirectory(dir=out) as tmp:
        samples, _, failures = ci.run([timed_case(c, side, out) for c in cases for side in SIDES], rounds, Path(tmp))
    changes = []
    for row in ci.summarize(samples):
        if "base" in row["ratios"]:
            lanes = "" if row["lanes"] == 1 else f", {row['lanes']} lanes"
            head = row["wall_ms"]
            changes.append(Change(f"{row['suite']}/{row['case']}", "run time, ms" + lanes,
                                  head / row["ratios"]["base"]["median"], head, TIME_LIMIT))
    return changes, failures


def cold_build(cp, source, exe):
    start = time.perf_counter_ns()
    subprocess.run([*jvm(cp), "fixed.Main", "ship", source, "-o", exe], cwd=ROOT, check=True, stderr=subprocess.DEVNULL,
                   stdout=subprocess.DEVNULL)
    return time.perf_counter_ns() - start


def build_times(build, names, measure, warm_ups, rounds):
    """The time of `build(side, program)`, which gives nanoseconds: both compilers in turn, each first in every
    other round."""
    times = {name: [] for name in names}
    for r in range(-warm_ups, rounds):
        for name in names:
            pair = {side: build(side, name) for side in (SIDES if r % 2 else SIDES[::-1])}
            if r >= 0:
                times[name].append(pair)
        print(f"{measure}: round {r + 1} of {rounds}", flush=True)
    changes = []
    for name, pairs in times.items():
        head = median(p["head"] for p in pairs) / 1e6
        ratio = median(p["head"] / p["base"] for p in pairs)
        changes.append(Change(f"build/{name}", measure, head / ratio, head, TIME_LIMIT))
    return changes


def confirmed(measure, names, rounds):
    """The changes that `measure(names, rounds)` finds. What is too slow is measured again for twice as long, and the
    second result counts: one slow spell of the machine is no loss."""
    changes = measure(names, rounds)
    slow = {c.program for c in changes if c.worse}
    again = [n for n in names if {n, f"build/{n}"} & slow]
    second = {c[:2]: c for c in (measure(again, 2 * rounds) if again else [])}
    return [second.get(c[:2], c) for c in changes]


def times(compilers, base, cases, out, cps):
    _, errors = prepared(compilers, base, cases, out, stats=False)
    both = {label(c): c for c in cases if not any(c in errors[side] for side in SIDES)}

    def runs(names, rounds):
        changes, failures = run_times([both[n] for n in names], rounds, out)
        for failure in failures:
            program, side = failure["case"].rsplit("/", 1)
            errors[side][both[program]] = failure["error"]
        return changes

    def ship(side, name):
        return compilers[side].ship(out / "head" / name / "program.fixed", out / side / name / "timed")[0]

    def cold(side, name):
        return cold_build(cps[side], out / "head" / name / "program.fixed", out / side / name / "timed")

    changes = confirmed(runs, list(both), ROUNDS)
    changes += confirmed(lambda names, rounds: build_times(ship, names, "build time, ms", WARM_UPS, rounds),
                         [n for n in BUILT if n in both], ROUNDS)
    changes += confirmed(lambda names, rounds: build_times(cold, names, "build time in a new JVM, ms", 0, rounds),
                         [n for n in (COLD,) if n in both], COLD_ROUNDS)
    return changes, errors


def report(title, changes, errors, reasons):
    """(Markdown, whether the gate is open). Head must build and answer; a program that BASE cannot build is new."""
    lost = [c for c in changes if c.worse and not acceptance(c.program, reasons)]
    taken = [c for c in changes if c.worse and acceptance(c.program, reasons)]
    gained = [c for c in changes if c._replace(base=c.head, head=c.base).worse]
    lines = [f"## {title}", ""]

    def table(heading, rows):
        if rows:
            lines.extend([f"### {heading}", "", "| Program | Measure | Before | After | Change | Limit |",
                          "|---|---|---:|---:|---:|---:|"])
            for c in sorted(rows, key=lambda c: -abs(c.ratio - 1)):
                lines.append(f"| `{c.program}` | {c.measure} | {c.base:,.0f} | {c.head:,.0f} | "
                             f"{c.ratio - 1:+.1%} | {c.limit:+.0%} |")
            lines.append("")

    table("Worse than the limit", lost)
    table("Worse, and accepted", taken)
    used = dict.fromkeys(acceptance(c.program, reasons) for c in taken)
    lines += [f"- `{pattern}`: {reasons[pattern]}" for pattern in used]
    table("Better by more than the limit", gained)
    lines += [f"- `{label(case)}` fails: {e}" for case, e in errors["head"].items()]
    lines += [f"- `{label(case)}` is not compared, since the older compiler does not build it or fails: {e}"
              for case, e in errors["base"].items()]
    programs = {c.program.removeprefix("build/") for c in changes} - {"first"}
    lines += ["", f"{len(programs)} programs, {len(changes)} measurements compared."]
    if lost:
        lines += ["", "To accept a loss, give its reason in a commit message, one line for each program: "
                      "`Bench-accept: <program> <reason>`. `*` stands for any text, as in `build/*`."]
    return "\n".join(lines) + "\n", bool(changes) and not lost and not errors["head"]


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("what", choices=("counts", "times"))
    parser.add_argument("base", type=Path, help="a checkout of the commit to compare with")
    parser.add_argument("out", type=Path, help="where summary.md goes")
    parser.add_argument("--filter", default="", help="a regular expression on <suite>/<program>")
    parser.add_argument("--drift", action="store_true", help="compare the commits of a week, not one change")
    args = parser.parse_args()
    base = args.base.resolve()
    args.out.mkdir(parents=True, exist_ok=True)
    cases = [c for c in ci.all_cases() if isinstance(c.build, ci.Fixed) and re.search(args.filter, label(c))]
    with ThreadPoolExecutor() as pool:
        old = pool.submit(lambda: os.getenv("FIXED_BASE_CP") or compiled_classpath(base))
        cps = {"head": classpath(), "base": old.result()}
    commit = ci.output("git", "-C", str(base), "rev-parse", "HEAD")
    log = subprocess.check_output(["git", "log", "--format=%B", f"{commit}..HEAD"], cwd=ROOT, text=True)
    compilers = {side: Compiler(cps[side], args.out / f"{side}.log") for side in SIDES}
    try:
        with tempfile.TemporaryDirectory() as tmp:
            changes, errors = (counts(compilers, base, cases, Path(tmp)) if args.what == "counts" else
                               times(compilers, base, cases, Path(tmp), cps))
    finally:
        for compiler in compilers.values():
            compiler.close()
    if args.drift and args.what == "counts":
        changes = [c._replace(limit=DRIFT * c.limit) for c in changes]
    summary, is_open = report(f"Performance {args.what} against `{commit[:8]}`", changes, errors, accepted(log))
    (args.out / "summary.md").write_text(summary)
    print(summary)
    return 0 if is_open else 1


if __name__ == "__main__":
    sys.exit(main())
