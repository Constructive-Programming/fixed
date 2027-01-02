"""Benchmark runner of .github/workflows/benchmarks.yml; it also runs on any Linux machine.

`ci.py native OUT` builds the programs, checks every answer and writes OUT/results.json (metadata,
summary and every sample) and OUT/summary.md. `ci.py jmh JSON OUT` does the same for a JMH result
file of the compiler's front end. README.md, "Continuous benchmarks", says how to read them.
"""
import argparse
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
import json
import math
import os
from pathlib import Path
import platform
import random
import re
from statistics import geometric_mean, median, quantiles
import subprocess
import sys
import tempfile
from typing import Any, NamedTuple

import continuations
import memory
import multicore
from run import HERE, ROOT, classpath, compile_native
import scale

ROUNDS = 21
SEED = 47040
CFLAGS = ["-O2", "-std=c11"]


class Case(NamedTuple):
    """One program on one input. `stdin` and `expected` are bytes, or functions that give them."""
    suite: str
    name: str
    impl: str
    build: Any  # builds the executable at the path it is given
    stdin: Any
    expected: Any
    reference: bool = False  # what the Fixed programs of the same name are compared with
    parallel: bool = False  # also run with every CPU of the machine
    tolerance: float = 0.0


class Failed(Exception):
    """A program that does not build, does not run or gives a wrong answer."""


def value(x):
    return x() if callable(x) else x


def correct(actual, expected, tolerance):
    if actual == expected:
        return True
    try:
        a, b = float(actual), float(expected)
    except ValueError:
        return False
    return tolerance > 0 and math.isclose(a, b, rel_tol=tolerance)


# --- The programs -----------------------------------------------------------

class Fixed:
    """Builds a Fixed source; `stats` builds it with the runtime's counters."""

    def __init__(self, source, edit=None):
        self.source, self.edit = source, edit

    def __call__(self, exe, stats=False):
        source = self.source
        if self.edit:
            source = exe.with_suffix(".fixed")
            source.write_text(memory.replace_once(self.source.read_text(), *self.edit))
        if stats:
            subprocess.run(["java", "-cp", classpath(), "fixed.Main", "ship", "--stats", source,
                            "-o", exe], cwd=ROOT, check=True)
        else:
            compile_native("fixed", source, "", exe, classpath())


def clang(source, *flags):
    return lambda exe: subprocess.run(["clang", *(flags or CFLAGS), "-o", exe, source, "-lm"], check=True)


def peer(language, source):
    """A Blood source is named by its module in the package `blood`."""
    return lambda exe: compile_native(language, source, source.stem, exe, None)


def rust(source):
    return peer("rust", source)


def rayon_queens(exe):
    target = exe.with_suffix(".cargo")
    subprocess.run(["cargo", "build", "--release", "--locked", "--target-dir", target],
                   cwd=continuations.DIR / "idiomatic", check=True)
    exe.symlink_to(target / "release/queens")


def histogram_c(exe):
    source = exe.with_suffix(".c")
    source.write_text(memory.upstream(multicore.C_SOURCE))
    clang(source, "-O3", "-DD=24", "-DB=0", "-DR=1")(exe)


def rust_trees(kind):
    def build(exe):
        work = exe.with_suffix(".src")
        work.mkdir()
        (work / "bench.rs").write_text(memory.upstream(memory.GOOSE + "rust/bench.rs"))
        source = memory.upstream(memory.GOOSE + f"rust/bintrees_{kind}.rs")
        (work / "main.rs").write_text(
            memory.replace_once(source, "MAXDEPTH: i64 = 15", "MAXDEPTH: i64 = 17"))
        rust(work / "main.rs")(exe)
    return build


def goose_trees(exe):
    source = exe.with_suffix(".goose")
    source.write_text(memory.upstream(memory.GOOSE + "goose/bintrees.goose"))
    peer("goose", source)(exe)


def bend_histogram(exe):
    """2^24 keys once, in 2^11 blocks that its threads share."""
    text = memory.upstream(memory.BEND + "histogram/main.bend")
    source = exe.with_suffix(".bend")
    source.write_text(memory.replace_once(text, "def rounds() -> Nat:\n  128n", "def rounds() -> Nat:\n  1n"))
    peer("bend", source)(exe)


def generated(source):
    """The input that a program `<name>.gen.c` writes."""
    def run():
        with tempfile.TemporaryDirectory() as tmp:
            exe = Path(tmp) / "gen"
            clang(source)(exe)
            return subprocess.run([exe], stdout=subprocess.PIPE, check=True).stdout
    return run


def c_suite(suite, tolerance):
    """The programs of bench/<suite>, each with its C version. Those that need measured data that is
    not in the repository are left out."""
    folder = ROOT / "bench" / suite
    for source in sorted(folder.glob("*.fixed")):
        name = source.stem
        fixture, generator = folder / f"{name}.input", folder / f"c/{name}.gen.c"
        if fixture.exists():
            stdin = fixture.read_bytes()
        elif generator.exists():
            stdin = generated(generator)
        else:
            print(f"left out: {suite}/{name}, its measured data is not in the repository", flush=True)
            continue
        expected = (folder / f"{name}.expected").read_bytes()
        yield Case(suite, name, "fixed", Fixed(source), stdin, expected, tolerance=tolerance)
        yield Case(suite, name, "c", clang(folder / f"c/{name}.c"), stdin, expected, True, tolerance=tolerance)


def answer(n):
    return f"{n}\n".encode()


def subset_sums(n):
    """The ways to pick some of the numbers 1 to n that add up to half of them all, by a table of sums."""
    ways = [1] + [0] * (n * (n + 1) // 4)
    for weight in range(1, n + 1):
        for total in range(len(ways) - 1, weight - 1, -1):
            ways[total] += ways[total - weight]
    return ways[-1]


def number_suite(suite, module, sources, cases):
    """Programs that read `10 * count + mode` and print one number."""
    builds = {impl: Fixed(path) if path.suffix == ".fixed" else peer(impl, path) for impl, path in sources.items()}
    for mode, name, n in cases:
        def expected(mode=mode, n=n):
            return answer(module.reference(mode, {n})[n])
        for impl, build in builds.items():
            yield Case(suite, name, impl, build, answer(10 * n + mode), expected,
                       not isinstance(build, Fixed))


def all_cases():
    yield from c_suite("runtime", 0.0)
    yield from c_suite("imaging", 1e-9)  # the C maths library is not the same everywhere (bench/runtime/run.sh)

    # No iterations: what a process costs before it computes, which every time here includes.
    cases = [(1, "startup", 0), *((mode, *case) for mode, case in scale.CASES.items())]
    yield from number_suite("scale", scale, scale.SOURCES, cases)

    folder = HERE / "subset-sum"
    for impl, build in (("fixed-direct", Fixed(folder / "direct.fixed")),
                        ("fixed-effects", Fixed(folder / "effects.fixed")),
                        *((language, peer(language, folder / f"main.{extension}")) for language, extension in
                          (("rust", "rs"), ("bend", "bend"), ("goose", "goose"))),
                        ("blood", peer("blood", HERE / "blood/src/subset_sum.blood"))):
        yield Case("effects", "subset-sum", impl, build, b"24\n", lambda: answer(subset_sums(24)),
                   not isinstance(build, Fixed))

    trees = b"".join(map(answer, memory.tree_answers()))
    # Folds, as Fixed discourages recursion. The file starts with its first declaration, which the import precedes.
    folds = HERE / "folds"
    head = "data Tree:\n"
    yield Case("memory", "trees", "fixed", Fixed(folds / "trees.fixed.inc",
               (head, "use std.io.Console\n\n" + head)), b"", trees)
    for kind in ("box", "arena"):
        yield Case("memory", "trees", f"rust-{kind}", rust_trees(kind), b"", trees, True)

    yield Case("memory", "trees", "goose", goose_trees, b"", trees, True)
    yield Case("memory", "trees", "bend", peer("bend", memory.DIR / "trees.bend"), b"", trees, True)
    yield Case("memory", "trees", "blood", peer("blood", HERE / "blood/src/trees.blood"), b"", trees, True)

    bitops = HERE / "bitops"
    keys = answer(multicore.ANSWERS[24])
    yield Case("bitops", "histogram", "fixed", Fixed(memory.DIR / "histogram.fixed",
               ("generate(4194304)", "generate(16777216)")), b"", keys, parallel=True)
    yield Case("bitops", "histogram", "c", histogram_c, b"", keys, True)
    for language, build in (("bend", bend_histogram),
                            ("goose", peer("goose", bitops / "histogram/histogram.goose")),
                            ("blood", peer("blood", HERE / "blood/src/histogram.blood"))):
        yield Case("bitops", "histogram", language, build, b"", keys, True, True)
    yield Case("bitops", "queens-13", "fixed", Fixed(bitops / "queens/queens.fixed"),
               b"13\n", b"73712\n", parallel=True)
    yield Case("bitops", "queens-13", "rust-rayon", rayon_queens, b"13\n", b"73712\n", True, True)
    idiomatic = continuations.DIR / "idiomatic"
    for language, source in (("bend", idiomatic / "queens.bend"), ("goose", idiomatic / "queens.goose"),
                             ("blood", HERE / "blood/src/queens.blood")):
        yield Case("bitops", "queens-13", language, peer(language, source), b"13\n", b"73712\n", True, True)
    # The answers of bitops/fold_set_bits/samples.csv, on which three implementations agree.
    for name, mode, words, digest in (("set-bits-sparse", 0, 20_000_000, 318691936213),
                                      ("set-bits-dense", 1, 2_000_000, 5008711193084634028)):
        yield Case("bitops", name, "fixed", Fixed(bitops / "fold_set_bits/foldSetBits.fixed"),
                   answer(10 * words + mode), answer(digest))
    # Two reads of a short list, which the compiler places on the frame or unfolds: placement/README.md.
    for name, stdin, total in (("rint", b"", 333294), ("pint", b"", 333294),
                               ("rstr", b"hello\n", 333312), ("pstr", b"hello\n", 333312)):
        yield Case("placement", name, "fixed", Fixed(HERE / f"placement/{name}.fixed"), stdin, answer(total))


# --- Measuring --------------------------------------------------------------

def configure(cpus, lanes):
    """The last CPUs: the first one usually serves the machine's interrupts."""
    os.sched_setaffinity(0, cpus[-lanes:])
    os.environ.update(FIXED_RT_LANES=str(lanes), RAYON_NUM_THREADS=str(lanes), GOOSE_THREADS=str(lanes),
                      BLOOD_THREADS=str(lanes), BENDRTS=f"--threads {lanes} --gpu off")


def trial(measure, exe, stdin, case, expected):
    """Run once under memory/measure.c; the times are of the whole process."""
    with stdin.open("rb") as stream:
        p = subprocess.run([measure, exe], stdin=stream, capture_output=True)
    usage = p.stderr.split()
    if p.returncode or len(usage) != 6 or usage[0] != b"usage":
        raise Failed(f"exit status {p.returncode}: {p.stderr[-500:]!r}")
    if not correct(p.stdout, expected, case.tolerance):
        raise Failed(f"wrong answer {p.stdout[:200]!r}, expected {expected[:200]!r}")
    cpu, wall, rss = map(int, usage[1:4])
    return {"wall_ns": wall, "cpu_us": cpu, "rss_kib": rss}


def counters(exe, stdin, case, expected):
    """The runtime's counters: the same in every run, on every machine."""
    with stdin.open("rb") as stream:
        p = subprocess.run([exe], stdin=stream, capture_output=True, timeout=300,
                           env=dict(os.environ, FIXED_RT_LANES="1", FIXED_RT_STATS="1"))
    if p.returncode or not correct(p.stdout, expected, case.tolerance):
        raise Failed(f"with --stats, exit status {p.returncode}, answer {p.stdout[:200]!r}")
    found = json.loads(p.stderr)
    return {k: v for k, v in found.items() if k not in ("wall_ns", "peak_rss_kb")}


def compiled(build, exe):
    """(executable, the one with counters or None), or why there is none."""
    stats = exe.with_name(exe.name + "-stats") if isinstance(build, Fixed) else None
    try:
        build(exe)
        if stats:
            build(stats, stats=True)
        return exe, stats
    except (OSError, ValueError, subprocess.SubprocessError) as e:
        return Failed(f"does not build: {e}")


def prepare(case, i, out, program):
    """Check the answer of a program that is built: (executable, input, answer, counters)."""
    if isinstance(program, Failed):
        raise program
    exe, stats = program
    stdin = out / f"{i}.in"
    stdin.write_bytes(value(case.stdin))
    expected = value(case.expected)
    return exe, stdin, expected, counters(stats, stdin, case, expected) if stats else None


def run(cases, rounds, out):
    """(samples, counters, failures). A case that fails is dropped, and the others still run."""
    measure = out / "measure"
    subprocess.run(["clang", "-O2", memory.DIR / "measure.c", "-o", measure], check=True)
    cpus = sorted(os.sched_getaffinity(0))
    ready, counts, failures, samples = {}, {}, [], []
    # Nothing is timed yet, so two builds may share the machine. Cases may share a program.
    names = {c.build: out / f"{i}-{c.name}-{c.impl}" for i, c in enumerate(cases)}
    with ThreadPoolExecutor(max_workers=2) as pool:
        built = dict(zip(names, pool.map(compiled, names.keys(), names.values())))

    def fail(key, error):
        print(f"FAILED {'/'.join(key)}: {error}", flush=True)
        failures.append({"case": "/".join(key), "error": str(error)})
        ready.pop(key, None)

    for i, case in enumerate(cases):
        key = case[:3]
        try:
            *ready[key], count = prepare(case, i, out, built[case.build])
            if count:
                counts["/".join(key)] = count
            print("ready", *key, flush=True)
        except (Failed, OSError, ValueError, subprocess.SubprocessError) as e:
            fail(key, e)
    jobs = [(case, lanes) for case in cases for lanes in ((1, len(cpus)) if case.parallel else (1,))]
    jobs = list(dict.fromkeys(jobs))  # a machine of one CPU has one width
    rng = random.Random(SEED)
    try:
        for r in range(-1, rounds):  # round -1 warms up
            rng.shuffle(jobs)
            for case, lanes in jobs:
                key = case[:3]
                if key not in ready:
                    continue
                exe, stdin, expected = ready[key]
                configure(cpus, lanes)
                try:
                    sample = trial(measure, exe, stdin, case, expected)
                except Failed as e:
                    fail(key, e)
                    continue
                if r >= 0:
                    samples.append(dict(suite=case.suite, case=case.name, impl=case.impl, lanes=lanes,
                                        reference=case.reference, round=r, **sample))
            print("warmed up" if r < 0 else f"round {r + 1} of {rounds}", flush=True)
    finally:
        os.sched_setaffinity(0, cpus)
    failed = {f["case"] for f in failures}
    samples = [s for s in samples if f"{s['suite']}/{s['case']}/{s['impl']}" not in failed]
    return samples, counts, failures


# --- Reporting --------------------------------------------------------------

def quartiles(values):
    return quantiles(values, n=4, method="inclusive") if len(values) > 1 else [values[0]] * 3


def summarize(samples):
    """One row per program and width. A ratio is taken within each round, so that a slow spell of the
    machine, which reaches both programs, mostly cancels."""
    groups = defaultdict(list)
    for s in samples:
        groups[s["suite"], s["case"], s["impl"], s["lanes"]].append(s)
    rows = []
    for (suite, case, impl, lanes), group in groups.items():
        wall = [s["wall_ns"] / 1e6 for s in group]
        mid = median(wall)
        row = {"suite": suite, "case": case, "impl": impl, "lanes": lanes, "rounds": len(group),
               "reference": group[0]["reference"], "wall_ms": mid, "wall_min_ms": min(wall),
               "wall_mad_ms": median(abs(w - mid) for w in wall),
               "cpu_ms": median(s["cpu_us"] for s in group) / 1000,
               "peak_mib": median(s["rss_kib"] for s in group) / 1024, "ratios": {}}
        for (*other_case, other, width), peers in groups.items():
            if other_case == [suite, case] and width == lanes and peers[0]["reference"] and not row["reference"]:
                theirs = {s["round"]: s["wall_ns"] for s in peers}
                low, middle, high = quartiles([s["wall_ns"] / theirs[s["round"]] for s in group])
                row["ratios"][other] = {"q1": low, "median": middle, "q3": high}
        rows.append(row)
    return sorted(rows, key=lambda r: (r["suite"], r["case"], r["lanes"], r["reference"], r["impl"]))


def output(*command):
    try:
        proc = subprocess.run(command, cwd=ROOT, text=True, capture_output=True, check=True)
        # rustup logs installation progress on stderr. java -version uses stderr for its version.
        text = proc.stdout.strip() or proc.stderr.strip()
        # The JVM may first say which options it takes from the environment.
        return next((line for line in text.splitlines() if not line.startswith("Picked up")), "")
    except (OSError, subprocess.SubprocessError):
        return None


def metadata():
    env = os.environ.get
    cpuinfo = Path("/proc/cpuinfo").read_text()
    model = re.search(r"model name\s*: (.*)", cpuinfo)
    build = (ROOT / "project/build.properties").read_text()
    status = subprocess.check_output(["git", "status", "--porcelain"], cwd=ROOT)
    return {
        "schema": 1,
        "started": datetime.now(timezone.utc).isoformat(timespec="seconds"),
        "commit": output("git", "rev-parse", "HEAD"),
        "local_changes": bool(status.strip()),
        "ref": env("GITHUB_REF"),
        "run": f"{env('GITHUB_SERVER_URL')}/{env('GITHUB_REPOSITORY')}/actions/runs/{env('GITHUB_RUN_ID')}"
               if env("GITHUB_RUN_ID") else None,
        "attempt": env("GITHUB_RUN_ATTEMPT"),
        "runner": {"environment": env("RUNNER_ENVIRONMENT", "local"), "image": env("ImageOS"),
                   "image_version": env("ImageVersion"), "kernel": platform.release(),
                   "arch": platform.machine(), "cpu": model and model[1],
                   "cpus": len(os.sched_getaffinity(0)),
                   "memory_mib": os.sysconf("SC_PAGE_SIZE") * os.sysconf("SC_PHYS_PAGES") >> 20,
                   "load_average": os.getloadavg()},
        "toolchain": {"java": output("java", "-version"), "clang": output("clang", "--version"),
                      "rustc": output("rustc", "--version"), "cc": output("cc", "--version"),
                      "bend": env("BEND_VERSION"),  # peers.sh sets it: bend does not print one
                      "goose": output("goose", "--version"), "blood": output("blood", "--version"),
                      "python": platform.python_version(),
                      "sbt": build.partition("sbt.version=")[2].strip()},
    }


def stolen():
    """(ticks another guest took from this machine, all ticks), since it started."""
    ticks = [int(t) for t in Path("/proc/stat").read_text().splitlines()[0].split()[1:9]]
    return ticks[7], sum(ticks)


def heading(title, meta):
    runner, tools = meta["runner"], meta["toolchain"]
    commit = f"`{meta['commit']}`" + (" with local changes" if meta["local_changes"] else "")
    image = f"{runner['image']} {runner['image_version']}" if runner["image"] else "no image"
    return [f"## {title}", "",
            f"- Commit {commit}, {meta['started']}",
            f"- {runner['cpu']}, {runner['cpus']} CPUs, {runner['memory_mib']} MiB, "
            f"{runner['environment']} ({image}), Linux {runner['kernel']}",
            "- " + " · ".join(f"{t}: {tools[t]}" for t in tools if tools[t])]


def markdown(result):
    rows, meta = result["summary"], result["metadata"]
    lines = heading("Native programs", meta) + [
        f"- {result['rounds']} rounds in random order after one warm-up. Every answer was checked.",
        f"- Other guests took {result['steal_percent']:.2f}% of the machine's CPU time.", ""]
    if result["failures"]:
        lines += ["### Failures", "", *(f"- `{f['case']}`: {f['error']}" for f in result["failures"]), ""]
    lines += ["Wall time of the whole process, start-up included. A ratio below 1 means that Fixed is faster. "
              "It is the median over the rounds, with its middle half in brackets: when that range holds 1, "
              "read no difference. Compare ratios between runs, not milliseconds: "
              "the next run may get another CPU.", ""]
    means = []
    for suite in dict.fromkeys(r["suite"] for r in rows):
        found = [q["median"] for r in rows if r["suite"] == suite and r["impl"] == "fixed" and r["lanes"] == 1
                 and "c" in r["ratios"] for q in [r["ratios"]["c"]]]
        if len(found) > 1:
            means.append(f"| {suite} | {len(found)} | {geometric_mean(found):.2f} |")
    if means:
        lines += ["| Suite | Programs | Fixed / C, geometric mean |", "|---|---:|---:|", *means, ""]
    for suite in dict.fromkeys(r["suite"] for r in rows):
        own = [r for r in rows if r["suite"] == suite and not r["reference"]]
        others = sorted({other for r in own for other in r["ratios"]})
        lines += [f"### {suite}", "",
                  "| Program | Fixed version | CPUs | Fixed ms (± MAD) | "
                  + "".join(f"Fixed / {other} | " for other in others) + "Allocations |",
                  "|---|---|---:|---:|" + "---:|" * (len(others) + 1)]
        for r in own:
            ratios = [f"{q['median']:.2f} [{q['q1']:.2f}, {q['q3']:.2f}]" if q else ""
                      for q in map(r["ratios"].get, others)]
            count = result["counters"].get(f"{suite}/{r['case']}/{r['impl']}", {}).get("allocs", "")
            lines.append(" | ".join([f"| `{r['case']}`", r["impl"], str(r["lanes"]),
                                     f"{r['wall_ms']:.2f} ± {r['wall_mad_ms']:.2f}", *ratios, f"{count} |"]))
        lines.append("")
    return "\n".join(lines) + "\n"


def jmh_markdown(meta, benchmarks):
    lines = heading("Compiler front end (JMH)", meta) + [
        "", "One operation is one pass over `examples/`. The error is JMH's 99.9% confidence interval.", "",
        "| Benchmark | Score | Error | Unit | Allocated per operation |", "|---|---:|---:|---|---:|"]
    for b in benchmarks:
        m = b["primaryMetric"]
        found = b["secondaryMetrics"].get("gc.alloc.rate.norm")
        allocated = f"{found['score'] / 1e6:.2f} MB" if found else ""
        error = float(m["scoreError"])  # the string "NaN" when there are too few iterations
        lines.append(f"| `{b['benchmark'].rsplit('.', 1)[1]}` | {m['score']:.1f} | "
                     f"{'' if math.isnan(error) else f'± {error:.1f}'} | {m['scoreUnit']} | {allocated} |")
    return "\n".join(lines) + "\n"


def save(out, result, text):
    (out / "results.json").write_text(json.dumps(result, indent=1) + "\n")
    (out / "summary.md").write_text(text)
    print(text)


def native(out, rounds, pattern):
    meta = metadata()
    cases = [c for c in all_cases() if re.search(pattern, f"{c.suite}/{c.name}")]
    if not cases:
        sys.exit(f"no program matches {pattern!r}")
    os.environ["FIXED_CP"] = classpath()
    before = stolen()
    with tempfile.TemporaryDirectory() as tmp:
        samples, counts, failures = run(cases, rounds, Path(tmp))
    steal, total = (b - a for a, b in zip(before, stolen()))
    result = {"metadata": meta, "rounds": rounds, "seed": SEED, "filter": pattern,
              "steal_percent": 100 * steal / max(total, 1), "failures": failures,
              "summary": summarize(samples), "counters": counts, "samples": samples}
    save(out, result, markdown(result))
    return 1 if failures else 0


def jmh(source, out):
    benchmarks = json.loads(source.read_text())
    if not benchmarks:
        sys.exit("JMH measured nothing")
    meta = metadata()
    save(out, {"metadata": meta, "jmh": benchmarks}, jmh_markdown(meta, benchmarks))
    return 0


def positive(text):
    n = int(text)
    if not 1 <= n <= 1000:
        raise argparse.ArgumentTypeError("give a number from 1 to 1000")
    return n


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    commands = parser.add_subparsers(dest="command", required=True)
    n = commands.add_parser("native")
    n.add_argument("out", type=Path)
    n.add_argument("--rounds", type=positive, default=ROUNDS)
    n.add_argument("--filter", default="", help="a regular expression on <suite>/<program>")
    j = commands.add_parser("jmh")
    j.add_argument("json", type=Path)
    j.add_argument("out", type=Path)
    args = parser.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    return native(args.out, args.rounds, args.filter) if args.command == "native" else jmh(args.json, args.out)


if __name__ == "__main__":
    sys.exit(main())
