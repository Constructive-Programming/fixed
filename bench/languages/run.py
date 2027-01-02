"""Compare Fixed with C, Rust, Goose, Blood and Bend on Linux.

    python3 bench/languages/run.py            build, check, measure, write the CSV files and the pages
    python3 bench/languages/run.py --page     only write the tables and bars into the site's pages
    python3 bench/languages/run.py --check    only compare the CSV files and the pages with samples.csv

README.md names the toolchains and says how the numbers are made.
"""
import csv
import math
import os
import random
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from statistics import median

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PAGES = [ROOT / "site/docs/benchmarks.md", ROOT / "site/docs/index.md"]
SHORT = ("generator", "snapshots", "trees", "queens")  # the workloads on the landing page
LANGUAGES = {"fixed": "Fixed", "c": "C", "rust": "Rust", "goose": "Goose", "blood": "Blood", "bend": "Bend"}
PROGRAMS = ("kernels", "search", "trees", "queens")
# name: (title, program, standard input). The answers are computed by `answers`, not by a program under test.
WORKLOADS = {
    "recurrence": ("Integer recurrence", "kernels", 10 * 64_000_000 + 1),
    "gcd": ("Euclid's gcd", "kernels", 10 * 4_000_000 + 2),
    "decimal": ("Format and parse", "kernels", 10 * 8_000_000 + 3),
    "generator": ("Generator", "search", 100 * 400_000 + 3),
    "snapshots": ("Array snapshots", "search", 100 * 22 + 10),
    "trees": ("Binary trees", "trees", 0),
    "fib": ("Fibonacci", "search", 100 * 40 + 1),
    "bst": ("Search-tree shapes", "search", 100 * 16 + 7),
    "queens": ("13 queens", "search", 100 * 1 + 8),
}
THREADS = (1, 2, 4, 8, 16)
ROUNDS = 9


def step(x):
    return (25173 * x + 13849) % 65521


def answers():
    """Reference results, by other algorithms where a direct one would be slow in Python."""
    orbit, x = [], 17  # The recurrence repeats: keep one period.
    while not orbit or x != 17:
        orbit.append(x)
        x = step(x)
    period = len(orbit)

    def over_orbit(n, f):
        values = [f(orbit[i], orbit[(i + 1) % period]) for i in range(period)]
        return (n // period * sum(values) + sum(values[:n % period])) % 1_000_000_007

    a, b = 1, 0  # 128 steps and their running sum are affine in x: (sum + x) = a * x + b.
    pa, pb = 1, 0
    for _ in range(128):
        pa, pb = pa * 25173 % 65521, (pb * 25173 + 13849) % 65521
        a, b = (a + pa) % 65521, (b + pb) % 65521
    g = 17
    for i in range(1, 400_001):
        g = (a * g + b + i) % 65521

    size, h = 1 << 22, 0
    cycle = [step(i) for i in range(65521)]
    for i in range(size):
        h = (h * 25173 + 13849 + cycle[i % 65521]) % 65521
    shots = 0
    for k in range(1, 5):
        at = size // 2 + k
        shots += (h + k * pow(25173, size, 65521) + (k - cycle[at % 65521]) * pow(25173, size - at - 1, 65521)) % 65521

    fa, fb = 0, 1
    for _ in range(40):
        fa, fb = fb, fa + fb
    trees = [2 ** 19 - 1 + 18]
    for depth in range(4, 17, 2):
        n = 1 << (21 - depth)
        trees += [n, depth, n * (2 ** (depth + 1) - 1 + depth)]
    return {
        "recurrence": orbit[64_000_000 % period],
        "gcd": over_orbit(4_000_000, math.gcd),
        "decimal": over_orbit(8_000_000, lambda _, y: int(f"1{y}")),
        "generator": g,
        "snapshots": shots,
        "trees": "\n".join(map(str, trees + [2 ** 18 - 1 + 17])),
        "fib": fa,
        "bst": math.comb(32, 16) // 17,
        "queens": 73_712,  # OEIS A000170(13)
    }


def build(out):
    fixed = ROOT / "target/fixed"
    if not fixed.exists():
        sys.exit("run `sbt launcher` first: it writes target/fixed")
    tool = lambda name: os.getenv(name.upper(), name)
    subprocess.run(["clang", "-O2", HERE / "measure.c", "-o", out / "measure"], check=True)
    jobs = []
    for p in PROGRAMS:
        jobs += [
            ([fixed, "ship", f"{p}.fixed"], HERE, "fixed", p),
            (["clang", "-O2", "-std=c11", "-pthread", f"{p}.c"], HERE, "c", p),
            (["rustc", "--edition=2021", "-O", "-C", "overflow-checks=yes", f"{p}.rs"], HERE, "rust", p),
            ([tool("goose"), "build", f"{p}.goose"], HERE, "goose", p),
            ([tool("blood"), "build", f"suite.{p}.main", "--release"], HERE / "blood", "blood", p),
            ([tool("bend"), f"{p}.bend"], HERE, "bend", p),
        ]

    def one(job):
        command, cwd, language, program = job
        done = subprocess.run([*command, "-o", out / f"{language}-{program}"], cwd=cwd, capture_output=True, text=True)
        if done.returncode:
            sys.exit(f"{language} {program}: {done.stdout}{done.stderr}")

    with ThreadPoolExecutor(4) as pool:
        list(pool.map(one, jobs))


def trial(out, language, program, stdin, expected, threads):
    env = dict(os.environ, FIXED_RT_LANES=str(threads), THREADS=str(threads), GOOSE_THREADS=str(threads),
               BLOOD_THREADS=str(threads), BENDRTS=f"--threads {threads} --gpu off")
    with (out / f"{stdin}.in").open("rb") as data:
        p = subprocess.run([out / "measure", out / f"{language}-{program}"], stdin=data, capture_output=True, env=env)
    if p.returncode or p.stdout.decode().strip() != str(expected):
        sys.exit(f"{language} {program} on {stdin}: got {p.stdout!r} {p.stderr!r}, expected {expected}")
    _, cpu_us, wall_ns, rss_kib, _, _ = p.stderr.split()
    return int(cpu_us), int(wall_ns), int(rss_kib)


def measure(out):
    """One warm-up round, then ROUNDS rounds, each of every program in a new random order."""
    known = answers()
    # One thread of each core, the first `n` for `n` threads: SMT siblings are the second half on this kind of machine.
    cpus = sorted(os.sched_getaffinity(0))
    jobs = [("serial", w, language, 1) for w in WORKLOADS for language in LANGUAGES]
    jobs += [("parallel", "queens", language, n) for language in LANGUAGES for n in THREADS]
    for stdin in {w[2] for w in WORKLOADS.values()} | {13}:
        (out / f"{stdin}.in").write_text(f"{stdin}\n")
    rng, rows = random.Random(47040), []
    for i in range(-1, ROUNDS):
        rng.shuffle(jobs)
        for suite, workload, language, n in jobs:
            _, program, stdin = WORKLOADS[workload] if suite == "serial" else (None, "queens", 13)
            os.sched_setaffinity(0, cpus[2:3] if suite == "serial" else cpus[:n])
            result = trial(out, language, program, stdin, known[workload], n)
            if i >= 0:
                rows.append((suite, workload, language, n, i, *result))
        print("warm-up" if i < 0 else f"round {i + 1} of {ROUNDS}", flush=True)
    return rows


def summarize(rows):
    keys = list(dict.fromkeys(tuple(r[:4]) for r in sorted(rows, key=lambda r: tuple(map(str, r[:3])) + (int(r[3]),))))
    for key in keys:
        cpu, wall, rss = zip(*(map(int, r[5:]) for r in rows if tuple(r[:4]) == key))
        mid = median(cpu)
        yield (*key, round(mid / 1000, 2), round(median(abs(c - mid) for c in cpu) / 1000, 2),
               round(median(wall) / 1e6, 2), round(median(rss) / 1024, 1))


HEADERS = {"samples": "suite workload language threads round cpu_us wall_ns rss_kib",
           "results": "suite workload language threads cpu_ms cpu_mad_ms wall_ms peak_mib"}


def save(name, rows):
    with (HERE / f"{name}.csv").open("w") as f:
        csv.writer(f, lineterminator="\n").writerows([HEADERS[name].split(), *rows])


def load(name):
    with (HERE / f"{name}.csv").open() as f:
        return [tuple(r) for r in csv.reader(f)][1:]


def table(first, rows, columns=LANGUAGES.values()):
    yield f"| {first} | " + " | ".join(columns) + " |"
    yield "|---|" + "---:|" * len(columns)
    for title, cells in rows:
        yield f"| {title} | " + " | ".join(cells) + " |"


def sections():
    """The generated parts of the page: marker name -> lines."""
    results = {tuple(r[:4]): tuple(map(float, r[4:])) for r in load("results")}
    cpu = {w: {l: results["serial", w, l, "1"][0] for l in LANGUAGES} for w in WORKLOADS}

    def bar_card(title, values, fmt, kicker=None, note=None):
        top = max(values.values())
        out = ['<div class="bench bench-card">']
        if kicker:
            out.append(f'<p class="bench-cat">{kicker}</p>')
        out.append(f'<p class="bench-title">{title}</p>')
        for l, name in LANGUAGES.items():
            own = " bench-own" if l == "fixed" else ""
            out.append(f'<div class="bench-row{own}"><span>{name}</span><span class="bench-track">'
                       f'<span class="bench-bar" style="width:{100 * values[l] / top:.1f}%"></span></span>'
                       f"<span>{fmt(values[l])}</span></div>")
        if note:
            out.append(f'<p class="bench-note">{note}</p>')
        out.append("</div>")
        return out

    def bar_grid(names):
        out = ['<div class="bench-grid">']
        for w in names:
            title = WORKLOADS[w][0]
            top = max(cpu[w].values())
            out.append(f'<div class="bench"><p class="bench-title">{title}</p>')
            for l, name in LANGUAGES.items():
                own = " bench-own" if l == "fixed" else ""
                out.append(f'<div class="bench-row{own}"><span>{name}</span><span class="bench-track">'
                           f'<span class="bench-bar" style="width:{100 * cpu[w][l] / top:.1f}%"></span></span>'
                           f"<span>{f'{cpu[w][l]:.0f}' if cpu[w][l] >= 1 else '&lt;1'} ms</span></div>")
            out.append("</div>")
        out.append("</div>")
        return out

    times = lambda names: list(table("CPU time, ms", ((WORKLOADS[w][0], [f"{v:.1f}" for v in cpu[w].values()])
                                                     for w in names)))
    memory = table("Peak memory, MiB", ((WORKLOADS[w][0], [f"{results['serial', w, l, '1'][3]:.1f}" for l in LANGUAGES])
                                        for w in WORKLOADS))
    wall = {l: [results["parallel", "queens", l, str(n)][2] for n in THREADS] for l in LANGUAGES}
    parallel = table("Elapsed time, ms", ((name, [*(f"{t:.1f}" for t in wall[l]), f"{wall[l][0] / min(wall[l]):.1f}×"])
                                          for l, name in LANGUAGES.items()),
                     [*(f"{n} thread{'s' * (n > 1)}" for n in THREADS), "Best speedup"])
    hero_trees = bar_card(
        "Binary trees",
        cpu["trees"],
        lambda v: f"{v:.0f} ms",
        kicker='<a href="benchmarks.html#compared-with-other-languages">Recursion &amp; effects</a>',
        note=f"{cpu['trees']['c'] / cpu['trees']['fixed']:.1f}&times; faster than C, "
             f"{cpu['trees']['rust'] / cpu['trees']['fixed']:.1f}&times; faster than Rust (CPU time, 1 core).",
    )
    hero_decimal = bar_card(
        "Format and parse",
        cpu["decimal"],
        lambda v: f"{v:.0f} ms",
        kicker='<a href="benchmarks.html#compared-with-other-languages">Scalar &amp; text</a>',
        note=f"{cpu['decimal']['c'] / cpu['decimal']['fixed']:.1f}&times; faster than C, "
             f"{cpu['decimal']['rust'] / cpu['decimal']['fixed']:.1f}&times; faster than Rust (CPU time, 1 core).",
    )
    wall_1t = {l: wall[l][0] for l in LANGUAGES}
    hero_threads = bar_card(
        "13 queens (bitops, auto-parallel)",
        wall_1t,
        lambda v: f"{v:.1f} ms",
        kicker='<a href="benchmarks.html#on-several-threads">On several threads</a>',
        note=f"Fastest of all 6 on 1 thread; scales automatically to {min(wall['fixed']):.1f} ms on 16 threads "
             f"({wall['fixed'][0] / min(wall['fixed']):.1f}&times; speedup).",
    )
    compile_rows = load("compile")
    compile_avg = {
        l: sum(float(r[2]) for r in compile_rows if r[0] == l) / len(PROGRAMS)
        for l in LANGUAGES
    }
    hero_compiler = bar_card(
        "Average compile time",
        compile_avg,
        lambda v: f"{v:.0f} ms",
        kicker='<a href="benchmarks.html#compared-with-other-languages">Compiler</a>',
        note="Mean release build time across kernels, search, trees &amp; queens "
             "(native <code>fixed ship</code>, proofs + LLVM -O2).",
    )
    return {"bars": bar_grid(WORKLOADS), "short-bars": bar_grid(SHORT),
            "hero-trees": hero_trees, "hero-decimal": hero_decimal,
            "hero-threads": hero_threads, "hero-compiler": hero_compiler,
            "times": times(WORKLOADS), "short": times(SHORT),
            "memory": list(memory), "parallel": list(parallel)}


def pages():
    """Each page with its generated parts as the CSV files have them now."""
    for path in PAGES:
        text = path.read_text()
        for name, lines in sections().items():
            start, end = f"<!-- languages:{name} -->", f"<!-- /languages:{name} -->"
            if start in text:
                before, rest = text.split(start)
                text = before + start + "\n\n" + "\n".join(lines) + "\n\n" + end + rest.split(end)[1]
        yield path, text


def main():
    if "--check" in sys.argv:
        stale = [tuple(map(str, r)) for r in summarize(load("samples"))] != load("results")
        if stale or any(text != path.read_text() for path, text in pages()):
            sys.exit("results.csv or a page does not match samples.csv: run with --page")
        return
    if "--page" not in sys.argv:
        with tempfile.TemporaryDirectory(dir=ROOT / "target") as tmp:
            build(Path(tmp))
            rows = measure(Path(tmp))
        save("samples", rows)
    save("results", summarize(load("samples")))
    for path, text in pages():
        path.write_text(text)


if __name__ == "__main__":
    main()
