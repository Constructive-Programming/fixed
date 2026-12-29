"""Generate Markdown tables from checked Fixed trials. No external dependencies."""
from collections import defaultdict
import csv
import json
from statistics import median

from continuation_styles import STYLES, VARIANTS


def grouped(suite):
    rows = defaultdict(lambda: defaultdict(list))
    with (STYLES / f"{suite}-samples.csv").open() as stream:
        for row in csv.DictReader(stream):
            case = row.get("case", suite)
            n = int(row.get("parameter", row.get("batches", 16)))
            workers = int(row.get("workers", 1))
            rows[case, n, workers][row.get("language", row.get("variant"))].append(row)
    return rows


def med(rows, field):
    return median(int(row[field]) for row in rows)


def input_label(case, n):
    if case in ("immutable", "mutable"):
        return f"{4 * 2**(n-20)} MiB"
    return "N=13" if case == "queens" else str(n)


def report():
    print("""# Fixed benchmark medians

Each row shows the same input in all three styles. Plain uses folds and unfolds.
The handlers variant adds effect operations where the workload calls for them. The pure
Fibonacci function is identical in both higher-level programs.

## Serial CPU milliseconds

| Workload | Input | Direct | Plain | Handlers | Plain / direct | Handlers / plain |
|---|---:|---:|---:|---:|---:|---:|""")
    groups = {suite: grouped(suite) for suite in ("core", "ext", "native", "par", "fusion")}
    for suite in ("core", "ext"):
        for (case, n, w), variants in sorted(groups[suite].items()):
            if case == "parallel_queens":
                continue
            a, b, c = [med(variants[v], "cpu_us") / 1000 for v in VARIANTS]
            label = input_label(case, n)
            print(f"| {case} | {label} | {a:.2f} | {b:.2f} | {c:.2f} | {b/a:.2f}× | {c/b:.2f}× |")
    print("""
Core inputs are batch counts. Extended inputs are depths, repetitions, Fibonacci
indices, tree sizes, board sizes or array sizes as appropriate.

## Median peak RSS in MiB

| Workload | Input | Direct | Plain | Handlers |
|---|---:|---:|---:|---:|""")
    for (case, n, w), variants in sorted(groups["ext"].items()):
        if case in ("bst", "immutable", "mutable", "queens", "fib"):
            label = input_label(case, n)
            values = [med(variants[v], "max_worker_kib") / 1024 for v in VARIANTS]
            print(f"| {case} | {label} | " + " | ".join(f"{v:.2f}" for v in values) + " |")
    print("""
## N-Queens elapsed milliseconds

These measurements include scheduling delays on a busy machine. Each row
counts 73,712 solutions. An em dash marks a compile failure (E113).

| Method | CPUs | Direct | Plain | Handlers |
|---|---:|---:|---:|---:|""")
    for suite, method in (("native", "Tabulate"), ("par", "Explicit par"), ("ext", "Processes")):
        for (case, n, w), variants in sorted(groups[suite].items()):
            if not case.endswith("_queens"):
                continue
            values = [f'{med(variants[v], "wall_ns") / 1e6:.2f}' if v in variants else "—" for v in VARIANTS]
            print(f"| {method} | {w} | " + " | ".join(values) + " |")
    print("""
## BST bound experiment

| Step | CPU ms | Peak RSS MiB |
|---|---:|---:|""")
    for name, rows in groups["fusion"]["fusion", 16, 1].items():
        print(f'| {name} | {med(rows, "cpu_us") / 1000:.2f} | {med(rows, "rss_kib") / 1024:.2f} |')

    counters = json.loads((STYLES / "counters.json").read_text())
    print("""
## Allocation counts at the largest serial inputs

Separate instrumented builds, with one lane. Each cell reports runtime
`allocs` / `frame_allocs`. These count events over a run, not live bytes.

| Workload | Direct | Plain | Handlers |
|---|---:|---:|---:|""")
    for case, variants in sorted(counters.items()):
        counts = [f'{variants[v]["allocs"]:,} / {variants[v]["frame_allocs"]:,}' for v in VARIANTS]
        print(f"| {case} | " + " | ".join(counts) + " |")


if __name__ == "__main__":
    report()
