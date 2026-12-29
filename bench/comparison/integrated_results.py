"""Generate the combined benchmark tables from the archived measurements."""
import csv
from statistics import median

from integrated import DEST

LANGUAGES = ("plain", "handlers", "rust", "bend", "goose", "blood", "direct", "effects")
HEADINGS = ("Fixed plain", "Fixed handlers", "Rust", "Bend", "Goose", "Blood", "Fixed recursive", "Recursive handlers")
CASES = {
    "fib": "Fibonacci 37", "linear": "Linear chain", "nested": "Nested handlers",
    "abort": "Abortive unwind", "generator": "Generator", "affine": "Affine unwind",
    "depth": "Suspension at depth 512", "repeated": "Eight resumes",
    "fork": "Binary fork", "prune": "Pruned search", "replay": "Deep replay",
    "immutable": "Shared 16 MiB", "mutable": "Updated 16 MiB",
    "bst": "BST, 16 keys", "queens": "13-Queens",
}


def rows(file):
    with (DEST / file).open() as f:
        return list(csv.DictReader(f))


def comparison():
    # Select implementation by its language construct, independent of the timing.
    chosen = {}
    for file, field in (("core-results", "batches"), ("ext-results", "parameter")):
        for r in rows(file + ".csv"):
            k = r["case"], r["language"]
            if k[0] in CASES and (k not in chosen or int(r[field]) > int(chosen[k][field])):
                chosen[k] = r
    for r in rows("native-results.csv"):
        if r["cpus"] == "1" and (r["variant"] in ("flow", "queens") or
                                 (r["case"], r["language"]) == ("generator", "bend")):
            chosen[r["case"], r["language"]] = r
    return {name: [int(chosen[case, lang]["cpu_us"]) / 1000 for lang in LANGUAGES]
            for case, name in CASES.items()}


def scaling(filename):
    data = rows(filename)
    return {label: [int(next(r["wall_ns"] for r in data if r["language"] == lang
                             and r["variant"] == "queens" and int(r["cpus"]) == n)) / 1e6
                    for n in (1, 2, 4, 8)] for lang, label in zip(LANGUAGES, HEADINGS)}


def table(first, header, entries, *, last=False):
    print("|", " | ".join([first, *header]), "|")
    print("|---|" + "---:|" * len(header))
    for label, numbers in entries.items():
        print("|", label, "|", " | ".join(f"{n:.2f}" for n in numbers), "|")
    if not last:
        print()


def report():
    print("# Combined compiler measurements\n")
    print("[Interpretation, sources and method](README.md)\n")
    print("## Single CPU\n\nMedian process CPU time in milliseconds. Each row uses its largest input.\n")
    table("Workload", HEADINGS, comparison())
    print("## Native 13-Queens\n\nMedian elapsed milliseconds for 73,712 solutions.\n")
    entries = scaling("native-results.csv")
    samples = rows("styles/par-handlers-samples.csv") + rows("styles/par-samples.csv")
    for lang in ("plain", "handlers", "direct"):
        entries["Explicit par, " + lang] = [
            median(int(r["wall_ns"]) for r in samples if r["language"] == lang and int(r["workers"]) == w) / 1e6
            for w in (1, 2, 4, 8)]
    table("Implementation", ("1 CPU", "2 CPUs", "4 CPUs", "8 CPUs", "Speedup at 8×"),
          {name: [*times, times[0] / times[-1]] for name, times in entries.items()})
    print("### Independent native rerun\n\nSame worker limits and a fresh build. The host was shared during both runs.\n")
    table("Implementation", ("1 CPU", "2 CPUs", "4 CPUs", "8 CPUs"), scaling("repeat/native-results.csv"))
    print("## Scale\n\nFitted CPU nanoseconds per input item.\n")
    data = rows("folds/scale/results.csv") + rows("scale/results.csv")
    table("Kernel", ("Fixed folds", "Fixed recursive", *HEADINGS[2:6]),
          {name: [float(next(r["cpu_ns_per_item"] for r in data if r["kernel"] == name and r["language"] == lang))
                  for lang in ("fold", "fixed", *LANGUAGES[2:6])] for name in ("recurrence", "gcd", "decimal")})
    print("## Memory\n\nMedian process CPU milliseconds and peak resident MiB.\n")
    for path, label in (("folds/memory", "Recursion-free Fixed"), ("memory", "Original memory suite")):
        print(f"### {label}\n")
        table("Program", ("CPU ms", "Peak MiB"),
              {r["program"]: [float(r["cpu_ms"]), float(r["peak_mib"])] for r in rows(path + "/results.csv")})
    print("## Histogram\n\nElapsed milliseconds by worker limit. The XOR probe uses modified LLVM.\n")
    data = rows("multicore/results.csv")
    table("Keys and implementation", ("1", "2", "4", "8", "16"),
          {f"2^{n} {name}": [float(next(r["wall_ms"] for r in data if r["log2_keys"] == str(n)
                                        and r["program"] == lang and int(r["workers"]) == w))
                            for w in (1, 2, 4, 8, 16)] for n in (22, 24)
           for lang, name in (("fixed", "Fixed"), ("bend", "Bend"), ("probe", "XOR probe"))}, last=True)


if __name__ == "__main__":
    report()
