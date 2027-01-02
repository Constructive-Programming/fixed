"""Build pinned upstream kernels in a scratch directory and compare their Fixed ports."""
import csv
import hashlib
import os
from pathlib import Path
import random
import statistics
import subprocess
import tempfile
import urllib.request

from run import HERE, PROGRAMS, classpath, compile_native

DIR = HERE / "memory"
GOOSE = "aardappel/goose/55c1b442f617f9d57e5a05b0d0d897b94e636b23/bench/"
BEND = "bendlang/bend/6dda2093ab084e21529e1906b3d0e55b8b5ebe50/bench/runtime/"
BLOOD = "anomalyco/blood/5cb05eabdec6157cab7217393fd9036f4ffe2df2/bench/bvr/"
RUST = "rust-lang/rust/1.95.0/library/alloctests/benches/"
PINS = {
    GOOSE + "goose/bintrees.goose": "ebc2e89f36ba7ab9e078ea252d8c643bd0aebb1b0d3bc69aa33fa615e06ef4ed",
    GOOSE + "rust/bench.rs": "887dffd1c4c7b858b0072a8feb86ad0c72a93bc83ab8ce482444b8a830c5b09c",
    GOOSE + "rust/bintrees_box.rs": "c182cadf2b1ee716a03298e863a258e9a01922d175194278d45efa215fc5bee8",
    GOOSE + "rust/bintrees_arena.rs": "4c660c2fe5c7189a5c90dd851ef56a0ab683d657c79011218977f89bcde8999b",
    BEND + "histogram/main.bend": "c8d83ea9f09cc2fed9a8635a09564cd25176897ef70f9af33605cf7a0f9e0fe4",
    BLOOD + "suite.blood": "2bfc7f956efd2b6505a6baeec70058ad131bd41e2318a3d6cd2f5a1533ac96fa",
    RUST + "vec.rs": "86fc48054e53b24d76ebc2b60dfd0e8130e54ce1cdca4a04d4343bd64b2a9166",
}
ROUNDS = 7
# The last commit whose memory/histogram.fixed builds xor from arithmetic and counts with a `rec fn`.
ARITHMETIC = "fb3b7c71"


def upstream(path):
    digest = PINS[path]
    with urllib.request.urlopen("https://raw.githubusercontent.com/" + path, timeout=30) as f:
        data = f.read(2_000_000)
    if hashlib.sha256(data).hexdigest() != digest:
        raise ValueError(f"Unexpected upstream source: {path}")
    return data.decode()


def arithmetic_histogram():
    """The old histogram, which the xor and recursion experiments measure."""
    return subprocess.check_output(
        ["git", "show", ARITHMETIC + ":bench/comparison/memory/histogram.fixed"], cwd=HERE, text=True)


def replace_once(text, old, new):
    if text.count(old) != 1:
        raise ValueError(f"Expected one occurrence of {old!r}")
    return text.replace(old, new)


def build(out):
    cp = classpath()
    subprocess.run(["cc", "-O2", "-Wall", "-Wextra", DIR / "measure.c",
                    "-o", out / "measure"], check=True)

    def port(language, name, source, suffix):
        path = out / (name + suffix)
        path.write_text(source)
        compile_native(language, path, "", out / name, cp)

    port("goose", "goose_tree", upstream(GOOSE + "goose/bintrees.goose"), ".goose")
    (out / "bench.rs").write_text(upstream(GOOSE + "rust/bench.rs"))
    for kind in ("box", "arena"):
        src = upstream(GOOSE + f"rust/bintrees_{kind}.rs")
        port("rust", "rust_" + kind, replace_once(src, "MAXDEPTH: i64 = 15", "MAXDEPTH: i64 = 17"), ".rs")

    # Extract the actual range collector. Replace libtest with a full-vector consumer.
    src = upstream(RUST + "vec.rs").split("fn do_bench_from_fn(", 1)[1]
    expr = src.split("b.iter(|| ", 1)[1].split(")\n}", 1)[0]
    port("rust", "rust_range", f"""fn main() {{
    let src_len = 4000000usize;
    let v = std::hint::black_box({expr});
    println!("{{}}", v.iter().rev().sum::<usize>());
}}
""", ".rs")

    src = upstream(BLOOD + "suite.blood")
    start = src.index("pub fn row_std_vec_push_pop(")
    kernel = src[start:src.index("\n}", start) + 2]
    pkg = out / "blood"
    pkg.mkdir()
    (pkg / "package.blood").write_text('Package { name: "memory" }\n')
    (pkg / "main.blood").write_text("namespace memory\n" + kernel + r"""
pub fn main() -> u8 needs { std.sys.Stdio } {
    try { std.sys.Stdio.write_out("${row_std_vec_push_pop(4000000)}\n")?; 0 } catch { _ => 1 }
}
""")
    subprocess.run(["blood", "build", "memory.main", "--release", "-o", out / "blood_stack"],
                   check=True, cwd=pkg)

    src = upstream(BEND + "histogram/main.bend")
    for knob, old, new in (("size", 24, 22), ("depth", 11, 0), ("rounds", 128, 1)):
        prefix = f"def {knob}() -> Nat:\n  "
        src = replace_once(src, prefix + str(old) + "n", prefix + str(new) + "n")
    port("bend", "bend_hist", src, ".bend")
    simple = replace_once(src, "U32.mod(prng(prng(((j + 1) * 2654435761 + s : U32))), 256)",
                          "U32.mod(((j + 1) * 2654435761 + s : U32), 256)")
    port("bend", "bend_simple", simple, ".bend")
    for source in (*(DIR / f"{name}.fixed" for name in ("trees", "stack", "packed", "range")),
                   PROGRAMS / "arrays/histogram.fixed"):
        compile_native("fixed", source, "", out / ("fixed_" + source.stem), cp)
    src = (PROGRAMS / "arrays/histogram.fixed").read_text()
    simple = replace_once(src, "prng(prng(i.wrappingAdd(1).wrappingMul(2654435761).wrappingAdd(7)))",
                          "i.wrappingAdd(1).wrappingMul(2654435761).wrappingAdd(7)")
    port("fixed", "fixed_simple", simple, ".fixed")


def histogram(simple):
    mask = (1 << 32) - 1

    def mix(x):
        x ^= (x << 13) & mask
        x ^= x >> 17
        return x ^ ((x << 5) & mask)

    bins = [0] * 256
    for i in range(1, (1 << 22) + 1):
        x = (i * 2654435761 + 7) & mask
        key = x if simple else mix(mix(x))
        bins[key % 256] += 1
    h = 0
    for n in bins:
        h = (h * 2654435761 & mask) ^ n
    return h


def tree_answers():
    tree = [(1 << 19) - 1]
    for depth in range(4, 18, 2):
        iterations = 1 << (21 - depth)
        tree.extend([iterations, depth, iterations * ((1 << (depth + 1)) - 1)])
    return [*tree, (1 << 18) - 1]


def cases():
    total = [4_000_000 * 3_999_999 // 2]
    groups = [
        ("trees", tree_answers(), ["fixed_trees", "goose_tree", "rust_box", "rust_arena"]),
        ("range", total, ["fixed_range", "rust_range"]),
        ("stack", total, ["fixed_stack", "fixed_packed", "blood_stack"]),
        ("histogram", [histogram(False)], ["fixed_histogram", "bend_hist"]),
        ("simple", [histogram(True)], ["fixed_simple", "bend_simple"]),
    ]
    return [(group, name, "".join(f"{x}\n" for x in expected).encode())
            for group, expected, names in groups for name in names]


def measure(out, jobs=None):
    if jobs is None:
        jobs = cases()
    rng = random.Random(47040)
    cpu = int(os.getenv("BENCH_CPU", min(os.sched_getaffinity(0))))
    os.sched_setaffinity(0, {cpu})
    env = dict(os.environ, FIXED_RT_LANES="1", BENDRTS="--threads 1")
    rows = []
    for i in range(-1, ROUNDS):
        rng.shuffle(jobs)
        for group, name, expected in jobs:
            p = subprocess.run([out / "measure", out / name], capture_output=True, env=env)
            if p.returncode or p.stdout != expected:
                raise RuntimeError(f"{name}: {p.stderr!r}, got {p.stdout!r}, expected {expected!r}")
            fields = p.stderr.split()
            if len(fields) != 6 or fields[0] != b"usage":
                raise ValueError(p.stderr)
            if i >= 0:
                rows.append((group, name, i, *map(int, fields[1:])))
        print(f"CPU {cpu}, round {i} passed", flush=True)
    return rows


def summarize(rows):
    for group, name in sorted({r[:2] for r in rows}):
        batch = [r for r in rows if r[:2] == (group, name)]
        cpu, wall, rss, minor, major = [statistics.median(c) for c in list(zip(*batch))[3:]]
        mad = statistics.median(abs(r[3] - cpu) for r in batch)
        yield (group, name, cpu / 1000, mad / 1000, round(wall / 1e6, 3),
               round(rss / 1024, 3), minor, major)


def save(rows):
    for filename, header, data in (
        ("samples", "case program round cpu_us wall_ns rss_kib minor_faults major_faults", rows),
        ("results", "case program cpu_ms cpu_mad_ms wall_ms peak_mib minor_faults major_faults",
         summarize(rows)),
    ):
        with (DIR / (filename + ".csv")).open("w") as f:
            writer = csv.writer(f, lineterminator="\n")
            writer.writerow(header.split())
            writer.writerows(data)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        build(Path(tmp))
        save(measure(Path(tmp)))
