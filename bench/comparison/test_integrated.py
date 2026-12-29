"""Recompute the combined comparison from each checked trial."""
from collections import defaultdict
from contextlib import redirect_stdout
import csv
from io import StringIO
import json
from statistics import median
import unittest

from integrated import DEST
from continuation_extra import reference, CASES
from continuation_idioms import jobs
import continuations as core


def read(name):
    with (DEST / name).open() as f:
        return list(csv.DictReader(f))


class Combined(unittest.TestCase):
    def test_report(self):
        from integrated_results import report
        output = StringIO()
        with redirect_stdout(output):
            report()
        self.assertEqual(output.getvalue(), (DEST / "RESULTS.md").read_text())

    def test_primary(self):
        variants = (*core.PEERS, "direct", "effects", "plain", "handlers")
        widths = (1, 2, 4, 8)
        controls = {}
        for mode, (case, n) in core.CASES.items():
            answers = core.reference(mode, {n // 4, n})
            for size in (n // 4, n):
                for lang in variants:
                    controls[case, lang, str(size)] = answers[size]
        self.verify("core", controls, 7)
        extended = {(case, lang, str(n), "1"): reference(mode, n)
                    for mode, (case, sizes) in CASES.items() for lang in variants for n in sizes}
        extended.update({("parallel_queens", lang, "13", str(w)): 73712 for lang in variants for w in widths})
        self.verify("ext", extended, 5)
        for name in ("native", "repeat/native"):
            self.verify(name, {tuple(map(str, job[:5])): job[-1] for job in jobs(variants, widths)}, 7)

    def verify(self, suite, expected, rounds):
        rows = read(suite + "-samples.csv")
        keys = list(rows[0])[:list(rows[0]).index("round")]
        groups = defaultdict(list)
        for row in rows:
            key = tuple(row[k] for k in keys)
            self.assertEqual(int(row["answer"]), expected[key], key)
            groups[key].append(row)
        self.assertEqual(set(groups), set(expected))
        for row in read(suite + "-results.csv"):
            key = tuple(row[k] for k in keys)
            trials = groups.pop(key)
            self.assertEqual(sorted(int(t["round"]) for t in trials), list(range(rounds)))
            for field in ("cpu_us", "wall_ns", "max_worker_kib", "rss_kib"):
                if field in row:
                    self.assertEqual(int(row[field]), median(int(t[field]) for t in trials))
        self.assertFalse(groups)

    def test_controlled_inline(self):
        rows = read("inline-pair.csv")
        self.assertCountEqual([(r["case"], r["variant"], int(r["round"]), int(r["answer"])) for r in rows],
                              [(c, v, i, a) for c, a in (("fib", 24157817), ("bst", 35357670))
                               for v in ("default", "off") for i in range(9)])

    def test_allocations(self):
        counts = json.loads((DEST / "styles/counters.json").read_text())
        self.assertEqual(len(counts), 15)
        for case, versions in counts.items():
            self.assertEqual(set(versions), {"plain", "direct", "handlers"})
            for c in versions.values():
                self.assertEqual(c["allocs"], c["frees"], case)
                self.assertEqual(c["frame_allocs"], c["frame_frees"], case)

    def test_explicit_lanes(self):
        for file, variants in (("par-samples", ["direct", "plain"]), ("par-handlers-samples", ["handlers"])):
            rows = read("styles/" + file + ".csv")
            self.assertCountEqual([(r["language"], int(r["workers"]), int(r["round"]), int(r["answer"]))
                                   for r in rows], [(v, w, r, 73712) for v in variants
                                                    for w in (1, 2, 4, 8) for r in range(3)])

    def test_fold_ports(self):
        for suite, field, rounds in (("scale", "kernel", 7), ("memory", "case", 7)):
            base = read(suite + "/samples.csv")
            rows = read("folds/" + suite + "/samples.csv")
            if suite == "scale":
                expected = {(r[field], r["count"], r["round"], r["checksum"]) for r in base if r["language"] == "fixed"}
                self.assertCountEqual([(r[field], r["count"], r["round"], r["checksum"]) for r in rows], expected)
            else:
                self.assertCountEqual([(r[field], r["program"], r["round"]) for r in rows],
                                      [(r[field], r["program"], r["round"]) for r in base if r["program"].startswith("fixed_")])
            self.assertEqual(len(set(r["round"] for r in rows)), rounds)
