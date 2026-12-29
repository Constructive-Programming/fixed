import csv
import re
import unittest
from graphlib import TopologicalSorter

from continuation_styles import STYLES, VARIANTS, core, extra, source


def samples(suite):
    with (STYLES / f"{suite}-samples.csv").open() as f:
        return list(csv.DictReader(f))


class FixedStyles(unittest.TestCase):
    def test_no_recursive_calls(self):
        for suite in ("core", "ext", "native", "par"):
            for variant in ("plain", "handlers"):
                program = source(suite, variant)
                self.assertEqual(program.count("fn main()"), 1)
                # Only top-level user functions. Ignore methods and the derived builder.
                sections = re.split(r"^fn (\w+)\(", program, flags=re.M)
                definitions = dict(zip(sections[1::2], sections[2::2]))
                graph = {name: set(re.findall(r"(?<![.\w])(\w+)\(", body)) & definitions.keys()
                         for name, body in definitions.items()}
                list(TopologicalSorter(graph).static_order())
                self.assertEqual("handle " in program, variant == "handlers")

    def test_measurements(self):
        jobs = {}
        for mode, (case, n) in core.CASES.items():
            for size, answer in core.reference(mode, {n // 4, n}).items():
                if size:
                    jobs[case, size, 1] = answer
        self.check("core", jobs, 7)
        jobs = {(case, n, 1): extra.reference(mode, n)
                for mode, (case, sizes) in extra.CASES.items() for n in sizes}
        widths = (1, 2, 4, 8)
        jobs.update({("parallel_queens", 13, w): 73712 for w in widths})
        self.check("ext", jobs, 3)
        for suite in ("native", "par"):
            self.check(suite, {(suite + "_queens", 13, w): 73712 for w in widths},
                       3, VARIANTS if suite == "native" else ("direct", "plain"))

    def check(self, suite, jobs, rounds, variants=VARIANTS):
        expected = {(case, n, workers, name, r): value
                    for (case, n, workers), value in jobs.items()
                    for name in variants for r in range(rounds)}
        for row in samples(suite):
            key = (row["case"], int(row.get("parameter") or row["batches"]),
                   int(row.get("workers", 1)), row["language"], int(row["round"]))
            self.assertEqual(expected.pop(key), int(row["answer"]), key)
            self.assertGreater(int(row["cpu_us"]), 0)
            self.assertGreater(int(row["wall_ns"]), 0)
        self.assertFalse(expected)

    def test_fusion(self):
        self.assertCountEqual([(r["variant"], int(r["round"]), int(r["answer"]))
                               for r in samples("fusion")],
                              [(v, i, 35357670) for v in ("plain", "bounded") for i in range(5)])

    def test_published_tables(self):
        from contextlib import redirect_stdout
        from io import StringIO
        from style_results import report
        output = StringIO()
        with redirect_stdout(output):
            report()
        self.assertEqual(output.getvalue(), (STYLES / "RESULTS.md").read_text())
