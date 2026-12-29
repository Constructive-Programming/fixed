import csv
import statistics
import unittest

from continuations import CASES, DIR, PEERS, reference


class ContinuationBenchmarks(unittest.TestCase):
    def test_short_prefixes(self):
        for mode, expected in enumerate([
            (896, 12465, 24933), (55071, 23998, 3616), (34958, 26713, 24325),
            (7567, 2, 26100), (32157, 44030, 17308),
        ], 1):
            self.assertEqual(reference(mode, {0, 1, 2, 17}),
                             dict(zip([0, 1, 2, 17], [17, *expected])))

    def test_peer_run(self):
        with (DIR / "samples.csv").open() as f:
            rows = list(csv.DictReader(f))
        with (DIR / "results.csv").open() as f:
            results = list(csv.DictReader(f))
        expected = {(case, lang, n) for case, size in CASES.values()
                    for lang in PEERS for n in (size // 4, size)}
        self.assertEqual(len(rows), len(expected) * 7)
        self.assertEqual(len(results), len(expected))
        self.assertEqual(len({r["cpu"] for r in rows}), 1)
        for result in results:
            key = result["case"], result["language"], int(result["batches"])
            expected.remove(key)
            group = [r for r in rows if (r["case"], r["language"], int(r["batches"])) == key]
            self.assertEqual(sorted(int(r["round"]) for r in group), list(range(7)))
            for metric in ("cpu_us", "wall_ns", "rss_kib"):
                median = statistics.median(int(r[metric]) for r in group)
                self.assertGreater(median, 0)
                self.assertEqual(median, int(result[metric]))
            cpu = int(result["cpu_us"])
            mad = statistics.median(abs(int(r["cpu_us"]) - cpu) for r in group)
            self.assertEqual(mad, int(result["cpu_mad_us"]))
            self.assertEqual(round(cpu*1000/key[2], 2), float(result["ns_per_batch"]))
        self.assertFalse(expected)
        for case, size in CASES.values():
            for n in (size // 4, size):
                outputs = {r["answer"] for r in rows
                           if r["case"] == case and int(r["batches"]) == n}
                self.assertEqual(len(outputs), 1)
