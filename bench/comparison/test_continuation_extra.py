import csv
from statistics import median
import unittest

from continuation_extra import CASES, MOD, OUT, PEERS, ROUNDS, columns, reference, scalar, step


class ExtendedBenchmarks(unittest.TestCase):
    def test_batch_oracle(self):
        for mode in range(2, 7):
            n = 3
            x = 17
            for i in range(1, (32768 if mode == 4 else n) + 1):
                x = (scalar(mode, n, x) + i) % MOD
            self.assertEqual(reference(mode, n), x)

    def test_capture_isolation(self):
        base = [step(i) for i in range(32)]
        for mode in (9, 10):
            total = 0
            for k in range(1, 5):
                branch = base.copy()
                if mode == 10:
                    branch[16+k] = k
                h = k
                for v in branch:
                    h = (step(h) + v) % MOD
                total += h
            self.assertEqual(reference(mode, 5), total)
        self.assertNotEqual(reference(9, 5), reference(10, 5))

    def test_search_oracles(self):
        self.assertEqual(reference(1, 37), 24157817)
        self.assertEqual(reference(7, 16), 35357670)
        self.assertEqual(columns(), tuple(reversed(columns())))
        for workers in (1, 2, 4, 8):
            self.assertEqual(sum(reference(8, i*100+workers) for i in range(workers)), 73712)

    def test_recorded_trials(self):
        def read(name):
            with (OUT / name).open() as f:
                return list(csv.DictReader(f))

        samples, results = read("samples.csv"), read("results.csv")
        jobs = {(case, lang, n, 1): reference(mode, n)
                for mode, (case, sizes) in CASES.items() for lang in PEERS for n in sizes}
        workers = {int(r["workers"]) for r in results if r["case"] == "parallel_queens"}
        self.assertTrue(workers and workers <= {1, 2, 4, 8})
        jobs.update({("parallel_queens", lang, 13, w): 73712 for lang in PEERS for w in workers})
        self.assertEqual(len(samples), ROUNDS * len(jobs))
        self.assertEqual(len(results), len(jobs))

        def key(r):
            return r["case"], r["language"], int(r["parameter"]), int(r["workers"])

        for result in results:
            answer = jobs.pop(key(result))
            rows = [r for r in samples if key(r) == key(result)]
            self.assertEqual(sorted(int(r["round"]) for r in rows), list(range(ROUNDS)))
            self.assertEqual({int(r["answer"]) for r in rows}, {answer})
            for metric in ("cpu_us", "wall_ns", "max_worker_kib"):
                value = median(int(r[metric]) for r in rows)
                self.assertGreater(value, 0)
                self.assertEqual(value, int(result[metric]))
            mad = median(abs(int(r["wall_ns"])-int(result["wall_ns"])) for r in rows)
            self.assertEqual(mad, int(result["wall_mad_ns"]))
        self.assertFalse(jobs)
