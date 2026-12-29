import csv
import unittest

from memory import DIR, ROUNDS, histogram, replace_once, summarize


class MemoryTests(unittest.TestCase):
    def test_upstream_edits_fail_closed(self):
        for source in ("", "word word"):
            with self.assertRaises(ValueError):
                replace_once(source, "word", "new")

    def test_histogram_oracle(self):
        self.assertEqual(histogram(False), 2193965948)
        # Odd multiplier permutes all 256 low bytes exactly once per block.
        h = 0
        for _ in range(256):
            h = ((h * 2654435761) % (2 ** 32)) ^ (2 ** 14)
        self.assertEqual(histogram(True), h)

    def test_run(self):
        with (DIR / "samples.csv").open() as f:
            rows = [(g, name, *map(int, nums)) for g, name, *nums in list(csv.reader(f))[1:]]
        self.assertEqual(len(rows), 13 * ROUNDS)
        self.assertEqual(len({r[:3] for r in rows}), len(rows))
        for i in range(ROUNDS):
            self.assertEqual(sum(r[2] == i for r in rows), 13)
        for row in rows:
            self.assertGreater(min(row[3:6]), 0)
        with (DIR / "results.csv").open() as f:
            self.assertEqual(list(csv.reader(f))[1:], [list(map(str, r)) for r in summarize(rows)])
