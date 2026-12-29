import csv
from collections import Counter
import unittest

from continuation_idioms import NATIVE, PEERS, ROUNDS, jobs, summarize


class LanguageIdioms(unittest.TestCase):
    def test_prefix_partition(self):
        order = [i*137 % 256 for i in range(256)]
        self.assertEqual(sorted(order), list(range(256)))
        valid = [i//16 < 13 and i%16 < 13 and abs(i//16-i%16) > 1 for i in order]
        self.assertEqual(sum(valid), 132)
        self.assertEqual([sum(valid[i:i+32]) for i in range(0, 256, 32)],
                         [17, 17, 16, 15, 16, 18, 15, 18])

    def test_recorded_outputs_and_statistics(self):
        def read(name):
            with (NATIVE / name).open() as f:
                return [(a, b, c, *map(int, rest))
                        for a, b, c, *rest in list(csv.reader(f))[1:]]

        rows = read("samples.csv")
        widths = sorted({row[4] for row in rows})
        self.assertEqual(widths, [1, 2, 4, 8][:len(widths)])
        expected = Counter((*job[:5], r, job[-1])
                           for job in jobs(PEERS, widths) for r in range(ROUNDS))
        self.assertEqual(Counter(row[:7] for row in rows), expected)
        self.assertTrue(all(min(row[7:]) > 0 for row in rows))
        self.assertEqual(read("results.csv"), list(summarize(rows)))
