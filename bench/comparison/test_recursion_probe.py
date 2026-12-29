import csv
from statistics import median
import unittest

from recursion_probe import DEST, reference


def read(name):
    with (DEST / name).open() as stream:
        return list(csv.DictReader(stream))


class RecursionProbe(unittest.TestCase):
    def test_trials(self):
        for prefix, count in (("", 38), ("expand-", 16), ("fold-", 8)):
            groups = {}
            for row in read(prefix + "samples.csv"):
                key = row["case"], int(row["size"]), row["variant"]
                expected = reference({"fib": 1, "bst": 7}[key[0]], key[1])
                self.assertEqual(int(row["answer"]), expected)
                groups.setdefault(key, []).append(row)
            self.assertEqual(len(groups), count)
            for summary in read(prefix + "results.csv"):
                trials = groups.pop((summary["case"], int(summary["size"]), summary["variant"]))
                self.assertEqual(sorted(int(t["round"]) for t in trials), list(range(9)))
                times = [int(t["cpu_us"]) for t in trials]
                m = median(times)
                self.assertEqual(m, int(summary["cpu_us"]))
                self.assertEqual(median(abs(t-m) for t in times), int(summary["mad_us"]))
            self.assertFalse(groups)
