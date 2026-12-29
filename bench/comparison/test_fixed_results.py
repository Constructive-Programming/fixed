"""Cross-check saved continuation summaries against every timed trial."""
import csv
from collections import defaultdict
from pathlib import Path
from statistics import median
import unittest

BASE = Path(__file__).resolve().parent / "continuations"


def read(path):
    with path.open() as stream:
        return list(csv.DictReader(stream))


class FixedResults(unittest.TestCase):
    def test_trials(self):
        for prefix, rounds, count in (("combined", 7, 60), ("extended/combined", 5, 114),
                                      ("extended/baseline", 5, 19), ("idiomatic/combined", 7, 49)):
            with self.subTest(prefix=prefix):
                groups = defaultdict(list)
                answers = defaultdict(set)
                samples = read(BASE / f"{prefix}-samples.csv")
                keys = list(samples[0])[:list(samples[0]).index("round")]
                for row in samples:
                    groups[tuple(row[k] for k in keys)].append(row)
                    answers[row["case"], row.get("parameter", row.get("batches"))].add(row["answer"])
                self.assertEqual(len(groups), count)
                for key, values in answers.items():
                    self.assertEqual(len(values), 1, key)
                for row in read(BASE / f"{prefix}-results.csv"):
                    trials = groups.pop(tuple(row[k] for k in keys))
                    self.assertEqual(sorted(int(t["round"]) for t in trials), list(range(rounds)))
                    for field in ("cpu_us", "wall_ns", "rss_kib", "max_worker_kib"):
                        if field in row:
                            self.assertEqual(int(row[field]), median(int(t[field]) for t in trials))
                self.assertFalse(groups)

    def test_explicit_lanes(self):
        trials = read(BASE / "extended/native-lanes-direct.csv")
        self.assertCountEqual([(int(t["lanes"]), int(t["round"])) for t in trials],
                              [(n, i) for n in (1, 2, 4, 8) for i in range(5)])
