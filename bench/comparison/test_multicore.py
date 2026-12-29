import csv
import unittest

from multicore import ANSWERS, DIR, SIZES, TRIALS, WIDTHS, summary


class MulticoreTests(unittest.TestCase):
    def test_sweep(self):
        with (DIR / "samples.csv").open() as f:
            rows = [(int(d), name, *map(int, rest))
                    for d, name, *rest in list(csv.reader(f))[1:]]
        expected = {(d, name, n, i) for d in SIZES for name in ("bend", "fixed", "probe", "serial", "c")
                    for n in (WIDTHS if name in ("bend", "fixed", "probe") else (1,))
                    for i in range(TRIALS)}
        self.assertEqual(len(rows), len(expected))
        self.assertEqual({row[:4] for row in rows}, expected)
        for row in rows:
            self.assertEqual(row[-1], ANSWERS[row[0]])
            self.assertGreater(min(row[4:7]), 0)
        with (DIR / "results.csv").open() as f:
            self.assertEqual(list(csv.reader(f))[1:], [list(map(str, r)) for r in summary(rows)])

    def test_verification(self):
        checks = dict(hist20=2058924540, hist21=3218401270, hist22=ANSWERS[22],
                      hist23=3596183420, hist24=ANSWERS[24], rounds8=936545590,
                      bend_hist=ANSWERS[22], bend_simple=369098752)
        with (DIR / "verification.csv").open() as f:
            rows = list(csv.DictReader(f))
        self.assertEqual(len(rows), 11 * len(checks))
        for r in rows:
            self.assertEqual(int(r["checksum"]), checks[r["program"]])

    def test_sustained(self):
        with (DIR / "sustained.csv").open() as f:
            rows = list(csv.DictReader(f))
        self.assertEqual({(int(r["workers"]), int(r["trial"])) for r in rows},
                         {(w, i) for w in WIDTHS for i in range(3)})
        self.assertTrue(all(r["checksum"] == "122845198" for r in rows))
