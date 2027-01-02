import unittest

from scale import CASES, SOURCES, reference, summarize


class ScalingTests(unittest.TestCase):
    def test_prefixes(self):
        # The first two states are 48664 and 52105. Both pairs are coprime.
        self.assertEqual(reference(1, [2, 0, 1]), {0: 17, 1: 48664, 2: 52105})
        self.assertEqual(reference(2, [0, 1, 2]), {0: 0, 1: 1, 2: 2})
        self.assertEqual(reference(3, [0, 1, 2]), {0: 0, 1: 148664, 2: 300769})

    def test_slope_ignores_constant_startup(self):
        rows = [(name, lang, n, 0, 0, 450 + n // 100, 800000 + 15 * n)
                for name, unit in CASES.values() for lang in SOURCES
                for n in (0, unit, 2 * unit, 4 * unit)]
        for row in summarize(rows):
            self.assertEqual(row[3:6], (10, 15, 450))
