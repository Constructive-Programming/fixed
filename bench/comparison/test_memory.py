import unittest

from memory import histogram, replace_once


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
