"""Tests of the performance gate: python3 -m unittest test_gate, from this directory."""
import contextlib
import io
from pathlib import Path
import tempfile
import unittest

import ci
import gate
from gate import Change

CLEAN = {"base": {}, "head": {}}


def script(text):
    def build(exe):
        exe.write_text(f"#!/bin/sh\n{text}\n")
        exe.chmod(0o755)
    return build


class LimitTests(unittest.TestCase):
    def test_a_loss_counts_beyond_both_its_limit_and_the_slack(self):
        for base, head, slack, worse in ((100, 120, 0, False), (100, 121, 0, True), (100, 50, 0, False),
                                         (0, 1000, 1000, False), (0, 1001, 1000, True), (2, 900, 1000, False)):
            self.assertEqual(Change("p", "m", base, head, 0.20, slack).worse, worse, (base, head, slack))

    def test_cells_that_move_from_the_frame_to_the_heap_are_a_loss_and_the_reverse_is_not(self):
        heap, frame = ({"allocs": 2_000_000, "frame_allocs": 0}, {"allocs": 2, "frame_allocs": 2_000_000})
        def worse(a, b):
            return [c.measure for c in gate.count_changes("p", (10**9, a), (10**9, b)) if c.worse]
        self.assertEqual(worse(frame, heap), ["heap cells"])
        self.assertEqual(worse(heap, frame), [])


class ReportTests(unittest.TestCase):
    def is_open(self, log="", errors=CLEAN, ratio=2.0, program="build/recursion/rbset"):
        return gate.report("t", [Change(program, "m", 100, 100 * ratio, 0.01)], errors, gate.accepted(log))[1]

    def test_a_loss_closes_the_gate_until_a_commit_gives_a_reason(self):
        self.assertFalse(self.is_open())
        self.assertTrue(self.is_open("fix(backend): x\n\nBench-accept: build/recursion/rbset checks more\n"))
        self.assertTrue(self.is_open("Bench-accept: build/* the prelude grew"))
        for log in ("Bench-accept: build/recursion/rbset\nnext line", "Bench-accept: recursion/rbset why",
                    "see Bench-accept: build/* in the text"):
            self.assertFalse(self.is_open(log), log)

    def test_the_gate_is_closed_when_head_fails_or_nothing_was_compared(self):
        case = ci.Case("s", "p", "fixed", None, b"", b"")
        self.assertTrue(self.is_open(ratio=1.0))
        self.assertFalse(self.is_open(ratio=1.0, errors={"base": {}, "head": {case: "wrong answer"}}))
        self.assertTrue(self.is_open(ratio=1.0, errors={"base": {case: "is new"}, "head": {}}))
        self.assertFalse(gate.report("t", [], CLEAN, {})[1])


class TimeTests(unittest.TestCase):
    def test_only_what_is_slow_twice_is_slow(self):
        asked = []

        def measure(names, rounds):
            asked.append((names, rounds))
            return [Change(n, "m", 100, 200 if n == "slow" or len(asked) == 1 and n == "spell" else 100, 0.2)
                    for n in names]
        found = gate.confirmed(measure, ["slow", "spell", "even"], 11)
        self.assertEqual([c.program for c in found if c.worse], ["slow"])
        self.assertEqual(asked, [(["slow", "spell", "even"], 11), (["slow", "spell"], 22)])

    def test_a_program_that_runs_longer_is_found(self):
        with tempfile.TemporaryDirectory() as tmp, contextlib.redirect_stdout(io.StringIO()):
            case = ci.Case("s", "p", "fixed-direct", None, b"", b"1\n")
            for side, text in (("base", "echo 1"), ("head", "sleep 0.05; echo 1")):
                (Path(tmp) / side / "s/p-direct").mkdir(parents=True)
                script(text)(Path(tmp) / side / "s/p-direct/plain")
            (change,), failures = gate.run_times([case], 3, Path(tmp))
        self.assertEqual((change.program, change.worse, failures), ("s/p-direct", True, []))


if __name__ == "__main__":
    unittest.main()
