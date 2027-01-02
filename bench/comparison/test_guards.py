"""Tests of the check of the guards: python3 -m unittest test_guards, from this directory."""
import contextlib
import io
from pathlib import Path
import re
import unittest

import ci
import guards
from run import PROGRAMS, ROOT


def case(name, source="a.fixed"):
    return ci.Case("suite", name, "fixed", ci.Fixed(Path(source)), b"", b"")


class GuardTests(unittest.TestCase):
    def test_a_guard_holds_while_one_case_of_its_source_needs_the_switch(self):
        one, two = case("one"), case("two")
        for with_one, with_two, holds in ((1011, 1000, True), (1000, 1011, True), (1010, 1010, False), (900, 900, False)):
            results = {(one, ""): 1000, (two, ""): 1000, (one, "frames"): with_one, (two, "frames"): with_two}
            self.assertEqual(guards.report(results, {})[1], holds, (with_one, with_two))
            self.assertFalse(guards.report(results, {(one, "fusion"): "does not build"})[1])
        self.assertFalse(guards.report({}, {})[1])

    def test_each_switch_is_guarded_by_a_program_that_is_measured(self):
        # On one lane, where instructions are counted, only time on all CPUs shows the gain of `parallel`: gate.py times.
        with contextlib.redirect_stdout(io.StringIO()):
            measured = {c.build.source for c in ci.all_cases() if isinstance(c.build, ci.Fixed)}
        named = {p: guards.guarded(p.read_text()) for p in PROGRAMS.glob("*/*.fixed")}
        self.assertEqual({p.name for p in named if p not in measured}, {"lodopab_fbp.fixed", "walnut_fdk.fixed"})
        parser = (ROOT / "compiler/src/main/scala/fixed/cli/CliParser.scala").read_text()
        flags = parser.split("boolModeFlags: Set[String] = Set(", 1)[1].split(")", 1)[0]
        self.assertEqual({s for p in measured for s in named[p]}, set(re.findall(r'"--no-([\w-]+)"', flags)) - {"parallel"})
