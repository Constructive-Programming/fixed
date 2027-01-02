"""Tests of the runner of the benchmark workflow: python3 -m unittest test_ci, from this directory."""
import contextlib
import io
import os
from pathlib import Path
import tempfile
import unittest

import ci
from run import exported_classpath


def script(text):
    def build(exe):
        exe.write_text(f"#!/bin/sh\n{text}\n")
        exe.chmod(0o755)
    return build


def case(impl, text, **options):
    return ci.Case("suite", "sum", impl, script(text), b"41\n", lambda: b"42\n", **options)


def sample(impl, r, wall, reference):
    return {"suite": "s", "case": "p", "impl": impl, "lanes": 1, "reference": reference, "round": r,
            "wall_ns": wall * 1_000_000, "cpu_us": wall * 1000, "rss_kib": 1024}


GOOD = "read x; echo $((x + 1))"


class ClasspathTests(unittest.TestCase):
    def test_sbt_terminal_controls_are_not_the_classpath(self):
        with tempfile.TemporaryDirectory() as tmp:
            main = Path(tmp) / "fixed/Main.class"
            main.parent.mkdir()
            main.touch()
            cp = f"{tmp}:/deps/library.jar"
            self.assertEqual(exported_classpath(f"[info] compiling\n\x1b[0m{cp}\n\x1b[0J"), cp)
            self.assertEqual(exported_classpath(cp + "\n[success] done\n"), cp)
        with self.assertRaises(RuntimeError):
            exported_classpath(f"{cp}\n\x1b[0J")


class RunTests(unittest.TestCase):
    def setUp(self):
        # `run` sets these for the programs that it times.
        before = os.environ.copy()
        self.addCleanup(lambda: (os.environ.clear(), os.environ.update(before)))

    def run_cases(self, cases, rounds=2):
        with tempfile.TemporaryDirectory() as tmp, contextlib.redirect_stdout(io.StringIO()):
            return ci.run(cases, rounds, Path(tmp))

    def test_a_failing_program_is_reported_and_the_others_are_measured(self):
        def broken(exe):
            raise ValueError("no such compiler")

        samples, _, failures = self.run_cases([
            case("fixed", GOOD), case("wrong", "echo 41"), case("crash", "echo 42; exit 3"),
            case("noisy", "echo 42; echo oops >&2"),
            ci.Case("suite", "sum", "broken", broken, b"", b"")])
        self.assertEqual([(s["impl"], s["round"]) for s in samples], [("fixed", 0), ("fixed", 1)])
        self.assertTrue(all(s["wall_ns"] > 0 for s in samples))
        self.assertEqual({f["case"] for f in failures},
                         {f"suite/sum/{i}" for i in ("wrong", "crash", "noisy", "broken")})

    def test_a_late_wrong_answer_drops_every_sample_of_the_program(self):
        # Right in the warm-up and in the first round, wrong in the second.
        text = 'echo >> "$0.runs"; [ $(wc -l < "$0.runs") -gt 2 ] && echo 0 || echo 42'
        samples, _, failures = self.run_cases([case("late", text)])
        self.assertEqual(samples, [])
        self.assertEqual(len(failures), 1)

    def test_the_cpus_are_given_back(self):
        before = os.sched_getaffinity(0)
        samples, _, _ = self.run_cases([case("fixed", GOOD, parallel=True)], 1)
        self.assertEqual({s["lanes"] for s in samples}, {1, len(before)})
        self.assertEqual(os.sched_getaffinity(0), before)


class AnswerTests(unittest.TestCase):
    def test_only_the_imaging_kernels_have_a_tolerance(self):
        self.assertTrue(ci.correct(b"1.0000000001\n", b"1.0\n", 1e-9))
        self.assertFalse(ci.correct(b"1.0000000001\n", b"1.0\n", 0.0))
        self.assertFalse(ci.correct(b"1.00001\n", b"1.0\n", 1e-9))
        self.assertFalse(ci.correct(b"", b"1.0\n", 1e-9))
        self.assertFalse(ci.correct(b"nan\n", b"1.0\n", 1e-9))
        with contextlib.redirect_stdout(io.StringIO()):
            suites = {c.suite for c in ci.all_cases() if c.tolerance}
        self.assertEqual(suites, {"arrays"})

    def test_the_programs_have_distinct_names_and_something_to_compare_with(self):
        with contextlib.redirect_stdout(io.StringIO()):
            cases = list(ci.all_cases())
        self.assertEqual(len({c[:3] for c in cases}), len(cases))
        for c in cases:
            if c.name.startswith("set-bits") or c.name in ("rint", "pint", "rstr", "pstr"):  # no other language has a version of it
                continue
            self.assertTrue(any(o[:2] == c[:2] and o.reference != c.reference for o in cases), c[:3])


class ReportTests(unittest.TestCase):
    def test_tool_version_prefers_stdout_and_accepts_stderr_only(self):
        with tempfile.TemporaryDirectory() as tmp:
            tool = Path(tmp) / "tool"
            script("echo progress >&2; echo version")(tool)
            self.assertEqual(ci.output(tool), "version")
            script("echo 'Picked up JAVA_TOOL_OPTIONS' >&2; echo version >&2")(tool)
            self.assertEqual(ci.output(tool), "version")

    def test_ratios_are_paired_by_round(self):
        # Both programs slow down together: the ratio does not move.
        rows = ci.summarize([sample(i, r, w, i == "c") for i, walls in
                             (("fixed", (2, 20, 4)), ("c", (1, 10, 2))) for r, w in enumerate(walls)])
        fixed, c = rows
        self.assertEqual(fixed["ratios"], {"c": {"q1": 2, "median": 2, "q3": 2}})
        self.assertEqual((fixed["wall_ms"], fixed["wall_min_ms"], fixed["wall_mad_ms"]), (4, 2, 2))
        self.assertEqual(c["ratios"], {})

    def test_the_summary_shows_failures(self):
        result = {"metadata": ci.metadata(), "rounds": 1, "steal_percent": 0.0, "counters": {},
                  "failures": [{"case": "s/q/fixed", "error": "wrong answer"}],
                  "summary": ci.summarize([sample("fixed", 0, 1, False)])}
        text = ci.markdown(result)
        self.assertIn("`s/q/fixed`: wrong answer", text)
        self.assertIn("| `p` | fixed | 1 | 1.00 ± 0.00 |", text)

    def test_the_front_end_table(self):
        text = ci.jmh_markdown(ci.metadata(), [
            {"benchmark": "fixed.bench.FrontEndBench.scan", "secondaryMetrics": {},
             "primaryMetric": {"score": 12.34, "scoreError": "NaN", "scoreUnit": "us/op"}},
            {"benchmark": "fixed.bench.FrontEndBench.typer",
             "secondaryMetrics": {"gc.alloc.rate.norm": {"score": 2_500_000.0}},
             "primaryMetric": {"score": 5.0, "scoreError": 0.25, "scoreUnit": "us/op"}}])
        self.assertIn("| `scan` | 12.3 |  | us/op |  |", text)
        self.assertIn("| `typer` | 5.0 | ± 0.2 | us/op | 2.50 MB |", text)


if __name__ == "__main__":
    unittest.main()
