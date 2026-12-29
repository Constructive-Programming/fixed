"""Run with python3 -m unittest from this directory."""
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

from run import HERE, ROOT, validate


class GoldenTests(unittest.TestCase):
    def test_numeric_exception_is_local(self):
        expected = (ROOT / "examples/golden/05_phantom_types.out").read_bytes()
        rounded = expected.replace(b"10.438413361169102", b"10.438414")
        validate("bend05", rounded, expected)
        for key, actual in (
            ("fixed05", rounded),
            ("bend05", rounded.replace(b"10.438414", b"10.4385")),
            ("bend05", rounded.replace(b"m/s", b"mph")),
            ("bend05", rounded.replace(b"8080", b"8081")),
            ("bend05", rounded.rstrip()),
        ):
            with self.subTest(key=key, actual=actual), self.assertRaises(ValueError):
                validate(key, actual, expected)


class TypeTests(unittest.TestCase):
    def test_invalid_transitions_and_units(self):
        cp = os.getenv("FIXED_CP") or subprocess.check_output(
            ["sbt", "export compiler/Compile/fullClasspath"], cwd=ROOT, text=True
        ).strip().splitlines()[-1]
        source = (HERE / "fixed/05.fixed").read_text()
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "probe.fixed"
            for anchor, invalid, diagnostic in (
                ("|> lock()", "open(door)", "expected is Door of Unlocked, got is Door of Locked"),
                ("divideUnits(distance, time)", "add(distance, time)",
                 "expected is Quantity of Meters, got is Quantity of Seconds"),
            ):
                with self.subTest(invalid=invalid):
                    self.assertEqual(source.count(anchor), 1)
                    path.write_text(source.replace(anchor, f"{anchor}\n    let invalid = {invalid}"))
                    result = subprocess.run(
                        ["java", "-cp", cp, "fixed.Main", path], cwd=ROOT,
                        text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                    )
                    self.assertNotEqual(result.returncode, 0)
                    self.assertIn("error[T002]", result.stdout)
                    self.assertIn(diagnostic, result.stdout)
