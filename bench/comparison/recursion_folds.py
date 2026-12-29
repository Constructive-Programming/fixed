"""Measure explicit small-subtree rules separately from compiler inlining."""
from pathlib import Path
import tempfile

import recursion_probe as probe
from continuation_styles import source
from run import classpath, compile_native


def program(shortcuts):
    text = source("ext", "plain").replace("if slots == 0:", "if slots == 0 || slots > 34:")
    if shortcuts:
        # Fib(2) and Fib(3) are 1 and 2. A final key fits any of the open slots.
        text = text.replace("if k < 2: Branches.Answer(k)", """if k < 4: Branches.Answer(if k < 2: k else: k - 1)""")
        text = text.replace("if keys == 0: Branches.Answer(1)", """if keys <= 1: Branches.Answer(if keys == 0: 1 else: slots)""")
    return text


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        folder = Path(tmp)
        cp = classpath()
        for name in ("bounded", "shortcut"):
            src = folder / (name + ".fixed")
            src.write_text(program(name == "shortcut"))
            compile_native("fixed", src, "extended", folder / name, cp)
        probe.measure(folder, ["bounded", "shortcut"], "fold-")
