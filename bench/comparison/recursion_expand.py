"""Simulate bounded recursive inlining in Fixed before LLVM optimization."""
from pathlib import Path
import tempfile

import recursion_probe as probe
from run import classpath, compile_native


def expanded(depth):
    # Re-bind each argument once, before testing the callee's guard.
    def fib(i, indent):
        if not i:
            return indent + "fib(n0)"
        n = f"n{i}"
        def child(offset):
            return (f"{indent}        let n{i-1} = {n} - {offset}\n"
                    + fib(i-1, indent + "        "))
        return (f"{indent}if {n} < 2: {n}\n{indent}else:\n"
                f"{indent}    let a{i} = if true:\n{child(1)}\n{indent}    else: 0\n"
                f"{indent}    let b{i} = if true:\n{child(2)}\n{indent}    else: 0\n"
                f"{indent}    a{i}.wrappingAdd(b{i})")

    def trees(i, indent):
        if not i:
            return indent + "trees(k0, s0)"
        def child(keys, slots):
            return (f"{indent}            let k{i-1} = {keys}\n"
                    f"{indent}            let s{i-1} = {slots}\n"
                    + trees(i-1, indent + "            "))
        return (f"{indent}if k{i} == 0: 1\n{indent}else:\n"
                f"{indent}    if s{i} == 0: 0\n{indent}    else:\n"
                f"{indent}        let a{i} = if true:\n{child(f'k{i} - 1', f's{i} + 1')}\n{indent}        else: 0\n"
                f"{indent}        let b{i} = if true:\n{child(f'k{i}', f's{i} - 1')}\n{indent}        else: 0\n"
                f"{indent}        a{i} + b{i}")

    text = probe.fixed_program(False, False, False)
    start = text.index("fn fib(")
    text = (text[:start] + f"fn fib(n{depth}: u32) -> u32 =\n"
            + fib(depth, "    ") + "\n\n" + text[text.index("rec fn abortLoop("):])
    return (text[:text.index("fn trees(")] + f"fn trees(k{depth}: u32, s{depth}: u32) -> u32 with Overflow =\n"
            + trees(depth, "    ") + "\n\n" + text[text.index("fn countTrees("):])


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        folder = Path(tmp)
        cp = classpath()
        names = []
        for depth in (1, 2, 3, 4):
            name = f"levels-{depth}"
            src = folder / (name + ".fixed")
            src.write_text(expanded(depth))
            compile_native("fixed", src, "extended", folder / name, cp)
            names.append(name)
        probe.measure(folder, names, "expand-")
