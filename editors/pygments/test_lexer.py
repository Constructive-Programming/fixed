"""Corpus test for the Fixed lexer: every program of the repository lexes
without an Error token. Run from anywhere: python3 editors/pygments/test_lexer.py
"""

import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(HERE))

from pygments.token import Error, Keyword, Name, Number, Operator, Punctuation, String  # noqa: E402

from fixed_pygments.lexer import FixedLexer  # noqa: E402

CORPUS = ["examples", "bench/programs/*", "compiler/src/main/resources/stdlib", "compiler/src/test/fixed/modes"]


def corpus():
    for d in CORPUS:
        assert list(ROOT.glob(f"{d}/*.fixed")), f"no .fixed file in {ROOT / d}"
    return sorted(p for d in CORPUS for p in ROOT.glob(f"{d}/*.fixed"))


def tokens(source):
    return [(t, v) for t, v in FixedLexer().get_tokens(source) if v.strip()]


def test_corpus_has_no_error_tokens():
    bad = {}
    for f in corpus():
        errors = [v for t, v in tokens(f.read_text()) if t is Error]
        if errors:
            bad[str(f.relative_to(ROOT))] = len(errors)
    assert not bad, f"Error tokens: {bad}"


def test_names_and_primitive_types():
    assert tokens("let total = count") == [
        (Keyword, "let"),
        (Name, "total"),
        (Operator, "="),
        (Name, "count"),
    ]
    for prim in ("u8", "u16", "u32", "u64", "i8", "i16", "i32", "i64", "f32", "f64", "bool", "char"):
        assert tokens(f"x: {prim}")[-1] == (Keyword.Type, prim), prim
    assert tokens("u64x")[0] == (Name, "u64x")


def test_numbers():
    for number in ("1.5", "1e21", "2.5E-3", "6.02e+23"):
        assert tokens(number) == [(Number.Float, number)], number
    assert tokens("42") == [(Number.Integer, "42")]


def test_contextual_modifiers():
    declaration = Keyword.Declaration
    assert tokens("singular cap Resource")[0] == (declaration, "singular")
    assert tokens("codata Stream of A:")[0] == (declaration, "codata")
    assert tokens("codata + 1")[0] == (Name, "codata")
    assert tokens("rec fn f(rec: u64)")[0] == (declaration, "rec")
    assert (Name.Variable, "rec") in tokens("rec fn f(rec: u64)")
    assert (declaration, "consume") in tokens("fn drop(consume h: H) -> ()")
    assert tokens("consume + singular") == [(Name, "consume"), (Operator, "+"), (Name, "singular")]
    assert (Name.Variable, "consume") in tokens("fn f(consume: u64)")


def test_interpolated_strings():
    text, hole = String.Double, String.Interpol
    assert tokens('s"a $b, ${f("}")}"') == [
        (text, 's"'),
        (text, "a "),
        (hole, "$"),
        (Name, "b"),
        (text, ", "),
        (hole, "${"),
        (Name.Function, "f"),
        (Punctuation, "("),
        (text, '"'),
        (text, "}"),
        (text, '"'),
        (Punctuation, ")"),
        (hole, "}"),
        (text, '"'),
    ]
    assert (hole, "}") == tokens('s"${P{x: 1}}"')[-2]
    assert tokens(r'raw"\$b$$"')[1:4] == [(String.Escape, "\\"), (hole, "$"), (Name, "b")]
    assert tokens('f"$n%5d" 1')[-1] == (Number.Integer, "1")


if __name__ == "__main__":
    test_corpus_has_no_error_tokens()
    test_names_and_primitive_types()
    test_contextual_modifiers()
    test_interpolated_strings()
    print(f"pygments: {len(corpus())} files, no Error token")
