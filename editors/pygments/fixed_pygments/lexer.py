"""Pygments lexer for the Fixed programming language.

Fixed is the capability-level language specified in ``spec/syntax_grammar.ebnf``.
The lexer is deliberately lexical: Fixed has contextual keywords (``is``,
``of``, ``with``, ``as``, ``using``), so this file scopes them as keywords
wherever they occur rather than attempting a parse.
"""

from pygments.lexer import RegexLexer, bygroups, include, words
from pygments.token import (
    Comment,
    Keyword,
    Name,
    Number,
    Operator,
    Punctuation,
    String,
    Whitespace,
)

__all__ = ["FixedLexer"]


class FixedLexer(RegexLexer):
    """Lexer for the Fixed language."""

    name = "Fixed"
    aliases = ["fixed"]
    filenames = ["*.fixed"]
    mimetypes = ["text/x-fixed"]

    tokens = {
        "root": [
            (r"//.*$", Comment.Single),

            # Declarations: keep the declared name out of the generic
            # identifier rule so editors can colour it as a definition.
            (
                r"\b(fn)(\s+)([a-z_][A-Za-z0-9_]*)",
                bygroups(Keyword.Declaration, Whitespace, Name.Function),
            ),
            (
                r"\b(Self)(\s*\.\s*)(fn)(\s+)([a-z_][A-Za-z0-9_]*)",
                bygroups(
                    Name.Builtin.Pseudo,
                    Punctuation,
                    Keyword.Declaration,
                    Whitespace,
                    Name.Function,
                ),
            ),
            # Contextual modifiers: identifiers anywhere else.
            (r"\bsingular(?=\s+cap\b)", Keyword.Declaration),
            (r"\brec(?=\s+(?:fn|Self)\b)", Keyword.Declaration),
            (r"\bconsume(?=\s+[a-z_][A-Za-z0-9_]*\s*:)", Keyword.Declaration),
            (
                r"\b(cap|data|codata|effect|type)(\s+)([A-Z][A-Za-z0-9_]*)",
                bygroups(Keyword.Declaration, Whitespace, Name.Class),
            ),
            (
                r"\b(prop)(\s+)([a-z_][A-Za-z0-9_]*)",
                bygroups(Keyword.Declaration, Whitespace, Name.Function),
            ),
            (
                r"\b(assume)(\s+)(prop)(\s+)([a-z_][A-Za-z0-9_]*)",
                bygroups(
                    Keyword,
                    Whitespace,
                    Keyword.Declaration,
                    Whitespace,
                    Name.Function,
                ),
            ),
            (
                r"\b([A-Z][A-Za-z0-9_]*|impossible)(\s+)(satisfies)"
                r"(\s+)([A-Z][A-Za-z0-9_]*)",
                bygroups(
                    Name.Class,
                    Whitespace,
                    Keyword,
                    Whitespace,
                    Name.Class,
                ),
            ),
            (r"\b(satisfies)\b", Keyword),
            (
                r"\b(fip)(\s*)(\()(\s*)(strict)(\s*)(\))",
                bygroups(
                    Keyword.Declaration,
                    Whitespace,
                    Punctuation,
                    Whitespace,
                    Keyword.Constant,
                    Whitespace,
                    Punctuation,
                ),
            ),
            (
                r"\b(fip)(\s*)(\()(\s*)(\d[\d_]*)(\s*)(\))",
                bygroups(
                    Keyword.Declaration,
                    Whitespace,
                    Punctuation,
                    Whitespace,
                    Number.Integer,
                    Whitespace,
                    Punctuation,
                ),
            ),
            (
                r"\b(use)(\s+)([a-z_][A-Za-z0-9_.]*)",
                bygroups(Keyword.Namespace, Whitespace, Name.Namespace),
            ),
            (r"\b(using)\b", Keyword.Namespace),

            # Literals. A name that touches the quote makes the string an
            # interpolated one.
            (r'[a-z_][A-Za-z0-9_]*"', String.Double, "interpolated"),
            (r'"', String.Double, "string"),
            (r"'", String.Char, "char"),
            (
                r"\b\d[\d_]*(?:\.\d[\d_]*(?:[eE][+-]?\d+)?|[eE][+-]?\d+)\b",
                Number.Float,
            ),
            (r"\b\d[\d_]*\b", Number.Integer),

            # Reserved words. 35 in v0.4.23, plus the contextual
            # ``assume``/``strict``/``singular``/``codata``/``rec``/``consume`` handled above.
            (
                words(
                    (
                        "if",
                        "else",
                        "match",
                        "handle",
                        "do",
                        "let",
                        "resume",
                        "return",
                    ),
                    suffix=r"\b",
                ),
                Keyword,
            ),
            (
                words(
                    (
                        "fn",
                        "cap",
                        "data",
                        "effect",
                        "type",
                        "prop",
                        "satisfies",
                        "use",
                        "using",
                        "pub",
                        "linear",
                        "affine",
                        "multishot",
                        "fip",
                    ),
                    suffix=r"\b",
                ),
                Keyword.Declaration,
            ),
            (
                words(
                    (
                        "forall",
                        "suchThat",
                        "implies",
                        "is",
                        "of",
                        "with",
                        "as",
                        "extends",
                        "in",
                        "mod",
                        "par",
                        "impossible",
                        "unreachable",
                    ),
                    suffix=r"\b",
                ),
                Keyword,
            ),
            (r"\b(true|false)\b", Keyword.Constant),
            (r"\b(Self|self|Part)\b", Name.Builtin.Pseudo),

            # Names.
            (
                r"\b([a-z_][A-Za-z0-9_]*)(\s*)(:)",
                bygroups(Name.Variable, Whitespace, Punctuation),
            ),
            (
                r"(\.)(\s*)([A-Z][A-Za-z0-9_]*)",
                bygroups(Punctuation, Whitespace, Name.Class),
            ),
            (
                r"(\.)(\s*)([a-z_][A-Za-z0-9_]*)",
                bygroups(Punctuation, Whitespace, Name.Attribute),
            ),
            (
                words(
                    ("u8", "u16", "u32", "u64", "i8", "i16", "i32", "i64", "f32", "f64", "bool", "char"),
                    prefix=r"\b",
                    suffix=r"\b",
                ),
                Keyword.Type,
            ),
            (r"\b([a-z_][A-Za-z0-9_]*)(?=\s*\()", Name.Function),
            (r"\b[A-Z][A-Za-z0-9_]*\b", Name.Class),
            (r"[a-z_][A-Za-z0-9_]*", Name),
            # The prelude's own functions start with `$`.
            (r"\$(?=[a-z_])", Name.Function),

            # Operators and punctuation.
            (r"->|=>|\|>|<-", Operator),
            (r"==|!=|<=|>=|&&|\|\|", Operator),
            (r"[+\-*/%<>=!|]", Operator),
            (r"[(){}\[\],.:;]", Punctuation),
            (r"\s+", Whitespace),
        ],
        "string": [
            (r'[^"\\]+', String.Double),
            (r"\\(?:u\{[0-9A-Fa-f]+\}|.)", String.Escape),
            (r'"', String.Double, "#pop"),
        ],
        "interpolated": [
            (r'[^"\\$\n]+', String.Double),
            (r"\\[^$\n]?|\$\$", String.Escape),
            (r"(\$)([a-z_][A-Za-z0-9_]*)", bygroups(String.Interpol, Name)),
            (r"\$\{", String.Interpol, "hole"),
            (r'"', String.Double, "#pop"),
        ],
        "hole": [
            (r"\}", String.Interpol, "#pop"),
            (r"\{", Punctuation, "braces"),
            include("root"),
        ],
        "braces": [
            (r"\}", Punctuation, "#pop"),
            (r"\{", Punctuation, "#push"),
            include("root"),
        ],
        "char": [
            (r"[^'\\]", String.Char),
            (r"\\(?:u\{[0-9A-Fa-f]+\}|.)", String.Escape),
            (r"'", String.Char, "#pop"),
        ],
    }
