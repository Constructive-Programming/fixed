# Fixed editor and highlighter support

See the [installation guide](https://fixed.constructive.dev/editors.html) for setup,
the [VS Code changelog](vscode/CHANGELOG.md) for extension changes and the
[documentation guide](../docs/README.md) for compiler and language references.

Use the [syntax grammar](../spec/syntax_grammar.ebnf) to check reserved words,
literal syntax and contextual keywords when updating an integration.

All of `editors/` is under the MIT licence of Fixed (`LICENSE` in each artifact),
except the three headers in `tree-sitter-fixed/src/tree_sitter/`, which are
tree-sitter's, under its own MIT licence (`LICENSE` beside them).

| Artifact | Ecosystem | Entry point |
|---|---|---|
| [vscode](vscode/README.md) | VS Code, TextMate, Sublime, Nova, Shiki | `syntaxes/fixed.tmLanguage.json` (`source.fixed`) |
| [zed](zed/README.md) | Zed | `extension.toml`, `languages/fixed/*.scm` |
| [tree-sitter-fixed](tree-sitter-fixed/README.md) | Neovim, Helix, Zed, Emacs 29+ | `grammar.js`, `queries/*.scm` |
| [pygments](pygments/README.md) | Sphinx, MkDocs, Jupyter, `pygmentize` | `fixed_pygments.lexer:FixedLexer` |
| [highlightjs](highlightjs/README.md) | highlight.js web pages | `fixed.js` |
| [FixedSyntax.scala](../project/FixedSyntax.scala) | fixed.constructive.dev (Laika) | `SyntaxHighlighting.withSyntax(FixedSyntax)` |

## Find and install

| Tool | Artifact | Install / use |
|---|---|---|
| VS Code | `vscode/` | `cd editors/vscode && npx @vscode/vsce package`; install the `.vsix`. Marketplace/Open VSX once published. |
| Zed | `zed/` | `zed: install dev extension` → `editors/zed`; registry once published. |
| Neovim | `tree-sitter-fixed/` | `:TSInstall fixed` after the nvim-treesitter parser PR; use the local parser config until then. |
| Helix | `tree-sitter-fixed/` | Add `[[grammar]]` and `[[language]]` entries; queries in `queries/`. |
| Emacs 29+ | `tree-sitter-fixed/` | Add the grammar to `treesit-language-source-alist`; see the tree-sitter README. |
| Pygments | `pygments/` | `python -m pip install -e editors/pygments`; then `pygmentize -l fixed`. |
| highlight.js | `highlightjs/` | `hljs.registerLanguage("fixed", require("./editors/highlightjs/fixed.js"))`. |
| Shiki | `vscode/syntaxes/fixed.tmLanguage.json` | Load the grammar with `createHighlighter({ langs: [...] })`. |
| Laika | `../project/FixedSyntax.scala` | Already used by `sbt docs/tlSite`; no install step. |
| TextMate | `vscode/syntaxes/fixed.tmLanguage.json` | Bundle/extension; GitHub highlighting uses Linguist. |

## Upstream status

| Target | Status |
|---|---|
| VS Code Marketplace / Open VSX | Extension is packaged in `vscode/`; publish pending. |
| Zed extension registry | Extension is scaffolded in `zed/`; registry PR pending. The grammar `commit` is pinned (`zed/README.md`). |
| nvim-treesitter | Parser and queries are ready; parser PR pending. |
| Helix | Queries are ready; language/grammar PR pending. |
| Pygments core | Local lexer works; core PR deferred by Pygments’ community-size expectation. |
| highlight.js | Local module works; `SUPPORTED_LANGUAGES.md` listing PR pending. |
| Shiki bundled | TextMate grammar is ready; bundled-registry PR deferred by the popularity/Linguist gate. |
| GitHub Linguist | TextMate grammar is ready; PR deferred until the extension meets the 2,000-file usage threshold. |
| Laika upstream | Optional; the site uses the local highlighter. |

The Laika highlighter is not portable: Laika 1.3 ships its own highlighter
registry and has no highlight.js integration, so the docs site needs the Scala
`SyntaxHighlighter`. It lives in `project/` because `laikaExtensions` is
evaluated on the build-definition classpath.

## tree-sitter capabilities

`tree-sitter-fixed/` ships the full editor query set:

- `queries/highlights.scm` — contextual captures (`@keyword.operator` for
  `is`/`of`/`with`/`as`/`extends`, `@keyword.import` for `use`/`using`,
  `@keyword.function`, `@keyword.conditional`, `@keyword.exception`),
  declarations, calls, parameters, properties, types, operators, punctuation.
- `queries/locals.scm` — scopes and definitions for functions, lambdas,
  blocks, `let`, `do` binds, and `forall` binders.
- `queries/folds.scm` — fold regions for declarations and indented bodies.
- `queries/indents.scm` — Neovim `@indent.begin`/`@indent.end` and Helix
  `@indent`/`@outdent`.
- `queries/textobjects.scm` — function/class/parameter/block/comment objects.
- `queries/tags.scm` — definitions plus call/module references for
  `tree-sitter tags` and symbol navigation.
- `test/corpus/core.txt` — corpus cases for functions, caps/data,
  effects/handlers, and match/contextual keywords; `test/corpus/forms.txt` —
  one-line member bodies, parenthesised patterns, an inline `if` branch, the
  tuple forms that are not tuples, a requirement with `else`, and a summand with a block
  (`{TaskQueue pop -> popFront, -head}`, whose member names highlight as
  methods; the lexical highlighters need nothing for it), interpolated
  strings and a handler clause without a parameter list.

`tree-sitter.json` records the schema-supported `highlights`, `locals`, and
`tags`; folds, indents, and textobjects are discovered by filename in Neovim
and Helix. The Zed extension has its own copies under `zed/languages/fixed/`
because Zed's capture set differs from Neovim/Helix.

## Checks

`editors/check.sh` is the test that keeps the grammars true to the language.
It lexes every program of the repository (`examples/`, `bench/programs/`, the
prelude, `compiler/src/test/fixed/modes/`) with the Pygments lexer and fails on
an `Error` token (`pygments/test_lexer.py`), and with the tree-sitter CLI it
checks that `src/` is what `grammar.js` generates, runs the corpus tests,
compiles every query file and parses the same programs, failing on an `ERROR`
or `MISSING` node. A tool that is absent is skipped with a `SKIP` line; the CI
job `editor grammars` installs both tools and runs the script. None of
these programs is a negative test (the build compiles and runs all of them),
so none is excluded. It is a script because it needs Python, the tree-sitter
CLI and a C compiler, which the sbt build does not:

```sh
TREE_SITTER=/path/to/tree-sitter editors/check.sh   # or tree-sitter on PATH
```

The committed `src/` was generated with tree-sitter CLI 0.26.13 (0.27.2
generates the same files). A change to `spec/syntax_grammar.ebnf` asks for a
change under `editors/` in the same commit (`.claude/hooks/doc-sync-check.sh`,
tested by `.claude/hooks/test-doc-sync-check.sh`), or the line `Editors: none`.

## Smoke tests

```sh
# Pygments (no install required)
PYTHONPATH=editors/pygments python3 -c \
  'from pygments import highlight; from pygments.formatters import Terminal256Formatter; \
   from fixed_pygments.lexer import FixedLexer; \
   print(highlight(open("examples/01_basics.fixed").read(), FixedLexer(), Terminal256Formatter()))'

# Pygments as a registered plugin
python3 -m venv --system-site-packages editors/.venv
editors/.venv/bin/pip install --no-deps -e editors/pygments
editors/.venv/bin/python -m pygments -l fixed -f html -O nowrap examples/01_basics.fixed

# highlight.js
npm install --no-save highlight.js
node -e 'const h=require("highlight.js"); h.registerLanguage("fixed", require("./editors/highlightjs/fixed.js")); console.log(h.highlight(require("fs").readFileSync("examples/01_basics.fixed","utf8"),{language:"fixed"}).value)'

# TextMate (Shiki is a TextMate-compatible renderer)
npm install --no-save shiki
node --input-type=module -e '
import fs from "node:fs";
import { createHighlighter } from "shiki";
const g = JSON.parse(fs.readFileSync("editors/vscode/syntaxes/fixed.tmLanguage.json", "utf8"));
const { name, scopeName, ...rest } = g;
const h = await createHighlighter({ themes: ["github-dark"], langs: [{ name: "fixed", scopeName, ...rest }] });
console.log(h.codeToHtml(fs.readFileSync("examples/01_basics.fixed", "utf8"), { lang: "fixed", theme: "github-dark" }));
'

# tree-sitter
cd editors/tree-sitter-fixed
npx tree-sitter-cli generate
npx tree-sitter-cli test
npx tree-sitter-cli parse ../../examples/01_basics.fixed
npx tree-sitter-cli query queries/highlights.scm ../../examples/01_basics.fixed
```

`tree-sitter highlight` and `tree-sitter tags` additionally need the grammar
directory in `~/.config/tree-sitter/config.json` (`parser-directories`).
`pygmentize -l fixed` works after the editable install above; the lexer is also
importable directly through `PYTHONPATH`.

## Known limits

TextMate, Pygments, highlight.js and Laika use lexical rules. Tree-sitter
uses a parser and highlight queries. See `KEYWORDS` in the grammar for the
reserved words. In the tree-sitter queries, `self` and `Part` are coloured as built-ins, through a predicate on the identifier. Reserved words such as
`is`, `of`, `with`, `as`, `extends`, `using` and `Self` take part only in some
productions; the TextMate, Pygments, highlight.js and Laika grammars scope them
as keywords wherever the reserved token appears.
`assume` is recognized only before `prop`, and `strict` only inside
`fip(...)`, `singular` only before `cap`, `codata` only before a type name, `rec` only before `fn` or `Self.fn`, and
`consume` only before a parameter. The tree-sitter grammar encodes the contexts in the grammar, so
those words remain identifiers outside them.

The tree-sitter grammar is tuned for highlighting, not conformance. Every
program of the repository parses with zero `ERROR`/`MISSING` nodes
(`check.sh`), and the corpus tests cover the main declaration, effect, handler,
and pattern forms. The real parser remains the Scala compiler.

In an interpolated string (`s"…"`) the values are highlighted as code. A layout
after a value (`$n%5d`) is coloured as text. Only `s`, `f`, `trace` and
`unreachable` have escapes such as `\n`; all but the Laika highlighter colour
them after `raw` and a program's own prefix too, and Laika colours only `\\`
and `\"`.

A tuple is a pair (`spec/type_system.md` Rule 5.12): `(e,)` and tuples of three
or more, which the compiler reads only to report `T031`, are left as an
`ERROR` node; parameter lists and `of (A, B, C)` parse. Block statements are
not separated by the newline in this grammar, so `f(x)(y)` at the start of a
statement reads as two statements (an `ERROR` in an inline `if` branch followed
by `else:`); no program of the repository has that form.
