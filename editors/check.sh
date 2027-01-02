#!/usr/bin/env sh
# Corpus checks for the editor grammars (editors/README.md, "Checks"). A tool
# that is absent is skipped with a SKIP line; a failed check exits 1.
#
#   editors/check.sh                     # tree-sitter from PATH
#   TREE_SITTER=/path/to/tree-sitter editors/check.sh
set -u
editors=$(cd "$(dirname "$0")" && pwd)
root=$(dirname "$editors")
status=0

if python3 -c 'import pygments' 2>/dev/null; then
  python3 "$editors/pygments/test_lexer.py" || status=1
else
  echo "SKIP pygments: python3 with pygments not found"
fi

ts=${TREE_SITTER:-tree-sitter}
if ! command -v "$ts" >/dev/null 2>&1; then
  if [ -n "${TREE_SITTER:-}" ]; then
    echo "FAIL tree-sitter: TREE_SITTER=$TREE_SITTER is not a command"
    exit 1
  fi
  echo "SKIP tree-sitter: not on PATH (set TREE_SITTER)"
  exit $status
fi

work=$(mktemp -d "${TMPDIR:-/var/tmp}/fixed-editors.XXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' INT TERM
export TREE_SITTER_LIBDIR="$work/lib" XDG_CONFIG_HOME="$work/config"
mkdir -p "$TREE_SITTER_LIBDIR"
"$ts" init-config >/dev/null 2>&1
cd "$editors/tree-sitter-fixed" || exit 1

mkdir "$work/gen" && cp grammar.js tree-sitter.json "$work/gen/"
if ! (cd "$work/gen" && "$ts" generate >/dev/null); then
  echo "FAIL tree-sitter: generate failed"
  status=1
elif (for f in parser.c grammar.json node-types.json; do cmp -s "$work/gen/src/$f" "src/$f" || exit 1; done); then
  echo "tree-sitter: src/ is what grammar.js generates"
else
  echo "FAIL tree-sitter: src/ is not what grammar.js generates; run 'tree-sitter generate'"
  status=1
fi

"$ts" test || status=1
for q in queries/*.scm ../zed/languages/fixed/*.scm; do
  "$ts" query "$q" "$root/examples/01_basics.fixed" >/dev/null || { echo "FAIL query $q"; status=1; }
done

set --
for d in examples bench/programs/* compiler/src/main/resources/stdlib compiler/src/test/fixed/modes; do
  for f in "$root"/$d/*.fixed; do
    [ -f "$f" ] || { echo "FAIL tree-sitter: no .fixed file in $d"; exit 1; }
    set -- "$@" "$f"
  done
done
if "$ts" parse -q "$@"; then
  echo "tree-sitter: $# files parse with no ERROR or MISSING node"
else
  echo "FAIL tree-sitter: ERROR or MISSING nodes (above)"
  status=1
fi

exit $status
