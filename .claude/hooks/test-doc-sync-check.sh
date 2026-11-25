#!/usr/bin/env sh
# Test of doc-sync-check.sh in a throwaway repository: .claude/hooks/test-doc-sync-check.sh
set -u
hook=$(cd "$(dirname "$0")" && pwd)/doc-sync-check.sh
repo=$(mktemp -d "${TMPDIR:-/var/tmp}/doc-sync-test.XXXXXX")
trap 'rm -rf "$repo"' EXIT
cd "$repo" && git init -q && mkdir docs spec site editors compiler
for f in docs/a site/a spec/a spec/syntax_grammar.ebnf editors/a compiler/a; do echo 1 > "$f"; done
failed=0

# expect <status> <what> <message flags>: runs the hook on `git commit <flags>`.
expect() {
  want=$1 what=$2
  shift 2
  printf '{"tool_input":{"command":"git commit -m x %s"}}' "$*" | sh "$hook" >/dev/null 2>&1
  got=$?
  [ "$got" -eq "$want" ] || { echo "FAIL $what: exit $got, want $want"; failed=1; }
}
stage() { git reset -q; git add "$@"; }

stage docs/a site/a spec/syntax_grammar.ebnf
expect 2 "grammar without editors/"
expect 0 "grammar acknowledged" "-m 'editors: none'"
stage docs/a site/a spec/syntax_grammar.ebnf editors/a
expect 0 "grammar with editors/"
stage docs/a site/a spec/a
expect 0 "other spec file"
stage docs/a
expect 2 "one doc root (rule 2)"
expect 0 "one doc root acknowledged" "-m 'Tandem: ok'"
stage compiler/a
expect 2 "code without docs (rule 1)"
expect 0 "code acknowledged" "-m 'Docs: none'"

[ "$failed" -eq 0 ] && echo "doc-sync-check: all cases pass"
exit "$failed"
