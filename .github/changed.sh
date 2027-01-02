#!/usr/bin/env sh
# Which checks a change needs: reads the changed paths from standard input, one on each line, and prints
# `<name>=true` or `<name>=false` for the workflows ci.yml and performance.yml.
#
#   code         the tests, the native image and the proofs: for every path that is not known to be a document
#   documents    the three test suites that read a document, if one of those changed and `code` does not run
#   editors      the corpus checks of the highlighters
#   performance  the performance gate
#
#   git diff --no-renames --name-only main | .github/changed.sh
#   .github/changed.sh --test
set -eu

classify() {
  code=false documents=false editors=false performance=false
  while IFS= read -r path; do
    case "$path" in
      site/docs/tour.md | docs/feature-matrix.md) documents=true ;;
      spec/syntax_grammar.ebnf) documents=true editors=true ;;
      editors/*) editors=true ;;
      *.md | site/* | docs/* | spec/* | .claude/* | LICENSE | playground/*) ;;
      .github/workflows/deploy-site.yml | .github/workflows/release.yml | .github/workflows/benchmarks.yml) ;;
      .github/workflows/performance.yml) performance=true ;;
      compiler/src/test/* | examples/* | formal/* | scalafix/* | wiremap/* | .github/workflows/ci.yml)
        code=true editors=true ;;
      bench/*.csv | bench/*.json) ;;
      *) code=true editors=true performance=true ;;
    esac
  done
  if $code; then documents=false; fi
  echo "code=$code documents=$documents editors=$editors performance=$performance"
}

expect() {
  want=$1; shift
  got=$(printf '%s\n' "$@" | classify)
  [ "$got" = "$want" ] || { echo "$*: expected $want, got $got" >&2; exit 1; }
}

if [ "${1:-}" = --test ]; then
  none="code=false documents=false editors=false performance=false"
  all="code=true documents=false editors=true performance=true"
  expect "$none" site/docs/index.md site/docs/css/site.css docs/plans/streams.md README.md bench/comparison/README.md
  expect "$all" site/docs/index.md compiler/src/main/scala/fixed/Main.scala
  expect "$all" build.sbt
  expect "$all" a-new-directory/file
  expect "$all" site/docs/tour.md bench/programs/recursion/rbset.fixed
  expect "code=false documents=true editors=false performance=false" site/docs/tour.md
  expect "code=false documents=true editors=true performance=false" spec/syntax_grammar.ebnf
  expect "code=true documents=false editors=true performance=false" compiler/src/test/scala/fixed/cli/CliSuite.scala
  expect "code=false documents=false editors=true performance=false" editors/check.sh
  echo "changed.sh: ok"
else
  classify | tr ' ' '\n'
fi
