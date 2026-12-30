#!/usr/bin/env bash
# Mutation testing, coverage and test times for the compiler module. Run from a checkout; one run per checkout at a time.
#
#   qa.sh mutate <file.scala>[,...] <suite>[,...]   mutants of the files, killed by the suites
#   qa.sh coverage <suite>...                       statement and branch coverage the suites give
#   qa.sh times <suite>...                          seconds of each test, slowest first (one JVM, nothing else running)
#
# Files are relative to compiler/src/main/scala/fixed, suites to the package `fixed` (source.SourceFileSuite).
# Work goes to $QA_WORK (default /var/tmp/fixed-qa), never /tmp.
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
cd "$(git rev-parse --show-toplevel)"
work=${QA_WORK:-/var/tmp/fixed-qa}
mkdir -p "$work/jtmp"
export JAVA_TOOL_OPTIONS="-Djava.io.tmpdir=$work/jtmp"

usage() { sed -n '4,6s/^# *//p' "${BASH_SOURCE[0]}" >&2; exit 2; }
[ $# -ge 2 ] || usage
cmd=$1; shift

qa_sbt() { sbt -Dsbt.server.autostart=false "$@" </dev/null; }
# a,b -> "<prefix>a<suffix>","<prefix>b<suffix>"
quoted() { local out=; local IFS=,; for x in $3; do out="$out,\"$1$x$2\""; done; printf '%s' "${out#,}"; }

case $cmd in
  mutate)
    [ $# -eq 2 ] || usage
    for f in ${1//,/ }; do [ -f "compiler/src/main/scala/fixed/$f" ] || { echo "no such file: $f" >&2; exit 2; }; done
    qa_sbt "set compiler / strykerMutate := Seq($(quoted src/main/scala/fixed/ '' "$1"))" \
      "set compiler / strykerTestFilter := Seq($(quoted fixed. '' "$2"))" \
      'project compiler' stryker | grep -v 'gitUncommittedChanges'
    report=$(find compiler/target/stryker4s-report -name report.json -printf '%T@ %p\n' | sort -n | tail -1 | cut -d' ' -f2)
    # One line per mutant, keyed as the eval phase compares them: file line column mutator replacement status.
    jq -r '.files | to_entries[] | .key as $f | .value.mutants[]
      | [$f, .location.start.line, .location.start.column, .mutatorName, .replacement, .status] | @tsv' "$report" |
      sort -t"$(printf '\t')" -k1,1 -k2,2n -k3,3n > "$work/mutants.tsv"
    cut -f6 "$work/mutants.tsv" | sort | uniq -c
    echo "mutants: $work/mutants.tsv   report: $report"
    ;;
  coverage)
    # Its instrumented classes must not stay in the checkout: a copy of the sources, in $work.
    rm -rf "$work/coverage" && mkdir -p "$work/coverage"
    git ls-files -z --cached --others --exclude-standard | xargs -0 cp --parents -t "$work/coverage" 2>/dev/null || true
    cd "$work/coverage" && git init -q
    qa_sbt "-addPluginSbtFile=$here/coverage-plugin.sbt" 'set ThisBuild / scalacOptions -= "-Werror"' coverage "compiler/testOnly $(printf 'fixed.%s ' "$@")" compiler/coverageReport | grep -E 'Statement coverage|Branch coverage|error|Failed|Passed'
    find "$work/coverage" -name scoverage.xml
    ;;
  times)
    sbt -warn 'compiler/Test/compile' 'export compiler/Test/fullClasspath' </dev/null > "$work/build.log" 2>&1 || { tail -30 "$work/build.log"; exit 1; }
    java -Xmx2g -cp "$(grep test-classes "$work/build.log" | tail -1)" "$here/SuiteTimes.java" "${@/#/fixed.}" 2>"$work/times.err"
    ;;
  *) usage ;;
esac
