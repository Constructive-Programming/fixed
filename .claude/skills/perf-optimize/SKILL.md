---
name: perf-optimize
description: Profile-driven optimization loop for the compiler, the programs it emits, or a slow test suite. Measures a baseline, profiles, proposes ranked changes, builds only what the user approves, measures again, and repeats until the target is met. Use when asked to speed up the compiler, a benchmark, a kernel or the tests. Usage - /perf-optimize <target> [--target <N>x|<N>%]
---

# Performance loop

**baseline -> profile -> propose -> review -> user approves -> change -> verify -> evaluate**, again from profile.

Announce: "Starting the performance loop for `<target>`; goal: `<goal or none>`."

| Target | Measure | Profile |
|---|---|---|
| Front end (`bench/`, JMH: `scan`, `parseOnly`, `scanAndParse`, `namer`, `typer`) | `sbt 'bench/Jmh/run -rf json -rff /var/tmp/fixed-perf/0.json <regex>'` | the same with `-f 1 -prof gc`, `-prof stack`, `-prof jfr:dir=/var/tmp/fixed-perf/jfr` |
| An emitted program (`bench/runtime`, `bench/imaging`) | `[SUITE=imaging] bench/runtime/run.sh`, or for one binary the least of 5 or more runs of `perf stat -e cycles:u,instructions:u` | `perf record`, `perf annotate`, and the emitted `.ll` |
| A test suite, or one compile | `.claude/skills/improve-test-leverage/scripts/qa.sh times <suite>`; `time` of one compile | JFR, below |

JFR needs nothing installed. Classpath: `sbt 'export compiler/Runtime/fullClasspath'`, last line.

```sh
java -Djava.io.tmpdir=/var/tmp/fixed-perf/jtmp -XX:+UnlockDiagnosticVMOptions -XX:+DebugNonSafepoints \
  -XX:StartFlightRecording=filename=/var/tmp/fixed-perf/c.jfr,settings=profile \
  -Xss16m -cp "$CP" fixed.Main compile <file.fixed> -o /dev/null
jfr view hot-methods /var/tmp/fixed-perf/c.jfr
jfr print --events jdk.ExecutionSample --stack-depth 64 /var/tmp/fixed-perf/c.jfr |
  grep -oE 'fixed\.[A-Za-z.$]+' | sort | uniq -c | sort -rn | head -30      # which of our functions are on the stack
```

## Steps

1. **Baseline.** Record commit, machine, load (`uptime`), JDK and clang, and the numbers. Do not override the
   JMH annotations for these; shorter settings are for profiling only. On this shared machine prefer
   instructions to cycles, and the least of several runs to the mean.
2. **Profile and rank.** `% | where | kind | note`; kinds: algorithm, repeated work (a goal proved or a file
   compiled again), allocation, boxing, solver budget, process start (`clang`, a new JVM). Leave out what is
   under 2%, unless the fix is one line.
3. **Propose.** `# | change | hotspot | expected | risk | sketch`. A hotspot of N% gives at most N/(100-N), and
   usually about half. State what must stay equal: the output, the golden files, `props.lock`, the diagnostics.
4. **Review** a change that is not local with one fresh agent (`compound-engineering:ce-performance-oracle`
   or `compound-engineering:ce-correctness-reviewer`): is it still correct, is it simpler another way?
5. **The user approves.** Always, before any change. They may take a part, revise, or stop.
6. **Change**, one idea at a time, and compile.
7. **Verify.** The suites of what changed; for the prover, `PropsLockSuite`; for the backend, the golden files.
   Then the baseline's measurement, same settings, old and new side by side.
8. **Evaluate.** Goal met: report. Within the noise: undo it if it added complexity. Worse by more than 5%:
   undo it. Better: profile again. Stop after 10 rounds, or when only a redesign is left, and say so.
9. **Log.** Each round, undone ones too, in `/var/tmp/fixed-perf/log.md`: change, numbers before and after, what
   the profile shows now.

**Report:** baseline, final, one row for each round, what is left and why. A result worth keeping goes to
`docs/baselines/` and to the pages that quote the old number (`docs/plans/`, `site/docs/benchmarks.md`), in the
same change (`CLAUDE.md`).

If two git refs are to be compared, use `bench-compare`.
