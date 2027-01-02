---
name: bench-compare
description: Benchmark two git refs one after the other in worktrees and compare them side by side, for the compiler's front end (JMH) or the programs it emits (bench/programs). Use when asked to compare performance between commits or branches, or to check for a regression. Usage - /bench-compare <frontend|programs|category of bench/programs> <baseline-ref> <candidate-ref> [benchmark-regex]
---

# Compare two refs

Announce: "Comparing `<baseline>` and `<candidate>` for `<what>`."

1. **Check.** `git rev-parse --verify <ref>^{commit}` for both. Uncommitted changes are in neither: say so. Look at
   `uptime`; on a busy machine trust instructions more than time.
2. **One worktree for each ref**, outside the checkout:

   ```sh
   W=/var/tmp/fixed-bench; mkdir -p $W/jtmp
   git worktree add --detach $W/base <baseline-sha>; git worktree add --detach $W/cand <candidate-sha>
   export JAVA_TOOL_OPTIONS=-Djava.io.tmpdir=$W/jtmp
   ```

3. **Run, never two at the same time**, with the same settings:

   ```sh
   # frontend
   for r in base cand; do (cd $W/$r && sbt "bench/Jmh/run -f 1 -wi 3 -i 5 -rf json -rff $W/$r.json <regex>" </dev/null); done
   # programs: cycles, instructions, time and memory against C, for both build modes
   for r in base cand; do (cd $W/$r && CATEGORY=<category, or empty for all> NAME=$r REPORT_DIR=$W bench/programs/run.sh); done
   ```

   A ref from before 2027-01-02 has `SUITE=<runtime|imaging> bench/runtime/run.sh` instead.

   A ref without the benchmark: report that, do not substitute another. To confirm a small difference, run
   base, cand, base again: the two base runs show the noise.
4. **Compare.** From the JMH JSON: `benchmark`, `params`, `primaryMetric.score`, `.scoreError`, `.scoreUnit`,
   joined by name and parameters. The front-end benchmarks measure time for one pass: **lower is better**.

   | Benchmark | Baseline | Candidate | Change | Verdict |
   |---|---:|---:|---:|---|

   Better or worse from 5% on; below it, or where `score ± error` overlap, "within noise". For programs, 1% in
   instructions is a change, since they are nearly the same in each run. Outputs must be equal.
5. **Clean up, also after a failure:** `git worktree remove --force` for the two made here, and check
   `git worktree list`. Remove no other worktree.

Save the table in `docs/baselines/` only if the user wants it kept.
