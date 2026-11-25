# Runtime baseline, 2026-11-23: fusion of `unfold` with `fold`

Guaranteed fusion (`spec/type_system.md` Rule 7.4.b.1) and the inlining it brings for the functions
of a fused site (Rule 7.4.b.2), against the base commit `e758b98` (`/var/tmp/fixed-bench/l1.txt`)
and against the same commit with `--no-fusion`.

- Commits: `5365740` (fusion, and the `Rc` fault review found), and this report, on a branch; on
  `main` they are `2a1baed` and `b3d377c`. The section "Consumers: a fold of a parameter" is
  `0eb2f4f` on `main`.
- Machine: Linux 7.2.15-gentoo-x86_64 x86_64, AMD RYZEN AI MAX+ 395 w/ Radeon 8060S; `clang -O2`
- Instructions: median of 5 runs (deterministic up to a few dozen). Cycles: minimum of 5 interleaved
  runs, read from the CPU's counters. Allocations and peak RSS: `FIXED_RT_STATS=1`. The base
  binaries (`/var/tmp/fixed-bench/l1`, and the base built with `--no-specialise`) were measured again
  in the same session, so their cycles and RSS differ a little from `l1.txt`.

## Design

`backend/Fusion.scala` is a pass over the lowered Core of the whole program, run by `Lower` after
`main` and everything it reaches are lowered, before `Demands`, `Versions`, `Frames`, `Aborts` and
`Rc`. It replaces a site by a call of generated functions (`fused.N`, `fused.N.up`) that are
ordinary Core: every later pass sees a loop, and reference counting, reuse and frame placement apply
to it as to any function. `Generated` records what each derived member is (`unfold`, `map`, left
fold, `fold`, and of which data type); `Lower.lambda` records which lambdas have an empty effect
row.

A site is a `let r = F(…, xs, …)` where `F` is a derived `fold` (Rule 7.4.a) or the left fold of a
list (`Folding.fold`, condition 3 of the rule), and these hold:

1. `xs` is bound by a derived `unfold(seed, step)` of the same data type, or by derived `map`s of a
   list over such an `unfold`, or by a call of a **builder**;
2. `xs`, and each list between the `unfold` and the fold, occurs exactly once among the operands of
   the function, closure captures included;
3. the step and every `map` function have an empty effect row (the typer's row of the lambda, or the
   arrow type of a function value); the fold's functions may have any effect;
4. the shape has a fused form: a left fold (one loop, with `map` stages); a `fold` of linear data whose
   one recursive variant holds only `Self`, as `Nat` (a loop that runs the steps and counts, then a
   loop that applies the callbacks: the unfused order); a `fold` of other data whose recursive fields
   are all `Self` itself, a tree (a recursive function over the seed, one native frame per level, as
   the unfused derived `fold` of a tree takes: Rule 7.4.b.3, second paragraph);
5. technical conditions, each of which leaves the site unfused: the seed's Core type is the inlined
   step's parameter type, a left fold's initial value has the result's Core type, a `map`'s element
   type is known, and the generated loop needs no variable but its parameters. No benchmark or test
   program meets one of them.

A **builder** is a function that is known (a call of a lowered function), monomorphic, does not
reach itself through calls or its closures, and whose body is `let`s of moves, scalar operations,
constructors, field reads or closures used once, then one derived `unfold` whose result it returns.
Its body, with the arguments for its parameters, is inlined at the fold: its `let`s are placed just
before the fold, and the `unfold` is fused there. This is the inlining step of
`docs/baselines/runtime-2026-11-23-debts.md` §3; nothing else is inlined.

The functions of a site: a lambda built in the same function (or in the builder) is **inlined**
(Rule 7.4.b.2). Its code's body is copied with its variables renamed, its captures become parameters
of the loop, and the copy's results are rewritten at each tail: where a step returns a constructor
(`List.Cons(i, i + 1)`), its fields go straight to the next step, and no layer cell exists. Any
other function value is called through its closure: one indirect call per step and, for a step, its
layer is a cell that the loop reads and drops (no list cell either way). An inlined closure is no
longer built where the call was its only use; used elsewhere too, it is still built there. A nested
`fn` as step or `map` function is not fused: only lambdas record an empty row.

The loop's seed and accumulator carry the typer types of what they stand for, so `Demands` offers
the accumulator's cell for reuse: a record accumulator rebuilt each step is reused in place. Clone
requests (Rule CM5.4) made in inlined code are copied to the loops it is inlined into, those of
removed calls are dropped, and `Specialise` and `Versions` count a fused loop as part of its caller,
one loop step deeper.

`--no-fusion` builds every site as before, for measurement; the test harness runs every program of
`bench/runtime` and `compiler/src/test/fixed/modes` both ways and compares the output.

## Decided not to fuse, and why

| Case | Why |
|---|---|
| A step or `map` function with an effect in its row | The steps would run between the fold's callbacks instead of before them, and output would change order. The rule says nothing about effects: question 1 below. |
| A right `fold` (Rule 7.4.a) of a list whose cells hold an element | The callbacks run from the last element; without the list the elements must be kept somewhere: native stack (against Rule 7.4.b.3) or a heap stack (an allocation per element). |
| A `fold` of a parameter: `count(make(20))` in `bintrees`, `total(orders(…))` in `records` | Condition 1 asks for the result of an `unfold` consumed by a `fold`; a call in between is neither. It would need the consumer inlined too, which is not built. Built later the same day: "Consumers" below. |
| A right `fold` of linear data whose recursive variant holds more than `Self` (a list's, above); a `fold` of data that mentions itself other than as `Self` (a rose tree); `map`s before a derived `fold` | No fused form is built for these shapes. |
| A list used twice, returned, captured or passed on | Condition 2 of the rule. |
| `para` (Rule 7.4.g, outside Rule 7.4.b.1) | Its callbacks receive the original sub-structure. |
| A builder that is generic, recursive, or has more than `let`s and one `unfold` | The inlining stays a substitution of arguments with no growth beyond the `unfold`'s own code; a generic builder would have to be inlined after specialisation. |

## Soundness

- **Order.** The left fold applies its function to the elements in order; the `Nat` form applies the
  terminal callback after all steps, then the recursive one from the last layer to the first, as
  `foldDown`/`foldUp` do; the tree form recurses in field order and applies callbacks after their
  children, as the derived `fold` of a tree does. `fusion_order.fixed` and `fusion_shapes.fixed`
  check non-associative folds of each shape, and both run with and without fusion.
- **Aborts.** A fold function that aborts (`Fail`) under a handler stops the loop; the steps after it
  never run, which a step with an empty row cannot observe.
- **Panics and divergence.** A step's row does not show division by zero (Rule E3.6, not built),
  and an `unfold` that may not end has no `Diverge` (Rule 7.4.i, not built). Fused, the steps (and a
  builder's `let`s) run at the fold, not where the `unfold` was: a step that panics now does so after
  any output between the two, and, in the left-fold and tree forms, after the fold's earlier output,
  or not at all if the fold aborts first; an infinite `unfold` whose left fold aborts now ends. The
  `Nat` form runs every step before any callback, as unfused. See question 2 below.
- **Counts and frames.** The loops go through `Rc`, `Frames` and the runtime's checked modes like any
  function. Review found one fault on the way, older than fusion: a call that both consumes and
  borrows one variable left the borrowed alias without a count, so the callee could reuse the cell
  it still read. `Rc` now keeps a count across such a call (`alias_args.fixed`).

## Open questions for the owner

The owner answered questions 1 to 3 on 2026-11-23
(`docs/decisions/P6-resolution-round-2026-11-20.md`, "Fusion: three points (2026-11-23)"), and
adopted the wording of question 3, generic consumers and transformers included, on 2026-11-24
(round of 2026-11-24, item 18; the generic case is not built).

1. **Effects in a step or `map` function.** Rule 7.4.b.1 says nothing about effects, so as written it
   requires fusing a site whose step prints, which would change the order of output (all steps,
   then the fold's effects, becomes interleaved). Options: (a) add to the rule "the step of the
   `unfold`, and every `map` between it and the `fold`, has an empty effect row"; (b) let fusion
   reorder effects. **Recommendation:** (a), which is what is built.
2. **Panics and divergence.** Under the spec they are settled once Rules E3.6 and 7.4.i are built:
   division by zero is the effect `DivideByZero`, and an `unfold` that may not end has `Diverge`.
   **Recommendation:** with (a) of question 1, require also that the `unfold` call's own row has no
   `Diverge`; until E3.6 and 7.4.i are built, accept that a fused program may panic later, or end,
   where the unfused one panics earlier or runs out of memory.
3. **Condition 1 and builder functions.** The rule speaks of the result of an `unfold`; the inlining
   that brings `upto(n).fold(…)` under it is outside its wording. Proposed wording (*proposal*):
   "1. The result of an `unfold`, of a conversion the compiler derives from one, such as `toNat`, or
   of a call of a function declared in the same package that does not reach itself and whose body
   is `let`s without effects followed by such an expression, is consumed by exactly one `fold`."
   Built: only for a monomorphic function, and without a check of the package (every function of a
   program is in one unit today). This differs from the wording of the debts report ("the
   function's parameters as its only free variables") because `upto`'s step is a closure built in
   the body, not a parameter.

## Benchmarks

Instructions (M), minimum cycles (M), heap allocations, peak RSS (KiB). Base: `e758b98` (`l1`, and
built from it with `--no-specialise`). `--no-fusion` matches base in every program (instructions
within 50, allocations equal). Cycles under 2 M are given to two decimals.

| Program | Mode | Instructions base → fused | Cycles base → fused | Allocations base → fused | Peak RSS base → fused |
|---|---|---:|---:|---:|---:|
| `bintrees` | default | 831.69 → 831.69 | 233.1 → 233.9 | 2,097,151 → 2,097,151 | 50,764 → 51,060 |
| | `--no-specialise` | 867.34 → 867.34 | 242.2 → 243.2 | same | 51,060 → 51,028 |
| `nat_loop` | default | 1,452.92 → 0.19 | 286.1 → 0.26 | 4,000,402 → 1 | 2,168 → 1,928 |
| | `--no-specialise` | 1,472.92 → 0.19 | 295.7 → 0.24 | 4,000,402 → 1 | 2,136 → 1,904 |
| `list_pipeline` | default | 2,042.73 → 0.19 | 437.5 → 0.27 | 4,000,602 → 1 | 2,192 → 1,952 |
| | `--no-specialise` | 2,172.74 → 0.19 | 517.5 → 0.26 | 4,000,602 → 1 | 2,160 → 1,880 |
| `records` | default | 1,470.12 → 1,470.02 | 292.7 → 300.6 | 3,000,302 → 3,000,101 | 2,696 → 2,708 |
| | `--no-specialise` | 1,485.13 → 1,485.02 | 306.0 → 302.9 | 3,000,302 → 3,000,101 | 2,688 → 2,668 |
| `fail_chain` | default | 1,372.61 → 1,372.57 | 290.8 → 286.4 | 4,000,602 → 4,000,201 | 2,176 → 2,160 |
| | `--no-specialise` | 1,456.60 → 1,456.54 | 326.8 → 330.3 | 4,000,602 → 4,000,201 | 2,160 → 2,188 |
| `shared_map` | default | 1,161.46 → 1,161.42 | 230.4 → 234.4 | 2,020,404 → 2,020,002 | 2,652 → 2,676 |
| | `--no-specialise` | 1,209.76 → 1,209.71 | 255.9 → 254.5 | 2,020,404 → 2,020,002 | 2,640 → 2,696 |
| `fresh_map` | default | 1,693.36 → 1,686.68 | 352.3 → 350.6 | 4,020,603 → 4,000,201 | 2,428 → 2,164 |
| | `--no-specialise` | 1,787.66 → 1,780.68 | 398.3 → 401.8 | 4,020,603 → 4,000,201 | 2,128 → 2,160 |
| `acc_loop` | default | 1,432.29 → 88.19 | 278.5 → 16.3 | 4,000,003 → 2 | 94,860 → 1,912 |
| | `--no-specialise` | 1,490.29 → 96.19 | 313.1 → 16.5 | 4,000,003 → 2 | 95,096 → 1,896 |
| `points` | default | 864.65 → 5.69 | 171.3 → 1.64 | 2,000,602 → 1 | 2,184 → 1,924 |
| | `--no-specialise` | 910.66 → 5.69 | 202.1 → 1.65 | 2,000,602 → 1 | 1,908 → 1,936 |
| `temps` | default | 1,452.29 → 128.19 | 275.4 → 17.9 | 4,000,002 → 1 | 95,088 → 1,932 |
| | `--no-specialise` | 1,508.29 → 128.19 | 309.7 → 17.8 | 4,000,002 → 1 | 95,328 → 1,912 |
| `scratch_tree` | default | 938.98 → 922.06 | 244.2 → 232.4 | 2,560,002 → 2,520,001 | 2,944 → 1,928 |
| | `--no-specialise` | 982.60 → 965.12 | 253.9 → 245.9 | 2,560,002 → 2,520,001 | 2,652 → 1,900 |

Cycle differences under about 3% are within the noise of this machine (`--no-fusion` against base,
near-identical code, moves by up to 2.5%); RSS differences of a few hundred KiB are noise too
(`fresh_map`'s base 2,428 is one: its `--no-fusion` build gives 2,164).

**What moved.** Every `main` of the form `upto(n).fold(…)` is fused; so is every site in `nat_loop`,
`list_pipeline`, `points`, `acc_loop` and `temps`. In `nat_loop` and `list_pipeline` nothing is left
but arithmetic on the seed, and `clang` folds `main` to a constant (`fx_show_u64(i64 2000000)` and
`fx_show_u64(i64 29999000000)`): 0.19 M instructions are the process itself. These two programs no
longer measure lists; a benchmark that should keep measuring cells needs a fold the rule does not
fuse. `bintrees` is unchanged: its fold is in `count`, a function of its own. `records`,
`fail_chain` and `scratch_tree` lose their outer loop's list, 2n + 1 allocations; `shared_map` that
and the closure of its fold function, which captures `base` and is now inlined (402); `fresh_map`
both of `main`'s lists (401 + 20,001). Their inner folds consume a parameter and are not fused.

**Against the hand-written loops** of `docs/baselines/runtime-2026-11-23-debts.md` §3:

| Program | Hand-written: instructions / cycles / allocations / RSS | Fused (default) |
|---|---|---|
| `acc_loop` | 88.19 M / 16.3 M / 2 / 1,872 | 88.19 M / 16.3 M / 2 / 1,912 |
| `temps` | 284.19 M / 52.4 M / 2,000,001 / 1,876 | 128.19 M / 17.9 M / 1 / 1,932 |

`acc_loop` equals the hand-written loop to 0.01 M instructions (the estimate was measured on the
older base `d646b53`): the `Acc` is reused in place each step without a test. `temps` beats the
hand-written estimate because its `Box3` is now bumped in the loop's frame (`make#frame`, the frames
work), where the estimate kept it on the heap. No gap remains to explain.

## Not built

- Fusion of a fold of a parameter (`bintrees`: `count(make(20))`); the consumer would need inlining.
  Built later the same day: "Consumers" below.
- A right fold of a list (no fused form within Rule 7.4.b.3 without an allocation per element).
- `para`; `unfoldN` (not built); no derived conversion such as `toNat` exists yet.
- A nested `fn` as step or `map` function (its row is not recorded).
- A named top-level function passed as a value: the backend does not lower one today.
- A step or fold function that is a function value not built in view still costs an indirect call
  per step, and a step's layer a cell per step.
- `Memory`'s fork facts and carried-accumulator facts recognise derived loops by name; a fused tree
  loop is not reported as a fork site, and an allocation kept by a fused loop is reported "at 0".

## Consumers: a fold of a parameter (2026-11-23, later)

The case above that was not built: the `fold` is in another function, which receives the structure
as a parameter (`count(make(20))` in `bintrees` and `scratch_tree`, `total(orders(…).map(…))` in
`records`, `total(upto(…))` under a `handle` in `fail_chain`, `bump_sum(upto(…))` in `fresh_map`).
The pass now inlines that function, a **consumer**, at the call, and then fuses the site as above.
Commit: the one that adds this section, on `kryptt/v-param`.

**Condition.** At `let r = c(args)` in a function `f`, `c` is inlined when all of these hold
(`Fusion.consumed`):

1. `c` is a known function (a call of a lowered function, not a derived member), monomorphic (no
   witness or table among its parameters or lets), and does not reach itself through calls or its
   closures;
2. an argument `xs` is a variable bound by a call (a producer: an `unfold`, a builder, derived
   `map`s of either, or a transformer, below) and occurs once in `f`;
3. `c`'s body, its parameters replaced by the arguments, has on its spine (not inside a branch) a
   let that is a fusible site (conditions 1 to 5 above) whose producer chain is `xs`'s; since the
   inlined body is counted again, the parameter occurs once in `c` and nowhere else;
4. every let of `c` before that site is a `Move`, a scalar operation other than a division, a
   constructor, a field read or a closure, or a `map` the fusion removes: lets without effects
   that cannot panic, so moving the producer's steps after them changes nothing observable;
5. `c`'s body ends in a value of the call's type (not the unit of dead code after an abort).

What follows the fold in `c` is any code, effects included, and stays where it was. Nothing is
inlined unless the fold then fuses: where the argument is not a fresh producer (a list kept for
later, a parameter, a list used twice) nothing would be gained.

**Transformer.** A function whose body is `let`s without effects then one derived `map` of a
parameter (`fn doubled(xs) = xs.map((x) -> x * 2 + 1)`) is inlined like a builder when that
parameter occurs once in it and its argument, used once in the caller, is itself a producer:
`sum(doubled(upto(n)))` is one loop. It is the builder rule with a `map` where the `unfold` was,
about ten lines (`Fusion.builder`). `records` does not need it (its `map` is at the call site);
it is built because it was as small as the other two.

**Effects.** The fold's functions may have any effect, as before. A consumer with `Fail` in its row,
called in a `handle` (`fail_chain`), is inlined into the handle's subject, which is a function of
its own (`Rhs.Catch`): an abort inside the fused loop returns from the loop and from the subject,
as it returned from the consumer before, and the handler reads the same payload.
`fusion_params.fixed` aborts part way through a list fold and through a tree fold, with a record
accumulator, and compares the payload with the unfused build; every build checks that nothing leaks.

**Clone requests and reuse.** Clone requests made in a consumer's body follow it into its caller,
and from there into any loop the caller is inlined into (the moved requests are now followed
transitively). A record accumulator in an inlined consumer is the loop's accumulator, so it is
rebuilt in place as before: `fusion_record` (EmitSuite) pins 1,000 reuses without a test by
default and after one with `--no-specialise`, and 2 allocations. A fused loop called from several
functions (a consumer's own loop, copied into a caller) counts as mandatory where any caller is
(`Specialise`).

**Division in a builder's lets.** Review found that a builder's or transformer's lets are moved to
the fold, after effects the caller performs in between: a division by zero there panicked before
those effects and now after them. A `let` with a division or remainder now stops a builder, a
transformer and the lets before a consumer's fold (`Fusion.plain`); a step that divides is still
fused (condition 3 above, and open question 2).

**Not inlined, and why.**

| Case | Why |
|---|---|
| The argument is not a fresh producer: a variable used again (`shared_map`'s `bump_sum(base)`), a parameter, a list kept | No structure disappears; inlining would only copy code. |
| The parameter is used twice in the consumer, or captured | Condition 2 of the rule: the structure is observed twice. |
| A consumer that reaches itself, or a generic one | Bounded like the builder: inlining stays a substitution, and a generic consumer would have to be inlined after specialisation. |
| The fold inside a branch of the consumer, or after a call or a division in it | The steps would run after effects that ran before them unfused (condition 4). |
| `map`s before a derived `fold` of a tree; a right `fold` of a list | Unchanged: no fused form (above). Neither falls out of consumer inlining. |

**Rule 7.4.b.1, condition 1.** A fold in a called function is still exactly one `fold`, but the
structure is "consumed" by the call, not by the fold, so as written the rule does not obviously
cover it; the builder got a clause for the same reason. *Proposal* (not applied to the rule):

> 1. The result of an `unfold`, of a conversion the compiler derives from one, such as `toNat`, or
> of a builder, is consumed by exactly one `fold`, either directly or as the argument of a call of
> a **consumer**: a function declared in the same package that does not reach itself and whose
> body, after `let`s without effects, consumes that parameter by such a `fold` and uses it nowhere
> else. Derived `map`s of a list may stand between the two, at the call, in the consumer, or as
> the body of a function between them (a **transformer**, `fn doubled(xs) = xs.map(…)`).

Built: only for a monomorphic consumer and transformer, without a check of the package.

### Benchmarks

Base: `bdbe596` (`/var/tmp/fixed-bench/z` and `zn`, numbers in `z.txt`), measured again
in the same session, interleaved with the new builds. Instructions (M, deterministic), minimum
cycles of 5 (M), heap allocations (from a `--stats` build; the same in both modes), peak RSS (KiB,
`/usr/bin/time`). Cycles under 2 M are given to two decimals.

| Program | Mode | Instructions base → new | Cycles base → new | Allocations base → new | Peak RSS base → new |
|---|---|---:|---:|---:|---:|
| `bintrees` | default | 330.01 → 0.19 | 176.4 → 0.25 | 2,097,151 → 1 | 34,412 → 1,916 |
| | `--no-specialise` | 355.17 → 0.19 | 178.8 → 0.26 | same | 33,628 → 1,948 |
| `nat_loop` | default | 0.19 → 0.19 | 0.27 → 0.26 | 1 → 1 | 1,948 → 1,876 |
| | `--no-specialise` | 0.19 → 0.19 | 0.27 → 0.27 | same | 1,912 → 1,992 |
| `list_pipeline` | default | 0.19 → 0.19 | 0.26 → 0.27 | 1 → 1 | 1,936 → 1,848 |
| | `--no-specialise` | 0.19 → 0.19 | 0.27 → 0.27 | same | 1,904 → 1,892 |
| `records` | default | 533.62 → 63.25 | 102.0 → 13.0 | 3,000,101 → 1,000,001 | 2,680 → 1,952 |
| | `--no-specialise` | 576.62 → 130.25 | 120.6 → 21.6 | same | 2,668 → 1,908 |
| `fail_chain` | default | 416.31 → 0.19 | 99.7 → 0.26 | 4,000,201 → 1 | 2,208 → 1,916 |
| | `--no-specialise` | 466.31 → 0.19 | 136.6 → 0.27 | same | 2,156 → 1,884 |
| `shared_map` | default | 326.60 → 326.60 | 83.2 → 82.7 | 2,020,002 → 2,020,002 | 2,468 → 2,508 |
| | `--no-specialise` | 366.86 → 366.86 | 117.0 → 116.3 | same | 2,412 → 2,412 |
| `fresh_map` | default | 586.40 → 0.19 | 153.9 → 0.27 | 4,000,201 → 1 | 2,212 → 1,920 |
| | `--no-specialise` | 672.41 → 0.19 | 231.8 → 0.26 | same | 2,152 → 1,916 |
| `acc_loop` | default | 0.19 → 0.19 | 0.27 → 0.26 | 2 → 2 | 1,912 → 1,916 |
| | `--no-specialise` | 76.19 → 76.19 | 40.7 → 39.2 | same | 1,940 → 1,900 |
| `points` | default | 5.69 → 5.69 | 1.70 → 1.63 | 1 → 1 | 1,900 → 1,952 |
| | `--no-specialise` | 5.69 → 5.69 | 1.63 → 1.67 | same | 1,880 → 1,896 |
| `temps` | default | 62.19 → 62.19 | 9.79 → 9.53 | 1 → 1 | 1,920 → 1,896 |
| | `--no-specialise` | 62.19 → 62.19 | 9.47 → 9.45 | same | 1,928 → 1,996 |
| `scratch_tree` | default | 377.81 → 0.19 | 83.8 → 0.26 | 2,520,001 → 1 | 1,896 → 1,916 |
| | `--no-specialise` | 406.93 → 0.19 | 82.0 → 0.25 | same | 1,884 → 1,920 |

Programs whose sites are unchanged (`nat_loop`, `list_pipeline`, `shared_map`, `acc_loop`, `points`,
`temps`) match base to within 0.001 M instructions; their cycle and RSS differences are noise.

**What moved.** `bintrees`, `scratch_tree`, `fail_chain` and `fresh_map` are now fused throughout
and, like `nat_loop` and `list_pipeline` before them, no longer measure what they were written
for: 0.19 M instructions is the process alone. In `bintrees` the fused tree loop is a recursive
function over the seed whose two calls take the same seed (`Node(d - 1, d - 1)`), so `clang`
merges them and `count(make(20))` is 20 calls. `fail_chain`'s loop, with the runtime inlined into
the plain build, is folded by `clang` to the abort it always reaches. `records` keeps its
1,000,000 `Order`s, one per step, each rebuilt in place by `discount`; its lists, layers and
closures are gone: 2,000,100 fewer allocations, 8.4× fewer instructions. `shared_map` is unchanged:
`base` is kept, so `bump_sum(base)` is not inlined. A benchmark that should keep measuring cells,
trees or aborts needs input the compiler cannot see; the benchmark rewrite in progress elsewhere
(sizes read from input) gives that.

**A fused tree, per node.** To measure the cost of the fused tree form where `clang` cannot merge
the calls, `bintrees` with the seed's low bit marking the side (`Node((d - 1) * 2, (d - 1) * 2 + 1)`,
the same 2,097,151 nodes): fused, 23.78 M instructions and 6.2 M cycles, 11.2 instructions and 2.9
cycles a node, no allocation (the printed string only) and peak RSS of the process; unfused
(`--no-fusion`), 340.5 M instructions and 181.5 M cycles, 162 instructions and 87 cycles a node, and
two allocations a `Node`. What remains per node is one native call (the tree form takes one frame
per level, Rule 7.4.b.3), the step's comparison and arithmetic, and the callback's addition.
