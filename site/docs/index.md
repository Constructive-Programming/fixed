{%
laika.excludeFromNavigation = false
%}

# Fixed

<div class="fx-hero">
  <p class="fx-hero-kicker">Purely functional &middot; Native LLVM &middot; No garbage collector</p>
  <p class="fx-hero-lead">
    Write simple, pure functional code that frees memory without a garbage
    collector, runs automatically on all cores, <strong>proves its own invariants</strong>,
    and runs <strong>faster than C</strong> across CPUs, WebAssembly, and GPUs.
  </p>
  <p class="fx-hero-sub">
    You say what the code can do. The compiler chooses how to store it, proves away
    impossible checks, updates unique values in place, and splits independent work
    across cores.
  </p>
  <div class="fx-cta-row">
    <a class="fx-btn fx-btn-primary" href="playground.html">Try in Browser</a>
    <a class="fx-btn fx-btn-secondary" href="getting-started.html">Install Fixed</a>
    <a class="fx-btn fx-btn-ghost" href="tour.html">Take the 10-min Tour &rarr;</a>
  </div>
  <div class="fx-install-bar" aria-label="Quick install command">
    <span class="fx-install-prompt" aria-hidden="true">$</span>
    <code id="fx-install-cmd">curl -fsSL https://fixed.constructive.dev/install.sh | sh</code>
    <button type="button" class="fx-copy-btn" data-copy-target="fx-install-cmd">Copy</button>
  </div>
</div>

## See Fixed in 30 seconds

<div class="fx-showcase">
  <input class="fx-tab-radio" type="radio" name="fx-showcase" id="fx-tab-capabilities" checked />
  <input class="fx-tab-radio" type="radio" name="fx-showcase" id="fx-tab-proofs" />
  <input class="fx-tab-radio" type="radio" name="fx-showcase" id="fx-tab-effects" />
  <input class="fx-tab-radio" type="radio" name="fx-showcase" id="fx-tab-checks" />
  <div class="fx-tab-bar" role="tablist" aria-label="Fixed language highlights">
    <label class="fx-tab" for="fx-tab-capabilities" role="tab">Capabilities</label>
    <label class="fx-tab" for="fx-tab-proofs" role="tab">Proved Laws</label>
    <label class="fx-tab" for="fx-tab-effects" role="tab">Algebraic Effects</label>
    <label class="fx-tab" for="fx-tab-checks" role="tab">Zero-Cost Checks</label>
  </div>
  <div class="fx-tab-panel" role="tabpanel" data-panel="capabilities">
    <p class="fx-panel-caption">
      Ask for what a value can <em>do</em>, never which container holds it.
      <code>total</code> folds any collection of any number type &mdash; specialized at compile time with zero boxing.
    </p>
    <pre class="keep-together"><code class="nohighlight" data-fx-code>use std.io.Console

fn total(numbers: is Folding of (Number is Numeric)) -&gt; Number with Arithmetic =
    numbers.fold(0, (sum, number) -&gt; sum + number)

fn main() -&gt; () with Console + Arithmetic =
    Console.printLine(total([3, 4, 5]).show())
    Console.printLine(total([0.5, 0.25]).show())</code></pre>
    <div class="fx-panel-footer">
      <span class="fx-panel-output">Output: <code>12</code> / <code>0.75</code></span>
      <a class="fx-panel-try" href="playground.html#example=capabilities">Run in Playground &rarr;</a>
    </div>
  </div>
  <div class="fx-tab-panel" role="tabpanel" data-panel="proofs">
    <p class="fx-panel-caption">
      State invariants right beside your code. The compiler proves them by induction &mdash; or hands you a concrete counterexample at compile time.
    </p>
    <pre class="keep-together"><code class="nohighlight" data-fx-code>data Class:
    First
    Second

data Train:
    End
    Wagon(class: Class, next: Train)

fn couple(front: Train, back: Train) -&gt; Train =
    front.fold(() -&gt; back, (class, coupled) -&gt; Train.Wagon(class, coupled))

prop swap: forall (front: Train, back: Train) -&gt; couple(front, back) == couple(back, front)</code></pre>
    <div class="fx-panel-footer">
      <span class="fx-panel-output">Compiler: <code>error[E102]: prop failed: swap; counterexample: front = Wagon(First, End), ...</code></span>
      <a class="fx-panel-try" href="playground.html#example=proofs">Run in Playground &rarr;</a>
    </div>
  </div>
  <div class="fx-tab-panel" role="tabpanel" data-panel="effects">
    <p class="fx-panel-caption">
      I/O, failure, and custom control flow live in the type &mdash; no monad stacks, no separate <code>tryMap</code>. Linear effects compile to direct calls.
    </p>
    <pre class="keep-together"><code class="nohighlight" data-fx-code>use std.io.Console

fn board(passengers: Number is Ord, seats: Number) -&gt; Number with Fail of String =
    if passengers &lt;= seats: passengers else: Fail.fail("a train is full")

fn main() -&gt; () with Console =
    handle Console.printLine([80, 110].map((p) -&gt; board(p, 120)).show()):
        Fail.fail(why) =&gt; Console.printLine(why)
        return(done) =&gt; done
    handle Console.printLine([80, 200].map((p) -&gt; board(p, 120)).show()):
        Fail.fail(why) =&gt; Console.printLine(why)
        return(done) =&gt; done</code></pre>
    <div class="fx-panel-footer">
      <span class="fx-panel-output">Output: <code>Cons(80, Cons(110, Nil))</code> / <code>a train is full</code></span>
      <a class="fx-panel-try" href="playground.html#example=effects">Run in Playground &rarr;</a>
    </div>
  </div>
  <div class="fx-tab-panel" role="tabpanel" data-panel="checks">
    <p class="fx-panel-caption">
      Division by zero, overflow, and bounds are tracked effects. When the prover sees a check can never fail, both the effect and the runtime check vanish.
    </p>
    <pre class="keep-together"><code class="nohighlight" data-fx-code>use std.io.Console

fn main() -&gt; () with Console =
    let trains = [4, 0, 3]
    let each = trains.map((wagons) -&gt; if wagons == 0: 0 else: 120 / wagons)
    Console.printLine(each.show())</code></pre>
    <div class="fx-panel-footer">
      <span class="fx-panel-output">Output: <code>Cons(30, Cons(0, Cons(40, Nil)))</code> &mdash; no <code>with DivideByZero</code> needed</span>
      <a class="fx-panel-try" href="playground.html#example=checks">Run in Playground &rarr;</a>
    </div>
  </div>
</div>

## Why developers try Fixed

<div class="fx-feature-grid">
  <div class="fx-feature-card">
    <h3><a href="tour.html#update-in-place-without-mutation">Pure FP, no loops, no gc, faster than C</a></h3>
    <p>Compiler-placed reference counts eliminate most allocations and update uniquely owned values in place. Files and handles close deterministically where their owner ends.</p>
  </div>
  <div class="fx-feature-card">
    <h3><a href="tour.html#state-a-law-and-have-it-proved">Laws proved beside your code</a></h3>
    <p>Write <code>prop</code> invariants next to the functions they govern. Fixed proves them by induction, drops impossible runtime checks, or prints a failing counterexample.</p>
  </div>
  <div class="fx-feature-card">
    <h3><a href="tour.html#ask-for-what-you-need">Capabilities, not Category Theory</a></h3>
    <p>Functions request <code>is Folding</code>, <code>Numeric</code>, or <code>Ord</code> instead of concrete data structures, freeing the compiler to pick optimal memory layouts.</p>
  </div>
  <div class="fx-feature-card">
    <h3><a href="tour.html#explicit-algebraic-effects">Effects, not Monads</a></h3>
    <p>I/O, errors, and state are declared, inferred, and handled uniformly. Single-shot linear effects compile to direct code; <code>multishot</code> effects support backtracking search.</p>
  </div>
  <div class="fx-feature-card">
    <h3><a href="tour.html#several-cores-same-result">Automatic deterministic parallelism</a></h3>
    <p>Independent work runs across multiple CPU cores while guaranteeing the exact result &mdash; and first failure &mdash; of the sequential program. Formally verified in <a href="proofs.html">Lean</a>.</p>
  </div>
  <div class="fx-feature-card">
    <h3><a href="tour.html#one-program-three-kinds-of-machine">Native, WebAssembly &amp; AMD GPU</a></h3>
    <p>One source compiles to native LLVM executables, <code>wasm32-wasip1</code> WebAssembly modules, and AMD GPU kernels via HIP.</p>
  </div>
</div>

## How fast is it?

Purely functional does not mean slow. Our best result from each of the eight
[benchmark categories](benchmarks.md), and a search written with effects
(shorter is better):

<div class="bench-grid">
<div class="bench bench-card">
<p class="bench-cat"><a href="benchmarks.html#runtime-baseline">Placement</a></p>
<p class="bench-title"><code>points</code> (CPU cycles vs C)</p>
<div class="bench-row bench-own"><span>Fixed</span><span class="bench-track"><span class="bench-bar" style="width:17.0%"></span></span><span>0.17&times; C</span></div>
<div class="bench-row"><span>C</span><span class="bench-track"><span class="bench-bar" style="width:100.0%"></span></span><span>1.00&times; C</span></div>
<p class="bench-note">5.9&times; faster than C (0.12&times; instructions) by keeping intermediate cells off the heap.</p>
</div>
<div class="bench bench-card">
<p class="bench-cat"><a href="benchmarks.html#runtime-baseline">Reuse</a></p>
<p class="bench-title"><code>tree_twice</code> (CPU cycles vs C)</p>
<div class="bench-row bench-own"><span>Fixed</span><span class="bench-track"><span class="bench-bar" style="width:34.0%"></span></span><span>0.34&times; C</span></div>
<div class="bench-row"><span>C</span><span class="bench-track"><span class="bench-bar" style="width:100.0%"></span></span><span>1.00&times; C</span></div>
<p class="bench-note">2.9&times; faster than C (0.24&times; instructions) via Perceus in-place cell reuse.</p>
</div>
<!-- languages:hero-trees -->

<div class="bench bench-card">
<p class="bench-cat"><a href="benchmarks.html#compared-with-other-languages">Recursion &amp; effects</a></p>
<p class="bench-title">Binary trees</p>
<div class="bench-row bench-own"><span>Fixed</span><span class="bench-track"><span class="bench-bar" style="width:34.5%"></span></span><span>111 ms</span></div>
<div class="bench-row"><span>C</span><span class="bench-track"><span class="bench-bar" style="width:84.7%"></span></span><span>272 ms</span></div>
<div class="bench-row"><span>Rust</span><span class="bench-track"><span class="bench-bar" style="width:100.0%"></span></span><span>321 ms</span></div>
<div class="bench-row"><span>Goose</span><span class="bench-track"><span class="bench-bar" style="width:11.5%"></span></span><span>37 ms</span></div>
<div class="bench-row"><span>Blood</span><span class="bench-track"><span class="bench-bar" style="width:42.4%"></span></span><span>136 ms</span></div>
<div class="bench-row"><span>Bend</span><span class="bench-track"><span class="bench-bar" style="width:34.2%"></span></span><span>110 ms</span></div>
<p class="bench-note">2.5&times; faster than C, 2.9&times; faster than Rust (CPU time, 1 core).</p>
</div>

<!-- /languages:hero-trees -->
<!-- languages:hero-decimal -->

<div class="bench bench-card">
<p class="bench-cat"><a href="benchmarks.html#compared-with-other-languages">Scalar &amp; text</a></p>
<p class="bench-title">Format and parse</p>
<div class="bench-row bench-own"><span>Fixed</span><span class="bench-track"><span class="bench-bar" style="width:54.9%"></span></span><span>162 ms</span></div>
<div class="bench-row"><span>C</span><span class="bench-track"><span class="bench-bar" style="width:84.1%"></span></span><span>248 ms</span></div>
<div class="bench-row"><span>Rust</span><span class="bench-track"><span class="bench-bar" style="width:100.0%"></span></span><span>295 ms</span></div>
<div class="bench-row"><span>Goose</span><span class="bench-track"><span class="bench-bar" style="width:45.8%"></span></span><span>135 ms</span></div>
<div class="bench-row"><span>Blood</span><span class="bench-track"><span class="bench-bar" style="width:40.4%"></span></span><span>119 ms</span></div>
<div class="bench-row"><span>Bend</span><span class="bench-track"><span class="bench-bar" style="width:49.2%"></span></span><span>145 ms</span></div>
<p class="bench-note">1.5&times; faster than C, 1.8&times; faster than Rust (CPU time, 1 core).</p>
</div>

<!-- /languages:hero-decimal -->
<div class="bench bench-card">
<p class="bench-cat"><a href="benchmarks.html#imaging-kernels">Arrays</a></p>
<p class="bench-title"><code>filter_chain</code> (CPU cycles vs C)</p>
<div class="bench-row bench-own"><span>Fixed</span><span class="bench-track"><span class="bench-bar" style="width:85.0%"></span></span><span>0.85&times; C</span></div>
<div class="bench-row"><span>C</span><span class="bench-track"><span class="bench-bar" style="width:100.0%"></span></span><span>1.00&times; C</span></div>
<p class="bench-note">15% faster than C with proved bounds; <code>octree_cast</code> hits 11.8&times; automatic speedup on 16 threads.</p>
</div>
<div class="bench bench-card">
<p class="bench-cat"><a href="benchmarks.html#runtime-baseline">Generic calls</a></p>
<p class="bench-title"><code>generic_chain</code> (CPU cycles vs C)</p>
<div class="bench-row bench-own"><span>Fixed</span><span class="bench-track"><span class="bench-bar" style="width:84.0%"></span></span><span>0.84&times; C</span></div>
<div class="bench-row"><span>C</span><span class="bench-track"><span class="bench-bar" style="width:100.0%"></span></span><span>1.00&times; C</span></div>
<p class="bench-note">16% faster than C (0.82&times; instructions) with specialized capabilities and zero vtables.</p>
</div>
<div class="bench bench-card">
<p class="bench-cat"><a href="benchmarks.html#runtime-baseline">Fusion</a></p>
<p class="bench-title"><code>records</code> (CPU cycles vs C)</p>
<div class="bench-row bench-own"><span>Fixed</span><span class="bench-track"><span class="bench-bar" style="width:92.0%"></span></span><span>0.92&times; C</span></div>
<div class="bench-row"><span>C</span><span class="bench-track"><span class="bench-bar" style="width:100.0%"></span></span><span>1.00&times; C</span></div>
<p class="bench-note">8% faster than C with 7 heap allocations in all via flat values and fold fusion.</p>
</div>
<!-- languages:hero-compiler -->

<div class="bench bench-card">
<p class="bench-cat"><a href="benchmarks.html#compared-with-other-languages">Compiler</a></p>
<p class="bench-title">Average compile time</p>
<div class="bench-row bench-own"><span>Fixed</span><span class="bench-track"><span class="bench-bar" style="width:57.0%"></span></span><span>1464 ms</span></div>
<div class="bench-row"><span>C</span><span class="bench-track"><span class="bench-bar" style="width:4.2%"></span></span><span>108 ms</span></div>
<div class="bench-row"><span>Rust</span><span class="bench-track"><span class="bench-bar" style="width:9.3%"></span></span><span>238 ms</span></div>
<div class="bench-row"><span>Goose</span><span class="bench-track"><span class="bench-bar" style="width:5.5%"></span></span><span>141 ms</span></div>
<div class="bench-row"><span>Blood</span><span class="bench-track"><span class="bench-bar" style="width:100.0%"></span></span><span>2569 ms</span></div>
<div class="bench-row"><span>Bend</span><span class="bench-track"><span class="bench-bar" style="width:67.9%"></span></span><span>1745 ms</span></div>
<p class="bench-note">Mean release build time across kernels, search, trees &amp; queens (native <code>fixed ship</code>, proofs + LLVM -O2).</p>
</div>

<!-- /languages:hero-compiler -->
<div class="bench bench-card" style="grid-column: 1 / -1">
<p class="bench-cat"><a href="benchmarks.html#a-search-with-effects">A search with effects</a></p>
<p class="bench-title">Subset sum (effects in Fixed, direct calls elsewhere)</p>
<div class="bench-row bench-own"><span>Fixed</span><span class="bench-track"><span class="bench-bar" style="width:30.8%"></span></span><span>19.3 ms</span></div>
<div class="bench-row"><span>Rust</span><span class="bench-track"><span class="bench-bar" style="width:61.8%"></span></span><span>38.8 ms</span></div>
<div class="bench-row"><span>Goose</span><span class="bench-track"><span class="bench-bar" style="width:35.7%"></span></span><span>22.4 ms</span></div>
<div class="bench-row"><span>Blood</span><span class="bench-track"><span class="bench-bar" style="width:55.6%"></span></span><span>34.9 ms</span></div>
<div class="bench-row"><span>Bend</span><span class="bench-track"><span class="bench-bar" style="width:100.0%"></span></span><span>62.8 ms</span></div>
<p class="bench-note">2.0&times; faster than Rust and 1.2&times; faster than Goose, with a handler that resumes each choice twice (hosted AMD EPYC 7763, 1 core).</p>
</div>
</div>

See [all benchmark suites](benchmarks.md) for every workload, memory
profile, multi-core scaling table, and how to reproduce them.

## Project status

Fixed is an active **pre-1.0 preview**. Prebuilt native compiler binaries are
available via [Getting started](getting-started.md), and every program in the
[Tour](tour.md) is automatically verified by the compiler test suite. Want to
help build the compiler or track what ships next? See
[Contributing](contributing.md), the
[implementation plan][plan], and the
[feature matrix](https://github.com/Constructive-Programming/fixed/blob/main/docs/feature-matrix.md).

## Go deeper

- [Getting started](getting-started.md): install via `curl` and compile Hello World in 60 seconds.
- [Playground](playground.md): run Fixed compiled to WebAssembly right in your browser.
- [Design Manifesto](manifesto.md): the principles behind capabilities, Quine's predicate functors, and zero-GC proofs.
- [Cookbook](cookbook/README.md): recipes for errors, recursion schemes, JSON, state machines, effects, and properties.
- [Compilation targets](compiler/compilation-targets.md), [Runtime and parallelism](compiler/runtime.md), and [Editor support](editors.md).
- [Lean proofs](proofs.md) of the memory model and parallel execution, plus [References](references/README.md) (starting with [Koka](https://koka-lang.github.io/koka/doc/index.html)).
- [Contributing](contributing.md) &amp; [Source on GitHub](https://github.com/Constructive-Programming/fixed).

## The specification

The language is specified in these documents, served straight from `spec/`:

- [Type system](type_system.md) &middot; [Syntax grammar (EBNF)](syntax_grammar.ebnf) &middot; [Effects](effects.md) &middot; [Pattern matching](pattern_matching.md)
- [Properties](properties.md) &middot; [Quantities (QTT)](quantities.md) &middot; [Memory management](memory_management.md) &middot; [Standard library](stdlib.md)
- [Compilation model](compilation_model.md) &middot; [Cost contracts](cost.md) *(planned)* &middot; [Reports](reports.md) &middot; [Diagnostics](diagnostics.md)

<script src="js/landing.js" defer></script>

[plan]: https://github.com/Constructive-Programming/fixed/blob/main/docs/plans/implementation-plan.md
