{%
laika.excludeFromNavigation = false
%}

# Design Manifesto

> Just as Quine showed that logic does not need bound variables,
> Fixed shows that programming does not need bound data types.

This page says what Fixed is for, which decisions follow from that, and what
each of them costs. The [tour](tour.md) shows the language as it runs today.
Here we describe the aim, and we say where the compiler has not reached it
yet. The rules themselves are in the [specification](type_system.md).

## What we are aiming for

1. **Say what a value can do, not what it is.** The program names
   capabilities. The compiler chooses how to represent your intentions.
   Layouts, ownership, borrowing, and threads are the compiler's work.
2. **Avoid the boilerplate.** The compiler is responsible for the bookkeeping,
   and for everything that can be derived from the structure of your data.
3. **Proved pragmatically.** Our prover guides performance as much as it guides
   correctness. A check that cannot fail should leave no trace, and a check that
   can fail should be visible in the type. We may choose to restrict the
   language so that the compiler and prover can make better decisions instead.
4. **General purpose, at its best in huge codebases.** Packages compile once,
   and code that asks only for capabilities does not change when a
   representation does. The programs should still compete cycle for cycle with
   those of systems programming languages. The [benchmarks](benchmarks.md) show
   where they do today, and where they do not.
5. **Agents at the forefront.** An agent reads the output that you read.

## Capabilities come before data

Most functional languages ask you to choose `List`, `Vec` or `Either` early.
Later the choice does not compose, or is slow, and to change it is to rewrite.
John De Goes called for the
["Death of Data"](https://degoes.net/articles/kill-data): ask for the
operations you need. W. V. O. Quine had shown the same for logic. His
[predicate functors](https://en.wikipedia.org/wiki/Predicate_functor_logic)
need no names for variables, only a few ways to combine predicates.

A capability is such a predicate over types, and Quine's operations are how
capabilities combine:

| Quine | Fixed |
|---|---|
| Cropping: hide a variable | return `is Sequencing`, and name no type |
| Padding: add a variable that says nothing | a phantom type parameter |
| Permutation: change the order | `A + B` is `B + A` |
| Reflection: make two variables one | `N is Numeric` used for two parameters |
| Composition: join predicates | `extends`, and `+` in a bound |

This is the tagless final encoding, used for a whole language: a program is
written against interfaces, and the compiler is the interpreter that gives
them a meaning.

`data` stays, for the case where the shape is the point: a closed set of
variants that you want to match on. It declares variants and fields, never a
layout.

More: [Capabilities, not data](cookbook/capabilities-not-data.md).

## Decide late, compile early

The more capabilities you ask for, the fewer representations are left. Ask for
`Folding`, and anything will do. Ask for `RandomAccess` and `Sized`, and it
should be an array. You steer performance by saying what you need.

But who chooses? The package that declares an abstract type cannot know how
the rest of the program uses it. To compile the whole program at once would
answer that, and we rejected it, because it does not scale. So a package is
compiled **once**, to code that works for every representation. The choice is
made when the application is linked, and written to a lock file that you can
read, review and pin. A choice that changes recompiles nothing.

*Today* the compiler chooses while it lowers source code, and in part when it
links packages. The full choice across compiled packages is not built.

More: [Application link](compilation_model.md).

## A choice must not change the answer

If the compiler may choose, its choices must be invisible to the program. Many
smaller rules follow from this one:

- `show`, `==` and `clone` need a bound. A default `show` for every type would
  print a list and an array differently, and a program could branch on it.
- `inspect` and `trace` print anything, and are no effect, because the program
  cannot read back what they print.
- Measurements may choose between alternatives that are all correct. Only what
  is proved, or what you explicitly assume, may remove a check.
- A program on sixteen threads gives the result of one thread, down to which
  failure is reported.
- Two ways to order the same type differ in results and not in speed. So the
  compiler never picks one: it stops and asks.

The last rule has a price. We do not require that a type satisfies a
capability in one way only, so you will sometimes have to say which way you
mean. (The syntax for it, `using`, is specified and not built.)

## Structure instead of recursion

Every function returns, unless its type says `with Diverge`. A type that hid a
possible endless loop would weaken every other promise it makes.

The compiler derives `fold`, `para` and `unfold` from the shape of your data.
A fold follows that shape, so it always ends. On a list it runs in bounded
stack and fuses with the code that builds the list, and the prover handles it
in one step. A recursive function has to earn each of these on its own.

So we steer you towards folds. A recursive function must be marked `rec fn`,
and the compiler warns about it. A future version may not allow recursion at
all.

Two cases stand in the way, because folds still express them poorly:

- two structures that shrink in turn, as when you merge two sorted lists;
- a walk by an integer that carries a proof, as when you follow the parent
  links of a tree stored in an array.

More: [Recursion schemes](cookbook/recursion-schemes.md).

## Every effect is in the type

Input, output, failure, division by zero and overflow are effects. A function
lists them, a handler takes them away, and there are no monads to stack.

- **Overflow is an effect too.** It neither wraps in silence nor stops the
  program behind your back. Where the prover shows that a result fits, the
  effect is gone. Where you want to wrap, you write `wrappingAdd`.
- **A handler resumes at most once.** Then an effect can compile to a call that
  returns or a jump out, and nothing that is owned gets owned twice.
- **A list of effects is an ordinary part of a type.** A function that takes a
  function performs what that one performs, so `map` needs no second version.

The price: a generic function over `Numeric` says `with Overflow` even when
you call it with floats, which cannot overflow. Its type must not depend on
who calls it.

*Today* handlers that abort, and handlers that resume as their last step, are
built. Handlers that keep a continuation are specified and not built.

More: [Effects and handlers](cookbook/effects-and-handlers.md).

## Prove it, or say that it is open

A law stands beside the code it is about, and the compiler tries to prove it on
every build. What it cannot decide is **open**: reported, counted, and used for
nothing.

- **A test is not a proof.** A search for counterexamples can break a law, but
  a thousand tries that find none give it no status. (The search, `fixed
  falsify`, is planned.)
- **An assumption is written down.** `assume prop` is your word, and the report
  says so. The compiler never assumes by itself.
- **A proof does not depend on the machine.** The prover's budget counts steps
  and not seconds, so a build cannot pass here and fail there.
- **What the prover should know is taught in Fixed.** You give it a fact by
  writing a law, not by changing the compiler.

We want routine arithmetic to need no help from you. For deeper laws, proofs
that you or an agent write are a proposal, and not decided.

More: [Properties](cookbook/properties.md).

## No mutation, no collector, no annotations

Values never change. That is what makes the rest possible: a value that nobody
else holds can be updated in place without anyone noticing, and one that is
shared can be read by many threads without a lock.

The compiler works out how often each binding is used, and who owns each value.
These are two questions: a name used once may still refer to a value that others
hold. Neither answer is written in your program, not even at the edge of a
package. There is no garbage collector. Memory is freed on a stack where
possible, and by reference counts where not.

When you depend on it, say so, and the compiler checks it or refuses. A `fip`
function that would allocate does not compile, and neither does a `par` call
that cannot be split.

More: [Memory management](memory_management.md).

## The package is the boundary

A package is compiled once, and its users link against it. Declarations are
private unless marked `pub`. How a function is called does not depend on its
body, so a new body does not break its callers. If your users know a value only
by its capability, you may change how it is stored.

Generic code always exists in one version that works for every type. Faster
copies for the types that matter come on top, within a budget. They change
the speed and never the layout or the result.

More: [Compilation model](compilation_model.md).

## Avoid the boilerplate

The compiler is responsible for the bookkeeping, and for everything that can be
derived from the structure of your data. You write only what it cannot know.

- **Bookkeeping is inferred.** Your program does not say how a value is laid
  out, who owns it, or when its memory is freed.
- **Structure is derived.** Declare the shape of a type, and you get the
  functions that build it, take it apart and change its elements (`unfold`,
  `fold`, `para` and `map`), as well as `==`, `compare` and `show`.
- **You can add derivations of your own.** Write a member once over the fields
  of a type, such as a printer or a hash. Each data type whose fields have it
  can then have it too.

What cannot be derived is an ordinary function that you can read. The standard
library follows the same order: derive a member, else write it in Fixed, and
use the runtime only for what Fixed cannot say. Syntax macros are not ruled
out, but they come after everything that can be done without them.

More: [Derivations over the
fields](cookbook/recursion-schemes.md#derivations-over-the-fields).

## The compiler is a partner

Each error has a code, a place and, where we have one, a fix you can paste.
Where there are several good answers, the compiler shows them and stops. It
suggests, and you decide.

It also accounts for its own work: what it allocated, copied or ran on several
threads, which effects it could drop, and how many states a type has. These
reports exist as text and as JSON, and each class of error has its own exit
code. A person at a terminal and an agent in a loop use the same interface.

The language stays small for the same reason. Everything is an expression.
There are no statements, no semicolons, no references and no layouts.

## What we leave out on purpose

- **Mutable state and references.** Reuse in place is an optimization with a
  contract, not a feature you program with.
- **Layouts in the source.** You ask for capabilities, and check the report.
- **Compiling the whole program at once.**
- **A built-in scheduler, `async` and `await`.** Tasks and channels are to be
  effects, with handlers written in Fixed. They need the handlers that are not
  built yet.
- **Compiler plug-ins.** Tools read the interfaces and the reports.
- **Guessing.** Where two readings give different results, we stop.

## How we decide

- **The specification leads.** It defines the language, and the compiler builds
  the parts it has reached.
- **Decisions are recorded with what they rejected.** The
  [decision records](https://github.com/Constructive-Programming/fixed/blob/main/docs/decisions/README.md)
  keep the alternatives, so a choice can be questioned later.
- **Measurements may overturn a decision.** We once stored every value wider
  than 64 bits behind a pointer. An MRI reconstruction showed the cost, and we
  reversed it: 6,355 million cycles became 2,621.
- **We prove the model and test the compiler.** [Lean proofs](proofs.md) cover
  small models of memory, lanes and layouts. They say nothing about the
  compiler's own code, and we do not claim that they do.

## Where the aim is ahead of the compiler

These are decided, and not built or only in part:

- choosing a representation across packages that are already compiled;
- handlers that keep a continuation;
- `using`, to choose between two ways to satisfy a capability;
- `fixed falsify`, `fixed test`, `fixed bench` and `fixed release`;
- contracts on cost, by which a capability can promise a constant-time `get`.

The [implementation plan](https://github.com/Constructive-Programming/fixed/blob/main/docs/plans/implementation-plan.md)
follows each of them.

## References and Inspirations

Fixed takes ideas from other languages, and owes a debt to each:

- [Koka](https://koka-lang.github.io/koka/doc/index.html): effects compiled by
  evidence passing, precise reference counts, and reuse in place. It is the
  base that Fixed builds on.
- [Idris 2](https://www.idris-lang.org/): quantities, from Quantitative Type
  Theory.
- [Goose](https://github.com/aardappel/goose): data stacks, which free memory
  without counting.
- [Neut](https://vekatze.github.io/neut/): generic code that learns the size of
  a type at run time.
- [Bend](https://github.com/bendlang/bend): work split near the root of a tree
  until every core is busy, and plain sequential code in the leaves.
- [ParLang](https://github.com/vansweej/parlang): closures treated as data, so
  that a call becomes a choice between known functions.

The [bibliography](references/bibliography.md) names the papers behind these
and other ideas, and says what Fixed takes from each.
