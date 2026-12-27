# P12 — A row of effects is an ordinary part of a type

**Status:** Built on 2026-12-27. The owner decided the direction, §2, and that it replaces P6 D14. Sections 3 to 5 are the
author's design.
**Specified in:** `spec/effects.md` Rules E4.4, E5.5.a, E7.8 and E8.5 to E8.7 (E5.5.b is removed), `spec/type_system.md`
Rule 5.1.1, `spec/compilation_model.md` Rule CM4.3, `spec/quantities.md` Rule Q5.13.a.1, `spec/reports.md` (`E085`).

## 1. Problem

The effects of a function are part of its type, but the compiler compares them only where a function is passed
directly. The row also decides which hidden arguments a function takes. So two types that the typer takes as equal are
called in different ways, and an accepted program can fail with a segmentation fault. With `effect Ask: fn ask() -> u64`:

| Program | Before |
|---|---|
| A function without effects in a list literal, expected `List of ((u64) -> u64 with Ask)` | crashes |
| A function with `Ask` in a list, expected `List of ((u64) -> u64)` | crashes |
| `List of ((u64) -> u64 with E)`, `E` a row variable, given functions with `Ask` | crashes |
| `twice(g: (u64) -> u64) -> u64` passed where `((u64) -> u64 with Ask) -> u64 with Ask` is expected | crashes |
| `ap(g: (u64) -> u64 with E) -> u64 with E` passed there | the compiler stops with an exception |
| A list of functions with `Fail` passed as `List of ((u64) -> u64)`, with no handler and no `Fail` in any row | accepted, crashes |

## 2. Decided: one rule

**A function type without a `with` clause in a parameter has an unnamed row variable, which the row of the function
includes.** `fn twice(g: (u64) -> u64) -> u64` is `fn twice(g: (u64) -> u64 with E) -> u64 with E`, as `x: is Show` in
a parameter is an unnamed type parameter (`spec/type_system.md` Rule 5.1.1). Rule E5.5.a describes such a type this way
already; the compiler treated it as a case of its own. Consequences:

1. Rows are compared wherever function types are compared, inside other types too. A row with fewer effects fits where
   more are allowed (Rule E4.4), and in the other direction for what a function takes.
2. Every function value is called in the same way, whatever its row. None is wrapped or copied when it meets another type.
3. An effect never leaves a type, so a function that is kept after its handler ended cannot be called without another.
   Captured evidence (Rule E7.8), the wrappers and the confinement check (Rule E5.5.b, `E085`) are not needed.
4. A function type in a field or a result has no caller to give the row. Without `with` it has no effects there.

It replaces P6 D14, by which a function captures its evidence so that functions that take functions pass none.

## 3. How evidence reaches a function value

A hidden argument on each call would change every generated member and every call from the runtime. Instead each thread
has one register, the **current evidence**: a chain of entries (effect instance and operation, clause, next entry).

- A caller sets it when the row of the called function value, or the solution of a row variable of the called function,
  has an operation that resumes. It restores the register when the call returns. Failures return through the call, so
  they restore it too.
- Every other call leaves it alone. A function without effects does not read it. `fold`, `map` and the other generated
  members pass it on by doing nothing, and code without such effects is compiled as before.
- A function value with such an effect reads its entries when it starts, by key, and holds them as a function that is
  called by name holds its evidence parameters now.
- An entry lives until the call it was set for returns, so it needs no reference count.

**A handler never serves an effect of a row variable by accident.** A function that handles `Ask` and calls its
parameter `g` of row `E` sets the register to the evidence of `E`, which is what it held when the function started,
without the entry of its own handler. Entries that one call sets form a group. The evidence of the row variable in a
function value of row `Ask + E` is the chain after the group in which `Ask` was found.

A function value whose own row is only a row variable, passed where the row names an effect besides (`Log + E`), cannot
tell that the entry of `Log` is not for it, where the row variable stands for `Log` as well. Where the value is at hand it
gets a closure that sets the register for it. Inside another type there is no value to give one to, and the call is refused
(Rule E8.7).

**Lanes.** A lane starts without current handlers. A row variable may stand in the row of a lane. The backend judges it
where the functions are known: one that performs an operation that resumes calls `fx_ev_get`, which no lane may (`E113`).

## 4. Built

1. The register: `fixed_rt.c` and `fixed_rt_gpu.cpp` (`fx_ev_*`), `backend/LowerEvidence.scala`, and
   `backend/CurrentHandlers.scala`, which restores it after an abort.
2. The unnamed row variable and the comparison of rows: `typer/Rows.scala`, `Effects.meet` and `Unifier.unifyRows`. One
   function has one such variable.
3. Captures, wrappers, `typer/Confinement.scala` and its use of `E085` are removed. `E085` stays for a closure that keeps a
   borrowed resource (`spec/quantities.md` Rule Q7.6).

**Measured.** The 31 programs of `bench/` compile to the same bytes as before. None has an effect that resumes in a function
value. `bench/runtime/closures.fixed` had to write `with Overflow` in the type of its list.

**What a program has to write now.** A function that is stored or returned has its effects in its type:
`-> (A -> C with E)` for `compose`, `Task(run: () -> () with Async)` for a field. A parameter without `with` cannot be
stored or returned; it needs a row with a name. Each program of §1 is a test (`FunctionRowSuite`, `FunctionRowRunSuite`).

## 5. Open

- **A parameter without effects.** No clause says it, since an omitted `with` in a parameter now means "any" (`spec/effects.md`
  OQ-E13). An explicit empty row would say it.
- **A row variable of a data type** (`spec/effects.md` OQ-E8). It is easier now, since no value changes its form.
- **An abort that belongs to an outer handler.** A function that handles `Fail of String` and calls a parameter that performs
  the caller's `Fail of String` handles that failure too. It did so before. Aborts have no entry, so the register does not
  help (`spec/effects.md` Rule E7.8, "Aborts").
