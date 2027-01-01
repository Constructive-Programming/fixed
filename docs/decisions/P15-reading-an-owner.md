# P15 — To read a resource is an effect

**Status:** Built on 2027-01-01, for resources of a known type and then for generic code (§5). The owner decided the
direction, accepted the program that it refuses (§4), and asked for the same rule in generic code.
**Specified in:** `spec/quantities.md` Rule Q7.6, `spec/effects.md` Rule E8.8.

## 1. Problem

A closure may read a resource, as `() -> h.n` does, and is a value like any other. It must not be called after `h` is
released. The compiler looked for the ways in which such a closure can leave: as a result, inside a data value, in the
payload of an abort. Each way was a case of its own in the ownership analysis, and each was found by a program that read a
released resource. One was still open: a closure given to an operation that resumes, whose handler keeps it.

```
fn kept() -> () -> u64 with Console =
    let f = handle work():
        Ask.ask(g) =>
            let _ = resume(())
            g                       // reads `h` of `work` after its release
```

## 2. Decided: one rule

**To read an owner is an effect, which the row of the closure names.** The type of `() -> h.n` is `() -> u64 with h`,
where `h` is the variable and not its type. [P12](P12-effect-rows.md) made a row an ordinary part of a type, so this entry
goes wherever the closure goes: into the type of a list, a stream, a payload or the instance of an effect. Two checks are
left, and neither has to know how the closure got there:

1. No type may name an owner that is not in scope (`E085`).
2. To perform a row uses each owner in it, so that owner has to be there (`E072`).

A program cannot write such an entry, and sees it only in an error. Nothing handles it, no evidence is passed for it, and
it is gone before code is made.

## 3. How it is built

- `typer/OwnerReads.scala` adds the entry where a name is used whose type carries an obligation, takes it out of the row of
  the function that binds the owner, and erases all of them after the ownership analysis.
- The ownership analysis asks the two questions at each expression (`WalkMoves.scoped`, `readBy`).
- A read runs nothing, as `Rounding` does not. So one function (`SymbolTable.silent`) tells the checks that ask whether a
  function is pure to pass over both.
- Where the type of an owner is not known at the place that reads it, the entry cannot be added. Such a program is refused
  (`E085`), with the advice to write the type.

## 4. What it refuses that was accepted

A field `f: () -> u64` has no effects, so it takes no closure that reads a resource, also where both stay in one function:

```
data Box:
    Box(f: () -> u64)

fn local() -> u64 with Console =
    let h = H.H(3)
    Box.Box(() -> h.n).f()          // E085
```

It is the rule for every other effect. `data Box of E: Box(f: () -> u64 with E)` takes the closure, and so do lists, tuples
and the streams of `std.stream`.

## 5. Generic code

Inside `fn later(x: T is Num) -> …`, `x` may or may not be a resource. The row of `() -> x.num` names `x` all the same.
The two checks are those of §2, but where one fails, the function is right and takes no resource for `x`: a call with one
is the error (`E072`, or `E085` where the closure reads no parameter of the function, but one of a lambda in it). A call
with a number is fine.

So a row that has no place for the read of such a value does not make two types differ. The entry is dropped and its owner
noted (`Unifier.lost`), and the ownership analysis reads the notes. This replaces the analysis that followed closures
through expressions (`qtt/Keeping.scala`), and closes the way out that it did not see, a resuming operation whose handler
keeps the closure. §4 holds here too: a function that puts such a closure in a field `f: () -> u64` takes no resource.

Each generic function now has such entries, also those of the prelude. The emitted code is the same, and so is the
time of a compile, within the 3 % by which two runs differ.

In a default body of a capability, `Self` is any type that satisfies it, so `self` is such a value too. A body
`fn late -> (() -> u64) = () -> self.val` takes no resource: a call on one is `E072`, and so is a call that gives one to a
function that calls `late` on a value of a type parameter. A resource that needs the member writes its own body.
