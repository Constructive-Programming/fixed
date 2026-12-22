import Fixed.Counting.Parse
import Fixed.Counting.Check

/- Small functions the checker accepts, and what it says of the same with a fault. `b` names a
   reference, `o` a scalar; `CountedCore.scala` describes the text. -/
namespace Fixed.Counting.Examples

/-- The problems of a program of `n` functions, `none` where it cannot be read. -/
def problems (n : Nat) (fns : String) : Option (List String) :=
  (Parse.read s!"program p 0 {n} {fns}").toOption.map fun ps => ps.toList.flatMap program

-- `P(x, x)`: one `dup`.
#guard problems 1 "fn f 1 bx 0 D bx L by k 0 2 bx bx R by" = some []
#guard problems 1 "fn f 1 bx 0 L by k 0 2 bx bx R by" = some ["f: bx is stored, but it is not owned"]
#guard problems 1 "fn f 1 bx 0 D bx D bx L by k 0 2 bx bx R by" = some ["f: ends still owning [bx]"]

-- The field of a cell that ends here: duplicated before, or moved out by the mask.
#guard problems 1 "fn f 1 bx 0 L bt g bx 1 D bt X bx R bt" = some []
#guard problems 1 "fn f 1 bx 0 L bt g bx 1 X bx D bt R bt" =
  some ["f: bt is duplicated after its last reference is gone"]
#guard problems 1 "fn f 1 bx 0 L bt g bx 1 L oe r fx_drop_moved 0 0 2 1 bx R bt" = some []
#guard problems 1 "fn f 1 bx 0 L bt g bx 1 L oe r fx_drop_moved 0 0 1 1 bx R bt" =
  some ["f: field 0 of bx moved out, but not read"]

-- A reuse token is used on every path, or dropped.
#guard problems 1 "fn f 2 bx 0 oc 0 L bk r fx_reuse 0 0 0 1 bx L br i oc L by u bk 1 _ R by X bk R _ R br" = some []
#guard problems 1 "fn f 2 bx 0 oc 0 L bk r fx_reuse 0 0 0 1 bx L br i oc L by u bk 1 _ R by R _ R br" =
  some ["f: branches of br leave bk owned differently"]

/-- `made` may abort, and then returns no reference. -/
def made := "fn made 0 L oa p 1 0 L ot r fx_aborting 0 0 0 0 L br i ot R _ L bc k 0 1 _ R bc R br "

/-- Its caller tests for the abort twice, and `last` is what it does where there was none. -/
def caller (last : String) :=
  "fn caller 0 L bv c made 0 L ot r fx_aborting 0 0 0 0 L ou i ot R _ R _ " ++
    s!"L ow r fx_aborting 0 0 0 0 L ox i ow R _ {last} R ox"

#guard problems 2 (made ++ caller "X bv R _") = some []
#guard problems 2 (made ++ caller "R _") = some ["caller: ends still owning [bv]"]
#guard problems 2 (made ++ "fn caller 0 L bv c made 0 L by k 0 1 bv R by") =
  some ["caller: a cell is made while an abort may be pending"]

/-- A cell `bx` with a hole, whose address is `hx`. -/
def holed := "L bm r fx_hole 0 0 0 0 L bx k 0 1 bm L hx h bx 0 "

#guard problems 1 s!"fn f 1 bv 0 {holed} L ou f hx bv R bx" = some []

-- Faults the random programs of `CountingRuns.lean` found this checker missing. A hole left open in a branch,
-- or on one side of it.
#guard problems 1 s!"fn f 1 oc 0 L br i oc {holed} R bx R _ R br" = some ["f: bx is a branch's result with an unfilled hole"]
#guard problems 1 s!"fn f 1 oc 0 {holed} L by i oc L ou f hx _ R _ R _ R bx" =
  some ["f: branches of by leave a hole unfilled"]
-- The open slot read, or the cell given to code that may read it.
#guard problems 1 s!"fn f 1 bv 0 {holed} L oy g bx 0 L ou f hx bv R bx" = some ["f: bx is read with an unfilled hole"]
#guard problems 2 s!"fn g 1 by 1 R _ fn f 1 bv 0 {holed} L bz c g 1 bx X bz L ou f hx bv R bx" =
  some ["f: bx is passed to g with an unfilled hole"]
-- A cell that ends up holding itself.
#guard problems 1 s!"fn f 0 {holed} L ou f hx bx R _" = some ["f: bx is filled into itself"]
#guard problems 1 s!"fn f 0 {holed} D bx L ou f hx bx R bx" = some ["f: bx is duplicated with an unfilled hole"]
#guard problems 1 "fn f 2 bv 0 oc 0 L bx k 0 1 _ L by i oc D bx R bx R _ L hx h bx 0 L ou f hx by R bx" =
  some ["f: slot 0 of bx is no hole"]
#guard problems 1 "fn f 1 bv 0 L bx k 1 1 _ L hx h bx 0 L ou f hx bv R bx" = some ["f: slot 0 of bx is no hole"]

/-- `g` may abort before it fills the hole. -/
def filler := "fn g 2 bx 1 hx 0 L oa p 1 0 L ot r fx_aborting 0 0 0 0 L bz i ot R _ L ou f hx _ R _ R bz "

#guard problems 2 s!"{filler} fn f 0 {holed} L bz c g 2 bx hx X bx R bz" = some []
#guard problems 2 s!"{filler} fn f 0 {holed} L bz c g 2 bx hx D bx X bx X bx R bz" =
  some ["f: bx is duplicated with an unfilled hole"]
#guard problems 3 (s!"{filler} fn h 1 bx 1 R _ fn f 0 {holed} L bz c g 2 bx hx " ++
    "L ou r fx_abort_suspend 0 0 0 0 L by c h 1 bx L ow r fx_abort_resume 0 0 0 0 X bx R bz") =
  some ["f: bx is passed to h with an unfilled hole"]
-- The hole of a call that aborted, with its handler going on to use the cell.
#guard problems 2 (s!"{filler} fn f 0 {holed} L bz t g 2 bx hx " ++
    "L ot r fx_abort_catch 0 0 0 0 L br i ot R bx X bx R _ R br") =
  some ["f: bx is a branch's result with an unfilled hole"]

end Fixed.Counting.Examples
