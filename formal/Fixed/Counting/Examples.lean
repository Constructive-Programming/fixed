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

end Fixed.Counting.Examples
