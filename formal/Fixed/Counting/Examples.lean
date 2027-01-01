import Fixed.Counting.Parse
import Fixed.Counting.Check
import Fixed.Counting.Run

/- Small functions the checker accepts, and what it says of the same with a fault. `b` names a
   reference, `o` a scalar; `CountedCore.scala` describes the text. -/
namespace Fixed.Counting.Examples

/-- A program of `n` functions, `none` where it cannot be read. -/
def parsed (n : Nat) (fns : String) : Option Program := (Parse.read s!"program p 0 {n} {fns}").toOption.bind (·[0]?)

def problems (n : Nat) (fns : String) : Option (List String) := (parsed n fns).map program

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

-- A cell of the frame that borrows a counted value (`b`, Rule MM4.2, case 1): no `dup` for it, and the owner drops it after
-- the last use of the cell.
#guard problems 1 "fn f 1 bx 0 L bc b 1 2 bx _ L bt g bc 0 L oe r fx_print 0 1 0 1 bt X bx R _" = some []
#guard problems 1 "fn f 1 bx 1 L bc b 1 1 bx L bt g bc 0 L oe r fx_print 0 1 0 1 bt R _" = some []

-- The owner dropped too early: neither the cell nor what was read out of it is there to use.
#guard problems 1 "fn f 1 bx 0 L bc b 1 2 bx _ X bx L bt g bc 0 L oe r fx_print 0 1 0 1 bt R _" =
  some ["f: bc is read after its last reference is gone"]
#guard problems 1 "fn f 1 bx 0 L bc b 1 2 bx _ L bt g bc 0 X bx L oe r fx_print 0 1 0 1 bt R _" =
  some ["f: bt is lent to fx_print after its last reference is gone"]
-- On one path only.
#guard problems 1 "fn f 2 bx 0 oc 0 L bc b 1 1 bx L oi i oc X bx R _ L oe r fx_print 0 1 0 1 bc X bx R _ L oe r fx_print 0 1 0 1 bc R _" =
  some ["f: bc is lent to fx_print after its last reference is gone"]
-- Given to a call that takes it over.
#guard problems 2 "fn end 1 bx 0 X bx R _ fn f 1 bx 0 L bc b 1 1 bx L oe c end 1 bx L ou r fx_print 0 1 0 1 bc R _" =
  some ["f: bc is lent to fx_print after its last reference is gone"]
-- One of two owners.
#guard problems 1 "fn f 2 bx 0 by 0 L bc b 3 2 bx by X by L oe r fx_print 0 1 0 1 bc X bx R _" =
  some ["f: bc is lent to fx_print after its last reference is gone"]
-- A cell that borrows a cell that borrows.
#guard problems 1 "fn f 1 bx 0 L bc b 1 1 bx L bd b 1 1 bc L oe r fx_print 0 1 0 1 bd X bx R _" = some []
#guard problems 1 "fn f 1 bx 0 L bc b 1 1 bx L bd b 1 1 bc X bx L oe r fx_print 0 1 0 1 bd R _" =
  some ["f: bd is lent to fx_print after its last reference is gone"]

-- It does not escape: not as a result, nor in another cell, nor to a call that takes it over or to code that is not known.
#guard problems 1 "fn f 1 bx 1 L bc b 1 1 bx R bc" = some ["f: returns bc, a cell of the frame that ends"]
#guard problems 1 "fn f 1 bx 1 L bc b 1 1 bx L bt g bc 0 R bt" = some ["f: returns bt, a cell of the frame that ends"]
#guard problems 1 "fn f 1 bx 1 L bc b 1 1 bx L bt g bc 0 D bt R _" =
  some ["f: bt is duplicated, but it is, or is in, a cell that borrows"]
#guard problems 1 "fn f 1 bx 1 L bc b 1 1 bx L bd k 0 1 bc X bd R _" =
  some ["f: bc, which borrows, is stored in a cell that does not borrow it"]
#guard problems 1 "fn f 1 bx 1 L bc b 1 1 bx L bd k 1 1 bc R _" = some ["f: bc, which borrows, is stored in a cell that does not borrow it"]
#guard problems 2 "fn end 1 bx 0 X bx R _ fn f 1 bx 1 L bc b 1 1 bx L oe c end 1 bc R _" =
  some ["f: bc is passed to end, but it is not owned"]
#guard problems 1 "fn f 2 bx 1 bg 0 L bc b 1 1 bx L oe v 2 bg bc R _" = some ["f: bc, which may be on a frame, is passed to unknown code"]
-- Nor to the next step of a loop, whose frame is another one.
#guard problems 1 "fn f 1 bx 1 L bc b 1 1 bx L ou c f 1 bc R ou" =
  some ["f: an argument for bx is a cell of the frame that ends"]

-- A function that borrows its parameter reads the cell, and keeps nothing of it.
#guard problems 2 "fn g 1 bp 1 L bt g bp 0 L oe r fx_print 0 1 0 1 bt R _ fn f 1 bx 0 L bc b 1 1 bx L oe c g 1 bc X bx R _" = some []
#guard problems 2 "fn g 1 bp 1 D bp X bp R _ fn f 1 bx 0 L bc b 1 1 bx L oe c g 1 bc X bx R _" =
  some ["g: bp is duplicated, but it is, or is in, a cell that borrows"]

-- It is not taken apart, as it owns nothing.
#guard problems 1 "fn f 1 bx 1 L bc b 1 1 bx L bt g bc 0 L oe r fx_drop_moved 0 0 1 1 bc X bt R _" =
  some ["f: bc is taken apart, but it borrows"]

-- A counted value that is not marked as lent is no field of a frame cell.
#guard problems 1 "fn f 1 bx 0 L bc k 1 1 bx R _" = some ["f: bx, a counted reference, is stored in a cell that may be on a frame"]
#guard problems 1 "fn f 2 bx 0 by 0 L bc b 1 2 bx by X bx R _" =
  some ["f: by, a counted reference, is stored in a cell that may be on a frame"]

-- A reuse token is used on every path, or dropped.
#guard problems 1 "fn f 2 bx 0 oc 0 L bk r fx_reuse 0 0 0 1 bx L br i oc L by u bk 1 _ R by X bk R _ R br" = some []
#guard problems 1 "fn f 2 bx 0 oc 0 L bk r fx_reuse 0 0 0 1 bx L br i oc L by u bk 1 _ R by R _ R br" =
  some ["f: branches of br leave bk owned differently"]

/-- The first field of what it borrows, or nothing at all. -/
def lentPart := "fl part 2 bx 1 oc 0 L br i oc L bt g bx 0 R bt L oe P R oe R br "

-- A lent result is read where what it is a part of lives, and has no reference that a caller could give up.
#guard problems 2 (lentPart ++ "fn f 2 bx 0 oc 0 L by c part 2 bx oc L oe r fx_print 0 1 0 1 by X bx R _") = some []
#guard problems 2 (lentPart ++ "fn f 2 bx 0 oc 0 L by c part 2 bx oc D by X bx R by") = some []
#guard problems 2 (lentPart ++ "fn f 2 bx 0 oc 0 L by c part 2 bx oc X bx L oe r fx_print 0 1 0 1 by R _") =
  some ["f: by is lent to fx_print after its last reference is gone"]
#guard problems 2 (lentPart ++ "fn f 2 bx 0 oc 0 L by c part 2 bx oc X by X bx R _") =
  some ["f: by is dropped, but it is not owned"]
#guard problems 2 (lentPart ++ "fn f 2 bx 1 oc 0 L by c part 2 bx oc R by") = some ["f: by is returned, but it is not owned"]
#guard problems 2 (lentPart ++ "fl f 2 bx 1 oc 0 L by c part 2 bx oc R by") = some []

-- Where it aborts, it gives nothing.
#guard problems 1 "fl f 2 bx 1 oc 0 L br i oc L bt g bx 0 R bt L oa r fx_abort_arith 1 0 0 0 R _ R br" = some []

-- What a function lends is a part of what it borrows, and it owns nothing of it.
#guard problems 1 "fl f 1 bx 0 R bx" = some ["f: lends bx, which it does not borrow"]
#guard problems 1 "fl f 0 L bx k 0 1 _ R bx" = some ["f: lends bx, which is no part of what it borrows"]
#guard problems 1 "fl f 1 bx 1 L by g bx 0 D by R by" = some ["f: lends by, which is no part of what it borrows"]
#guard problems 1 "fl f 0 L bx k 0 0 R bx" = some []

/-- One of the two it borrows. -/
def lentEither := "fl either 3 bx 1 by 1 oc 0 L br i oc R bx R by R br "

-- The result is a part of either argument, so both have to live.
#guard problems 2 (lentEither ++ "fn f 2 bx 0 by 0 L bz c either 3 bx by _ L oe r fx_print 0 1 0 1 bz X bx X by R _") = some []
#guard problems 2 (lentEither ++ "fn f 2 bx 0 by 0 L bz c either 3 bx by _ X by L oe r fx_print 0 1 0 1 bz X bx R _") =
  some ["f: bz is lent to fx_print after its last reference is gone"]

-- A branch lends its result too, on all its paths or on none.
#guard problems 1 "fn f 2 bx 0 oc 0 L br i oc L bt g bx 0 R bt R \" L oe r fx_print 0 1 0 1 br X bx R _" = some []
#guard problems 1 "fn f 2 bx 0 oc 0 L br i oc L bt g bx 0 R bt L bs k 0 0 R bs L oe r fx_print 0 1 0 1 br X bx R _" = some []
#guard problems 1 "fn f 2 bx 0 oc 0 L br i oc L bt g bx 0 R bt R \" X bx L oe r fx_print 0 1 0 1 br R _" =
  some ["f: br is lent to fx_print after its last reference is gone"]
#guard problems 1 "fn f 2 bx 0 oc 0 L br i oc L bt g bx 0 R bt L bk k 0 1 _ R bk L oe r fx_print 0 1 0 1 br X bx R _" =
  some ["f: branches of br leave it owned differently"]

-- What is owned before the branch is lent where another branch asks for that, and handed over where all do.
#guard problems 1 "fn f 2 bx 0 oc 0 L br i oc R bx L bs k 0 0 R bs L oe r fx_print 0 1 0 1 br X bx R _" = some []
#guard problems 1 "fn f 2 bx 0 oc 0 L br i oc R bx X bx L bs k 0 0 R bs X br R _" = some []
#guard problems 1 "fn f 2 bx 0 oc 0 L br i oc R bx L bs k 0 0 R bs X br R _" =
  some ["f: br is dropped, but it is not owned"]
#guard problems 1 "fn f 2 bx 0 oc 0 L br i oc R bx X bx L bs k 0 0 R bs L oe r fx_print 0 1 0 1 br X bx R _" =
  some ["f: bx is dropped, but it is not owned"]

-- A part of a frame cell or of a counted one is not a frame cell's once a hole is filled.
#guard problems 1 "fn f 1 oc 0 L ba k 1 1 _ L bb k 0 1 _ L bm r fx_hole 0 0 0 0 L bx k 0 1 bm L hx h bx 0 L br i oc R bb R ba \
  L ou f hx _ X bx X bb X br R _" = some ["f: br is dropped, but it is not owned"]

/-- Two words lent as one: the first field of what it borrows, and a scalar. -/
def lentWords := "fl words 2 bx 1 oc 0 L bt g bx 0 L ww r fx_words_lent 0 3 0 2 bt oc R ww "

-- A word taken out of them has a reference only where one is made for it, and lives as long as what it is a part of.
#guard problems 2 (lentWords ++ "fn f 2 bx 0 oc 0 L ww c words 2 bx oc L by g ww 0 L oe r fx_print 0 1 0 1 by X bx R _") = some []
#guard problems 2 (lentWords ++ "fn f 2 bx 0 oc 0 L ww c words 2 bx oc L by g ww 0 D by X bx R by") = some []
#guard problems 2 (lentWords ++ "fn f 2 bx 0 oc 0 L ww c words 2 bx oc L by g ww 0 X bx L oe r fx_print 0 1 0 1 by R _") =
  some ["f: by is lent to fx_print after its last reference is gone"]
#guard problems 2 (lentWords ++ "fn f 2 bx 0 oc 0 L ww c words 2 bx oc X bx L by g ww 0 R _") =
  some ["f: ww is read after its last reference is gone"]
#guard problems 2 (lentWords ++ "fn f 2 bx 1 oc 0 L ww c words 2 bx oc R ww") = some ["f: ww is returned, but it is lent"]
#guard problems 2 (lentWords ++ "fl f 2 bx 1 oc 0 L ww c words 2 bx oc R ww") = some []
#guard problems 1 "fl f 1 bx 0 L ww r fx_words_lent 0 1 0 1 bx R ww" = some ["f: lends ww, which it does not borrow"]

-- A branch lends several words as it lends one.
#guard problems 1 "fn f 2 bx 0 oc 0 L wv i oc L bt g bx 0 L ww r fx_words_lent 0 1 0 1 bt R ww L wu r fx_words_lent 0 0 0 1 _ R wu \
  L by g wv 0 L oe r fx_print 0 1 0 1 by X bx R _" = some []
#guard problems 1 "fn f 2 bx 0 oc 0 L wv i oc L bt g bx 0 L ww r fx_words_lent 0 1 0 1 bt R ww L bk k 0 1 _ L wu r fx_words 0 0 0 1 bk R wu \
  L by g wv 0 L oe r fx_print 0 1 0 1 by X bx R _" = some ["f: branches of wv leave it owned differently"]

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

/-- Words of `from'` taken before the test: those of the call's result are zeros where it aborted. -/
def worded (from' : String) :=
  s!"fn f 1 oz 0 L ov c made 0 L bw r fx_word 0 0 0 2 {from'} _ L ot r fx_aborting 0 0 0 0 L ou i ot R _ X bw R _ R _"
#guard problems 2 (made ++ worded "ov") = some []
#guard problems 2 (made ++ worded "oz") = some ["f: fx_word makes a value while an abort may be pending"]

/-- Its caller takes the cell apart unless `test`, which a copy of the test for an abort is, says that there is none:
    then the word is one of zeros. -/
def unpacked (test : String) :=
  s!"fn f 1 oz 0 L bv c made 0 L oa r fx_aborting 0 0 0 0 L ob m oa L ww i oz X bv R _ L wu i {test} X bv R _ " ++
    "L bx g bv 0 D bx X bv L wv r fx_words 0 0 0 1 bx R wv R wu " ++
    "L bw r fx_word 0 0 0 2 ww _ L ot r fx_aborting 0 0 0 0 L ou i ot R _ X bw R _ R _"
#guard problems 2 (made ++ unpacked "ob") = some []
#guard problems 2 (made ++ unpacked "oz") = some ["f: fx_word makes a value while an abort may be pending"]

/-- A frame for a yield is made only where the program yields, and then no abort is pending. -/
def yielded (yes no : String) :=
  s!"fn f 0 L ov c made 0 L oy r fx_yielding 0 0 0 0 L oz i oy {yes} {no} R _"
/-- The frame, put as the continuation. -/
def frame := "L bk r fx_yield_take 0 0 0 0 L bf k 0 1 bk L ou r fx_yield_put 0 0 0 1 bf R _"
#guard problems 2 (made ++ yielded frame "R _") = some []
#guard problems 2 (made ++ yielded "R _" frame) = some ["f: fx_yield_take makes a value while an abort may be pending"]

/-- Code at another level of the handlers may abort. What `fx_ev_back` gives is released all the same. -/
def leveled (last : String) :=
  "fn f 1 oz 0 L bl r fx_ev_go 0 0 0 0 L bv c made 0 L bi r fx_ev_back 0 0 0 1 bl " ++
    s!"L ot r fx_aborting 0 0 0 0 L ou i ot {last} X bi X bv R _ R _"
#guard problems 2 (made ++ leveled "X bi R _") = some []
#guard problems 2 (made ++ leveled "R _") = some ["f: branches of ou leave bi owned differently"]

/-- A cell `bx` with a hole, whose address is `hx`. -/
def holed := "L bm r fx_hole 0 0 0 0 L bx k 0 1 bm L hx h bx 0 "

#guard problems 1 s!"fn f 1 bv 0 {holed} L ou f hx bv R bx" = some []

/-- An abort ends the cell at `place`, whose hole stays open where there is none, and `last` is what follows. -/
def ended (place : Nat) (last : String) :=
  s!"fn f 0 L bm r fx_hole 0 0 0 0 L bx k {place} 1 bm L hx h bx 0 L bv c made 0 L ot r fx_aborting 0 0 0 0 L ou i ot " ++
    "L bk r fx_abort_suspend 0 0 0 0 L be k 0 0 L oy f hx be L oz r fx_abort_resume 0 0 0 1 bk R _ R _ " ++
    s!"L ow r fx_aborting 0 0 0 0 L oa i ow {last} R _"
#guard problems 2 (made ++ ended 0 "X bx R _ L ob f hx bv X bx R _") = some []
#guard problems 2 (made ++ ended 1 "R _ X bv L bd k 0 0 L ob f hx bd R _") = some []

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

-- A cell with an open hole that a branch puts into one of its own, and that into one made before.
#guard problems 1 (s!"fn f 1 bv 0 {holed} L bn r fx_hole 0 0 0 0 L by k 0 1 bn L hy h by 0 " ++
    "L oi i _ L bw k 0 1 by L o1 f hx bw R _ L bw k 0 1 by L o2 f hx bw R _ L bz g bx 0 L oz f hy bv R bx") =
  some ["f: bx is read with an unfilled hole"]

/-! ## Frames and destinations

Whole programs, each with what the checker says of it and what stops a run of it: a fault here is seen by both. -/

/-- The problems of a program, and the first fault of its runs on the heap model. -/
def both (n : Nat) (fns : String) : Option (List String × Option String) :=
  (parsed n fns).map fun p => (program p, (Run.paths p 60).bad.map (·.1))

/-- A cell `bx` in `place` with a hole, whose address is `hx`. -/
def holedIn (place : Nat) := s!"L bm r fx_hole 0 0 0 0 L bx k {place} 1 bm L hx h bx 0 "

/-- A value `bv` of one field. -/
def value (place : Nat) := s!"L bc k 0 0 L bv k {place} 1 bc "

/-- A test for an abort, up to its branches: `br` is its result. -/
def test := "L ot r fx_aborting 0 0 0 0 L br i ot"
/-- The same for a handler, with `oi`. -/
def caught := "L ot r fx_abort_catch 0 0 0 0 L oi i ot"

/-- As `test`: where one was caught, another may be pending. -/
def again := "L os r fx_aborting 0 0 0 0 L oy i os"

/-- A frame cell `by` with a hole at `hy`. -/
def outer := "L bn r fx_hole 0 0 0 0 L by k 1 1 bn L hy h by 0"

/-- A call that may abort and make nothing. -/
def mayFail := s!"fn mk 0 L oa p 1 0 {test} R _ {value 0} R bv R br"

/-- A counted value `ba` that the frame cell `bl` borrows. -/
def loan := "L ba k 0 1 _ L bl b 1 1 ba "
/-- `x` is read. -/
def seen (x : String) := s!"L oe r fx_print 0 1 0 1 {x} "

-- A loan, and what a run does where its owner goes too early, by itself or in a call; a second reference to the cell that
-- borrows, here or in a function that it is lent to, does not keep what it borrows.
#guard both 1 s!"fn main 0 {loan} L bt g bl 0 {seen "bt"} X ba R _" = some ([], none)
#guard both 1 s!"fn main 0 {loan} L bt g bl 0 X ba {seen "bt"} R _" =
  some (["main: bt is lent to fx_print after its last reference is gone"], some "lends a freed cell")
#guard both 1 s!"fn main 0 {loan} D bl X ba L bt g bl 0 {seen "bt"} X bl R _" =
  some (["main: bl is duplicated, but it is, or is in, a cell that borrows"], some "lends a freed cell")
#guard both 2 s!"fn g 1 bp 1 D bp R bp fn main 0 {loan} L bq c g 1 bl X ba L bt g bq 0 {seen "bt"} X bq R _" =
  some (["g: bp is duplicated, but it is, or is in, a cell that borrows"], some "lends a freed cell")
-- The cell escapes as a result; and its loan moves out of it, or into a heap cell, though no reference was made for it.
#guard both 2 s!"fn g 1 ba 1 L bl b 1 1 ba R bl fn main 0 L ba k 0 1 _ L bq c g 1 ba {seen "bq"} X ba R _" =
  some (["g: returns bl, a cell of the frame that ends"], some "lends a freed cell")
#guard both 1 s!"fn main 0 {loan} L bt g bl 0 L oe r fx_drop_moved 0 0 1 1 bl X bt X ba R _" =
  some (["main: bl is taken apart, but it borrows"], some "moves out what a cell borrows")
#guard both 1 s!"fn main 0 {loan} L bt g bl 0 L bk k 0 1 bt X ba {seen "bk"} X bk R _" =
  some (["main: bt, which borrows, is stored in a cell that does not borrow it"], some "drops a reference nobody owns")
-- Several words lent as one borrow too: through a branch, and through a function that lends its result.
#guard both 2 ("fn g 1 ba 1 L bl b 1 1 ba L wv i _ L ww r fx_words_lent 0 1 0 1 bl R ww " ++
  "L wu r fx_words_lent 0 1 0 1 bl R wu L by g wv 0 D by R by fn main 0 L ba k 0 1 _ L bq c g 1 ba L bt g bq 0 X ba R _") =
  some (["g: by is duplicated, but it is, or is in, a cell that borrows"], some "reads a freed cell")
#guard both 2 ("fl idw 1 wp 1 R wp fn main 0 L ba k 0 1 _ L bl b 1 1 ba L ww r fx_words_lent 0 1 0 1 bl " ++
  "L wx c idw 1 ww L by g wx 0 X ba L oe r fx_print 0 1 0 1 by R _") =
  some (["main: by is lent to fx_print after its last reference is gone"], some "lends a cell whose loan has ended")
#guard both 2 ("fl idw 1 wp 1 R wp fn main 0 L ba k 0 1 _ L bl b 1 1 ba L ww r fx_words_lent 0 1 0 1 bl " ++
  "L wx c idw 1 ww L by g wx 0 L oe r fx_print 0 1 0 1 by X ba R _") =
  some ([], none)
-- A function that lends is called while its caller builds a list, on the heap or on its frame: the hole stays as it is.
def lends := "fn g 1 ba 1 L bl b 1 1 ba L oe r fx_print 0 1 0 1 bl R _ "
#guard both 2 s!"{lends}fn main 0 L ba k 0 1 _ L bn r fx_hole 0 0 0 0 L bx k 0 1 bn L hx h bx 0 L oa c g 1 ba L ou f hx _ X bx X ba R _" =
  some ([], none)
#guard both 2 s!"{lends}fn main 0 L ba k 0 1 _ L bn r fx_hole 0 0 0 0 L bx k 1 1 bn L hx h bx 0 L oa c g 1 ba L ou f hx _ X ba R _" =
  some ([], none)
-- The callee is given a caller's cell to fill, and fills it while a cell of its own borrows. What lends must be another
-- value (`Lent.loan_live_spared`): not the cell with the open hole, nor what that cell reaches, in the callee or before.
def fillsLent (mid : String) := s!"fn g 3 ba 1 bx 1 hx 0 {mid} L ou f hx _ L oe r fx_print 0 1 0 1 bl R _ fn main 0 L ba k 0 1 _ "
def beside := "L bn r fx_hole 0 0 0 0 L bx k 1 1 bn L hx h bx 0 L oa c g 3 ba bx hx X ba R _"
def within := "L bn r fx_hole 0 0 0 0 L bx k 0 2 ba bn L hx h bx 1 "
#guard both 2 s!"{fillsLent "L bl b 1 1 ba"}{beside}" = some ([], none)
#guard both 2 s!"{fillsLent "L bl b 1 1 bx"}{beside}" = some (["g: bx is lent to a cell with an unfilled hole"], none)
#guard both 2 s!"{fillsLent "L bt g bx 0 L bl b 1 1 bt"}{within}L oa c g 3 ba bx hx X bx R _" =
  some (["g: bx is read with an unfilled hole", "main: ba is passed to g with an unfilled hole"], none)
#guard both 2 (s!"fn g 2 bx 1 hx 0 L ou f hx _ R _ fn main 0 L ba k 0 1 _ {within}L bl b 1 1 ba L oa c g 2 bx hx " ++
    "L oe r fx_print 0 1 0 1 bl X bx R _") = some (["main: ba is lent to a cell with an unfilled hole"], none)
-- A loan stored as if the cell owned it; and a cell whose loan has ended, given to code that may read it.
#guard both 1 "fn main 0 L ba k 0 1 _ L bl b 1 1 ba L bt g bl 0 L bm b 0 1 bt X ba R _" =
  some (["main: bt, which borrows, is stored in a cell that does not borrow it"], some "drops a reference nobody owns")
#guard both 1 "fn main 0 L ba k 0 1 _ L bl b 1 1 ba X ba L oe r fx_print 0 1 0 1 bl R _" =
  some (["main: bl is lent to fx_print after its last reference is gone"], some "lends a cell whose loan has ended")
#guard both 1 "fn main 0 L bs k 0 0 L bl b 1 1 bs L bn r fx_hole 0 0 0 0 L bx k 0 1 bn L hx h bx 0 L ou f hx _ L oe r fx_drop_moved 0 0 1 1 bl X bx R _" =
  some (["main: bl is taken apart, but it borrows"], some "moves out what a cell borrows")

-- A frame cell with a hole, filled with a counted one, which nothing gives up; or given one as a field.
#guard both 1 s!"fn main 0 {holedIn 1} {value 0} L ou f hx bv R _" =
  some (["main: bv, a counted reference, is stored in a cell that may be on a frame"], some "ends with a cell left")
#guard both 1 s!"fn main 0 {value 0} L bx k 1 1 bv R _" =
  some (["main: bv, a counted reference, is stored in a cell that may be on a frame"], some "ends with a cell left")
-- No count shows who holds a frame cell with an open hole, so it moves as a counted one does.
def chain := s!"L bm r fx_hole 0 0 0 0 L by k 1 1 bm L hy h by 0 {holedIn 1} L ou f hx by "
#guard both 1 s!"fn main 0 {chain} L bz g bx 0 L bd g bz 0 R _" =
  some (["main: bx is read with an unfilled hole"], some "reads a hole")
#guard both 1 s!"fn main 0 {chain} L ow f hy bx R _" = some (["main: bx is filled into itself"], some "ties a cycle")
#guard both 1 "fn main 0 L bx k 1 1 _ L by k 1 1 bx L hx h bx 0 L ou f hx by R _" =
  some (["main: slot 0 of bx is no hole"], some "ties a cycle")
-- A call that takes the cell may give it up unfilled where some caller has it on the heap.
def ends := "fn ends 2 bx 0 hx 0 X bx R _ "
#guard both 2 (s!"{ends} fn main 0 {holedIn 0} L oz c ends 2 bx hx " ++
    s!"L bn r fx_hole 0 0 0 0 L by k 1 1 bn L hy h by 0 L ow c ends 2 by hy L bz g by 0 R _") =
  some (["main: by is read after its last reference is gone"], some "reads a hole")
-- A hole goes with the cell that has it, which a callee may give up instead of filling it.
#guard both 2 s!"{ends} fn main 0 {value 0} {holedIn 0} L oz c ends 2 bv hx L bz g bx 0 X bx R _" =
  some (["main: hole hx passed without the value that holds it"], some "reads a hole")
-- A hole left open in one of two cells, another one on each side.
#guard both 1 (s!"fn main 0 {holedIn 0} L bn r fx_hole 0 0 0 0 L by k 0 1 bn L hy h by 0 " ++
    "L bo r fx_hole 0 0 0 0 L bz k 0 1 bo L hz h bz 0 L bc k 0 0 " ++
    "L oi i _ L o1 f hx bz L o2 f hy bc R _ L o3 f hy bz L o4 f hx bc R _ L bf g bx 0 L bb g bf 0 L og f hz bc X bx X by R _") =
  some (["main: branches of oi leave a hole in different cells"], some "reads a hole")

-- Moved in a branch, or left open there by a function that was to fill it.
def moves := s!"L bm r fx_hole 0 0 0 0 L by k 1 1 bm L hy h by 0 {holedIn 1} L oi i _ L o1 f hx by R _ L o2 f hx by R _ "
#guard both 1 s!"fn main 0 {moves} L bz g bx 0 L bd g bz 0 R _" =
  some (["main: bx is read with an unfilled hole"], some "reads a hole")
def fills (rest : String) := s!"fn f 2 bx 1 hx 0 L or i _ {rest} R _ L bc k 0 0 L ou f hx bc R _ R _ fn main 0 {holedIn 1} L ou c f 2 bx hx L by g bx 0 R _"
#guard both 2 (fills "") = some (["f: branches of or leave a hole unfilled"], some "reads a hole")

-- The end of a scope: what is returned, stored elsewhere or passed to the next step of a loop is not of it.
#guard both 2 s!"fn f 0 {value 1} R bv fn main 0 L bx c f 0 L by g bx 0 R _" =
  some (["f: returns bv, a cell of the frame that ends"], some "reads a freed cell")
#guard both 2 s!"fn f 0 {value 1} L bx k 0 1 bv R bx fn main 0 L bx c f 0 X bx R _" =
  some (["f: bv, which may be on a frame, is stored in a cell that may outlive it"], some "the runtime stops: drop")
#guard both 2 s!"fd f 0 {value 1} L bx k 2 1 bv R bx fn main 0 L bx d 1 f 0 L by g bx 0 L bz g by 0 R _" =
  some (["f: bv, which may be on a frame, is stored in a cell that may outlive it"], some "reads a freed cell")
def loop (rest : String) := s!"fn f 1 bx 1 {value 1} L by g bx 0 L or i _ R _ L ox c f 1 {rest} fn main 0 {value 0} L ou c f 1 bv X bv R _"
#guard both 2 (loop "bv R ox R or") =
  some (["f: an argument for bx is a cell of the frame that ends"], some "passes a freed cell")
-- What a function may do with an argument that is a frame cell at some call.
#guard both 2 s!"fn f 1 bx 0 L by k 0 1 bx R by fn main 0 {value 1} L bx c f 1 bv R _" =
  some (["f: bx, which may be on a frame, is stored in a cell that may outlive it", "main: ends still owning [bx]"], some "ends owning 1 references")

/-- `make` builds a cell in its destination. -/
def make := s!"fd make 0 {value 2} R bv "

-- A destination is the caller's to give, and there only where it has one.
#guard problems 1 s!"fn f 0 {value 2} R bv" = some ["f: a cell is made in the destination of a function without one"]
#guard problems 2 s!"{make} fn f 0 L bx d 2 make 0 R bx" = some ["f: make is given its caller's destination, but the caller has none"]
#guard problems 2 "fn f 0 R _ fn main 0 L ox d 1 f 0 R _" = some ["main: f is given a destination, but takes none"]

-- A destination cell given up is counted where it is on the heap; on a frame that does nothing.
#guard both 2 s!"{make} fn main 0 L bx c make 0 R _" =
  some (["main: ends still owning [bx]"], some "ends owning 1 references")
def twice (end' : String) (place : String) := s!"fd f 0 {value 2} {end'} R _ fn main 0 L ox {place} f 0 R _"
#guard both 2 (twice "" "c") = some (["f: ends still owning [bv]"], some "ends owning 1 references")
-- What it may hold: a static cell, one of the same destination, no other.
#guard both 2 s!"fd f 0 {value 0} L bx k 2 1 bv R bx fn main 0 L bx d 1 f 0 R _" =
  some (["f: bv, a counted reference, is stored in a cell that may be on a frame"], some "ends with a cell left")
#guard both 3 s!"{make} fd f 0 L bv d 1 make 0 L bx k 2 1 bv R bx fn main 0 L bx d 1 f 0 L by g bx 0 L bz g by 0 R _" =
  some (["f: bv, which may be on a frame, is stored in a cell that may outlive it"], some "reads a freed cell")
#guard both 3 s!"{make} fd f 0 L bv c make 0 L bx k 2 1 bv R bx fn main 0 L bx d 1 f 0 R _" =
  some (["f: bv, a counted reference, is stored in a cell that may be on a frame"], some "ends with a cell left")
-- A result that may be a heap cell is counted, and stays out of the caller's frame cells and destination cells.
def either := s!"{make} fd f 0 L bx i _ L ba d 2 make 0 R ba {value 0} R bv R bx "
#guard both 3 s!"{either} fn main 0 L bx d 1 f 0 R _" =
  some (["main: ends still owning [bx]"], some "ends owning 1 references")
#guard both 4 s!"{either} fd g 0 L ba d 2 f 0 L bx k 2 1 ba R bx fn main 0 L bx d 1 g 0 R _" =
  some (["g: ba, a counted reference, is stored in a cell that may be on a frame"], some "ends with a cell left")
-- So is one that may be an argument; one that is always of the same destination is not.
#guard both 3 s!"{make} fd f 1 bx 0 R bx fn main 0 {value 0} L by d 1 f 1 bv R _" =
  some (["main: ends still owning [by]"], some "ends owning 1 references")
def id' := "fd f 1 bx 0 R bx "
#guard both 3 s!"{id'} fd g 0 {value 1} L by d 2 f 1 bv R by fn main 0 L bx d 1 g 0 L by g bx 0 R _" =
  some (["g: returns by, a cell of the frame that ends"], some "reads a freed cell")
#guard both 5 (s!"{either} {id'} fd g 0 L ba d 1 f 0 L by d 2 h 1 ba R by fn main 0 L bx d 1 g 0 L by g bx 0 X bx R _".replace "fd f 1" "fd h 1") =
  some (["g: returns by, a cell of the frame that ends"], some "reads a freed cell")
#guard both 3 s!"{make} fd g 0 L by d 2 make 0 R _ fn main 0 L ox d 1 g 0 L oy c g 0 R _" =
  some (["g: ends still owning [by]"], some "ends owning 1 references")
-- To a function that is given null its own destination is the heap.
#guard both 3 (s!"fd f 1 bx 0 L by k 2 1 bx R by fd g 0 {value 1} L by c f 1 bv R by fn main 0 L bx d 1 g 0 X bx R _") =
  some (["f: bx, which may be on a frame, is stored in a cell that may outlive it"], some "the runtime stops: drop")
-- A heap cell may outlive the destination.
#guard both 4 s!"{make} fd f 0 L bv d 2 make 0 L bx k 0 1 bv R bx fn g 0 L bx d 1 f 0 R bx fn main 0 L bx c g 0 X bx R _" =
  some (["f: bv, which may be on a frame, is stored in a cell that may outlive it"],
    some "the runtime stops: drop")
#guard both 4 (s!"{make} fd g 1 bx 0 L by k 2 1 bx R by fd f 0 L bv d 1 make 0 L by d 2 g 1 bv R by " ++
    "fn main 0 L bx d 1 f 0 L by g bx 0 L bz g by 0 R _") =
  some (["g: bx, which may be on a frame, is stored in a cell that may outlive it"], some "reads a freed cell")
-- Nor may a hole of one take a destination cell, though the area given is the caller's own.
#guard both 3 (s!"fd f 2 bx 1 hx 0 {value 2} L ou f hx bv R _ fn g 0 {holedIn 0} L ou d 1 f 2 bx hx R bx " ++
    "fn main 0 L bx c g 0 X bx R _") =
  some (["f: bv, which may be on a frame, is stored in a cell that may outlive it"], some "the runtime stops: drop")
-- The code of a closure owns what it is given, whether or not the program lists it as called through a pointer.
#guard both 2 "fn f 2 bc 0 bv 1 X bc R _ fn main 0 L bv k 0 1 _ L bc l 1 f 0 0 L oy v 2 bc bv R _" =
  some (["f: code called through a pointer borrows a parameter"], some "ends owning 1 references")
-- Code the checker does not see, called through a pointer or in the runtime, may store what it is given on the heap.
#guard both 2 s!"fn f 2 bc 0 bx 0 X bc L by k 0 1 bx R by fn main 0 {value 1} L bc l 1 f 0 0 L by v 2 bc bv R by" =
  some (["main: bv, which may be on a frame, is passed to unknown code"], some "the runtime stops: drop")
#guard both 1 s!"fn main 0 {value 1} L by r fx_push 0 0 0 1 bv R by" =
  some (["main: bv, which may be on a frame, is passed to fx_push"], some "the runtime stops: drop")
-- A runtime function borrows some of its arguments and takes over others: what it is lent needs an owner of its own.
def joined (lent : Nat) (first second rest : String) :=
  s!"fn f 2 bx 0 by 0 L bz r fx_concat 0 {lent} 0 2 {first} {second} {rest} R bz fn main 0 L bv k 0 1 _ L bw k 0 1 _ L bs c f 2 bv bw R bs"
#guard both 2 (joined 0 "bx" "by" "") = some ([], none)
#guard both 2 (joined 3 "bx" "by" "X bx X by") = some ([], none)
#guard both 2 (joined 1 "bx" "by" "X bx") = some ([], none)
#guard both 2 (joined 3 "bx" "bx" "X bx X by") = some ([], none)
#guard both 2 (joined 3 "bx" "by" "X bx") = some (["f: ends still owning [by]"], some "ends owning 1 references")
#guard both 2 (joined 1 "bx" "by" "X bx X by") = some (["f: by is dropped, but it is not owned"], some "drops a reference nobody owns")
-- The runtime may free what it took over before it reads on.
#guard both 2 "fn f 1 bx 0 L oz r fx_eq 0 1 0 2 bx bx R _ fn main 0 L bv k 0 1 _ L oy c f 1 bv R _" =
  some (["f: bx is lent to fx_eq after its last reference is gone"], some "lends a freed cell")
-- A destination cell is not taken for reuse without a test, though no run of this one faults; with one, it is left alone.
def reused (take place : String) := s!"fd f 0 {value 2} L bk r {take} 0 0 0 1 bv L bn k 0 0 L bx u bk 1 bn R bx " ++
  s!"fn main 0 L bx {place} f 0 X bx R _"
#guard both 2 (reused "fx_reuse_excl" "d 1") =
  some (["f: bv, which may be on a frame, is reused without a test"], none)

/-- A list `bx` turned round in its own memory, onto `ba`: of one area, on the heap or on a frame of a caller. -/
def down := "fn down 2 bx 0 ba 0 L bs s bx 2 X bx R ba " ++
  "L by g bx 0 L bt r fx_reuse_excl_moved 0 0 1 1 bx L bz u bt 1 ba L br c down 2 by bz R br R bs "
/-- What both say of a `main` that reads a cell after a callee reused it. -/
def reusedSince (what : String) := some ([s!"main: {what} after its last reference is gone"], some "reads a cell reused since")
/-- A list `bw` of two cells. -/
def two (place : Nat) := s!"{value place} L bw k {place} 1 bv "
-- Every area that the callee may reach is one: not the heap and a frame, nor two frames, also not within one list.
#guard both 2 s!"{down} fn main 0 {two 1} L bi k 0 0 L bh k 0 1 bi L br c down 2 bw bh R _" =
  some (["down: ba, a counted reference, is stored in a cell that may be on a frame"], some "ends with a cell left")
#guard both 3 s!"{down} fn g 1 bx 0 {value 1} L br c down 2 bx bv R br fn main 0 {value 1} L br c g 1 bv L by g br 0 L bz g by 0 R _" =
  some (["down: ba, which may be on a frame, is stored in a cell that may outlive it", "g: returns br, a cell of the frame that ends"],
    some "reads a freed cell")
#guard both 3 s!"{down} fn g 1 bx 0 L bc k 0 0 L bw k 1 1 bx L br c down 2 bw bc R br fn main 0 {value 1} L br c g 1 bv L by g br 0 L bz g by 0 R _" =
  some (["down: bx, which may be on a frame, is reused without a test"], some "reads a freed cell")
-- Nor does the caller read a cell that the callee may reuse, or give it twice.
#guard both 2 s!"{down} fn main 0 {two 1} L br c down 2 bw bc L by g bw 0 R _" =
  some (["main: bw is read after its last reference is gone"], some "reads a cell reused since")
#guard both 2 s!"{down} fn main 0 {two 1} L br c down 2 bw bc L be c down 2 bw bc R _" =
  some (["main: bw is passed to down, but it is not owned"], some "passes a cell reused since")
-- A cell that borrows `bo` holds the list `bw` of its frame too: whoever reuses the list ends what reads that cell, and no one
-- reuses that cell itself.
def holdsBoth := s!"L bo k 0 1 _ {two 1} L bl b 1 2 bo bw L bm g bl 1 "
#guard both 2 s!"{down} fn main 0 {holdsBoth} L br c down 2 bw bc X bo R _" = some ([], none)
#guard both 2 s!"{down} fn main 0 {holdsBoth} L br c down 2 bw bc L by g bl 1 L bz g by 0 X bo R _" =
  some (["main: bl is read after its last reference is gone"], some "reads a cell reused since")
#guard both 2 s!"{down} fn main 0 L bo k 0 1 _ L bv k 0 0 L bl b 1 1 bo L br c down 2 bl bv X bo R _" =
  some (["down: bx is taken for reuse, but it borrows", "main: bl is passed to down, but it is not owned"],
    some "moves out what a cell borrows")
-- Nor twice in one call, whichever parameter comes first, nor beside a part of it.
def reread (first second : String) := s!"fn f 2 {first} 0 {second} 0 L bt r fx_reuse_excl 0 0 0 1 bx L bn k 0 0 L bz u bt 1 bn L by g ba 0 R _ "
#guard both 2 s!"{reread "ba" "bx"} fn main 0 {value 1} L ou c f 2 bv bv R _" =
  some (["main: bv is passed to f beside bv, which that may reuse without a test"], some "reads a cell reused since")
#guard both 2 s!"{reread "bx" "ba"} fn main 0 {two 1} L ou c f 2 bv bw R _" =
  some (["main: bw is passed to f beside bv, which that may reuse without a test"], none)
-- Nor what shares a cell with what the callee takes: the result of a call or of branches, a cell with a hole that a
-- callee filled, another cell with the same part, and what a callee rebuilds round another argument.
def takenApart (x : String) := s!"L be c down 2 {x} bc L bz g bv 0 R _"
#guard both 3 s!"{down} fd f 1 bx 1 L bz k 2 1 bx R bz fn main 0 {value 1} L br d 1 f 1 bv {takenApart "br"}" = reusedSince "bv is read"
#guard both 3 s!"{down} fn f 2 bx 0 oc 0 L bz i oc R bx L bn k 0 0 R bn R bz fn main 0 {value 1} L br c f 2 bv _ {takenApart "br"}" =
  reusedSince "bv is read"
#guard both 2 s!"{down} fn main 0 {value 1} L bx i _ L bp k 1 1 bv R bp L bq k 1 1 bv R bq {takenApart "bx"}" = reusedSince "bv is read"
#guard both 3 s!"{down} fn f 3 bx 1 hx 0 by 0 L ou f hx by R _ fn main 0 {holedIn 1} {value 1} L ou c f 3 bx hx bv {takenApart "bx"}" =
  reusedSince "bv is read"
#guard both 3 (s!"{down} fn peek 1 bx 1 L by g bx 0 L bz g by 0 R _ fn main 0 {two 1} L bt g bw 0 L bk k 1 1 bt " ++
  "L br c down 2 bk bc L oz c peek 1 bw R _") = some (["main: bw is lent to peek after its last reference is gone"], none)
#guard both 3 (s!"{down} fn f 2 bx 0 ba 0 L bt r fx_reuse_excl 0 0 0 1 bx L bz u bt 1 ba R bz fn main 0 {value 1} L bh k 1 1 bc " ++
  "L br c f 2 bh bv " ++ takenApart "br") = reusedSince "bv is read"
-- However many cells lie between, and under each name that a cell has: read again out of one it was put into, or out of
-- another name of the one it was read from.
#guard both 2 s!"{down} fn main 0 {value 1} L bx k 1 1 bv L bw k 1 1 bv L bh g bw 0 L be c down 2 bx bc L bz g bh 0 R _" =
  some (["main: bh is read after its last reference is gone"], some "reads a cell reused since")
def reusedAlone (x y : String) := s!"L bt r fx_reuse_excl 0 0 0 1 {x} L bn k 0 0 L bu u bt 1 bn L bo g {y} 0 R _"
#guard both 2 s!"fn f 1 bx 0 L bw k 1 1 bx L by g bw 0 {reusedAlone "bx" "by"} fn main 0 {value 1} L ou c f 1 bv R _" =
  some (["f: by is read after its last reference is gone"], some "reads a cell reused since")
#guard both 2 (s!"fn f 1 bx 0 L bs i _ R bx R bx L by g bx 0 L bz g bs 0 {reusedAlone "by" "bz"} " ++ s!"fn main 0 {two 1} L ou c f 1 bw R _") =
  some (["f: bz is read after its last reference is gone"], some "reads a cell reused since")
-- Also where the callee does not know whether its destination is a frame.
#guard both 3 (s!"{down} fd f 1 bx 0 L bz i _ L bp k 2 1 bx R bp L bq k 2 1 bx R bq R bz fn main 0 L bc k 0 0 L bh k 0 1 bc " ++
  s!"L ba c f 1 bh X ba L bv k 1 1 bc L br d 1 f 1 bv {takenApart "br"}") = reusedSince "bv is read"
-- Nor an argument that the callee put into a cell which another callee may reuse; one that is only lent is not put there.
def wrapped (borrowed : Nat) := s!"{down} fn f 2 bx 0 by {borrowed} L bc k 0 0 L bt r fx_reuse_excl 0 0 0 1 bx L bz u bt 1 by " ++
  s!"L br c down 2 bz bc R _ fn main 0 {value 1} L bw k 1 1 bc L ou c f 2 bw bv L bo g bv 0 R _"
#guard both 3 (wrapped 0) = reusedSince "bv is read"
#guard both 3 (wrapped 1) = some (["f: bz, which is lent, is reused without a test"], some "reads a cell reused since")
-- Two fields of a cell are two cells: one may be taken, and the other read.
#guard both 3 (s!"{down} fn f 1 bk 0 L bc k 0 0 L bx g bk 0 L by g bk 1 L be c down 2 bx bc L bz g by 0 R _ " ++
  s!"fn main 0 {two 1} L bh k 1 1 bc L bk k 1 2 bw bh L ou c f 1 bk R _") = some ([], none)
-- What the callee only reads is in no result.
#guard both 3 (s!"{down} fn f 2 bx 0 ba 0 L bz g ba 0 R bx fn main 0 {value 1} L bh k 1 1 bc L br c f 2 bh bv " ++ takenApart "br") =
  some ([], none)
-- What may be lent on one path is lent, whichever branch comes first.
def oneLent (first second : String) := s!"fn f 3 bx 0 by 1 oc 0 L bz i oc R {first} R {second} L bt r fx_reuse_excl 0 0 0 1 bz " ++
  s!"L bn k 0 0 L bq u bt 1 bn R _ fn main 0 {value 1} L bw k 1 1 bc L ou c f 3 bw bv _ L by g bv 0 R _"
#guard both 2 (oneLent "by" "bx") = some (["f: bz, which is lent, is reused without a test"], some "reads a cell reused since")
#guard both 2 (oneLent "bx" "by") = some (["f: bz, which is lent, is reused without a test"], some "reads a cell reused since")
-- A text read from a frame cell may be appended to: it is static there.
#guard problems 2 "fn f 1 bx 1 L bs g bx 0 L bt r fx_str_append 0 2 0 2 bs _ X bt R _ fn main 0 L bv k 1 1 \" L ou c f 1 bv R _" = some []
-- Nor is a cell reused that the caller only lends, or read after that.
#guard problems 2 (s!"fn f 1 bx 1 L bt r fx_reuse_excl 0 0 0 1 bx L bn k 0 0 L bz u bt 1 bn R _ fn main 0 {value 1} L ou c f 1 bv R _") =
  some ["f: bx, which is lent, is reused without a test"]
#guard problems 2 (s!"fn f 1 bx 0 L bt r fx_reuse_excl 0 0 0 1 bx L bn k 0 0 L bz u bt 1 bn L by g bx 0 R _ fn main 0 {value 1} L ou c f 1 bv R _") =
  some ["f: bx is read after its last reference is gone"]
-- An array written without a test is taken and given back: not twice, and not one on a frame.
def written (place : Nat) (rest : String) := s!"fn main 0 {value place} L bw r fx_array_alone 0 0 0 1 bv {rest} R _"
#guard both 1 (written 0 "X bw") = some ([], none)
#guard both 1 (written 0 "X bw X bv") =
  some (["main: bv is dropped, but it is not owned"], some "drops a freed cell")
#guard both 1 (written 1 "X bw") =
  some (["main: bv, which may be on a frame, is passed to fx_array_alone"], some "takes a frame cell without a test")
-- An element is read as a part of its array: owned from a `dup` on, and gone with the array before that.
def element (rest : String) := s!"fn main 0 {value 0} L bx r fx_array_get_ref 0 3 0 2 bv _ {rest} R _"
#guard problems 1 (element "X bv") = some []
#guard problems 1 (element "D bx X bv X bx") = some []
#guard problems 1 (element "D bx X bv") = some ["main: ends still owning [bx]"]
#guard problems 1 (element "X bx X bv") = some ["main: bx is dropped, but it is not owned"]
#guard problems 1 (element "X bv D bx X bx") = some ["main: bx is duplicated after its last reference is gone"]

-- A borrowed frame cell whose hole its callee leaves open, though in a cell of its own, or fills with a holed one; one read, or handed on, with the
-- hole that an aborted call left.
#guard both 2 s!"fn g 2 bx 1 hx 0 L bw k 1 1 bx R _ fn main 0 {holedIn 1} L oz c g 2 bx hx L by g bx 0 R _" =
  some (["g: ends with holes unfilled in [hx]"], some "reads a hole")
#guard both 2 (s!"fd g 2 bx 1 hx 0 {outer.replace "k 1" "k 2"} L ou f hx by R _ fn main 0 {holedIn 1} " ++
    "L oz d 1 g 2 bx hx L by g bx 0 L bz g by 0 R _") = some (["g: ends with holes unfilled in [hy]"], some "reads a hole")
#guard both 2 s!"{filler} fn main 0 {holedIn 0} L bz c g 2 bx hx L by g bx 0 X bx R _" =
  some (["main: bx is read with an unfilled hole"], some "reads a hole")
#guard both 2 s!"{filler} fn main 0 {holedIn 1} L bz t g 2 bx hx L bd i _ R bx R bx {caught} L by g bd 0 R _ R _ R _" =
  some (["main: bx is a branch's result with an unfilled hole"], some "reads a hole")
#guard both 2 (s!"fn g 2 bx 1 hx 0 L oa p 1 0 {test} R _ L ou f hx _ R _ R bx fn main 0 {holedIn 1} " ++
    s!"L bz t g 2 bx hx {caught} L by g bz 0 R _ R _ R _") =
  some (["g: bx is returned with an unfilled hole"], some "reads a hole")
#guard both 1 (s!"fn main 0 {holedIn 1} {outer} L oa p 1 0 {test} L o1 f hx by R _ L o1 f hx _ L o2 f hy _ R _ " ++
    s!"{caught} L bz g bx 0 L bd g bz 0 R _ R _ R _") =
  some (["main: bx is read with an unfilled hole"], some "reads a hole")
#guard both 2 s!"{filler} fn main 0 {holedIn 0} L bz c g 2 bx hx L oy r fx_size 0 1 0 1 bx X bx R _" =
  some (["main: bx is passed to fx_size with an unfilled hole"], some "passes a cell with a hole")
#guard both 2 s!"{filler} fn main 0 {holedIn 0} L bz c g 2 bx hx L oy r fx_open_get 0 1 0 1 bx X bx R _" =
  some (["main: bx is read with an unfilled hole"], some "passes a cell with a hole")
#guard both 2 (s!"{filler} fn main 0 {outer} {holedIn 1} L bz c g 2 bx hx L o1 f hy bx " ++
    "L bd g by 0 L be g bd 0 R _") = some (["main: by is read with an unfilled hole"], some "reads a hole")
#guard both 2 (s!"fn g 2 bx 1 hx 0 L oa p 1 0 {test} R _ L op P R _ R bx fn main 0 {holedIn 1} L bz t g 2 bx hx " ++
    s!"{caught} L by g bz 0 R _ R _ R _") =
  some (["g: bx is returned with an unfilled hole"], some "reads a hole")
-- A value that only one of the branches keeps alive; a field read before it was made a hole.
#guard both 1 (s!"fn main 0 {value 0} {holedIn 0} L oi i _ X bv L o2 f hx _ R _ L o1 f hx bv R _ L bq g bv 0 X bx R _") =
  some (["main: bv is read after its last reference is gone"], some "reads a freed cell")
#guard both 1 s!"fn main 0 {value 0} L bx k 0 1 _ L by g bx 0 D by L hx h bx 0 L ou f hx bv L bz g bx 0 X bz X bx R _" =
  some (["main: bz is dropped, but it is not owned"], some "drops a reference nobody owns")
#guard both 1 (s!"fn main 0 {value 0} {holedIn 0} L oa p 1 0 {test} X bv R _ L o1 f hx bv R _ " ++
    s!"{caught} L bq g bv 0 R _ R _ X bx R _") =
  some (["main: bv is read after its last reference is gone"], some "reads a freed cell")
-- The frame that ends is no destination for the next step.
#guard both 2 "fd f 0 L or i _ R _ L ox d 1 f 0 R ox R or fn main 0 L ox c f 0 R _" =
  some (["f: f is given the frame that ends"], some "gives away the frame that ends")

/-- A list built from its first cell on: `step` fills the hole before with a new cell in its destination. It is a frame
    value of a caller that gives its own area, and a counted one of a caller that gives null. -/
def list := "fd step 2 bx 0 hx 0 L br i _ L bc k 0 0 L ou f hx bc R bx " ++
  "L bn r fx_hole 0 0 0 0 L by k 2 1 bn L hy h by 0 L ou f hx by L bz d 2 step 2 bx hy R bz R br"

/-- Right programs: accepted, and no run of one faults. `CountingRuns.lean` puts faults into them. -/
def right : List (Nat × String) := [
  (2, s!"fn g 1 bp 1 L bt g bp 0 {seen "bt"} R _ fn main 0 L ba k 0 1 _ L bb k 0 1 _ L bl b 3 2 ba bb L ou c g 1 bl \
    L bt g bl 1 {seen "bt"} X bb X ba R _"),
  (1, s!"fn main 0 {loan} L bm b 1 2 bl _ L bt g bm 0 {seen "bt"} L bu g bt 0 {seen "bu"} X ba R _"),
  (1, s!"fn main 0 {holedIn 1} L bc k 0 0 L ou f hx bc L by g bx 0 R _"),
  (1, s!"fn main 0 {holedIn 1} {value 1} L ou f hx bv L by g bx 0 R _"),
  (1, s!"fn main 0 {chain} L bc k 0 0 L ow f hy bc L bz g bx 0 L bd g by 0 R _"),
  (2, s!"{ends} fn main 0 {holedIn 0} L oz c ends 2 bx hx R _"),
  (1, s!"fn main 0 {moves} L bc k 0 0 L ow f hy bc L bz k 1 2 bx by L bd k 1 2 by by R _"),
  (2, fills "L bd k 0 0 L ow f hx bd"),
  (2, loop "bx R ox R or"),
  (2, loop "bv L oq p 0 0 R ox R or"),
  (2, s!"fn g 1 bx 0 L by k 0 1 bx R by fn main 0 {value 0} L bx c g 1 bv X bx R _"),
  (2, s!"{make} fn main 0 L bx c make 0 X bx R _"),
  (2, s!"{make} fn main 0 L bx d 1 make 0 R _"),
  (2, s!"{make} fn main 0 L bx d 1 make 0 L by k 1 1 bx L bz c make 0 X bz R _"),
  (2, twice "X bv" "c"),
  (2, twice "" "d 1"),
  (2, s!"fd f 0 {value 2} L bx k 2 1 bv R bx fn main 0 L bx d 1 f 0 L by c f 0 X by R _"),
  (3, s!"{make} fd f 0 L bv d 2 make 0 L bx k 2 1 bv R bx fn main 0 L bx d 1 f 0 L by c f 0 X by R _"),
  (3, s!"{either} fn main 0 L bx d 1 f 0 X bx R _"),
  (4, s!"{either} fd g 0 L ba d 2 f 0 R ba fn main 0 L bx d 1 g 0 X bx R _"),
  (3, s!"{make} fd f 1 bx 0 R bx fn main 0 L bv d 1 make 0 L by d 1 f 1 bv L bz c make 0 L bw c f 1 bz X bw R _"),
  (2, s!"fn f 2 bc 0 bx 0 X bc L by k 0 1 bx R by fn main 0 {value 0} L bc l 1 f 0 0 L by v 2 bc bv R by"),
  (1, s!"fn main 0 {value 0} L by r fx_push 0 0 0 1 bv R by"),
  (2, s!"{lentPart} fn main 0 {value 0} L by c part 2 bv _ L oe r fx_print 0 1 0 1 by X bv R _"),
  (2, s!"{lentPart} fn main 0 {value 0} L by c part 2 bv _ D by X bv R by"),
  (3, s!"{lentPart} fl again 1 bx 1 L by c part 2 bx _ R by fn main 0 {value 0} L by c again 1 bv D by X bv R by"),
  (2, s!"{lentEither} fn main 0 L bv k 0 1 _ L bw k 0 1 _ L by c either 3 bv bw _ D by X bv X bw R by"),
  (2, s!"{lentWords} fn main 0 {value 0} L ww c words 2 bv _ L by g ww 0 L oe r fx_print 0 1 0 1 by D by X bv R by"),
  (2, reused "fx_reuse" "d 1"),
  (2, s!"{down} fn main 0 {two 1} L br c down 2 bw bc L bz g br 0 R _"),
  (2, s!"{down} fn main 0 {two 0} L br c down 2 bw bc L bz g br 0 X br R _"),
  (2, s!"{down} fn main 0 {two 1} L br c down 2 bw bc L be c down 2 br bc L bz g be 0 L bi k 0 0 L bh k 0 1 bi L bj c down 2 bh bi X bj R _"),
  (3, s!"{down} fn g 2 bx 0 ba 0 L br c down 2 bx ba R br fn main 0 {two 1} L bh k 1 1 bc L br c g 2 bw bh L bz g br 0 R _"),
  (2, s!"{list} fn main 0 {holedIn 1} L by d 1 step 2 bx hx L bz g by 0 " ++
    "L bq r fx_hole 0 0 0 0 L bp k 0 1 bq L hp h bp 0 L bo c step 2 bp hp X bo R _"),
  (2, s!"{filler} fn main 0 {holedIn 0} L bz c g 2 bx hx {test} X bx R _ L by g bx 0 X bx R _ R _"),
  (2, s!"{filler} fn main 0 {holedIn 1} L bz t g 2 bx hx {caught} R _ {again} R _ L by g bx 0 R _ R _ R _"),
  (1, s!"fn main 0 {holedIn 1} {outer} L oa p 1 0 {test} R _ L o1 f hx by L o2 f hy _ R _ {caught} R _ " ++
    s!"{again} R _ L bz g bx 0 L bd g bz 0 R _ R _ R _"),
  (1, s!"fn main 0 {value 0} {holedIn 0} L oi i _ L o1 f hx bv R _ L o2 f hx bv R _ L bq g bv 0 X bx R _"),
  (1, s!"fn main 0 {value 0} L bx k 0 1 _ L hx h bx 0 L ou f hx bv L bz g bx 0 X bx R _"),
  (2, s!"fd f 0 L or i _ R _ L ox d 2 f 0 R ox R or fn main 0 L ox c f 0 L oy d 1 f 0 R _"),
  (3, s!"{mayFail} fd f 0 L bx c mk 0 {test} R bx X bx {value 2} R bv R br " ++
    s!"fn main 0 L bx d 1 f 0 {test} R _ L by c f 0 {again} R _ X by R _ R _ R _")]
#guard right.all fun (n, p) => both n p = some ([], none)

-- A part of a value is lent with no count of its own while the value is owned; not after that, and nobody gives it up.
def part (rest : String) :=
  s!"fn g 1 by 1 L oz g by 0 R _ fn f 1 bx 0 L bt g bx 0 {rest} R _ " ++
    "fn main 0 L bv k 0 1 _ L bw k 0 1 bv L oy c f 1 bw R _"
#guard both 3 (part "L oz c g 1 bt X bx") = some ([], none)
#guard both 3 (part "X bx L oz c g 1 bt") =
  some (["f: bt is lent to g after its last reference is gone"], some "passes a freed cell")
#guard both 3 (part "L oz c g 1 bt X bt X bx") =
  some (["f: bt is dropped, but it is not owned"], some "drops a reference nobody owns")

-- A call of a closure whose code is known: a test of the code, reads of the captures, a direct call. The closure needs
-- no rule of its own then. `keep` captures a reference, `plus` a word; `keep'` is what `keep` does, given its capture.
def known (borrowed : Nat) (keep other after : String) :=
  "fn keep' 2 bk 1 ov 0 L oz g bk 0 R _ fn plus 2 bc 0 ov 0 L oi g bc 2 X bc R _ " ++
    "fn keep 2 bc 0 ov 0 L bk g bc 2 D bk X bc L oy c keep' 2 bk ov X bk R _ " ++
    s!"fn f 2 bc {borrowed} ov 0 L oq q bc keep L or i oq L bk g bc 2 {keep} L op q bc plus L os i op L oi g bc 2 {other} R os R or " ++
    s!"fn main 0 L bk k 0 1 _ L bc l 1 keep 0 1 bk L bd l 1 plus 0 1 _ L oy c f 2 bc _ L oz c f 2 bd _ {after} R _"
-- A borrowed closure: no count changes where the code is known, so a lane may make this call.
#guard both 5 (known 1 "L oy c keep' 2 bk ov R oy" "R _ D bc L oy v 2 bc ov R oy" "X bc X bd") = some ([], none)
-- One that ends here: all of it is given up before the call of unknown code, which is a jump.
#guard both 5 (known 0 "D bk X bc L oy c keep' 2 bk ov X bk R oy" "X bc R _ L oy v 2 bc ov R oy" "") = some ([], none)
-- A capture lent after the closure is gone; a closure one arm keeps.
#guard both 5 (known 0 "X bc L oy c keep' 2 bk ov R oy" "X bc R _ L oy v 2 bc ov R oy" "") =
  some (["f: bk is lent to keep' after its last reference is gone"], some "passes a freed cell")
#guard both 5 (known 0 "D bk X bc L oy c keep' 2 bk ov X bk R oy" "R _ L oy v 2 bc ov R oy" "") =
  some (["f: branches of os leave bc owned differently"], some "ends owning 1 references")
-- Asked for its code after its end.
#guard both 2 "fn g 1 bc 0 X bc R _ fn main 0 L bv k 0 1 _ L bc l 1 g 0 1 bv X bc L oq q bc g R _" =
  some (["main: bc is asked for its code after its last reference is gone"], some "asks the code of a freed cell")

/-! ## A sequential walk that borrows its tree (`Memory/Runtime/Borrow.lean`)

`check(t) = match t: Leaf => 1; Node(l, r) => 1 + check(l) + check(r)`, each addition a checked one that may abort. -/

/-- Its code, `t` borrowed or owned; `node`: what follows the reads of the fields; `late`: what follows the last call. -/
def walk (lent : Nat) (leaf node late : String) :=
  s!"fn check 1 bt {lent} L bz s bt 3 {leaf} R _ {leaf} R _ L bl g bt 0 L br g bt 1 {node} L oa c check 1 bl " ++
    "L o1 r fx_aborting 0 0 0 0 L x1 i o1 " ++ (if lent = 1 then "" else "X br ") ++ "R _ L oc p 1 1 oa " ++
    "L o2 r fx_aborting 0 0 0 0 L x2 i o2 " ++ (if lent = 1 then "" else "X br ") ++ "R _ L ob c check 1 br " ++
    s!"L o3 r fx_aborting 0 0 0 0 L x3 i o3 R _ {late} L od p 1 2 oc ob R od R x3 R x2 R x1 R bz "

def walkLent := walk 1 "" "" ""
def walkOwned := walk 0 "X bt" "L oe r fx_drop_moved 0 0 3 1 bt" ""

/-- `Node(Node(v, v), v)` in `place`, walked and, if the walk borrows it, dropped; `v` has a field, so it is no static cell. -/
def walked (place : Nat) (after : String) :=
  s!"fn main 0 L b0 k 0 0 L b1 k {place} 1 b0 L b2 k {place} 1 b0 L b3 k {place} 2 b1 b2 L b4 k {place} 1 b0 " ++
    s!"L b5 k {place} 2 b3 b4 L or c check 1 b5 {after} R _"

/-- As `both`, with the number of runs that ended well: one without an abort, and one for an abort at each of the two
    additions of each of the two nodes. -/
def tally (fns : String) : Option (List String × Option String × Nat) :=
  (parsed 2 fns).map fun p => let r := Run.paths p 60; (program p, r.bad.map (·.1), r.ended)

-- Borrowed, on the heap and on a frame; and owned, as built today.
#guard tally (walkLent ++ walked 0 "X b5") = some ([], none, 5)
#guard tally (walkLent ++ walked 1 "") = some ([], none, 5)
#guard tally (walkOwned ++ walked 0 "") = some ([], none, 5)
-- Walked again by the same caller, if the first walk did not abort.
#guard both 2 (walkLent ++ walked 0
  "L ot r fx_aborting 0 0 0 0 L oi i ot R _ L os c check 1 b5 R _ X b5") = some ([], none)
-- The caller forgets its drop, or drops the tree before the call; the walk ends a cell it borrows.
#guard both 2 (walkLent ++ walked 0 "") =
  some (["main: ends still owning [b5]"], some "ends owning 1 references")
#guard both 2 (walkLent ++ (walked 0 "").replace "L or" "X b5 L or") =
  some (["main: b5 is lent to check after its last reference is gone"], some "passes a freed cell")
#guard both 2 (walk 1 "" "" "X bt" ++ walked 0 "X b5") =
  some (["check: bt is dropped, but it is not owned"], some "drops a reference nobody owns")

end Fixed.Counting.Examples
