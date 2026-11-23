package fixed.typer

import fixed.core.SymbolId

/** What the typer records for a tree (slice §4.3): a call's candidate, a nested `fn`, or the
  * checks an integer operation keeps (`Overflow`, `DivideByZero`; none recorded: all). */
enum Resolution:
  case Field(variant: SymbolId, index: Int)
  case CapMember(cap: SymbolId, member: SymbolId)
  case DerivedFold(data: SymbolId, para: Boolean)
  case NestedFn(fn: SymbolId)
  case Arith(overflow: Boolean, zero: Boolean)
