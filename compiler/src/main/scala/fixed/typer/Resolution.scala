package fixed.typer

import fixed.core.SymbolId

/** The selected target or retained arithmetic checks for a typed expression. */
enum Resolution:
  case Field(variant: SymbolId, index: Int)

  /** An observation of a codata value: the field's function, called. It gives no part of the value (Rule 7.7.c). */
  case Observe(variant: SymbolId, index: Int)
  case CapMember(cap: SymbolId, member: SymbolId)
  case DerivedFold(data: SymbolId, form: Paras.Form)
  case NestedFn(fn: SymbolId)
  case Arith(overflow: Boolean, zero: Boolean)
  case UnprovedUnfold

  /** Compiler intrinsics for suppressed failure lookup and inspection. */
  case Intrinsic(name: String)
