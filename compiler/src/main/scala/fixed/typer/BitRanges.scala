package fixed.typer

import fixed.ast.IntLiteral
import fixed.prover.{CmpOp, Formula, Term, VarType}

/** Sound prover range facts for built-in fixed-width integer bit operations (`spec/stdlib.md`
  * Rule S4.9.m, proved in `formal/Fixed/BitOps.lean`). Restricted strictly to prelude capability
  * members on concrete primitive integer types; never inferred for custom providers or type
  * parameters.
  */
private[typer] object BitRanges:

  private def primitiveInt(s: TyperState, t: fixed.ast.Tree): Option[VarType] =
    s.typeOf(t).map(s.unifier.resolve) match
      case Some(fixed.core.Type.PrimType(p)) => Ranges.bounded(p)
      case _                                 => None

  private def width(vt: VarType): Int = vt.spelling.drop(1).toInt

  private val handledMembers: Set[(String, String)] = Set(
    ("Bits", "and"),
    ("Bits", "shiftRightLogical"),
    ("BitSize", "bitSize"),
    ("BitComposition", "countOnes"),
    ("BitComposition", "leadingZeros"),
    ("BitComposition", "trailingZeros")
  )

  def handles(s: TyperState, m: fixed.ast.Trees.MethodCall): Boolean =
    s.memberOf(m).exists(handledMembers.contains) && primitiveInt(s, m.receiver).isDefined

  def term(
      s: TyperState,
      m: fixed.ast.Trees.MethodCall,
      scope: Map[String, fixed.core.SymbolId],
      sure: Boolean,
      intType: fixed.ast.Tree => Option[VarType],
      subterm: (fixed.ast.Tree, Map[String, fixed.core.SymbolId], Boolean) => Option[Term],
      fresh: VarType => Term,
      assume: Formula => Unit
  ): Option[Term] =
    def boundedByRecv(extra: Term => Unit): Option[Term] =
      intType(m).map { vt =>
        val v = fresh(vt)
        subterm(m.receiver, scope, sure).foreach(x => assume(Formula.Cmp(CmpOp.Le, v, x)))
        extra(v)
        v
      }

    (s.memberOf(m), m.args, primitiveInt(s, m.receiver)) match
      case (Some(("Bits", "and")), Some(List(b)), Some(inVt)) if inVt.lo == 0 =>
        boundedByRecv(v => subterm(b, scope, sure).foreach(y => assume(Formula.Cmp(CmpOp.Le, v, y))))
      case (Some(("Bits", "shiftRightLogical")), Some(List(d)), Some(inVt)) if inVt.lo == 0 =>
        boundedByRecv { v =>
          d match
            case IntLiteral(k) if k >= 0 =>
              val w = width(inVt)
              val bound =
                if k >= w then Formula.Cmp(CmpOp.Eq, v, Term.Const(0))
                else Formula.Cmp(CmpOp.Le, v, Term.Const(inVt.hi >> k.toInt))
              assume(bound)
            case _ => ()
        }
      case (Some(("BitSize", "bitSize")), None | Some(Nil), Some(inVt)) =>
        Some(Term.Const(BigInt(width(inVt))))
      case (Some(("BitComposition", "countOnes" | "leadingZeros" | "trailingZeros")), None | Some(Nil), Some(inVt)) =>
        intType(m).map { vt =>
          val v = fresh(vt)
          assume(Formula.Cmp(CmpOp.Le, v, Term.Const(BigInt(width(inVt)))))
          v
        }
      case _ => None
