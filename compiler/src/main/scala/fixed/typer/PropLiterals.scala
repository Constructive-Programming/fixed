package fixed.typer

import fixed.ast.{Tree, Trees}
import fixed.core.{SymKind, SymbolId, Type}
import fixed.prover.{Props, VarType}
import fixed.util.{DiagCode, Span}

/** An integer literal of a prop body at a type parameter (`spec/properties.md` Rule P4.2, owner's decision of
  * 2026-11-30, item 7) is a condition of the prop, which speaks of the types in which its literals fit. It is checked
  * where the type is known: at each instantiation the program writes, of a capability or a data type, a satisfaction's
  * capability included (`is Sum of u8`, `Box satisfies Sum of u8`, `Pair of i8`, through an alias too), and at each
  * refinement of an integer type (`n: u8 is small()`, one of a result or in a function type too); one that does not fit is `T023`, as in code.
  */
object PropLiterals:

  /** A literal `value` of the prop named `prop`, of the type parameter `at`. */
  final private case class Lit(value: BigInt, at: SymbolId, prop: String)

  /** `s` with a `T023` for each literal of a prop of `items` that does not fit a type it is instantiated at. */
  def check(s: TyperState, items: List[Tree]): TyperState =
    val lits = literals(s, items)
    if lits.isEmpty then s
    else
      instances(s).foldLeft(s) { case (si, (at, prim, span)) =>
        lits.filter(_.at == at).flatMap(misfit(_, prim)).foldLeft(si)(_.error(DiagCode.T023, span, _))
      }

  /** The integer literals of the props of `items` whose type is a type parameter. */
  private def literals(s: TyperState, items: List[Tree]): List[Lit] =
    Props.declared(items).flatMap { (name, p) =>
      LiteralChecks.signedLiterals(Trees.subtrees(p.body)).flatMap((_, v, l) =>
        s.typeOf(l).collect { case Type.TypeRef(id, _) if s.symbols(id).kind == SymKind.TypeParam => Lit(v, id, name) }
      )
    }

  /** Each type parameter an integer type is known for, with that type's name and the span to report. */
  private def instances(s: TyperState): List[(SymbolId, String, Span)] =
    val written = s.symbols.written.reverse.flatMap((t, span) =>
      Members.expandAliases(s.symbols, List(t)).flatMap {
        case Satisfaction.Applied(head, args) =>
          s.symbols.typeParamsOf(head).zip(Satisfaction.typeArgs(args)).collect { case (p, Type.PrimType(n)) =>
            (p, n, span)
          }
        case _ => Nil
      }
    )
    val refined = s.symbols.denotations.toList.flatMap { d =>
      val own = s.symbols.refinementsOf(d.id)
      val places = d.info match
        case Type.ArrowType(lhs, ret, _) => (ret -> own) :: Members.params(lhs).zip(s.symbols.inputsOf(d.id))
        case t                           => List(t -> own)
      places.collect { case (Type.PrimType(n), rs) =>
        rs.flatMap(r => constrained(s, r.generator)).map((_, n, d.span))
      }.flatten
    }
    written ++ refined

  /** The type parameter a refinement generator `fn … -> cap of N` constrains. */
  private def constrained(s: TyperState, gen: SymbolId): Option[SymbolId] = s.symbols(gen).info match
    case Type.ArrowType(_, Type.CapType(Some(Type.TypeRef(p, _))), _) => Some(p)
    case _                                                            => None

  /** The message of `T023` where `lit` does not fit the integer type `prim`. */
  private def misfit(lit: Lit, prim: String): Option[String] =
    VarType.integer(prim).filterNot(_.contains(lit.value)).map { vt =>
      s"${lit.value} is out of the range of $prim (${vt.lo} to ${vt.hi}): a literal of prop ${lit.prop}, at $prim here; " +
        "a prop speaks of the types its literals fit"
    }
