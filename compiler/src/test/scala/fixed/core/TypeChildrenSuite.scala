package fixed.core

import scala.compiletime.constValue
import scala.deriving.Mirror

import fixed.core.Type.*

/** `Type.children` and `mapChildren` are written by hand: a derived plate costs more per walk
  * (`docs/baselines/compiler-2026-11-25-cats-eo.md`). This suite checks them, for a sample of every
  * case, against the types found in the case's fields by reflection, whatever their shape.
  */
class TypeChildrenSuite extends munit.FunSuite:
  import TypeChildrenSuite.*

  test("the samples cover every case of Type"):
    assertEquals(samples.map(_.ordinal).toSet, (0 until caseCount[Type]).toSet)

  test("children lists every type in a case's fields, in field order"):
    samples.foreach(t => assertEquals(t.children, fieldTypes(t), t))

  test("mapChildren rewrites every type in a case's fields and nothing else"):
    samples.foreach { t =>
      val mapped = t.mapChildren(wrap)
      assertEquals(fieldTypes(mapped), fieldTypes(t).map(wrap), t)
      assertEquals(mapped.ordinal, t.ordinal)
    }

object TypeChildrenSuite:
  private inline def caseCount[T](using m: Mirror.SumOf[T]): Int = constValue[Tuple.Size[m.MirroredElemTypes]]

  private val wrap: Type => Type = t => TupleType(List(t))

  /** The types in `t`'s fields that no other type in them encloses, in field order. */
  private def fieldTypes(t: Type): List[Type] = t.productIterator.toList.flatMap(outermost)

  private def outermost(x: Any): List[Type] = x match
    case t: Type        => List(t)
    case p: Product     => p.productIterator.toList.flatMap(outermost)
    case i: Iterable[?] => i.toList.flatMap(outermost)
    case _              => Nil

  private val (a, b, c, d) = (PrimType("a"), PrimType("b"), TypeVar(1), TypeVar(2))
  private val sym = SymbolId(5)

  private val samples: List[Type] = List(
    a,
    UnitType,
    NeverType,
    ArrowType(a, b, EffectRow(List(EffectBound(sym, List(c)), EffectBound(sym, Nil), EffectBound(sym, List(d))))),
    ArrowType(TupleType(List(a, c)), b, EffectRow.empty),
    TupleType(List(a, b)),
    IsBound(List(a, b)),
    CapType(Some(a)),
    CapType(None),
    TypeRef(sym, List(a, b)),
    CapRef(sym, List(a, b)),
    SelfType(Some(a)),
    SelfType(None),
    PartType,
    RefinementType(sym, List(SymbolicTerm.LitInt(1))),
    ValueArg(SymbolicTerm.LitInt(1)),
    Layer(sym, List(a, b), c),
    c,
    AppliedVar(3, List(a, b))
  )
