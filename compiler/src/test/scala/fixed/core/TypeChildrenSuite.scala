package fixed.core

import fixed.core.Type.*

/** `Type.children` and `mapChildren` read a layer of the type ([[TypeF]]), whose cases are written by hand. This suite
  * checks them, for a sample of every case, against the types found in the case's fields by reflection, whatever their
  * shape.
  */
class TypeChildrenSuite extends munit.FunSuite:
  import TypeChildrenSuite.*

  test("the samples cover every case of Type"):
    assertEquals(samples.map(_.ordinal).toSet, (0 until caseCount).toSet)
    assertEquals(caseCount, samples.map(_.ordinal).max + 1, "the count is of cases, not of other members")

  test("mapChildren keeps a capability's block, which equality does not see"):
    val names = Names(List(Names.Item(Some("m"), Some("n"), fixed.source.Span(0, 1))))
    val adapted = CapRef(sym, List(a), names)
    adapted.mapChildren(wrap) match
      case r: CapRef => assertEquals(r.names.items, names.items)
      case other     => fail(s"expected a CapRef, got $other")
    assertEquals(adapted, CapRef(sym, List(a)), "a block leaves the capability as it is")

  test("children lists every type in a case's fields, in field order"):
    samples.foreach(t => assertEquals(t.children, fieldTypes(t), t))

  test("a fold joins the parts where it has no case, and a state goes through the parts in order"):
    samples.foreach { t =>
      assertEquals(t.folded[List[Int]] { case TypeF.TypeVarF(id) => List(id) }, variables(t), t)
      assertEquals(t.any { case TypeF.TypeVarF(2) => true }, variables(t).contains(2), t)
      val (seen, same) = t.mapAccumChildren(List.empty[Type])((ts, part) => (ts :+ part, wrap(part)))
      assertEquals((seen, same), (t.children, t.mapChildren(wrap)), t)
    }
    assertEquals(TupleType(List(a, TupleType(List(c)))).depth, 3)
    assertEquals(
      c.foldedAs[List[Int]](_ => TupleType(Nil)) { case TypeF.TypeVarF(id) => List(id) },
      Nil,
      "read before folded"
    )

  test("mapChildren rewrites every type in a case's fields and nothing else"):
    samples.foreach { t =>
      val mapped = t.mapChildren(wrap)
      assertEquals(fieldTypes(mapped), fieldTypes(t).map(wrap), t)
      assertEquals(mapped.ordinal, t.ordinal)
    }

object TypeChildrenSuite:
  /** The cases of `Type`, by reflection: a class for each case with fields, a field of the companion for each other.
    */
  private val caseCount: Int =
    classOf[Type].getDeclaredClasses.count(!_.getName.endsWith("$")) +
      Type.getClass.getDeclaredFields.count(_.getType == classOf[Type])

  private val wrap: Type => Type = t => TupleType(List(t))

  private def variables(t: Type): List[Int] = t match
    case TypeVar(id) => List(id)
    case _           => fieldTypes(t).flatMap(variables)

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
    AppliedVar(3, List(a, b)),
    Generic(List(sym), List(List(a)), ArrowType(c, b, EffectRow.empty))
  )
