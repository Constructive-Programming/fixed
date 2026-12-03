package fixed.typer

import fixed.ast.{Tree, Trees}
import fixed.core.{SymbolId, Type}
import fixed.util.{DiagCode, Diagnostic, Severity, Span}

/** The check of a declared `Substitutive` (`spec/stdlib.md` Rule S4.7.b; owner's decision of 2026-11-27, "Equality",
  * items 3 and 4): a data type whose `eq` a satisfaction writes may satisfy `Substitutive` in its own package, where
  * every reader of its structure has an empty row and carries the prop of its substitution, `forall (a: T, b: T) -> a
  * == b implies f(a) == f(b)`, `proved` or `assumed`. `pub` is not built, so every reader counts *(author's choice)*:
  * every read of the structure, found by its site ([[ReadSites]]): a read on a parameter of the function or member of
  * the type it stands in, outside lambdas, is a reader that carries the prop; any other read is `E109` at the site; and
  * its derived `show` and a member of a capability it satisfies that a derived field accessor serves are readers too
  * (owner's decision of 2026-12-01, evening, item 6). Its written `lt`, `le` and `compare`, where it satisfies
  * `PartialOrd`, read freely as `eq` does: their substitution follows from the laws of the order it discharges
  * (items 5 and 9 of that decision). Read after the prover (`E109`).
  */
object Substitution:

  /** `E109` for each read of a declared `Substitutive` type's structure that is not through a checked reader
    * ([[ReadSites]]): a read on anything but a parameter of the type of the function or member it stands in, inside a
    * lambda or a nested function, is `E109` at the site; a function or member that reads its own parameter needs an
    * empty row and the prop of its substitution, proved or assumed without resting on `Substitutive` (`counts`); so
    * do the derived readers (`show`, a member a field serves). A law that stands for the substitution of its written
    * order or of `==` must not rest on `Substitutive` either (`unaided`, by the law's qualified name).
    */
  def unproved(s: TyperState, items: List[Tree], counts: Span => Boolean, unaided: String => Boolean)
      : List[Diagnostic] =
    declared(s, items).flatMap { (data, at) =>
      val typeName = s.symbols(data).name
      val sites = ReadSites.of(s, items, data)
      val loose = sites.filter(_.param.isEmpty).map { site =>
        val msg = s"$typeName is not Substitutive: ${site.owner} reads the structure of $typeName here, not " +
          "through a parameter of its own"
        val hint = s"write a reader `fn f(p: $typeName)` with its prop and call it"
        Diagnostic(Severity.Error, DiagCode.E109, site.span, msg, Some(hint))
      }
      val through = sites.filter(_.param.nonEmpty).groupBy(_.key).toList.sortBy(_._2.head.span.start).map((k, ss) =>
        Reader(k, ss.head.owner, ss.exists(_.effects), ss.flatMap(_.param).distinct.sizeIs > 1)
      )
      val named = (through ++ derivedReaders(s, items, data)).distinctBy(_.key)
      circular(s, data, at, unaided) ++ loose ++
        named.flatMap(_.diagnostic(typeName, congruences(s, items, data), counts, at))
    }

  /** A reader by key (`fn:f`, `member:<id>`, `field:n`) and name, whether it performs an effect, and whether it reads
    * two parameters.
    */
  final private case class Reader(key: String, name: String, effects: Boolean = false, two: Boolean = false):
    def diagnostic(typeName: String, props: Map[String, List[Congruence]], counts: Span => Boolean, at: Span)
        : Option[Diagnostic] =
      val form =
        s"`prop …: forall (a: $typeName, b: $typeName) -> a == b implies $name(a) == $name(b)` (or `a.$name()`)"
      val counted = props.getOrElse(key, Nil).filter(c => counts(c.span))
      val unfit = Option.when(counted.nonEmpty && counted.forall(_.compares.nonEmpty))(counted.head.compares).flatten
      val why =
        if effects then Some(s"$name reads the structure of $typeName and performs effects")
        else if two then Some(s"$name reads the structure of two values of $typeName; a prop states one")
        else if counted.isEmpty then
          Some(s"$name reads the structure of $typeName without a proved or assumed prop of its substitution")
        else unfit.map(t => s"the prop of $name's substitution compares values of $t, which is not Substitutive")
      val hint = unfit.filter(_ => !effects && !two)
        .fold(form)(t => s"let $name return a Substitutive type, or make $t Substitutive")
      why.map(w => Diagnostic(Severity.Error, DiagCode.E109, at, s"$typeName is not Substitutive: $w", Some(hint)))

  /** A prop of one reader's substitution: where it is, and the type its `==` compares where that type is not
    * `Substitutive`, so that equal results say nothing.
    */
  final private case class Congruence(span: Span, compares: Option[String])

  /** `E109` for each law that stands for the substitution of `data`'s `==` and, where it satisfies `PartialOrd`, of
    * its written `lt`, `le` and `compare` ([[ReadSites]] reads them freely), and whose proof rests on `Substitutive`:
    * the circle that a reader's prop may not close either (owner's answer of 2026-12-03).
    */
  private def circular(s: TyperState, data: SymbolId, at: Span, unaided: String => Boolean): List[Diagnostic] =
    val name = s.symbols(data).name
    val laws = standIns.filter(l => l.startsWith("Eq.") || has(s, data, "PartialOrd")).map(l => s"$name.$l")
    laws.filterNot(unaided).map { law =>
      val msg = s"$name is not Substitutive: the law $law, on which the substitution of its `==` or order rests, " +
        "is proved through Substitutive"
      Diagnostic(Severity.Error, DiagCode.E109, at, msg, Some("prove the law from the bodies of its members"))
    }

  /** The laws from which the substitution of `==` and of a written order follows. */
  private[typer] val standIns = List(
    "Eq.reflexive",
    "Eq.symmetric",
    "Eq.transitive",
    "StrictPartialOrd.irreflexive",
    "StrictPartialOrd.transitive",
    "PartialOrd.nonStrict",
    "PartialOrd.congruent",
    "PartialOrd.congruentRight",
    "Ord.consistent"
  )

  /** The data types with a declared `eq` that a `satisfies Substitutive` of `items` names, with that block's span. */
  private def declared(s: TyperState, items: List[Tree]): List[(SymbolId, Span)] =
    val cap = s.symbols.prelude.get("Substitutive")
    def reaches(c: SymbolId) = cap.exists(sub => s.members.closure(c).contains(sub.toInt))
    items.collect { case d: Trees.SatisfiesDecl if Merges.capOf(s, d).exists(reaches) => d }.flatMap { d =>
      s.symbols.dataNamed(d.typeName).filter(id => s.declaredEq(Type.TypeRef(id, Nil))).map(_ -> d.span)
    }

  /** The derived readers of `data`: its derived `show`, and a member a field serves, keyed as the field. */
  private def derivedReaders(s: TyperState, items: List[Tree], data: SymbolId): List[Reader] =
    val (blocks, written) = writtenOf(s, items, s.symbols(data).name)
    val show = s.symbols.prelude.get("Show").flatMap(c => s.symbols.membersOf(c).find(_.name == "show"))
      .map(m => s.members.identity(m.id)).filter(id => has(s, data, "Show") && !written(id))
      .map(id => Reader(s"member:$id", "show"))
    show.toList ++ accessors(s, blocks, data, written).map(n => Reader(s"field:$n", n))

  /** The member, by identity (Rule 6.2.a), that the body named `name` in `d` defines, where it is one. */
  private[fixed] def defined(s: TyperState, d: Trees.SatisfiesDecl, name: String): Option[fixed.core.Denotation] =
    Merges.capOf(s, d).toList.flatMap(s.members.definedBy(_, fixed.core.SymKind.Method, name)) match
      case List(e) => Some(s.symbols(s.members.identity(e.member.id)))
      case _       => None

  /** Whether `t` names a data type of `set`, at any depth of its arguments and fields. */
  def holdsAny(symbols: fixed.core.SymbolTable, t: Type, set: Set[SymbolId]): Boolean =
    @annotation.tailrec
    def reach(todo: List[SymbolId], seen: Set[SymbolId]): Boolean = todo match
      case Nil                  => false
      case d :: _ if set(d)     => true
      case d :: rest if seen(d) => reach(rest, seen)
      case d :: rest            =>
        val fields = symbols.variantsOf(d).toList.flatMap(v => symbols.fieldsOf(v.id).toList)
        reach(fields.flatMap(f => fixed.core.Cardinality.dataRefs(symbols, f.info)) ++ rest, seen + d)
    reach(fixed.core.Cardinality.dataRefs(symbols, t), Set.empty)

  /** The members of the capabilities `data`'s satisfactions reach that a derived field accessor serves (Rule 7.4.d):
    * generic code with that capability in its bound reads the field through them.
    */
  private def accessors(
      s: TyperState,
      blocks: List[Trees.SatisfiesDecl],
      data: SymbolId,
      written: Set[SymbolId]
  )
      : List[String] =
    val fields = s.symbols.variantsOf(data).toList match
      case List(v) => s.symbols.fieldsOf(v.id).map(_.name).toSet
      case _       => Set.empty[String]
    derivedNames(s, blocks, written).filter(fields)

  /** The names of the members `blocks`' capabilities reach that no body of theirs defines, by identity. */
  private def derivedNames(s: TyperState, blocks: List[Trees.SatisfiesDecl], written: Set[SymbolId]): List[String] =
    blocks.flatMap(membersOf(s, _)).filterNot(m => written(s.members.identity(m.id))).map(_.name).distinct

  private def membersOf(s: TyperState, d: Trees.SatisfiesDecl): List[fixed.core.Denotation] =
    Merges.capOf(s, d).toList.flatMap(c => s.members.closure(c).toList.map(SymbolId(_))).flatMap(s.symbols.membersOf(_))

  /** The derived members whose substitution no prop of the fragment can state, since they take a function: `fold`,
    * `foldRight`, `find`, `map`, `para` and `unfold` (`Folding`, `Functor`, a capability's member served by a derived
    * one).
    */
  private val unstateable = Set("fold", "foldRight", "find", "map", "para", "unfold")

  /** Whether some type of `items` that declares its `Eq` and satisfies `Substitutive` lets generic code read its
    * structure through a derived member the check cannot see ([[unstateable]]): a type with arguments, whose derived
    * `Folding` and `Functor` read them, or a satisfaction whose capability such a member serves. The premise
    * `Substitutive[N]` at a bound is withheld in such a unit (`spec/stdlib.md` §4.7.a).
    */
  def unchecked(s: TyperState, items: List[Tree]): Boolean = declared(s, items).exists { (data, _) =>
    val (blocks, written) = writtenOf(s, items, s.symbols(data).name)
    s.symbols.typeParamsOf(data).nonEmpty ||
    derivedNames(s, blocks, written).exists(unstateable)
  }

  /** The `satisfies` blocks of the type named `name` and the members their bodies define, by identity. */
  private def writtenOf(s: TyperState, items: List[Tree], name: String)
      : (List[Trees.SatisfiesDecl], Set[SymbolId]) =
    val blocks = items.collect { case d: Trees.SatisfiesDecl if d.typeName == name => d }
    val bodies = blocks.flatMap(d =>
      d.mappings.collect { case m: Trees.InstanceMethod if m.body.isDefined => defined(s, d, m.name) }.flatten
    )
    (blocks, bodies.map(_.id).toSet)

  /** Whether `data` has the prelude capability `cap`, derived or declared. */
  private[typer] def has(s: TyperState, data: SymbolId, cap: String): Boolean =
    s.symbols.prelude.get(cap).exists(c => Satisfaction.holds(s, Type.TypeRef(data, Nil), c, Nil).isDefined)

  private def isData(s: TyperState, t: Tree, data: SymbolId): Boolean = s.typeOf(t).exists(isData(_, data))

  private[typer] def isData(t: Type, data: SymbolId): Boolean = t match
    case Type.TypeRef(id, _) => id == data
    case _                   => false

  /** The props of `items` that state the substitution of one function on `data`, by that function's key. */
  private def congruences(s: TyperState, items: List[Tree], data: SymbolId): Map[String, List[Congruence]] =
    fixed.prover.Props.declared(items).flatMap((_, p) => congruence(s, p, data)).groupMap(_._1)(_._2)

  /** `f` where `p` is `forall (a: T, b: T) -> a == b implies f(a) == f(b)` (or `a.f() == b.f()`), `T` being `data`,
    * with the type the conclusion compares where it is not `Substitutive`.
    */
  private def congruence(s: TyperState, p: Trees.PropDecl, data: SymbolId): Option[(String, Congruence)] =
    import Trees.BinOperator.Eq
    p.body match
      case Trees.ForallExpr(List(x, y), None, Trees.Implies(Trees.BinOp(Eq, l, r, _), Trees.BinOp(Eq, fa, fb, _), _), _)
          if List(x, y).forall(isData(s, _, data)) && named(l, x.name) && named(r, y.name) =>
        applied(s, fa, x.name).filter(f => applied(s, fb, y.name).contains(f)).map(_ ->
          Congruence(p.span, unsubstitutive(s, fa)))
      case _ => None

  /** `t`'s type, rendered, where it is not `Substitutive` ([[Merges.structural]]). */
  private def unsubstitutive(s: TyperState, t: Tree): Option[String] =
    import fixed.core.render
    s.typeOf(t).fold(Some("?"))(ty => Merges.structural(s, ty).map(_ => s.symbols.render(ty)))

  private def named(t: Tree, name: String): Boolean = t match
    case Trees.Ident(n, _) => n == name
    case _                 => false

  /** The key of what `t` applies to the binder `arg` alone: `f(arg)`, or `arg.f()` by what the call resolves to (a
    * field, or a member by identity, Rule 6.2.a), so that a prop covers that member and no other of its name.
    */
  private def applied(s: TyperState, t: Tree, arg: String): Option[String] = t match
    case Trees.Apply(Trees.Ident(f, _), List(a), _) if named(a, arg)                    => Some(s"fn:$f")
    case c @ Trees.MethodCall(r, m, args, _) if named(r, arg) && args.forall(_.isEmpty) =>
      s.types.resolution(c).collect {
        case _: Resolution.Field             => s"field:$m"
        case Resolution.CapMember(_, member) => s"member:${s.members.identity(member)}"
      }
    case _ => None
