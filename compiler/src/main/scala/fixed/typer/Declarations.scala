package fixed.typer

import scala.collection.immutable.BitSet

import fixed.ast.{Tree, Trees}
import fixed.core.{Denotation, EffectRow, SymKind, SymbolId, Type, TypeF, render}
import fixed.diagnostics.*

/** Declaration-level capability checks (`docs/plans/phase-3.1-capability-closure.md` §3.2, §3.5),
  * run after body typing: `satisfies` blocks against their capability, inherited-member conflicts
  * between a capability's parents (Rule 6.2), and the props of capabilities, data types and
  * satisfactions ([[PropTyper]], `spec/properties.md` §3).
  */
object Declarations:

  def check(s: TyperState, items: List[Tree]): TyperState =
    items.foldLeft(s) {
      case (si, d: Trees.SatisfiesDecl) =>
        Merges.stated(PropTyper.satisfiesProps(twoBodies(satisfiesBodies(satisfies(si, d), d), d, items), d), d)
      case (si, d: Trees.CapDecl) =>
        PropTyper.capProps(si.symbols.scope.get(d.name).fold(si)(cap => capBodies(restating(si, cap), cap, d)), d)
      case (si, d: Trees.DataDecl) => PropTyper.dataProps(dataDefaults(si, d), d)
      case (si, _)                 => si
    }

  /** Type each default expression of a `data` variant's fields against the field's declared type (Rule 8.1.a). */
  private def dataDefaults(s: TyperState, d: Trees.DataDecl): TyperState =
    s.symbols.scope.get(d.name).filter(s.symbols(_).kind == SymKind.Data).fold(s) { data =>
      val ctx = Context(s.symbols.typeParamsOf(data).map(p => s.symbols(p).name -> p).toMap, s.symbols.scope, data)
      d.variants.zip(s.symbols.variantsOf(data)).foldLeft(s) { case (si, (v, vsym)) =>
        v.fields.zip(s.symbols.fieldsOf(vsym.id)).foldLeft(si) { case (sj, (f, fsym)) =>
          f.default.fold(sj)(expr => Typer.typedExpr(sj, expr, Proto.ExpectedType(fsym.info))(using ctx)._1)
        }
      }
    }

  /** The items of a block written on capability reference `t` (Rule 6.2.f): each names a member of
    * the capability (`T001`), the short form `-> n` one with one instance method, its own or inherited (`T001`), and
    * no member is named twice (`T003`).
    */
  def block(s: TyperState, t: Type): TyperState =
    t match
      case r @ Type.CapRef(cap, _, _) if !r.names.isEmpty =>
        val members = s.members.names(cap)
        val methods = s.members.names(cap, Some(SymKind.Method))
        val name = s.symbols(cap).name
        r.names.items.foldLeft((s, Set.empty[String])) { case ((si, seen), item) =>
          item.target(methods) match
            case None =>
              val msg = s"`-> ${item.rename.getOrElse("")}` renames the one instance method of a capability, and " +
                s"$name has ${methods.size}"
              (si.error(DiagCode.T001, item.span, msg), seen)
            case Some(m) if !members(m) => (si.error(DiagCode.T001, item.span, s"`$m` is not a member of $name"), seen)
            case Some(m) if seen(m) => (si.error(DiagCode.T003, item.span, s"`$m` is named twice in this block"), seen)
            case Some(m)            => (si, seen + m)
        }._1
      case Type.IsBound(bs) => Merges.validate(s, bs)
      case _                => s

  /** `E066` (Rule 8.4.c) for each of the program's satisfactions of a pair that already has one, built in
    * ([[provided]]), declared by the prelude or, without a name too, by the program before it (a singular capability's
    * is [[singular]]'s to report): it must be named, and named satisfactions are not built.
    * Returns the other items, which [[check]] then checks.
    */
  def restated(s: TyperState, items: List[Tree], prelude: List[Trees.SatisfiesDecl]): (TyperState, List[Tree]) =
    def capName(d: Trees.SatisfiesDecl) = d.capRef match
      case r: Trees.CapRef => r.name
      case _               => ""
    def preludes(n: String) = s.symbols.prelude.get(n).exists(s.symbols.scope.get(n).contains)
    val singulars = Resources.singular(s.symbols, items)
    val twice = items.collect { case d: Trees.SatisfiesDecl => d }
      .groupBy(d => instance(s, d).filterNot((c, _) => singulars(c)).map(d.typeName -> _))
      .collect { case (Some(_), same) => same.sortBy(_.span.start).drop(1) }.flatten.toSet
    val (again, others) = items.partition {
      case d: Trees.SatisfiesDecl if twice(d) => true
      case d: Trees.SatisfiesDecl             =>
        val (t, c) = (d.typeName, capName(d))
        val primitive = Satisfaction.primitives(t)
        preludes(c) && (primitive || preludes(t)) &&
        ((primitive || t == "String") && provided(t, c) ||
          prelude.exists(p => p.typeName == t && capName(p) == c))
      case _ => false
    }
    val reported = again.collect { case d: Trees.SatisfiesDecl =>
      Diagnostic(Severity.Error, DiagCode.E066, d.span, s"${d.typeName} already satisfies ${capName(d)}; add `as X`")
    }
    (s.report(reported), others)

  /** A `singular cap` (`docs/plans/resource-ownership.md`, "Singular capabilities"): a type has at most one
    * satisfaction of it, whatever its `of` arguments, declared beside the type's own `data` declaration (`E066`).
    * A satisfaction of a capability that extends a singular one reaches it too (Rule 8.4.e): it is foreign where the
    * singular capability's own would be, and every path to the singular capability must agree on its arguments and
    * give each of its members at most one body, so `H satisfies Resource of E` beside `H satisfies Closeable`
    * (`cap Closeable extends Resource of E`, adding only its own members) is one satisfaction of `Resource`.
    * Named satisfactions and `using` are not built (`P099`), so neither can select or replace one.
    */
  def singular(s: TyperState, items: List[Tree]): TyperState =
    val symbols = s.symbols
    val isSingular = Resources.singular(symbols, items)
    val own = items.collect { case d: Trees.DataDecl => d.name }.toSet
    def error(d: Trees.SatisfiesDecl, text: String) = Diagnostic(Severity.Error, DiagCode.E066, d.span, text)

    /** Each satisfaction with its written capability and the singular capabilities that capability's chain reaches. */
    val sats = items.collect {
      case d @ Trees.SatisfiesDecl(_, r: Trees.CapRef, _, _) =>
        val cap = symbols.scope.get(r.name).flatMap(symbols.capability)
        val reached = cap.toList.flatMap(c => MemberTables.reached(symbols, c, None, BitSet.empty).map(_._1))
        (d, r.name, cap, reached.distinct.filter(isSingular))
    }.filter(_._4.nonEmpty)
    def through(name: String, sing: SymbolId) =
      if symbols(sing).name == name then "" else s" (through $name)"
    val foreign = sats.collect {
      case (d, name, _, sing :: _) if !own(d.typeName) =>
        error(
          d,
          s"${d.typeName} cannot satisfy singular capability ${symbols(sing).name}${through(name, sing)} here: " +
            s"only the declaration of ${d.typeName} may"
        )
    }
    val repeated = sats.filter((_, _, cap, _) => cap.exists(isSingular))
      .groupBy((d, name, _, _) => (d.typeName, name)).values.flatMap(_.sortBy(_._1.span.start).drop(1)).map {
        (d, name, _, _) =>
          error(
            d,
            s"${d.typeName} already satisfies singular capability $name; a singular capability has one satisfaction per type"
          )
      }

    /** Per data type: the paths to each singular capability must agree on its arguments, and at most one satisfaction gives each of its members a body. */
    val byType = sats.groupBy(_._1.typeName).toList.flatMap { (typeName, here) =>
      symbols.scope.get(typeName).filter(symbols(_).kind == SymKind.Data).toList.flatMap { data =>
        val paths = Resources.reached(symbols, Type.TypeRef(data, Nil))
        val ordered = here.sortBy(_._1.span.start)
        val disagree = paths.groupBy(_._1).toList.collect {
          case (sing, ps) if isSingular(sing) && ps.map(_._2).distinct.size > 1 =>
            ordered.filter(_._4.contains(sing)).drop(1).map { (d, name, _, _) =>
              val capability = symbols(sing).name
              error(
                d,
                s"${d.typeName} already satisfies singular capability $capability with other arguments" +
                  s"${through(name, sing)}; a singular capability has one satisfaction per type"
              )
            }
        }.flatten
        val bodies = ordered.flatMap { (d, name, cap, _) =>
          cap.toList.flatMap(c => MemberTables.givenBodies(symbols, s.members)(c, d)).collect {
            case (m, _) if isSingular(m.owner) => (m, d, name)
          }
        }
        val twice = bodies.groupBy(_._1.id).values.toList.flatMap(_.drop(1)).map { (m, d, name) =>
          error(
            d,
            s"${d.typeName} already gives `${m.name}` of singular capability ${symbols(m.owner).name} a body" +
              s"${through(name, m.owner)}; a singular capability has one satisfaction per type"
          )
        }
        disagree ++ twice
      }
    }
    s.report((foreign ++ repeated ++ byType).distinctBy(_.span))

  /** `T satisfies C`: every mapping names a constructor requirement `C` itself declares (Rule
    * 8.1.a) at most once, a constructor mapping's variant fields fit the requirement's
    * parameters, and every such requirement is mapped or `impossible` (Rule 8.1.b). Requirements
    * inherited through `extends` are covered by their own satisfactions or by derivation. What is no capability,
    * a refinement among it (Rule 6.3.4), is `T010`: nothing else reads such a block.
    */
  private def satisfies(s: TyperState, d: Trees.SatisfiesDecl): TyperState =
    def refused(why: String, hint: String) =
      s.error(DiagCode.T010, d.capRef.span, s"${d.typeName} cannot satisfy $why", Some(hint))
    def refinement(name: String) = refused(
      s"`$name`: what takes arguments refines a type, and no type satisfies a refinement",
      "state the condition on a member of a capability without arguments, as in " +
        "`cap Mk: fn mk(i: u64) -> u64 is above(5)`; a body that does not meet it is `E107`"
    )
    def alias(name: String, of: Type) =
      val parts = Members.expandAliases(s.symbols, List(of).flatMap { case Type.IsBound(bs) => bs; case t => List(t) })
      val each = parts.map(s.symbols.render)
      if parts.isEmpty || !parts.forall { case _: Type.CapRef => true; case _ => false } then other(name)
      else
        val whole = if each.sizeIs > 1 then s", or declare `cap $name extends ${each.mkString(" + ")}`" else ""
        refused(
          s"`$name`: it is an alias of ${each.mkString(" + ")}, which is a bound",
          s"write ${each.map(c => s"`${d.typeName} satisfies $c`").mkString(" and ")}$whole"
        )
    def other(name: String) = refused(s"`$name`: it is not a capability", "name a capability after `satisfies`")
    d.capRef match
      case Trees.CapRef(name, _, _) =>
        val named = s.symbols.scope.get(name)
        named.flatMap(s.symbols.capability) match
          case Some(cap) if s.ownLaws.exists((c, own) => c == cap && own.valueParams.nonEmpty) => refinement(name)
          case Some(cap)                                                                       => mappings(s, d, cap)
          case None                                                                            =>
            named.map(s.symbols(_)).fold(s)(n =>
              if n.kind == SymKind.TypeAlias then alias(name, n.info) else other(name)
            )
      case Trees.RefinementCall(name, _, _) => refinement(name)
      case Trees.PrimitiveType(name, _)     => other(name)
      case _                                => s

  private def mappings(s: TyperState, d: Trees.SatisfiesDecl, cap: SymbolId): TyperState =
    val requirements = s.symbols.membersOf(cap).filter(_.kind == SymKind.StaticMethod).map(m => m.name -> m).toMap
    val mapped = d.mappings.collect { case m: Trees.SatisfiesMapping => m }
    val capName = s.symbols(cap).name
    val (s0, _) = mapped.foldLeft((s, Set.empty[String])) { case ((si, seen), m) =>
      val name = m.capCtor
      if !requirements.contains(name) then
        (si.error(DiagCode.T014, m.span, s"$capName has no constructor requirement $name"), seen)
      else if seen(name) then (si.error(DiagCode.T014, m.span, s"$name is mapped more than once"), seen)
      else
        val si1 = m match
          case c: Trees.ConstructorMapping =>
            Invariants.mapping(
              constructor(
                Floats.built(
                  Callbacks.kept(si, requirements(name).id, c.span),
                  c.span,
                  si.symbols.dataNamed(d.typeName)
                ),
                d.typeName,
                c,
                requirements(name)
              ),
              d.typeName,
              c
            )
          case c: Trees.SelfMapping => Callbacks.kept(si, requirements(name).id, c.span)
          case _                    => si
        (si1, seen + name)
    }
    val s1 = Invariants.satisfaction(s0, d, cap)
    val written = d.mappings.collect { case fn: Trees.StaticMethod if fn.body.isDefined => fn.name }
    val builtIn = Satisfaction.primitives(d.typeName) && provided(d.typeName, s.symbols.preludeName(cap)) ||
      Satisfaction.providedOnData(s.symbols, s.symbols.dataNamed(d.typeName), s.symbols.preludeName(cap))
    val unmapped = requirements.values.filterNot(m =>
      builtIn || mapped.exists(_.capCtor == m.name) || written.contains(m.name) || s.symbols.hasDefault(m.id)
    )
    val missing = unmapped.map(_.name).toList.sorted ++ undefined(s1, d, cap)
    if missing.isEmpty then elementless(s1, d, cap)
    else
      s1.error(
        DiagCode.T010,
        d.span,
        s"${d.typeName} does not satisfy $capName: missing ${missing.mkString(", ")}",
        s.symbols.dataNamed(d.typeName).flatMap(id => Members.notFunctor(s.symbols, Type.TypeRef(id, Nil), cap))
          .orElse(PartLanes.hint(missing))
      )

  /** The capability block `d`'s clause names, with the arguments it writes in terms of `params`, the satisfying data
    * type's parameters, read as the Namer read it.
    */
  def clauseOf(symbols: fixed.core.SymbolTable, d: Trees.SatisfiesDecl, params: List[Type])
      : (fixed.core.SymbolTable, Option[Type.CapRef]) =
    val own = params.collect { case Type.TypeRef(id, Nil) => symbols(id).name -> id }.toMap
    val (table, clause) = Namer.clause(symbols, own, d.capRef)
    (table, clause.collect { case c: Type.CapRef => c })

  /** Whether `t` names a capability's parameter: an argument a `satisfies` clause does not write. */
  private def open(s: TyperState, t: Type): Boolean = t.any {
    case TypeF.TypeRefF(id, _)
        if s.symbols(id).kind == SymKind.TypeParam && s.symbols(id).owner != SymbolId.Root &&
          s.symbols(s.symbols(id).owner).kind == SymKind.Cap =>
      true
  }

  /** Rule 5.3: a capability without an `of` clause whose members use `Part` takes it from the satisfying type's last
    * argument, so a type without arguments cannot satisfy it (`T010`), unless an `extends` clause on the way from
    * `clause` writes it.
    */
  private def elementless(s: TyperState, d: Trees.SatisfiesDecl, cap: SymbolId): TyperState =
    lazy val clause = clauseOf(s.symbols, d, Nil)._2
    val bare = s.symbols.dataNamed(d.typeName).forall(s.symbols.typeParamsOf(_).isEmpty)
    def ofless(c: SymbolId) =
      !s.symbols.membersOf(c).exists(m => m.kind == SymKind.TypeParam || m.kind == SymKind.ValueParam)
    val parted = s.members.closure(cap).iterator.map(SymbolId(_)).filter(_ => bare).find(c =>
      ofless(c) && s.symbols.membersOf(c).exists(m => m.info.contains(Type.PartType)) &&
        Members.argumentsAt(s, clause, c, Nil)._2.isEmpty
    )
    parted.fold(s)(c =>
      s.error(
        DiagCode.T010,
        d.span,
        s"${d.typeName} does not satisfy ${s.symbols(cap).name}: ${s.symbols(c).name} uses `Part`, the element type a " +
          s"type takes from its last argument, and ${d.typeName} has none (Rule 5.3)",
        Some(passOn(s, cap, c))
      )
    )

  /** The hint for [[elementless]]: a capability with a `Part` of its own that extends `c` bare passes it on, else `c`
    * needs an `of` clause.
    */
  private def passOn(s: TyperState, cap: SymbolId, c: SymbolId): String =
    val name = s.symbols(c).name
    s.members.closure(cap).iterator.map(SymbolId(_))
      .filter(e => MemberTables.supers(s.symbols, e).contains(Type.CapRef(c, Nil)))
      .flatMap(e =>
        Members.partParam(s.symbols, e).map(p =>
          s"write `extends $name of ${s.symbols(p).name}` in `${s.symbols(e).name}`"
        )
      )
      .nextOption()
      .getOrElse(s"give `$name` an `of` clause that names the element type")

  /** Whether the compiler or the prelude's code provides capability `cap` for the primitive type or `String` named `t`
    * (`spec/stdlib.md` §4): `Show`, `Clone` and `StrictPartialOrd` for all of them, `Eq`, `PartialOrd`,
    * `Ord` and `Substitutive` for all but `f32` and `f64` (§4.9), `Numeric` and `FromInteger` for the numeric types,
    * `Parseable` for them too, `Concat` for `String`, `Boolean` for `bool`, `Limits` and `ToInteger` for the integer types,
    * `Float` for `f32` and `f64`, `ToFloat` for the numeric types.
    */
  private def provided(t: String, cap: String): Boolean =
    cap match
      case "Show" | "Clone" | "StrictPartialOrd"               => true
      case "Eq" | "PartialOrd" | "Ord" | "Substitutive"        => t != "f32" && t != "f64"
      case "Numeric" | "FromInteger" | "Parseable" | "ToFloat" => !Set("String", "Array", "bool", "char")(t)
      case "Concat"                                            => t == "String"
      case "Boolean"                                           => t == "bool"
      case "Limits" | "ToInteger" | "Bits" | "BitSize" | "BitComposition" | "BitRotation" =>
        fixed.prover.VarType.named(t).exists(_ != fixed.prover.VarType.Bool)
      case "SignedBits" => fixed.prover.VarType.named(t).exists(_.lo < 0)
      case "Text"       => t == "String"
      case "Float"      => t == "f32" || t == "f64"
      case _            => false

  /** Members of `cap` and of what it `extends`, but not its own constructor requirements (mapped
    * instead), that `d` leaves without a body, a default or a derivation (P6 D17). A member a
    * nearer capability redeclares (`Optional.fold` over `Folding.fold`) is that one. A capability
    * the type satisfies in a declaration of its own is checked there.
    */
  private def undefined(s: TyperState, d: Trees.SatisfiesDecl, cap: SymbolId): List[String] =
    val data = s.symbols.dataNamed(d.typeName)
    val self = Merges.named(s.symbols, d.typeName)
    val own = s.symbols.satisfactionsOf(self).collect { case Type.CapRef(c, _, _) => c }.toSet
    val builtin = data.isEmpty || data.exists(s.symbols.builtinData)
    def needed(k: SymbolId) = (k == cap || !own(k)) && !(builtin && provided(d.typeName, s.symbols.preludeName(k))) &&
      !Satisfaction.providedOnData(s.symbols, data, s.symbols.preludeName(k))

    /** A member that restates one of a capability the type satisfies elsewhere is defined there. */
    def restatedElsewhere(m: Denotation) =
      val root = s.symbols(s.members.identity(m.id)).owner
      root != cap && own(root)
    val written = writtenEntries(s, d, cap).map(e => s.members.identity(e.member.id)).toSet

    def defined(m: Denotation) = written(s.members.identity(m.id)) || s.bodies.of(s, self, m.id).isDefined ||
      s.symbols.hasDefault(m.id) ||
      data.exists(Satisfaction.derives(s, _, m)) || fromCompare(m) || fromLt(m)

    /** `le` of `PartialOrd`, which a type that writes no `le` takes from its `lt` as `a == b || a < b` (`spec/stdlib.md`
      * §4.8); a missing `lt` is reported as such.
      */
    def fromLt(m: Denotation) = s.symbols.preludeName(m.owner) == "PartialOrd" && m.name == "le"

    /** `lt` and `le` of a satisfaction of `Ord` are its `compare`'s (`spec/stdlib.md` §4.8). */
    def fromCompare(m: Denotation) = Set("StrictPartialOrd", "PartialOrd")(s.symbols.preludeName(m.owner)) &&
      s.symbols.prelude.get("Ord").exists(ord => s.members.closure(cap).contains(ord.toInt))

    /** A member by the name `cap` gives it, else, where a block excludes it there, as `Cap.member`. */
    val local = MemberTables.table(s.symbols, cap).values.flatMap(_.toList).flatMap((n, es) =>
      es.map(e => s.members.identity(e.member.id) -> n)
    ).toMap
    def shown(m: Denotation) = local.getOrElse(s.members.identity(m.id), s"${s.symbols(m.owner).name}.${m.name}")
    MemberTables.entries(s.symbols, cap)
      .filter(e => needed(e.cap) && (e.member.kind == SymKind.Method || e.cap != cap))
      .map(_.member).filterNot(restatedElsewhere).distinctBy(m => s.members.identity(m.id))
      .filterNot(defined).map(shown).distinct.sorted

  /** The members of `cap` that `d`'s bodies define ([[MemberTables.definedBy]]). */
  private def writtenEntries(s: TyperState, d: Trees.SatisfiesDecl, cap: SymbolId): List[MemberEntry] =
    d.mappings.collect {
      case fn: Trees.StaticMethod if fn.body.isDefined => (SymKind.StaticMethod, fn.name)
      case fn: Trees.FnLike if fn.body.isDefined       => (SymKind.Method, fn.name)
    }.flatMap((kind, name) => s.members.definedBy(cap, kind, name))

  /** `Variant as req`, written in `typeName`'s `satisfies`: the variant's fields unify with the
    * requirement's parameters, `Self` being the satisfying data type and `Part` its element type.
    */
  private def constructor(s: TyperState, typeName: String, mapping: Trees.ConstructorMapping, req: Denotation)
      : TyperState =
    val (variant, span) = (mapping.variant, mapping.span)
    s.symbols.dataNamed(typeName) match
      case None       => s
      case Some(data) =>
        s.symbols.variantsOf(data).find(_.name == variant) match
          case None    => s.error(DiagCode.T001, span, s"not found: variant $typeName.$variant")
          case Some(v) =>
            val (s1, args) = Members.freshArgs(s, data)
            val self = Type.TypeRef(data, args)
            val (s2, sig) =
              Members.instantiate(
                s1,
                req.info,
                Members.Subst(
                  scala.collection.immutable.IntMap.empty,
                  Set(req.id, req.owner),
                  Some(self),
                  Satisfaction.typeArgs(args).lastOption
                )
              )
            val (s3, fields) = Members.fieldTypes(s2, data, args, v.id, freshVariant = true)
            val params = Members.paramTypes(sig)

            /** Rule 8.1.a: trailing fields with a default may be absent from the requirement. */
            val omitted = s3.symbols.fieldsOf(v.id).drop(params.size).toList
            if params.size > fields.size || !omitted.forall(f => s3.symbols.hasDefault(f.id)) then
              s3.error(
                DiagCode.T010,
                span,
                s"$typeName.$variant has ${fields.size} field(s), ${req.name} takes ${params.size}" +
                  (if params.size < fields.size then " (the extra fields need defaults)" else "")
              )
            else
              params.zip(fields).foldLeft(s3) { case (si, (p, f)) =>
                si.unifying.unify(p, f, Members.isNumeric(si, _)) match
                  /** A field may refine an `is ...` parameter (Rule 8.1.a): it must satisfy the bound. */
                  case Right(u) =>
                    u.obligations.foldLeft(si.copy(unifier = u.copy(obligations = Nil))) { case (sj, (value, bound)) =>
                      Satisfaction.discharge(sj, value, bound, span)
                    }
                  case Left(_) =>
                    val r = si.symbols.render
                    si.error(
                      DiagCode.T010,
                      span,
                      s"$typeName.$variant field ${r(si.unifier.zonk(f))} does not fit ${req.name}'s ${r(si.unifier.zonk(p))}"
                    )
              }

  /** Rule 6.1.1 phase 1: a capability's default method bodies, typed against an abstract `Self` —
    * the capability's own anonymous bound, so only what the capability promises is available.
    */
  private def capBodies(s: TyperState, cap: SymbolId, d: Trees.CapDecl): TyperState =
    val params = s.symbols.typeParamsOf(cap)
    val self = defaultSelf(cap, params)
    withBodies(s, d.body) { (si, fn, kind) =>
      si.symbols.membersOf(cap).find(m => m.kind == kind && m.name == fn.name).fold(si) { m =>
        val sub =
          Members.Subst(Members.Subst.of(Nil, Nil), Set.empty, Some(self), Option.when(params.isEmpty)(Type.PartType))
        given Context =
          scope(si, cap, params ++ si.symbols.typeParamsOf(m.id), Members.partParam(si.symbols, cap))
            .copy(self = Some(self))
        memberBody(si, m, sub)(method(_, fn, m.id, _, Option.when(kind == SymKind.Method)(self)))
      }
    }

  /** The `Self` a default body of `cap` is typed with: its bound, at its parameters, or at a rigid `Part` where it has
    * none (§5.3: `Part` is then its implicit element type), so that `Part` is one type in the body and on its
    * members' receivers; the backend maps it to the satisfying type's last argument.
    */
  def defaultSelf(cap: SymbolId, params: List[SymbolId]): Type =
    Type.IsBound(List(Type.CapRef(
      cap,
      if params.isEmpty then List(Type.PartType) else params.map(Type.TypeRef(_, Nil))
    )))

  /** `satisfies` method bodies (§8.3): each is typed against the capability member it implements,
    * with `Self` the satisfying type and `Part` its element type.
    */
  private def satisfiesBodies(s: TyperState, d: Trees.SatisfiesDecl): TyperState =
    Merges.capOf(s, d).fold(s) { cap =>
      /** Rigid, like a capability's default body: the body is compiled once for every argument. */
      val self = s.symbols.dataNamed(d.typeName) match
        case Some(data) => Type.TypeRef(data, s.symbols.ownArguments(data))
        case None       => Type.PrimType(d.typeName)
      val recvArgs = self match
        case Type.TypeRef(_, args) => args
        case _                     => Nil
      val (table, clause) = clauseOf(s.symbols, d, recvArgs)
      withBodies(s.copy(symbols = table), d.mappings) { (si, fn, kind) =>
        si.members.definedBy(cap, kind, fn.name) match
          case Nil => si.error(DiagCode.T014, fn.span, s"${si.symbols(cap).name} has no member ${fn.name}")
          case several @ (_ :: _ :: _) =>
            val shown = several.map(e => s"${si.symbols(e.cap).name}.${fn.name}").mkString(", ")
            si.error(
              DiagCode.E067,
              fn.span,
              s"this body of `${fn.name}` may define ${several.size} members of ${si.symbols(cap).name}: $shown",
              Some("satisfy the capability that declares the member meant in a `satisfies` declaration of its own")
            )
          case List(e) =>
            val (args, part) = Members.argumentsAt(si, clause, e.cap, recvArgs)

            /** An argument the clause leaves open (`C satisfies Bytes`, a parameter of `Bytes`) stays fresh. */
            val written = si.symbols.typeParamsOf(e.cap).zip(args).filterNot((_, a) => open(si, a))
            val sub =
              Members.Subst(Members.Subst.of(written.map(_._1), written.map(_._2)), Set(e.cap), Some(self), part)
            val si1 = fn.params.foldLeft(si)((sj, p) => sj.reservedName(p.name, p.span))
            given Context = scope(si1, cap, si1.symbols.typeParamsOf(e.member.id)).copy(self = Some(self))
            memberBody(si1, e.member, sub) { (sj, sig) =>
              method(conform(sj, fn, sub, sig), fn, e.member.id, sig, Option.when(kind == SymKind.Method)(self))
            }
      }
    }

  /** Rule 6.1.1, phase 2: the types a `satisfies` body writes on its parameters and its result,
    * resolved like a signature's with the satisfying type's parameters in scope and read at the
    * satisfying type, must fit the requirement's signature `sig` (`T002`). A type variable written
    * there stands for one of the requirement's type variables, under any name and with the bounds
    * it restates (`T010`), never for another type (`o: Strng` where `Self` is required); an
    * anonymous bound `is C` is checked as a bound. The applied types written there are checked at
    * what their variables stand for. A wrong number of parameters is [[method]]'s to report.
    */
  private def conform(s: TyperState, fn: Trees.FnLike, sub: Members.Subst, sig: Type): TyperState =
    /** The result is `()` when none is written. */
    val params = fn.params.map(_.typeAnn)
    val own = sub.self match
      case Some(Type.TypeRef(_, args)) => args.collect { case Type.TypeRef(id, Nil) => s.symbols(id).name -> id }.toMap
      case _                           => Map.empty
    val trees = params :+ fn.returnType.getOrElse(Trees.UnitType(fn.span))
    val (table, types, diags) = Namer.translateAll(s.symbols, List(own, s.symbols.scope), SymbolId.Root, trees)
    val (s0, Type.TupleType(rowed)) = Rows.inferred(s, Type.TupleType(types)): @unchecked
    val written = Type.ArrowType(Type.TupleType(rowed.init), rowed.last, EffectRow.empty)
    val introduced = (s.symbols.nextId until table.nextId).map(SymbolId(_)).filter(id =>
      table(id).kind == SymKind.TypeParam && table(id).owner == SymbolId.Root
    ).toList
    val applied = table.written.take(table.written.size - s.symbols.written.size)

    /** One instantiation, so that the written types, their variables and the applied types share fresh variables. */
    val (s1, Type.TupleType(List(at, Type.TupleType(vars), Type.TupleType(wrote)))) = Members.instantiate(
      s0.copy(symbols = table.copy(written = s.symbols.written)).report(diags),
      Type.TupleType(List(
        written,
        Type.TupleType(introduced.map(Type.TypeRef(_, Nil))),
        Type.TupleType(applied.map(_._1))
      )),
      sub.copy(freshOwners = Set(SymbolId.Root))
    ): @unchecked
    val s3 = (at, sig) match
      case (Type.ArrowType(wl, wr, _), Type.ArrowType(rl, rr, _)) if Members.params(rl).sizeIs == params.size =>
        val pairs = (params ++ fn.returnType).zip(Members.params(wl).zip(Members.params(rl)) :+ (wr, rr))
        val s2 = pairs.foldLeft(s1) { case (si, (t, (w, req))) => Typer.unify(si, t.span, req, w) }

        /** A variable that stands for a type which is not a variable, where it is first written. */
        def standsFor(si: TyperState, id: SymbolId, v: Type): TyperState =
          si.unifier.zonk(v) match
            case Type.TypeVar(_)                                                 => si
            case Type.TypeRef(p, Nil) if si.symbols(p).kind == SymKind.TypeParam => si
            case other                                                           =>
              pairs.find((_, types) => types._1.contains(v)).fold(si) { (t, _) =>
                si.error(DiagCode.T002, t.span, s"expected ${si.symbols.render(other)}, got ${si.symbols(id).name}")
              }
        if s2.errors > s1.errors then s2
        else introduced.zip(vars).foldLeft(s2) { case (si, (id, v)) => standsFor(si, id, v) }
      case _ => s1
    applied.zip(wrote).foldLeft(s3) { case (si, ((_, span), w)) =>
      Satisfaction.checkWritten(si, si.unifier.zonk(w), span)
    }

  /** A body of capability member `m`, typed by `typed` against `m`'s signature under `sub`. The
    * member's own type parameters stay rigid; their bounds, instantiated under the same `sub`
    * (`Self`, `Part`, the capability's arguments), hold while the body is typed: for member lookup
    * and satisfaction (`TyperState.rigidBounds`) and for unification (`TyperState.unifying`). The
    * signature and the bounds are instantiated as one tuple so that both get the same fresh
    * variables. A `satisfies` body's `typed` first checks its written types against the signature
    * ([[conform]]).
    */
  private def memberBody(s: TyperState, m: Denotation, sub: Members.Subst)(typed: (TyperState, Type) => TyperState)
      : TyperState =
    val params = s.symbols.typeParamsOf(m.id)
    val bounds = params.map(p => Type.IsBound(Members.boundsOf(s.symbols, p)))
    val (s1, Type.TupleType(sig :: instantiated)) =
      Members.instantiate(s, Type.TupleType(m.info :: bounds), sub): @unchecked
    val rigid = scala.collection.immutable.IntMap.from(params.zip(instantiated).collect { case (p, Type.IsBound(bs)) =>
      p.toInt -> bs
    })
    typed(s1.copy(rigidBounds = rigid), sig).copy(rigidBounds = rigid.empty)

  /** The scope of a body of a member of capability `cap`: the type variables `params` over the
    * top-level scope, and `Part` as `part` where the capability's `of` clause gives it one (Rule 5.3).
    */
  private def scope(s: TyperState, cap: SymbolId, params: List[SymbolId], part: Option[SymbolId] = None): Context =
    Context(params.map(p => s.symbols(p).name -> p).toMap ++ part.map("Part" -> _), s.symbols.scope, cap)

  /** Fold `f` over the methods in `items` that have a body, with their member kind. */
  private def withBodies(s: TyperState, items: List[Tree])(f: (TyperState, Trees.FnLike, SymKind) => TyperState)
      : TyperState =
    items.foldLeft(s) {
      case (si, fn: Trees.StaticMethod) if fn.body.isDefined => f(si, fn, SymKind.StaticMethod)
      case (si, fn: Trees.FnLike) if fn.body.isDefined       => f(si, fn, SymKind.Method)
      case (si, _)                                           => si
    }

  /** Type `fn`'s body, of capability member `member`, against `sig`: its parameters take `sig`'s parameter types by
    * position, and a method's `self` is `self`.
    */
  private def method(s: TyperState, fn: Trees.FnLike, member: SymbolId, sig: Type, self: Option[Type])(using
      Context
  ): TyperState =
    sig match
      case arrow @ Type.ArrowType(lhs, _, _) =>
        val params = Members.params(lhs)
        if params.size != fn.params.size then
          s.error(
            DiagCode.T010,
            fn.span,
            s"${fn.name} takes ${params.size} parameter(s), this definition ${fn.params.size}"
          )
        else Typer.typedMethodBody(s, fn, member, fn.params.map(_.name).zip(params) ++ self.map("self" -> _), arrow)
      case _ => s

  /** Item 6 of the owner's decision of 2026-11-26 (`spec/type_system.md` Rule 6.2.c): a member of
    * `cap` that declares a parent's name with the same parameter types and another signature can
    * never be told apart from it by arguments, `W069` at the member. One that restates a member adds no refinement
    * (`E107`): a call through the parent would not establish that of a parameter, nor the parent's bodies the result's.
    */
  private def restating(s: TyperState, cap: SymbolId): TyperState =
    MemberTables.methods(s.symbols, cap).foldLeft(s) {
      (s0, m) =>
        val si = MemberFacts.restated(s0, m)
        MemberTables.indistinguishable(si.symbols, m) match
          case Nil     => si
          case parents =>
            val shown = parents.map(p => s"${si.symbols(p.owner).name}.${p.name}").mkString(", ")
            si.warn(
              DiagCode.W069,
              m.span,
              s"${si.symbols(cap).name}.${m.name} takes the parameter types of $shown with another result: " +
                s"no argument tells them apart, so a use of `${m.name}` that reaches both is ambiguous"
            )
    }

  /** Item 6 of the owner's decision of 2026-11-26 (`spec/type_system.md` Rule 6.2.c): `d`'s type gets two bodies for
    * one member, through its satisfactions in `items`: two written bodies, or, where none is written, two default
    * bodies (a parent's and a child's that restates it). Their equivalence is a [[Merges.Need]] at each satisfaction
    * that gives one of the bodies: `E068` where no satisfaction states it ([[Merges.finish]]) or where the prop that
    * states it is neither proved nor assumed ([[Merges.unproved]]).
    */
  private def twoBodies(s: TyperState, d: Trees.SatisfiesDecl, items: List[Tree]): TyperState =
    val bodies = items.collect { case o: Trees.SatisfiesDecl if o.typeName == d.typeName => bodiesOf(s, o) }
    def merged(key: (SymbolId, List[Type])) =
      val written = bodies.flatMap(_._1.get(key)).distinct
      if written.nonEmpty then written else bodies.flatMap(_._2.getOrElse(key, Nil)).distinct.sortBy(_._1)
    val (mine, defaults) = bodiesOf(s, d)
    val self = Merges.named(s.symbols, d.typeName)
    (mine.keySet ++ defaults.keySet).toList.sortBy(_._1.toInt).foldLeft(s) { (si, key) =>
      merged(key) match
        case all @ (_ :: _ :: _) =>
          val m = si.symbols(key._1)
          val what = s"${d.typeName} gets ${all.size} bodies for ${si.symbols(m.owner).name}.${m.name}: " +
            all.map(_._1).mkString(", ")
          val need = Merges.Need(self, all.map((_, cap) => Merges.Side(cap, key._1)), false, d.span, what)
          si.copy(needs = need :: si.needs)
        case _ => si
    }

  /** The bodies satisfaction `d` gives the members of its capability, each by its identity and its
    * capability's arguments there (one capability at two instantiations is two members, Rule 6.2.d),
    * with the capability that labels it: the ones it writes, and the default bodies of the members its capability's
    * chain reaches, a program capability's in place of the prelude's (`Numeric`'s `checked…`) that it restates.
    */
  private def bodiesOf(
      s: TyperState,
      d: Trees.SatisfiesDecl
  ): (Map[(SymbolId, List[Type]), (String, SymbolId)], Map[(SymbolId, List[Type]), List[(String, SymbolId)]]) =
    instance(s, d).fold((Map.empty, Map.empty)) { (c, args) =>
      val outer = s.symbols.argumentsOf(c, args)
      def key(e: MemberEntry) =
        val at = e.written.fold(args)(_.map(_.substituted(outer))).take(s.symbols.typeParamsOf(e.cap).size)
        (s.members.identity(e.member.id), at)
      val here = s"the body in `${d.typeName} satisfies ${s.symbols(c).name}`" -> c
      val defaults = MemberTables.entries(s.symbols, c)
        .filter(e => s.symbols.hasDefault(e.member.id)).groupBy(key)
        .view.mapValues(_.map(e => s"the default of ${s.symbols(e.cap).name}.${e.member.name}" -> e.cap).distinct)
        .mapValues(ds => Some(ds.filter(d => s.symbols.preludeName(d._2).isEmpty)).filter(_.nonEmpty).getOrElse(ds))
        .toMap
      (writtenEntries(s, d, c).map(key(_) -> here).toMap, defaults)
    }

  /** The capability `d` satisfies and the arguments it writes, the type's parameters in scope. */
  private def instance(s: TyperState, d: Trees.SatisfiesDecl): Option[(SymbolId, List[Type])] =
    d.capRef match
      case Trees.CapRef(name, ofArg, span) =>
        val params =
          s.symbols.dataNamed(d.typeName).toList.flatMap(s.symbols.typeParamsOf).map(p => s.symbols(p).name -> p)
        Namer.translate(
          s.symbols,
          List(params.toMap, s.symbols.scope),
          SymbolId.Root,
          Trees.TypeRef(name, ofArg, span)
        ) match
          case (_, Type.CapRef(c, args, _), _) => Some(c -> args)
          case _                               => None
      case _ => None
