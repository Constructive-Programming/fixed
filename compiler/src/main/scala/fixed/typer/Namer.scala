package fixed.typer

import cats.Traverse
import fixed.ast.*
import fixed.core.*
import fixed.diagnostics.*
import fixed.prover.{Obligation, Term}
import fixed.source.Span
import fixed.typer.Written.*

/** The signature pass (`docs/plans/phase-3-typer.md` §4.2, §5.1). Enters one symbol per top-level
  * declaration, per member (variant, method, effect operation), per parameter and per type
  * variable, and types every signature. Bodies are never visited.
  *
  * Pass 1 enters the prelude, the imports and every top-level name, so signatures may refer to
  * declarations in any order; pass 2 types each signature against that scope. Type variables
  * follow `spec/type_system.md` Rule 4.1: an unbound `UPPER_IDENT` in a signature introduces one,
  * scoped to that signature (or to the whole `cap` / `data` / `effect` body for `of` parameters).
  */
object Namer:

  /** `T031` (Rule 5.12): a tuple expression, pattern or type with more than two elements. */
  private[typer] val tupleSize = "a tuple has two elements; declare a data type with named fields"

  /** `T031` for a tuple expression, pattern or type of `n` elements: one (`(e,)`) or more than two. */
  private[typer] def tupleArity(n: Int): Option[String] =
    if n == 1 then Some("a tuple has exactly two elements; without the comma, `(x)` is `x`")
    else Option.when(n > 2)(tupleSize)

  /** `T032` (`spec/stdlib.md` §4.9): the names of the 128-bit integer types are reserved. */
  private[typer] def reserved(name: String): Option[String] =
    Option.when(name == "i128" || name == "u128")(s"$name is reserved; the widest integer type is i64")

  /** Index a compilation unit against the stdlib and any imported dependency modules: its symbol table
    * (with the final top-level scope) and the Namer's diagnostics, in source order. The prelude's
    * declarations are in scope everywhere; a stdlib or dependency module's only through `use`.
    */
  def index(unit: Tree, externalModules: Map[String, List[Tree]] = Map.empty): (SymbolTable, List[Diagnostic]) =
    index(unit, externalModules, typedStdlib)

  /** The stdlib by itself, before the prelude's bodies are typed. */
  private[typer] def bare: SymbolTable = index(Trees.CompilationUnit(Nil, Span.NoSpan), Map.empty, stdlib)._1

  /** What `items`, a module of the prelude's code, declare: names, variants and fields, not the types of the prelude. */
  private[typer] def declared(items: List[Tree]): SymbolTable =
    val (entered, decls) = Traverse[List].mapAccumulate(Ctx.empty(SymbolId.Prelude), items)(enterTopLevel)
    typeAll(entered, decls.flatten).table.copy(scope = entered.global)

  /** The stdlib with the symbols that typing the prelude's bodies entered, whose numbers a program's follow. The names
    * of the prelude's modules ([[Stdlib.compiled]]) leave its scope: a program has them by a `use`.
    */
  private lazy val typedStdlib: Ctx =
    val table = TyperPhase.prelude.symbols.copy(scope = stdlib.table.scope, prelude = stdlib.table.prelude)
    val compiled = Stdlib.compiled.transform((_, items) =>
      items.flatMap(Hiding.declared).flatMap((n, _) => stdlib.global.get(n).map(n -> _)).toMap
    )
    val scope = stdlib.global -- compiled.values.flatMap(_.keys)
    stdlib.copy(table = table, frames = List(scope), modules = stdlib.modules ++ compiled)

  private def index(
      unit: Tree,
      externalModules: Map[String, List[Tree]],
      stdlib: Ctx
  ): (SymbolTable, List[Diagnostic]) =
    val items = unit match
      case Trees.CompilationUnit(items, _) => items
      case other                           => List(other)

    /** Enter and type any compiled dependency modules before the package's own items. */
    val base =
      if externalModules.isEmpty then stdlib
      else
        externalModules.toList.foldLeft(stdlib) { case (c, (pkg, decls)) =>
          val (c1, names) = c.nested(SymbolId.Prelude) { ci =>
            val (ci1, entered) = Traverse[List].mapAccumulate(ci, decls)(enterTopLevel)
            val flat = entered.flatten
            val ids = flat.collect { case (_, id) if id != SymbolId.Root => id }
            val tagged = ids.foldLeft(ci1.table)((t, id) => t.withPackage(id, pkg).markPublic(id))
            val typedDep = typeAll(ci1.copy(table = tagged), flat)
            val exported = ids.map(id => typedDep.table(id).name -> id).toMap
            (typedDep.copy(diags = Nil), exported)
          }
          c1.copy(modules = c1.modules.updated(pkg, names))
        }

    /** The prelude's and dependencies' written types are not checked again with each program's. */
    val program = base.copy(owner = SymbolId.Root, table = base.table.copy(written = Nil))
    val (entered, decls) = Traverse[List].mapAccumulate(program, items)(enterTopLevel)
    val typed = typeAll(entered, decls.flatten)
    val table = unshadowed(typed.table, typed.global)
    (
      table.copy(scope = typed.global, prelude = stdlib.table.prelude, modules = base.modules),
      typed.diags.reverse ++ repeated(unit)
    )

  /** `T003` at each parameter of a `fn` or a lambda in `unit` with the name of one before it, but `_`
    * (`spec/type_system.md` Rule 4.3.d): what is known of a parameter is known by its name.
    */
  private def repeated(unit: Tree): List[Diagnostic] =
    Trees.subtrees(unit).collect {
      case fn: Trees.FnLike    => fn.params.map(p => p.name -> p.span)
      case l: Trees.LambdaExpr => l.params.map(p => p.name -> p.span)
    }.flatMap(ps => ps.filter(_._1 != "_").diff(ps.distinctBy(_._1))).map((name, at) =>
      Diagnostic(Severity.Error, DiagCode.T003, at, s"duplicate definition: parameter $name", None)
    )

  /** A prelude declaration whose name a top-level declaration of the program takes is renamed
    * `prelude.<name>`: the backend names functions, generated code and tables after it, and the two
    * must not meet under one name. Diagnostics of the later phases show the qualified name.
    */
  private def unshadowed(table: SymbolTable, scope: Map[String, SymbolId]): SymbolTable =
    stdlib.global.foldLeft(table) { case (t, (name, id)) =>
      if scope.get(name).exists(_ != id) then t.rename(id, s"prelude.$name") else t
    }

  /** The stdlib, indexed once: prelude names bound, modules recorded for `use`. Pure, so shared. */
  private lazy val stdlib: Ctx =
    val (builtin0, stringId) = Ctx.empty(SymbolId.Prelude).enter("String", SymKind.Data, Type.UnitType, Span.NoSpan)
    val (builtin1, arrayId) = builtin0.bind("String", stringId).enter("Array", SymKind.Data, Type.UnitType, Span.NoSpan)
    val (withArray, _) = builtin1.nested(arrayId)(_.enter("A", SymKind.TypeParam, Type.UnitType, Span.NoSpan))
    val withBuiltins = withArray.bind("Array", arrayId)
    val (preluded, preludeDecls) = Traverse[List].mapAccumulate(withBuiltins, Stdlib.prelude)(enterTopLevel)
    val (withModules, moduleDecls) =
      Traverse[List].mapAccumulate(preluded, Stdlib.modules.toList) { case (c, (module, decls)) =>
        val (c1, entered) = c.nested(SymbolId.Prelude)(Traverse[List].mapAccumulate(_, decls)(enterTopLevel))
        val names = entered.flatten.collect { case (_, id) if id != SymbolId.Root => c1.table(id).name -> id }.toMap
        (c1.copy(modules = c1.modules.updated(module, names)), entered.flatten)
      }

    /** A signature with a generic function reads the prelude's `Cleanup` ([[Generics.generic]]). */
    val named = withModules.copy(table = withModules.table.copy(prelude = preluded.global))
    val typed = typeAll(named, preludeDecls.flatten ++ moduleDecls.flatten)

    /** `SuppressedFailure` (`docs/plans/resource-ownership.md`): opaque, no variant a program could build; entered
      * last, so that the stdlib's symbols keep their numbers.
      */
    val (suppressed, suppressedId) = typed.enter("SuppressedFailure", SymKind.Data, Type.UnitType, Span.NoSpan)
    val stdlib = suppressed.bind("SuppressedFailure", suppressedId)
    val (rows, rowId) = stdlib.table.enterRow(SymbolId.Prelude, Span.NoSpan)
    val whole = stdlib.copy(table = rows).bind(Rows.key, rowId)
    whole.copy(table = rows.copy(prelude = whole.global))

  /** Translate a type annotation met inside a body (a lambda parameter's), or the types a
    * `satisfies` body writes (`Declarations.conform`), in `frames`; type variables it introduces
    * are owned by `owner`. With `open`, each anonymous bound is a type parameter of `owner`: a lambda's parameter.
    */
  def translate(
      table: SymbolTable,
      frames: List[Map[String, SymbolId]],
      owner: SymbolId,
      tree: Tree,
      open: Boolean = false
  ): (SymbolTable, Type, List[Diagnostic]) =
    if open then
      val (c0, written) = typeOf(Ctx.at(table, frames, owner), tree)
      val (c, t) = anonymous(c0, written, tree.span)
      (c.table, t, c.diags.reverse)
    else
      val (after, ts, diags) = translateAll(table, frames, owner, List(tree))
      (after, ts.head, diags)

  /** [[translate]] for the types `trees` of one signature, in which a name written twice is one variable. */
  def translateAll(table: SymbolTable, frames: List[Map[String, SymbolId]], owner: SymbolId, trees: List[Tree])
      : (SymbolTable, List[Type], List[Diagnostic]) =
    val functions = trees.exists { case _: Trees.ArrowType => true; case _ => false }
    if !functions then
      val (c, ts) = Traverse[List].mapAccumulate(Ctx.at(table, frames, owner), trees)(typeOf)
      (c.table, ts, c.diags.reverse)
    else
      val at = trees.head.span
      val (t0, holder) = table.enter("function type", owner, SymKind.Local, Type.UnitType, at)
      val (c, ts) = Traverse[List].mapAccumulate(Ctx.at(t0, frames, holder), trees) { (ci, tree) =>
        typeOf(ci, tree) match
          case (cj, a: Type.ArrowType) => anonymous(cj, a, tree.span)
          case other                   => other
      }
      val (scoped, types) = Generics.scoped(c.table, holder, ts)

      /** A bound that no function type owns stays the bound that is written. */
      val (bounds, left) = scoped.typeParamsOf(holder).partition(p => scoped(p).name.startsWith("is "))
      val written = bounds.foldLeft(Map.empty[SymbolId, Type])((m, p) => m.updated(p, scoped(p).info.substituted(m)))
      (scoped.moved(left, holder, owner), types.map(_.substituted(written)), c.diags.reverse)

  /** The capability a `satisfies` clause names, with its arguments, read with the names `own` binds over the top
    * level (no diagnostics: the Namer gave them where it read the clause first).
    */
  def clause(table: SymbolTable, own: Map[String, SymbolId], tree: Tree): (SymbolTable, Option[Type]) =
    val (c, cap) = capBound(Ctx.at(table, List(own, table.scope), SymbolId.Root), tree)
    (c.table, cap)

  /** Enter a `fn` declared inside a body and type its signature in `frames`. */
  def nestedFn(table: SymbolTable, frames: List[Map[String, SymbolId]], owner: SymbolId, fn: Trees.FnDecl)
      : (SymbolTable, SymbolId, List[Diagnostic]) =
    val (c, id) = member(Ctx.at(table, frames, owner), fn, SymKind.Fn)
    (c.table, id, c.diags.reverse)

  /** Type aliases first, so that a signature reads an alias of capabilities written bare as its bound, wherever the
    * alias is declared ([[typeOf]]).
    */
  private def typeAll(c: Ctx, decls: List[(Tree, SymbolId)]): Ctx =
    val (aliases, rest) = decls.partition {
      case (_: Trees.TypeAlias, _) => true
      case _                       => false
    }
    (aliases ++ rest).foldLeft(c) { case (ci, (tree, id)) => typeDecl(ci, tree, id) }

  /** Threaded Namer state. `table` and `diags` (newest first) are global; `frames`, `owner` and
    * `sigLocals` (type variables introduced by the signature being typed) are lexical. `frames` is
    * the scope innermost first: a signature binds into its own small frame instead of copying the
    * large global one.
    */
  final private case class Ctx(
      table: SymbolTable,
      diags: List[Diagnostic],
      frames: List[Map[String, SymbolId]],
      owner: SymbolId,
      sigLocals: Set[String],
      modules: Map[String, Map[String, SymbolId]]
  ):
    def enter(name: String, kind: SymKind, info: Type, span: Span): (Ctx, SymbolId) =
      val (t, id) = table.enter(name, owner, kind, info, span)
      (copy(table = t).reservedName(name, span), id)

    def bind(name: String, id: SymbolId): Ctx = copy(frames = frames.head.updated(name, id) :: frames.tail)

    def lookup(name: String): Option[SymbolId] = frames.iterator.flatMap(_.get(name)).nextOption()

    /** `f` applied to the symbol `name` refers to; if none, `T001` (not found: `what name`) at `span`. */
    def resolve[A](name: String, span: Span, what: String)(f: SymbolId => A): (Ctx, Option[A]) =
      lookup(name) match
        case Some(id) => (this, Some(f(id)))
        case None     => (error(DiagCode.T001, span, s"not found: $what $name"), None)

    /** The outermost frame: the top-level scope. */
    def global: Map[String, SymbolId] = frames.last

    /** `t` as written at `span`, recorded for the bound check when it applies a type to arguments. */
    def wrote(t: Type, span: Span): Ctx = copy(table = table.recordWritten(t, span))

    def error(code: DiagCode, at: Span, message: String, hint: Option[String] = None): Ctx =
      copy(diags = Diagnostic(Severity.Error, code, at, message, hint) :: diags)

    def reservedName(name: String, span: Span): Ctx = reserved(name).fold(this)(error(DiagCode.T032, span, _))

    /** Run `f` in a fresh lexical frame owned by `owner`; keep its symbols and diagnostics, drop its bindings. */
    def nested[A](owner: SymbolId)(f: Ctx => (Ctx, A)): (Ctx, A) =
      val (inner, a) = f(copy(frames = Map.empty :: frames, owner = owner, sigLocals = Set.empty))
      (copy(table = inner.table, diags = inner.diags), a)

  private object Ctx:
    def empty(owner: SymbolId): Ctx = Ctx(SymbolTable.empty, Nil, List(Map.empty), owner, Set.empty, Map.empty)

    /** A frame over an existing table and scope, for signatures met inside bodies. */
    def at(table: SymbolTable, frames: List[Map[String, SymbolId]], owner: SymbolId): Ctx =
      Ctx(table, Nil, Map.empty :: frames, owner, Set.empty, Map.empty)

  /** Enter a top-level item's name(s); returns the declarations pass 2 must type. */
  private def enterTopLevel(c: Ctx, item: Tree): (Ctx, List[(Tree, SymbolId)]) =
    item match
      case Trees.UseDecl(path, selectors, None, span) =>
        val (modulePath, names) =
          if selectors.nonEmpty then (path, selectors) else (path.dropRight(1), path.takeRight(1))
        val module = c.modules.get(modulePath.mkString("."))
        val c1 = names.foldLeft(c) { (ci, name) =>
          module.map(_.get(name)) match
            case Some(Some(id)) => ci.bind(name, id)
            case known          =>
              /** A name a known module lacks is `T001`, and its uses report nothing more (`Type.NeverType`). */
              val ci0 =
                if known.isEmpty then ci
                else ci.error(DiagCode.T001, span, s"not found: $name in ${modulePath.mkString(".")}")
              val (ci1, id) = ci0.enter(name, SymKind.Import, known.fold(Type.UnitType)(_ => Type.NeverType), span)
              ci1.bind(name, id)
        }
        (c1, Nil)
      case t: Trees.SatisfiesDecl => (c, List(t -> SymbolId.Root))
      case t: Trees.FnDecl        => declare(c, t, t.name, SymKind.Fn)
      case t: Trees.CapDecl       => declare(c, t, t.name, SymKind.Cap, t.ofParams)
      case t: Trees.DataDecl      => declare(c, t, t.name, SymKind.Data, t.ofParams)
      case t: Trees.EffectDecl    => declare(c, t, t.name, SymKind.Effect, t.ofParams)
      case t: Trees.TypeAlias     => declare(c, t, t.name, SymKind.TypeAlias)

      /** Parse errors (also the unsupported `mod` and `pub`) declare no name.
        * ponytail: `use … satisfies C` is skipped too, unread anywhere; give it a meaning when it is built.
        */
      case _ => (c, Nil)

  private def declare(c: Ctx, tree: Tree, name: String, kind: SymKind, of: List[Tree] = Nil)
      : (Ctx, List[(Tree, SymbolId)]) =
    val c1 = c.lookup(name).filter(c.table(_).owner == SymbolId.Root) match
      case Some(_) => c.error(DiagCode.T003, tree.span, s"duplicate definition: $name")
      case None    => c
    val (c2, id) = c1.enter(name, kind, Type.UnitType, tree.span)
    val c3 = if Trees.isPublic(tree) then c2.copy(table = c2.table.markPublic(id)) else c2
    (ofClause(c3, id, of).bind(name, id), List(tree -> id))

  private def typeDecl(c: Ctx, tree: Tree, id: SymbolId): Ctx =
    val (c1, info) = c.nested(id) { ci =>
      tree match
        case Trees.SatisfiesDecl(typeName, capRef, mappings, span) =>
          /** The satisfying type as this scope resolves it: a program's own `data Order` is not the prelude's. */
          val data = ci.lookup(typeName).filter(ci.table(_).kind == SymKind.Data)

          /** Its type parameters name themselves in the capability's arguments: `Parsed satisfies Result of (String, A)`. */
          val params = data.toList.flatMap(ci.table.typeParamsOf)
          val scoped = params.foldLeft(ci.reservedName(typeName, span))((c, p) => c.bind(c.table(p).name, p))
          val (ci1, cap) = capRef match
            case a: Trees.AdaptedCap =>
              (
                scoped.error(
                  DiagCode.T005,
                  a.span,
                  "a block names members through a bound; `satisfies` names the capability"
                ),
                None
              )
            case _ => capBound(scoped, capRef)
          val self = data.fold(Type.PrimType(typeName))(Type.TypeRef(_, Nil))
          val withCtors = cap match
            case Some(Type.CapRef(c, _, _)) =>
              mappings.foldLeft(ci1.table.satisfy(self, cap.get)) {
                case (t, Trees.ConstructorMapping(variant, ctor, _)) =>
                  data.fold(t)(t.mapConstructor(c, ctor, _, variant))
                case (t, _) => t
              }
            case Some(other) => ci1.table.satisfy(self, other)
            case None        => ci1.table
          (ci1.copy(table = withCtors), Type.UnitType)
        case t: Trees.FnDecl                         => topLevelFn(ci, t, id)
        case t: Trees.CapDecl                        => capSignature(ci, t)
        case t: Trees.DataDecl                       => dataSignature(ci, t, id)
        case t: Trees.EffectDecl                     => effectSignature(ci, t, id)
        case Trees.TypeAlias(_, valueParams, rhs, _) =>
          val (ci1, _) = Traverse[List].mapAccumulate(ci, valueParams)(valueParam(_, _))

          /** An alias names a refined type without establishing it: `E107` is for the places a value meets it. */
          val (ci2, t) = rhs match
            case Trees.IsBound(caps, _)                                                        => bound(ci1, caps)
            case a: Trees.AdaptedCap                                                           => bound(ci1, List(a))
            case r: Trees.CapRef if ci1.lookup(r.name).flatMap(ci1.table.capability).isDefined => bound(ci1, List(r))
            case _                                                                             => typeOf(ci1, rhs)
          val from = t match
            case Type.IsBound(bs)       => bs.collect { case r: Type.RefinementType => r }
            case r: Type.RefinementType => List(r)
            case _                      => Nil
          (if from.isEmpty then ci2 else ci2.copy(table = ci2.table.generator(id, from)), t)
        case _ => (ci, Type.UnitType)
    }
    if id == SymbolId.Root then c1 else c1.copy(table = c1.table.refine(id, info))

  /** A top-level `fn`'s signature, whose parameters and result may be refined; what a cap-generating one is
    * made from is recorded (`spec/type_system.md` §6.3).
    */
  private def topLevelFn(c: Ctx, fn: Trees.FnDecl, id: SymbolId): (Ctx, Type) =
    val (c1, t) = fnSignature(c, fn, anonymousBounds = true, refinable = true)
    if !generates(fn) then (c1, t)
    else
      val (c2, sum) = Traverse[List].mapAccumulate(c1, madeFrom(fn))(capBound)
      val from = sum.flatten.collect { case r: Type.RefinementType => r }
      (c2.copy(table = c2.table.generator(id, from)), t)

  /** `(params) -> ret with fx`. Parameters become `ValueParam` symbols in scope for the rest of the
    * signature (refinement calls such as `between(lo, hi)` refer to them).
    */
  private def fnSignature(c: Ctx, fn: Trees.FnLike, anonymousBounds: Boolean, refinable: Boolean)
      : (Ctx, Type) =
    val c0 = fn.typeParamsHint.foldLeft(c)((ci, name) => introduce(ci, name, Nil, fn.span)._1)
    val (c1, params) = Traverse[List].mapAccumulate(c0, fn.params)((ci, p) =>
      refinedParam(ci, p, refinable).getOrElse(valueParam(ci, p, anonymousBounds))
    )
    val written = fn.returnType.map(t =>
      refinedType(c1, t).filter(r =>
        refinable || selfType(r.base) && c.table(c.owner).kind == SymKind.StaticMethod
      ).getOrElse(Refined(t, Nil))
    )
    val (c2, ret) = written.fold((c1, Type.UnitType)) { r =>
      val (ci, rs) = refinements(c1, r)
      refinedBase(if rs.isEmpty then ci else ci.copy(table = ci.table.refined(c.owner, rs)), r, rs)
    }
    val (c3, result) = ret match
      case Type.ArrowType(lhs, r, fx) =>
        val (ci, l) = anonymous(c2, lhs, fn.span)
        (ci, Type.ArrowType(l, r, fx))
      case _ => (c2, ret)
    val rowed =
      if !anonymousBounds || c.table(c.owner).kind == SymKind.Operation || generates(fn) then None
      else Rows.unnamed(c3.table, c.owner, params, result, fn.span)
    val (rows, wide) = rowed.fold((c3.table, params :+ result))((t, ts, _) => (t, ts))
    val (table, types) = Generics.scoped(rows, c.owner, wide)
    val ids = table.membersOf(c.owner).filter(_.kind == SymKind.ValueParam).map(_.id).toList
    val typed = ids.zip(types).foldLeft(table) { case (t, (id, ty)) =>
      if t(id).info == ty then t else t.refine(id, ty)
    }
    arrow(c3.copy(table = typed), Type.TupleType(types.init), types.last, fn.withClause) match
      case (ci, Type.ArrowType(l, r, fx)) =>
        (ci, Type.ArrowType(l, r, EffectRow(fx.effects ++ rowed.map(_._3))))
      case other => other

  /** Each anonymous bound `is C` in a parameter type of a `fn` (top-level or nested), a capability
    * method, a static method or an effect operation becomes a type parameter of its own, named as
    * written (`spec/type_system.md` §5.1), also inside a function type (`f: (is C) -> u64`).
    */
  private def anonymous(c: Ctx, t: Type, span: Span): (Ctx, Type) =
    t match
      case Type.IsBound(bs) =>
        val (c1, inner) = Traverse[List].mapAccumulate(c, bs)(anonymous(_, _, span))
        val (c2, id) = c1.enter(c1.table.render(Type.IsBound(inner)), SymKind.TypeParam, Type.IsBound(inner), span)
        (c2, Type.TypeRef(id, Nil))
      case _: Type.TypeRef | _: Type.CapRef | _: Type.TupleType | _: Type.ArrowType =>
        t.mapAccumChildren(c)(anonymous(_, _, span))
      case other => (c, other)

  /** `lhs -> rhs [with row]`. */
  private def arrow(c: Ctx, lhs: Type, rhs: Type, withClause: Option[Tree]): (Ctx, Type) =
    val (c1, fx) = withClause.fold((c, EffectRow.empty))(effects(c, _))
    (c1, Type.ArrowType(lhs, rhs, fx))

  /** A parameter of a top-level `fn` or of a capability's method whose type is refined by generator calls (`n: u64 is between(0, 9)`), or is a
    * function type with such parameters (`f: (u64 is below(n)) -> f64`): its type is the one without them, and the
    * refinements are recorded on it (`spec/effects.md` Rule E3.6.e), or on a parameter of `f` for each of the type. An
    * argument names an earlier parameter, of the `fn` or of the same function type, and in a capability's method `self`.
    * A static member's parameter has only the latter.
    */
  private def refinedParam(c: Ctx, p: Trees.FnParam, refinable: Boolean): Option[(Ctx, Type)] =
    if p.default.nonEmpty then None
    else
      refinedType(c, p.typeAnn).filter(_ => refinable).map { r =>
        val (c1, rs) = refinements(c, r)
        val (c2, written) = refinedBase(c1, r, rs)
        val (ca, t) = anonymous(c2, written, p.span)
        val (c3, id) = param(ca, p, t)
        (c3.copy(table = c3.table.refined(id, rs)), t)
      }.orElse(if refinable || c.table(c.owner).kind == SymKind.StaticMethod then refinedInputs(c, p) else None)

  private def refinedInputs(c: Ctx, p: Trees.FnParam): Option[(Ctx, Type)] = p.typeAnn match
    case a: Trees.ArrowType =>
      val written = a.lhs match
        case Trees.TupleArrowLhs(types, _) => types
        case single                        => List(single)
      val split = written.map(t => refinedType(c, t).filterNot(r => r.elements || r.open).getOrElse(Refined(t, Nil)))
      Option.when(split.exists(_.calls.nonEmpty)) {
        val (c1, t) = typeOf(c, a.copy(lhs = Trees.TupleArrowLhs(split.map(_.base), a.lhs.span)))
        val (c2, f) = param(c1, p, t)
        val types = t match
          case Type.ArrowType(lhs, _, _) => Members.params(lhs)
          case _                         => Nil
        val inputs = split.lazyZip(types).lazyZip(a.names.padTo(split.size, None)).toList.zipWithIndex
        val c3 =
          inputs.foldLeft(c1.copy(table = c2.table, diags = c2.diags, owner = f)) { case (ci, ((r, ty, n), i)) =>
            val (cj, rs) = refinements(ci, r)
            val (ck, id) = cj.enter(n.getOrElse(s"${i + 1}"), SymKind.ValueParam, ty, p.span)
            val named = ck.copy(table = ck.table.refined(id, rs))
            n.fold(named)(named.bind(_, id))
          }
        (c2.copy(table = c3.table, diags = c3.diags), t)
      }
    case _ => None

  /** A type written with refinement calls: the type without them, whether they are of its elements, and whether it is
    * `open`, a type parameter that each call says the type of.
    */
  final private case class Refined(base: Tree, calls: List[Tree], elements: Boolean = false, open: Boolean = false)

  /** The type `r` is without its refinements `rs`; a type parameter keeps them among its bounds, as written. */
  private def refinedBase(c: Ctx, r: Refined, rs: List[Type.RefinementType]): (Ctx, Type) =
    typeOf(c, r.base) match
      case (c1, t @ Type.TypeRef(id, _)) if r.open && c1.table(id).kind == SymKind.TypeParam =>
        val own = c1.table(id).info match
          case Type.IsBound(bs) => bs
          case _                => Nil
        (c1.copy(table = c1.table.refine(id, Type.IsBound(own ++ rs))), t)
      case (c1, Type.IsBound(bs)) if r.open => (c1, Type.IsBound(bs ++ rs))
      case other                            => other

  /** `t`, an integer type, an array of one or a data type in scope with refinement calls only, as that type and the calls
    * (`spec/type_system.md` Rule 6.3.0, "What may stand before `is`"); or a type parameter, named or not, whose bounds
    * have refinement calls among them (`N is Numeric + between(0, 150)`).
    */
  private def refinedType(c: Ctx, t: Tree): Option[Refined] =
    def open(caps: List[Tree])(base: List[Tree] => Tree) =
      val (calls, others) = caps.partition(refines)
      Option.unless(caps.exists(primitive))(Refined(base(others), calls, open = true))
    val split = t match
      case Trees.IsBound((n: Trees.PrimitiveType) :: calls, _) if integer(n.name) => Some(Refined(n, calls))
      case Trees.IsBound((n: Trees.SelfType) :: calls, _)                         => Some(Refined(n, calls))
      case Trees.TypeRef("Array", Some(of), span) if c.lookup("Array") == c.table.prelude.get("Array") =>
        refinedType(c, of).collect:
          case Refined(n: Trees.PrimitiveType, calls, _, _) =>
            Refined(Trees.TypeRef("Array", Some(n), span), calls, elements = true)
      case Trees.NamedAlias(name, calls, span) if c.lookup(name).exists(id => refinable(c, c.table(id).kind)) =>
        Some(Refined(Trees.TypeRef(name, None, span), calls))
      case Trees.NamedAlias(name, caps, span) => open(caps)(Trees.NamedAlias(name, _, span))
      case Trees.IsBound(caps, span)          => open(caps)(Trees.IsBound(_, span))
      case _                                  => None
    split.filter(r => r.calls.nonEmpty && r.calls.forall(refines))

  /** A type parameter is refined only in a member of a capability, where each call says what type it is. */
  private def refinable(c: Ctx, kind: SymKind): Boolean =
    kind == SymKind.Data ||
      kind == SymKind.TypeParam && Set(SymKind.Method, SymKind.StaticMethod)(c.table(c.owner).kind)

  private def refinements(c: Ctx, of: Refined): (Ctx, List[Type.RefinementType]) =
    val (c1, bounds) = Traverse[List].mapAccumulate(c, of.calls)(capBound)
    (c1, bounds.flatten.collect { case r: Type.RefinementType => r.copy(elements = of.elements) })

  private def integer(name: String): Boolean = fixed.prover.VarType.integer(name).isDefined

  private def valueParam(c: Ctx, p: Trees.FnParam, anonymousBounds: Boolean = false): (Ctx, Type) =
    val (c0, written) = typeOf(c, p.typeAnn)
    val (c1, t) = if anonymousBounds then anonymous(c0, written, p.span) else (c0, written)
    (param(c1, p, t)._1, t)

  /** Parameter `p`, of type `t`, entered and bound. */
  private def param(c: Ctx, p: Trees.FnParam, t: Type): (Ctx, SymbolId) =
    val (c1, id) = c.enter(p.name, SymKind.ValueParam, t, p.span)
    (c1.bind(p.name, id), id)

  /** A cap's info is its `extends` chain; its methods are entered as members. */
  private def capSignature(c: Ctx, cap: Trees.CapDecl): (Ctx, Type) =
    val c1 = ofParams(c, cap.ofParams)
    val (c2, _) = Traverse[List].mapAccumulate(c1, cap.valueParams)(valueParam(_, _))
    val (ce, supers) = capBounds(noMerge(c2, cap.extendsList), cap.extendsList.map(withoutMerges))
    val c3 = unestablished(ce, supers, cap.span)
    val c4 = cap.body.foldLeft(c3.copy(table = c3.table.refine(c.owner, Type.IsBound(supers)))) { (ci, item) =>
      item match
        case m: Trees.InstanceMethod => withDefault(member(ci, m, SymKind.Method), m)
        case m: Trees.StaticMethod   => withDefault(member(ci, m, SymKind.StaticMethod), m)
        case _                       => ci
    }
    val c5 = partOf(c4, cap)
    (c5, c5.table(c.owner).info)

  /** Rule 5.3: in a capability with an `of` clause, `Part` is its first type parameter its members' signatures or
    * its `extends` clauses use, else its only one, so each member's `Part` becomes that parameter; with none (two
    * or more unnamed, or only value parameters) the capability is `Part`-less and a `Part` in it is `T034`. A
    * parameter named `Part` is itself.
    */
  private def partOf(c: Ctx, cap: Trees.CapDecl): Ctx =
    if cap.ofParams.isEmpty || c.lookup("Part").isDefined then c
    else
      Members.partParam(c.table, c.owner) match
        case Some(p) =>
          val part = Map(Type.PartType -> Type.TypeRef(p, Nil))
          (c.owner :: c.table.membersOf(c.owner).map(_.id).toList).foldLeft(c)((ci, id) =>
            ci.copy(table = ci.table.refine(id, Members.replaced(ci.table(id).info, part)))
          )
        case None =>
          val trees = Trees.subtrees(cap)
          val results = trees.collect { case f: Trees.FnLike =>
            f.sig.returnType.toList.flatMap(Trees.subtrees)
          }.flatten
          val names = c.table.typeParamsOf(c.owner).map(p => s"`${c.table(p).name}`")
          val (why, hint) =
            if names.isEmpty then
              ("`of` clause has no type parameter", s"give `${cap.name}`'s `of` clause a type parameter")
            else
              val listed = names.mkString(", ")
              (s"signatures name none of its type parameters $listed", s"write one of $listed in place of `Part`")
          (trees ++ results).collect { case Trees.TypeRef("Part", _, span) => span }.sortBy(_.start).foldLeft(c)(
            (ci, span) => ci.error(DiagCode.T034, span, s"`Part` in `${cap.name}`, whose $why (Rule 5.3)", Some(hint))
          )

  /** A capability member with a body is a default: a satisfaction need not define it (Rule 6.1). */
  private def withDefault(entered: (Ctx, SymbolId), m: Trees.FnLike): Ctx =
    val (c, id) = entered
    if m.body.isDefined then c.copy(table = c.table.markDefaulted(id)) else c

  /** A data type's info is `TypeRef(self, typeParams)`; each variant is a constructor. */
  private def dataSignature(c: Ctx, data: Trees.DataDecl, id: SymbolId): (Ctx, Type) =
    val c1 = ofParams(c, data.ofParams)
    val self: Type.TypeRef = Type.TypeRef(id, c1.table.ownArguments(id))
    val c2 = data.variants.foldLeft(c1) { (ci, v) =>
      val (ci1, vid) = ci.enter(v.name, SymKind.Variant, Type.UnitType, v.span)
      val (ci2, info) = ci1.nested(vid) { cv =>
        val (cv1, fields) = Traverse[List].mapAccumulate(cv, v.fields) { (cf, f) =>
          val (cf1, t) = typeOf(cf, f.typeAnn)
          val (cf2, fid) = cf1.enter(f.name, SymKind.Field, t, f.span)
          (if f.default.isDefined then cf2.copy(table = cf2.table.markDefaulted(fid)) else cf2, t)
        }
        val info = if fields.isEmpty then self else Type.ArrowType(Type.TupleType(fields), self, EffectRow.empty)
        (genericFields(cv1, v, fields), info)
      }
      ci2.copy(table = ci2.table.refine(vid, info))
    }

    /** Written with its defaults, so that each is checked as an argument (Rule 7.3.a). */
    val (values, types) = self.args.splitAt(c2.table.defaultsOf(id).size)
    val defaults = values.zip(c2.table.defaultsOf(id)).map((p, d) => d.getOrElse(p))
    (if defaults == values then c2 else c2.wrote(Type.TypeRef(id, defaults ++ types), data.span), self)

  /** `T005` for a field of `v` that holds a function which each call chooses a type for, alone or inside another type
    * (Rule 5.1.4, OQ-T8).
    */
  private def genericFields(c: Ctx, v: Trees.DataVariant, fields: List[Type]): Ctx =
    def functions(t: Type): List[Type] =
      t match
        case _: Type.ArrowType                                   => List(t)
        case _ if !t.any { case _: TypeF.ArrowTypeF[?] => true } => List(t)
        case _                                                   => t.children.flatMap(functions)
    val (own, types) = Traverse[List].mapAccumulate(c, fields)(anonymous(_, _, v.span))
    val parts = types.map(functions)
    val each = Generics.scoped(own.table, c.owner, parts.flatten)._2.iterator
    v.fields.zip(parts).foldLeft(c) { case (ci, (f, ps)) =>
      if ps.map(_ => each.next()).exists(_.any { case _: TypeF.GenericF[?] => true }) then
        ci.error(DiagCode.T005, f.span, "a function that each call chooses a type for is not supported in a field yet")
      else ci
    }

  private def effectSignature(c: Ctx, eff: Trees.EffectDecl, id: SymbolId): (Ctx, Type) =
    val c1 = ofParams(c, eff.ofParams)
    val c2 = eff.members.foldLeft(c1) { (ci, m) =>
      m match
        case op: Trees.FnLike => member(ci, op, SymKind.Operation)._1
        case _                => ci
    }
    (c2, Type.TypeRef(id, c1.table.ownArguments(id)))

  /** Enter a method, operation or nested `fn` and type its signature in its own frame. */
  private def member(c: Ctx, fn: Trees.FnLike, kind: SymKind): (Ctx, SymbolId) =
    val (c1, id) = c.enter(fn.name, kind, Type.UnitType, fn.span)
    val refined = kind == SymKind.Method &&
      (fn.params.map(_.typeAnn) ++ fn.returnType).exists(Trees.subtrees(_).exists(refines))
    val (c2, info) = c1.nested(id) { ci =>
      val (cj, self) = if refined then ci.enter("self", SymKind.Local, Type.SelfType(None), fn.span) else (ci, id)
      fnSignature(if refined then cj.bind("self", self) else ci, fn, anonymousBounds = true, refinable = refined)
    }
    (c2.copy(table = c2.table.refine(id, info)), id)

  /** The `of` clause of `id`, recorded before any type is read, so that one that names `id` has all its arguments
    * wherever `id` is declared. The default of a value parameter is a literal.
    */
  private def ofClause(c: Ctx, id: SymbolId, params: List[Tree]): Ctx =
    val (c1, clause) = Traverse[List].mapAccumulate(c, params) {
      case (ci, Trees.FnParam(name, _, Some(d), _)) =>
        val term = literalTerm(d)
        val cj =
          if term.isDefined then ci else ci.error(DiagCode.T005, d.span, s"the default of $name is not a literal")
        (cj, OfParam.OfValue(term))
      case (ci, _: Trees.FnParam) => (ci, OfParam.OfValue(None))
      case (ci, _)                => (ci, OfParam.OfType)
    }
    c1.copy(table = c1.table.recordClause(id, clause))

  /** An `of (...)` declaration list: bare names and `N is C` introduce type variables, value
    * parameters become `ValueParam`s.
    */
  private def ofParams(c: Ctx, params: List[Tree]): Ctx =
    params.foldLeft(c) { (ci, p) =>
      p match
        case fp: Trees.FnParam                                          => valueParam(ci, fp)._1
        case Trees.TypeRef(name, None, span) if ci.lookup(name).isEmpty =>
          introduce(ci, name, Nil, span)._1
        case other => typeOf(ci, other)._1
    }

  private def typeOf(c: Ctx, tree: Tree): (Ctx, Type) =
    tree match
      /** A lower-case name is a primitive, or a value parameter forwarded as an argument (`Range of (lo, N)`). */
      case Trees.PrimitiveType(name, span) if reserved(name).isDefined =>
        (c.reservedName(name, span), Type.NeverType)
      case Trees.PrimitiveType(name, _) =>
        val param =
          c.lookup(name).filter(id => c.table(id).kind == SymKind.ValueParam && !Satisfaction.primitives(name))
        (c, param.fold(Type.PrimType(name))(id => Type.ValueArg(SymbolicTerm.BoundVar(id))))
      case Trees.UnitType(_)     => (c, Type.UnitType)
      case Trees.NeverType(_)    => (c, Type.NeverType)
      case Trees.SelfType(of, _) =>
        val (c1, args) = typeArgs(c, of)
        (c1, Type.SelfType(args.headOption))

      /** An alias of capabilities written bare is its anonymous bound: `b: Bytes` is `b: is Bytes` (Rule 5.8.a). */
      case Trees.TypeRef(name, ofArg, span) if c.lookup(name).exists(capabilityAlias(c, _)) =>
        typeOf(c, Trees.IsBound(List(Trees.CapRef(name, ofArg, span)), span))
      case Trees.TypeRef(name, ofArg, span) =>
        val (c1, args) = typeArgs(c, ofArg)
        c1.lookup(name) match
          case Some(id) =>
            val t = reference(c1, id, args)
            (c1.wrote(t, span), t)
          case None if name == "Part" => (c1, Type.PartType)
          case None                   =>
            val (c2, id) = introduce(c1, name, Nil, span)
            (c2, Type.TypeRef(id, args))
      case a: Trees.NamedAlias if refinedType(c, a).exists(!_.open) =>
        val (c1, rs) = refinements(c, Refined(a, a.caps))
        val (c2, t) = typeOf(c1, Trees.TypeRef(a.name, None, a.span))
        (rs.headOption.fold(c2)(notEstablished(c2, _, a.name, a.span)), t)
      case Trees.NamedAlias(name, caps, span) =>
        val (c1, bounds) = capBounds(c, caps)
        val (c2, id) = introduce(unestablished(c1, bounds, span), name, bounds, span)
        (c2, Type.TypeRef(id, Nil))
      case Trees.IsBound(caps, span) =>
        val (c1, t) = bound(c, caps)
        (unestablished(c1, t.bounds, span), t)

      /** A parameter list is a list, not a tuple: no limit on its size (Rule 5.12). */
      case Trees.ArrowType(lhs, rhs, withClause, _, _) =>
        val (c1, params) = lhs match
          case Trees.TupleArrowLhs(types, _) => Traverse[List].mapAccumulate(c, types)(typeOf)
          case _: Trees.UnitType             => (c, Nil)
          case single                        =>
            val (ci, t) = typeOf(c, single)
            (ci, List(t))
        val (c2, r) = typeOf(c1, rhs)
        arrow(c2, Type.TupleType(params), r, withClause)
      case Trees.TupleArrowLhs(types, span) =>
        val (c1, ts) = Traverse[List].mapAccumulate(c, types)(typeOf)
        tupleArity(ts.size) match
          case Some(m) => (c1.error(DiagCode.T031, span, m), Type.NeverType)
          case None    => (c1, Type.TupleType(ts))
      case Trees.CapType(spec, _) =>
        spec match
          case None                               => (c, Type.CapType(None))
          case Some(Trees.CapReturnSpec.OfArg(a)) =>
            val (c1, ts) = typeArgs(c, Some(a))
            (c1, Type.CapType(Some(ts match { case List(t) => t; case _ => Type.TupleType(ts) })))
          case Some(Trees.CapReturnSpec.Extends(caps)) =>
            val (c1, bounds) = Traverse[List].mapAccumulate(c, caps)(capBound)
            (c1, Type.CapType(Some(Type.IsBound(bounds.flatten))))
      case Trees.ParenTypeApp(inner, ofArg, span) =>
        val (c0, t) = typeOf(c, inner)

        /** The name is recorded applied below, not bare. */
        val c1 = c0.table.written match
          case (_, at) :: rest if at == inner.span => c0.copy(table = c0.table.copy(written = rest))
          case _                                   => c0
        val (c2, args) = typeArgs(c1, Some(ofArg))
        t match
          case Type.TypeRef(id, Nil) =>
            val applied = reference(c2, id, args)
            (c2.wrote(applied, span), applied)
          case Type.CapRef(id, Nil, _) => (c2.wrote(Type.CapRef(id, args), span), Type.CapRef(id, args))
          case _: Type.PrimType | Type.UnitType | Type.NeverType | _: Type.TupleType | _: Type.ArrowType |
              _: Type.TypeRef | _: Type.CapRef =>
            (c2.error(DiagCode.T006, span, s"${c2.table.render(t)} takes no further type arguments"), t)
          case _ => (c2.error(DiagCode.T005, span, "type application to a non-name type"), t)

      /** An effect row as an `of` argument (`Resource of (Console + Log)`). */
      case row: Trees.EffectRow =>
        val (c1, fx) = effects(c, row)
        (c1, rowArgument(c1, fx.effects))

      /** Gap nodes were already reported by the parser. */
      case _: Trees.Error => (c, Type.NeverType)
      case other          =>
        val unsupported = (c.error(DiagCode.T005, other.span, "not supported in type position yet"), Type.NeverType)
        literalTerm(other).fold(unsupported)(v => (c, Type.ValueArg(v)))

  /** `of A` / `of (A, B)` / `of ()` as an argument list. */
  private def typeArgs(c: Ctx, ofArg: Option[Tree]): (Ctx, List[Type]) =
    ofArg match
      case None                                => (c, Nil)
      case Some(Trees.TupleArrowLhs(types, _)) => Traverse[List].mapAccumulate(c, types)(typeOf)
      case Some(t)                             =>
        val (c1, ty) = typeOf(c, t)
        (c1, List(ty))

  /** Whether `id` is a type alias whose right side is a sum of capabilities (`type Bytes = RandomAccess of (u8, u64) +
    * Eq`), not a refined or named type. An alias of one capability (`type Map = Indexed`) is that capability already.
    */
  private def capabilityAlias(c: Ctx, id: SymbolId): Boolean =
    c.table(id).kind == SymKind.TypeAlias && c.table.capability(id).isEmpty &&
      (c.table(id).info match
        case Type.IsBound(bs) => bs.nonEmpty && bs.forall { case _: Type.CapRef => true; case _ => false }
        case _                => false)

  /** A resolved name: a cap becomes `CapRef`, with the block `names` written on it, anything else `TypeRef`. */
  private def reference(c: Ctx, id: SymbolId, args: List[Type], names: Names = Names.none): Type =
    c.table.capability(id).fold[Type](Type.TypeRef(id, c.table.arranged(id, args)))(Type.CapRef(_, args, names))

  /** One entry of an `is` / `extends` / alias chain: a capability, a refinement call, a primitive or
    * a named type. Returns `None` (after reporting) when unresolvable.
    */
  private def capBound(c: Ctx, tree: Tree): (Ctx, Option[Type]) =
    tree match
      case ref: Trees.CapRef                                => capRef(c, ref, Names.none)
      case Trees.AdaptedCap(ref: Trees.CapRef, items, span) =>
        val (c0, names) = blockNames(c, items)
        capRef(c0, ref, names) match
          case (c1, Some(Type.TypeRef(id, _))) =>
            (c1.error(DiagCode.T005, span, s"a block of ${c1.table(id).name}, which is not a capability"), None)
          case other => other
      case Trees.RefinementCall(name, args, span) =>
        val (c1, terms) = Traverse[List].mapAccumulate(c, args)(symbolicTerm)
        c1.resolve(name, span, "capability generator")(Type.RefinementType(_, terms.flatten))
      case Trees.PrimitiveType(name, span) => (c.reservedName(name, span), Some(Type.PrimType(name)))
      case other                           =>
        (c.error(DiagCode.T005, other.span, "not a capability bound"), None)

  /** The items of a block; the other member's capability of a merge item resolved (`T001`, `T005`). */
  private def blockNames(c: Ctx, items: List[Tree]): (Ctx, Names) =
    val (c1, resolved) = Traverse[List].mapAccumulate(c, items.collect { case i: Trees.AdaptItem => i }) { (ci, item) =>
      item.merge match
        case None              => (ci, Some(Names.Item(item.member, item.rename, item.span)))
        case Some((cap, name)) =>
          ci.lookup(cap) match
            case Some(id) if ci.table(id).kind == SymKind.Cap =>
              (ci, Some(Names.Item(item.member, None, item.span, Some(Names.Merge(id, name, s"$cap.$name")))))
            case Some(_) => (ci.error(DiagCode.T005, item.span, s"$cap is not a capability"), None)
            case None    => (ci.error(DiagCode.T001, item.span, s"not found: capability $cap"), None)
    }
    (c1, Names(resolved.flatten))

  /** `C of args` written with the block `names` (none outside one), recorded as written. */
  private def capRef(c: Ctx, ref: Trees.CapRef, names: Names): (Ctx, Option[Type]) =
    val (c1, args0) = typeArgs(c, ref.ofArg)
    val args = args0.map(effectAlias(c1, _))
    val (c2, cap) = c1.resolve(ref.name, ref.span, "capability")(reference(c1, _, args, names))
    (cap.fold(c2)(c2.wrote(_, ref.span)), cap)

  /** `is C + D` as written. */
  private def bound(c: Ctx, caps: List[Tree]): (Ctx, Type.IsBound) =
    val (c1, bounds) = capBounds(c, caps)
    (c1, Type.IsBound(bounds))

  /** The entries of a sum as written, a capability written twice with a block on either reported. */
  private def capBounds(c: Ctx, caps: List[Tree]): (Ctx, List[Type]) =
    val (c1, bounds) = Traverse[List].mapAccumulate(c, caps)(capBound)
    val all = bounds.flatten
    val merging = all.exists { case r: Type.CapRef => r.names.merges.nonEmpty; case _ => false }
    val c2 = if merging then c1.wrote(Type.IsBound(all), caps.head.span) else c1
    (oneBlock(c2, bounds, caps), all)

  /** `T005` for each merge item in an `extends` clause: a bound states a merge (Rule 6.2.g), a capability does not. */
  private def noMerge(c: Ctx, trees: List[Tree]): Ctx =
    trees.collect { case Trees.AdaptedCap(_, items, _) => items }.flatten.foldLeft(c) {
      case (ci, i: Trees.AdaptItem) if i.merge.nonEmpty =>
        ci.error(DiagCode.T005, i.span, "a merge item is written in a bound, not in `extends`")
      case (ci, _) => ci
    }

  /** `T003` where a sum writes one capability twice, with a block on either: they are one summand
    * (Rule 6.2), whose names a single block states.
    */
  private def oneBlock(c: Ctx, bounds: List[Option[Type]], trees: List[Tree]): Ctx =
    bounds.zip(trees).tails.foldLeft(c) {
      case (ci, (Some(r: Type.CapRef), _) :: rest) =>
        val twice =
          rest.collectFirst { case (Some(o: Type.CapRef), at) if o == r && !(o.names.isEmpty && r.names.isEmpty) => at }
        twice.fold(ci)(at =>
          ci.error(
            DiagCode.T003,
            at.span,
            s"${ci.table(r.sym).name} is written twice in this sum, with a block: write one"
          )
        )
      case (ci, _) => ci
    }

  /** `E107` for a refinement of an integer type where none is established yet ([[notEstablished]]); one of a type
    * parameter, its own or an alias's, is left to the typer to report ([[SymbolTable.unestablished]]).
    */
  private def unestablished(c: Ctx, bounds: List[Type], span: Span): Ctx =
    val prim = bounds.collectFirst { case Type.PrimType(n) if integer(n) => n }
    Members.expandAliases(c.table, bounds).collectFirst { case r: Type.RefinementType => r }.fold(c)(r =>
      prim.fold(c.copy(table = c.table.unestablished(r, span)))(notEstablished(c, r, _, span))
    )

  /** `E107` for refinement `r` of the type `on`: only the parameters and the result of a top-level `fn` and of a capability's
    * method, and the parameters of a `fn`'s function types have a refinement proved where a value meets it
    * ([[refinedParam]]); elsewhere it would be taken on trust.
    */
  private def notEstablished(c: Ctx, r: Type.RefinementType, on: String, span: Span): Ctx =
    c.error(DiagCode.E107, span, s"refinement ${c.table.render(r)} on $on is not proved here: $places")

  /** Where a refinement is established. */
  private[typer] val places = "the compiler establishes a refinement by generator calls only on a parameter of a " +
    "top-level fn or of a capability's method, without a default, on a parameter of the function type of one or of a " +
    "static member's, and on the result of a top-level fn or of a method, so far"

  /** Arithmetic in an argument of a refinement (`spec/type_system.md` Rule 6.3.3): of integer literals it is one, any
    * other stands as written, for the prover.
    */
  private def arithmetic(c: Ctx, op: Trees.BinOperator, a: Tree, b: Tree, span: Span): (Ctx, Option[SymbolicTerm]) =
    import SymbolicTerm.{LitInt, Op}
    def operand(ci: Ctx, t: Tree) = symbolicTerm(ci, t) match
      case (cj, Some(v)) if !whole(cj, v) =>
        (cj.error(DiagCode.T005, t.span, "arithmetic in a refinement argument is on integers"), None)
      case other => other
    val (c1, x) = operand(c, a)
    val (c2, y) = operand(c1, b)
    val divides = op == Trees.BinOperator.Div || op == Trees.BinOperator.Mod
    x.zip(y).fold((c2, None)) {
      case (_, LitInt(w)) if divides && w == 0 =>
        (c2.error(DiagCode.T025, span, "constant arithmetic: division by zero"), None)
      case (LitInt(v), LitInt(w)) =>
        (c2, Obligation.constant(Conditions.arithmetic(op)(Term.Const(v), Term.Const(w))).map(LitInt(_)))
      case (_, _: (SymbolicTerm.BoundVar | Op)) if divides =>
        (c2.error(DiagCode.T005, b.span, "a refinement argument divides by a constant only"), None)
      case (v, w) => (c2, Some(Op(Conditions.inType(op), v, w)))
    }

  /** Whether `v` is a whole number: a literal, arithmetic, or a parameter of an integer type. */
  private def whole(c: Ctx, v: SymbolicTerm): Boolean = v match
    case _: (SymbolicTerm.LitInt | SymbolicTerm.Op) => true
    case SymbolicTerm.BoundVar(p)                   => Members.expandAliases(c.table, List(c.table(p).info)).exists {
        case Type.PrimType(n) => integer(n)
        case _                => false
      }
    case _ => false

  /** A refinement-call argument as a symbolic term. */
  private def symbolicTerm(c: Ctx, tree: Tree): (Ctx, Option[SymbolicTerm]) =
    Trees.bare(tree) match
      case t if literalTerm(t).isDefined => (c, literalTerm(t))
      case Trees.Ident(name, span)       =>
        c.resolve(name, span, "value")(identity) match
          case (c1, Some(id)) if !Set(SymKind.ValueParam, SymKind.Local)(c1.table(id).kind) =>
            (c1.error(DiagCode.T005, span, s"refinement argument $name is not a parameter"), None)
          case (c1, id) => (c1, id.map(SymbolicTerm.BoundVar(_)))
      case Trees.BinOp(op, a, b, span) if Conditions.arithmetic.contains(op) => arithmetic(c, op, a, b, span)
      case Trees.UnaryOp(Trees.UnaryOperator.Neg, a, span)                   =>
        arithmetic(c, Trees.BinOperator.Sub, Trees.IntLit(0, span), a, span)
      case other =>
        val what = "refinement argument must be a literal, a parameter or arithmetic on these"
        (c.error(DiagCode.T005, other.span, what), None)

  /** A `with` clause: its effect row. */
  private def effects(c: Ctx, tree: Tree): (Ctx, EffectRow) =
    val (c1, resolved) = Traverse[List].mapAccumulate(c, effectList(tree)) {
      case (ci, Trees.EffectBound(name, ofArg, span)) =>
        ci.lookup(name).filter(ci.table(_).kind != SymKind.TypeParam) match
          case Some(_) =>
            val (ci1, args) = typeArgs(ci, ofArg)
            val (ci2, found) = ci1.resolve(name, span, "effect")(EffectBound(_, args))
            val effect = found.filterNot(e => ci2.table(e.sym).info == Type.NeverType)
            (effect.fold(ci2)(e => ci2.wrote(Type.TypeRef(e.sym, args), span)), effect)
          case None =>
            /** A row variable (`spec/effects.md` §8.1), introduced at first use like a type variable. */
            val (ci1, id) = ci.lookup(name).fold(introduce(ci, name, Nil, span))((ci, _))
            val ci2 =
              if ofArg.isDefined then
                ci1.error(DiagCode.T001, span, s"not found: effect $name (a row variable takes no arguments)")
              else ci1
            (ci2, Some(EffectBound(id, List(Type.TypeRef(id, Nil)))))
      case (ci, other) => (ci.error(DiagCode.T005, other.span, "not an effect"), None)
    }
    (c1, EffectRow(resolved.flatten.flatMap(aliased(c1.table, _))))

  /** Rules E4.1 and E8.4.a. Only a row argument has set semantics. Keep ordinary tuple arguments positional.
    * A singleton after deduplication has the same representation as a bare effect.
    */
  private def rowArgument(c: Ctx, effects: List[EffectBound]): Type =
    val entries = effects.distinct.map { e =>
      val args = if c.table(e.sym).kind == SymKind.TypeParam then Nil else e.args
      Type.TypeRef(e.sym, args)
    }
    entries match
      case Nil       => Type.UnitType
      case List(one) => one
      case many      => Type.TupleType(many.sortBy(t => (c.table.render(t), t.toString)))

  /** Rule E8.4.a: an effect alias as a capability's argument (`Resource of IOs`, `type IOs = Console + Log`) is its
    * effects, as a row in an `of` list is: one effect, or the tuple of several.
    */
  private def effectAlias(c: Ctx, t: Type): Type = t match
    case Type.TypeRef(id, Nil) if c.table(id).kind == SymKind.TypeAlias =>
      aliased(c.table, EffectBound(id, Nil)) match
        case List(EffectBound(`id`, _)) => t
        case es                         => rowArgument(c, es)
    case _ => t

  /** Rules E4.5.a and E4.5.d: an effect alias (`type Arithmetic = Overflow + DivideByZero`) is its
    * effects, through aliases it names; one that names none is kept as written.
    */
  private[typer] def aliased(table: SymbolTable, e: EffectBound): List[EffectBound] =
    def parts(t: Type): List[EffectBound] = t match
      case Type.IsBound(bs)                                           => bs.flatMap(parts)
      case Type.TypeRef(id, args) if table(id).kind == SymKind.Effect => List(EffectBound(id, args))
      case Type.TypeRef(id, _) if table(id).kind == SymKind.TypeAlias => parts(table(id).info)
      case _                                                          => Nil
    if table(e.sym).kind != SymKind.TypeAlias then List(e)
    else Some(parts(table(e.sym).info)).filter(_.nonEmpty).getOrElse(List(e))

  /** Bind type variable `name` with `bounds`. Re-stating a variable of the current signature
    * (`-> N is positive()`) adds the bounds to it; re-binding an outer or global name is an error.
    */
  private def introduce(c: Ctx, name: String, bounds: List[Type], span: Span): (Ctx, SymbolId) =
    (c.lookup(name), c.sigLocals(name)) match
      case (Some(id), true) =>
        val prev = c.table(id).info match
          case Type.IsBound(caps) => caps
          case _                  => Nil
        (c.copy(table = c.table.refine(id, Type.IsBound(prev ++ bounds))), id)
      case (bound, _) =>
        val c1 =
          if bound.isDefined then c.error(DiagCode.T004, span, s"$name is already bound in an enclosing scope") else c
        val (c2, id) = c1.enter(name, SymKind.TypeParam, Type.IsBound(bounds), span)
        (c2.bind(name, id).copy(sigLocals = c2.sigLocals + name), id)
