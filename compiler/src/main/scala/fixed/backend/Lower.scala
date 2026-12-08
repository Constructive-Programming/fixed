package fixed.backend

import scala.collection.mutable

import fixed.CompilationUnit
import fixed.ast.{Tree, Trees}
import fixed.backend.Atom.Var
import fixed.core.{SymKind, SymbolId, SymbolTable, Type, render}
import fixed.typer.{Members, Resolution, Satisfaction}
import fixed.util.{DiagCode, Diagnostic, Severity, Span}

/** Typed tree to Core (slice §4.1–§4.4), in continuation-passing style: `expr(t, sc)(k)` lowers `t`
  * and hands its atom to `k`, which builds the rest of the function. Starts at `main` and lowers
  * each function it reaches. A polymorphic function is lowered once under its own name where it
  * can be (Rule CM3.1, [[baselineOf]]): it takes a witness and the tables of the bound set per type
  * parameter, and a value of a type parameter is a slot named by its witness. Derived members
  * (`fold`, `unfold`, `Folding.fold`) are generated as Core functions ([[Generated.member]]). A call
  * whose type arguments are all known requests the clone for them ([[specialised]], Rule CM5.4):
  * it calls that clone, the function lowered again at those types (`sc.sigma` maps its type
  * parameters to them), if the key is in `chosen` ([[Specialise]]), and else the baseline version
  * with static witnesses and tables (Rule CM5.6). A function whose baseline version cannot be
  * built is lowered per instance. Constructs beyond the current milestone are `B005`, and so is a
  * cell with a reference beyond its header's reference map (`refMapLimit`). Calls with a receiver
  * or a qualifier are in [[Methods]], abortive operations and `handle` in [[Handlers]], `match` in
  * [[Cases]]. An instance of a parameterised type at known arguments may be an immediate, and one
  * whose arguments mention a type parameter is laid out by its arguments' witnesses at run time
  * ([[Immediates]], [[Accessors]]). With `scalar`, a cell that is only read is not built, after
  * fusion ([[ScalarReplace]]).
  */
final class Lower(
    private[backend] val unit: CompilationUnit,
    chosen: Set[(String, String)] = Set.empty,
    fusion: Boolean = true,
    scalar: Boolean = true
) extends Cases, Immediates, Accessors, Methods, Decimals, Handlers, Fusion, Arith, ScalarReplace:
  private[backend] type Env = Map[String, Var]
  private[backend] type Sigma = Map[SymbolId, Type]

  /** Lexical bindings and the type substitution of the instance being lowered. */
  final private[backend] case class Scope(
      env: Env,
      sigma: Sigma,
      bounds: Map[Type, Type],
      generic: Map[Var, SymbolId] = Map.empty
  ):
    def bind(name: String, v: Var): Scope = copy(env = env.updated(name, v))

  /** What a function instance takes and returns: the witnesses and tables `hidden`, then `params`, and
    * the declared result type `ret`.
    */
  final private[backend] case class Signature(hidden: List[Var], params: List[Param], ret: Type)

  /** A declared parameter: `name` at `span`, of declared type `tpe`. */
  final private[backend] case class Param(name: String, span: Span, tpe: Type)

  /** A call of capability `cap`'s member `member` with `args` (the receiver first, if any, Rule CM4.6),
    * through the table of type parameter `on`'s bound set that holds `cap`'s members ([[tableCall]]).
    */
  final private[backend] case class TableCall(on: Type, cap: SymbolId, member: String, args: List[Atom])

  /** A value a pattern meets: `value`, of typer type `tpe`. */
  final private[backend] case class Scrutinee(value: Atom, tpe: Type)

  /** Pattern `pat` met by the field of type `tpe` at `slot` of a value ([[Layout.fieldsOf]]). */
  final private[backend] case class FieldPat(pat: Tree, tpe: Type, slot: Int)

  private[backend] val ids = Iterator.from(1)
  private[backend] val problems = mutable.ArrayBuffer.empty[Diagnostic]
  private[backend] val symbols: SymbolTable = unit.symbols
  private[backend] val fns = mutable.LinkedHashMap.empty[String, Fn]
  private[backend] val represent = Representation(unit)

  /** Concrete typer type of each Core variable lowering could type (by variable name), and the
    * source span of each variable and function. Read by `Demands` (3.4.M2).
    */
  val types: mutable.Map[String, Type] = mutable.HashMap.empty
  val spans: mutable.Map[String, Span] = mutable.HashMap.empty

  /** The function instances declared `fip fn`, with their contract (3.4.M5). */
  val fips: mutable.Map[String, Trees.Fip] = mutable.HashMap.empty

  /** Top-level functions with bodies, the prelude's and the unit's, by the name of their symbol. */
  private val decls: Map[String, (SymbolId, Trees.FnDecl)] =
    fixed.typer.Stdlib.functions(unit.tree, symbols).map((id, f) => symbols(id).name -> (id, f))

  /** The baseline versions built: functions and generated members compiled once for all
    * instantiations of their type parameters (Rule CM3.1).
    */
  val baselines: mutable.Set[String] = mutable.LinkedHashSet.empty

  /** The polymorphic functions and generated members lowered per instance, each with the reason
    * its baseline version could not be built.
    */
  val instances: mutable.Map[String, String] = mutable.LinkedHashMap.empty

  /** Whether each polymorphic function tried has a baseline version, or why not. */
  private val tried = mutable.Map.empty[String, Either[String, List[(Type, Type)]]]

  /** The anonymous bound each implicit type parameter stands for ([[baselineOf]]). */
  private[backend] val implicitBounds: mutable.Map[Type, Type] = mutable.HashMap.empty

  /** The type parameters, each with its key ([[baselineOf]]), of each baseline version being built:
    * what a recursive call passes; a finished version drops its phantom ones unless one reached it ([[recursed]]).
    */
  private val building = mutable.Map.empty[String, List[(Type, Type)]]
  private val recursed = mutable.Set.empty[String]

  /** The entries of its tables each type parameter's code calls, directly or by passing the table on. */
  private val calledEntries = mutable.Map.empty[Type, Set[String]].withDefaultValue(Set.empty)

  /** The call sites that request a clone (Rule CM5.4), in the order lowered; and each clone built,
    * with the baseline version it specialises and its key.
    */
  val requests: mutable.ListBuffer[Request] = mutable.ListBuffer.empty
  val typeClones: mutable.Map[String, (String, String)] = mutable.LinkedHashMap.empty

  /** The function whose code is being lowered, which owns the requests its call sites make. */
  private[backend] val owner = scala.util.DynamicVariable("")

  /** Each type parameter of the clones and instances being lowered, as what it derives from ([[recursionFrame]]). */
  private val frame = scala.util.DynamicVariable(Map.empty[SymbolId, Type])

  /** Every function instance built so far, including copies and table entries requested after [[program]]. */
  def functions: List[Fn] =
    fns.mapValuesInPlace((_, f) => opened(f))
    fns.values.toList

  private[backend] def functionNamed(name: String): Fn = fns(name)

  /** A function copying a value of type `t`: cells at part keys `parts` copied, the rest shared. */
  def copy(t: Type, parts: Set[(String, Int)]): Option[String] =
    cellData(t).map((d, args) => copyOf(d, args, parts))

  /** A variable of `fns` as a diagnostic names it: the constructor that binds it (`Pair.P`), else a
    * value of its typer type; none for a variable lowering did not type.
    */
  def described(fns: List[Fn]): String => Option[String] =
    val built = fns.flatMap(f => Core.lets(f.body).collect { case (x, Rhs.Con(tag, _)) => x.name -> tag }).toMap
    v =>
      types.get(v).map { t =>
        val ctor = built.get(v).zip(dataOf(t)).flatMap { case (tag, (d, _)) =>
          symbols.variantsOf(d).toList.lift(tag).map(c => s"the constructor `${symbols(d).name}.${c.name}`")
        }
        ctor.getOrElse(s"a value of type `${symbols.render(t)}`")
      }

  /** Whether `t` mentions no type parameter: the part keys of its values are the same everywhere. */
  def known(t: Type): Boolean = typeParamsIn(t).isEmpty

  /** Every function instance reachable from `main`, or the problems found. */
  def program: Either[List[Diagnostic], List[Fn]] =
    if !decls.contains("main") then Left(List(problem(DiagCode.B003, Span.NoSpan, "no `main` function")))
    else
      twoInstantiations()
      val _ = instance("main")(function(decls("main"), Scope(Map.empty, Map.empty, Map.empty), "main", Nil))
      if fusion then fuse()
      fns.values.foreach(refMapLimit)
      if scalar then scalarReplace()
      val all = functions
      if problems.isEmpty then Right(all) else Left(problems.toList)

  /** A cell of `f` with a reference in a slot its header's reference map cannot mark is `B005`. */
  private def refMapLimit(f: Fn): Unit =
    Core.lets(f.body).map(_._2).foreach { r =>
      val refs = r match
        case Rhs.Con(_, fs)        => Layout.refSlotsOf(fs.map(_.tpe))
        case Rhs.Closure(_, cs, _) => Layout.refSlotsOf(cs.map(_.tpe), first = Layout.closureCode)
        case _                     => Nil
      refs.find(_ >= Layout.refMapBits).foreach { s =>
        problems += problem(
          DiagCode.B005,
          spans.getOrElse(f.name, Span.NoSpan),
          s"`${f.name}` builds a cell with a reference in payload slot $s; a cell can hold references " +
            s"only in its first ${Layout.refMapBits} slots (a closure: in its first " +
            s"${Layout.refMapBits - Layout.closureCode} captures)"
        )
      }
    }

  /** Build function `name` once. A request made while `build` runs meets a placeholder with no
    * parameters, which [[code]] replaces with the function's signature before it lowers a body.
    */
  private[backend] def instance(name: String)(build: => Fn): String =
    if !fns.contains(name) then
      fns(name) = Fn(name, Nil, CType.Unit, Expr.Ret(Atom.UnitC))
      fns(name) = owner.withValue(name)(build)
    name

  /** `body`, or why it failed: the first problem it reported. On failure the functions it built, the
    * problems it reported and what it recorded about baseline versions are discarded, so that the
    * caller can lower the same code another way. (Implicit type parameters an abandoned attempt
    * made stay in `implicitBounds`, unused.)
    */
  private[backend] def attempt[A](body: => A): Either[String, A] =
    val (before, count, seen) = (fns.keySet.toSet, problems.size, tried.keySet.toSet)
    val (built, instead, entries) = (baselines.toSet, instances.keySet.toSet, calledEntries.toMap)
    val (asked, cloned, recursing) = (requests.size, typeClones.keySet.toSet, recursed.toSet)
    val result = body
    if problems.size == count then Right(result)
    else
      val why = problems(count).message
      fns.keySet.toList.filterNot(before).foreach(fns.remove)
      problems.remove(count, problems.size - count)
      tried.keySet.toList.filterNot(seen).foreach(tried.remove)
      baselines.filterInPlace(built)
      instances.keySet.toList.filterNot(instead).foreach(instances.remove)
      calledEntries.clear()
      calledEntries ++= entries
      requests.dropRightInPlace(requests.size - asked)
      typeClones.filterInPlace((c, _) => cloned(c))
      recursed.filterInPlace(recursing)
      Left(why)

  /** Instance `name` of `decl`, its body lowered in `outer`: its `sigma` for the type parameters, its
    * `bounds` for the anonymously bound parameter types (each replaced by the argument type at the call,
    * or in a baseline version by its implicit type parameter); the witnesses and tables `hidden` come
    * before the declared parameters.
    */
  private def function(fn: (SymbolId, Trees.FnDecl), outer: Scope, name: String, hidden: List[Var]): Fn =
    val (id, decl) = fn
    val (paramTypes, ret) = TypeOps.signature(symbols(id).info)
    decl.fip.foreach(fips(name) = _)
    val sig = Signature(hidden, decl.params.zip(paramTypes).map((p, t) => Param(p.name, p.span, t)), ret)
    inPrelude.withValue(symbols(id).owner == SymbolId.Prelude)(code(name, sig, decl, outer))

  /** Function `name` of signature `sig` over `body`, lowered in `outer` with its parameters bound, its
    * types made concrete by `outer`'s substitution. Run inside `instance(name)`, it records the signature in `fns` before lowering the
    * body, which may need a table with an entry over this very function (`Tables.adapter` reads the
    * parameters and result).
    */
  private[backend] def code(name: String, sig: Signature, body: Trees.FnLike, outer: Scope): Fn =
    val vars = sig.params.map { p =>
      val pt = concrete(p.tpe, outer.sigma, outer.bounds)
      typed(fresh(p.name, ctype(pt, p.span)), pt, p.span)
    }
    spans(name) = body.span
    val sc = sig.params.map(_.name).zip(vars).foldLeft(outer)((s, b) => s.bind(b._1, b._2))
    val rt = ctype(concrete(sig.ret, outer.sigma, outer.bounds), body.span)
    fns(name) = Fn(name, sig.hidden ++ vars, rt, Expr.Ret(Atom.UnitC))
    Fn(name, sig.hidden ++ vars, rt, body.body.fold(Expr.Ret(Atom.UnitC))(tail(_, sc)))

  private[backend] def expr(t: Tree, sc: Scope)(k: K): Expr =
    t match
      case l: Trees.IntLit   => intLit(l.value, l, sc)(k)
      case l: Trees.FloatLit =>
        ctype(typeOf(l, sc), l.span) match
          case c: CType.Float => k(Atom.FloatC(l.value, c))
          case _ => unsupported(l.span, "a float literal at a type other than `f32` or `f64` (no `fromF64`)", k)
      case Trees.BoolLit(v, _)     => k(Atom.BoolC(v))
      case Trees.CharLit(c, _)     => k(Atom.IntC(BigInt(c.toInt), CType.Int(32, signed = false)))
      case Trees.StringLit(s, _)   => k(Atom.StrC(s))
      case Trees.UnitLit(_)        => k(Atom.UnitC)
      case Trees.Ident(name, span) =>
        sc.env.get(name).filterNot(sc.generic.contains).fold(unsupported(span, s"`$name` as a value", k))(k)
      case Trees.TupleExpr(elems, _) => all(elems, sc)(as => bind(Rhs.Con(0, as), t, sc)(k))
      case Trees.Block(stmts, _)     => block(stmts, sc)(k)
      case b: Trees.BinOp            => binOp(b, sc)(k)
      case Trees.Ascribed(e, _, _)   => expr(e, sc)(k)
      case Trees.UnaryOp(Trees.UnaryOperator.Neg, l: Trees.IntLit, _) if l.value != 0 => intLit(-l.value, l, sc)(k)
      case u: Trees.UnaryOp                                                           => unaryOp(u, sc)(k)
      case i: Trees.IfExpr                                                            =>
        expr(i.cond, sc)(c => bind(Rhs.If(c, tail(i.thenBranch, sc), tail(i.elseBranch, sc)), i, sc)(k))
      case a: Trees.Apply           => application(a, sc)(k)
      case Trees.ListExpr(elems, _) =>
        val listType = typeOf(t, sc)
        all(elems, sc)(as => listOf(as, listType, t)(k))
      case p: Trees.Pipe       => application(p, sc)(k)
      case l: Trees.LambdaExpr => lambda(l, sc)(k)
      case m: Trees.MethodCall => method(m, sc)(k)
      case s: Trees.StaticCall => static(s, sc)(k)
      case m: Trees.MatchExpr  => matchExpr(m, sc)(k)
      case h: Trees.HandleExpr => handle(h, sc)(k)
      case other               => unsupported(other.span, other.getClass.getSimpleName, k)

  private[backend] def tail(t: Tree, sc: Scope): Expr = expr(t, sc)(Expr.Ret(_))

  /** Call `t`: of a top-level function instance, or of a closure. */
  private def application(t: Trees.Apply | Trees.Pipe, sc: Scope)(k: K): Expr =
    val (fn, args) = callParts(t)
    fn match
      case Trees.Ident(name, _) if sc.env.get(name).exists(sc.generic.contains) =>
        nestedCall(sc.env(name), t, sc)(k)
      case Trees.Ident(name, span) if !sc.env.contains(name) && fnNamed(name).isDefined =>
        fnNamed(name).map(symbols(_).name).filter(decls.contains) match
          case Some(key) => call(key, t, sc)(k)
          case None      => unsupported(span, s"call of `$name`, which has no body", k)
      case _ => expr(fn, sc)(c => all(args, sc)(as => bind(Rhs.CallClosure(c, as), t, sc)(k)))

  /** The function and the arguments of call `t`; a pipe passes its left side first. */
  private def callParts(t: Trees.Apply | Trees.Pipe): (Tree, List[Tree]) =
    t match
      case Trees.Apply(fn, args, _)                     => (Trees.bare(fn), args)
      case Trees.Pipe(lhs, Trees.Apply(fn, args, _), _) => (Trees.bare(fn), lhs :: args)
      case Trees.Pipe(lhs, fn, _)                       => (Trees.bare(fn), List(lhs))

  /** A list literal: `Cons` cells built from the last element back, ending in the static `Nil`. */
  private def listOf(elems: List[Atom], listType: Type, t: Tree)(k: K): Expr =
    dataOf(listType) match
      case Some((list, _)) =>
        val cons = symbols.variantsOf(list).indexWhere(_.name == "Cons")
        val nil = fresh("nil", CType.Boxed)
        val cells = elems.foldRight((List.empty[(Var, Rhs)], nil: Atom)) { case (e, (lets, next)) =>
          val cell = fresh("cell", CType.Boxed)
          ((cell, Rhs.Con(cons, List(e, next))) :: lets, cell)
        }
        val (lets, head) = cells
        Expr.Let(
          nil,
          Rhs.Con(symbols.variantsOf(list).indexWhere(_.name == "Nil"), Nil),
          lets.reverse.foldRight(k(head))((l, acc) => Expr.Let(l._1, l._2, acc))
        )
      case None => unsupported(t.span, s"a list literal of type ${symbols.render(listType)}", k)

  private def block(stmts: List[Tree], sc: Scope)(k: K): Expr =
    stmts match
      case Nil                        => k(Atom.UnitC)
      case (l: Trees.LetExpr) :: rest =>
        expr(l.init, sc)(a => bindPattern(l.pattern, Scrutinee(a, typeOf(l.init, sc)), sc)(block(rest, _)(k)))
      case (f: Trees.FnDecl) :: rest => nestedFn(f, sc)(block(rest, _)(k))
      case last :: Nil               => expr(last, sc)(k)
      case e :: rest                 => expr(e, sc)(_ => block(rest, sc)(k))

  /** Bind `pat` to `s`: binders, `_`, tuple, struct and variant patterns of those. A variant pattern binds the
    * fields of the type's only variant; of a type with several, only in a `match` whose case [[matches]] has tested it
    * (`joined`, the type the case's result has), and then in the branch of a `Switch` on its variant, so that a field
    * is read only where the value is of the variant that has it. The other branches are never taken.
    */
  private[backend] def bindPattern(pat: Tree, s: Scrutinee, sc: Scope, joined: Option[CType] = None)(
      k: Scope => Expr
  ): Expr =
    val Scrutinee(a, t) = s
    pat match
      case Trees.BinderPat(name, _) =>
        a match
          case v: Var => k(sc.bind(name, v))
          case c      =>
            val x = fresh(name, c.tpe)
            Expr.Let(x, Rhs.Move(c), k(sc.bind(name, x)))
      case Trees.WildcardPat(_)     => k(sc)
      case Trees.TuplePat(elems, _) =>
        /** `(A, B)` or `Tuple of (A, B)`; the typer has checked the arity. */
        fields(a, fieldPats(elems, dataOf(t).fold(Nil)(_._2), t, pat.span), sc, joined)(k)
      case p: Trees.StructDestructurePat =>
        positional(p, t) match
          case v: Trees.DataVariantPat => bindPattern(v, s, sc, joined)(k)
          case _                       => unsupportedThen(p.span, "this struct pattern", k(sc))
      case p: Trees.DataVariantPat =>
        val bound =
          (types: List[Type]) => fields(a, fieldPats(p.fields.getOrElse(Nil), types, t, pat.span), sc, joined)(k)
        dataOf(t).filter((data, _) => symbols.variantsOf(data).exists(_.name == p.variant)) match
          case Some((data, dargs)) if symbols.variantsOf(data).size == 1 =>
            bound(fieldTypes(data, dargs, symbols.variantsOf(data).next().id))
          case Some((data, dargs)) if joined.isDefined =>
            val out = fresh("variant", joined.get)
            val branches =
              byVariant(data, dargs)((v, types) => if v == p.variant then bound(types) else Expr.Ret(Atom.UnitC))
            Expr.Let(out, Rhs.Switch(a, branches), Expr.Ret(out))
          case _ => unsupportedThen(p.span, "pattern DataVariantPat", k(sc))
      case other => unsupportedThen(other.span, s"pattern ${other.getClass.getSimpleName}", k(sc))

  /** Each of `pats` with the type and slot of the field of a `t` it meets, the fields of types `types`. */
  private[backend] def fieldPats(pats: List[Tree], types: List[Type], t: Type, span: Span): List[FieldPat] =
    val slots = Layout.fieldsOf(ctype(t, span), types.map(ctype(_, span)))
    pats.zip(types).zip(slots).map { case ((p, ft), slot) => FieldPat(p, ft, slot) }

  /** Load the fields `pats` bind from `obj`. */
  private[backend] def fields(obj: Atom, pats: List[FieldPat], sc: Scope, joined: Option[CType] = None)(
      k: Scope => Expr
  ): Expr =
    pats match
      case Nil       => k(sc)
      case f :: rest =>
        f.pat match
          case Trees.WildcardPat(_) => fields(obj, rest, sc, joined)(k)
          case _                    =>
            loadField(obj, f)(bindPattern(f.pat, _, sc, joined)(fields(obj, rest, _, joined)(k)))

  private def binOp(b: Trees.BinOp, sc: Scope)(k: K): Expr =
    import Trees.BinOperator.*
    b.op match
      case And =>
        expr(b.lhs, sc)(l => bind(Rhs.If(l, tail(b.rhs, sc), Expr.Ret(Atom.BoolC(false))), b, sc)(k))
      case Or =>
        expr(b.lhs, sc)(l => bind(Rhs.If(l, Expr.Ret(Atom.BoolC(true)), tail(b.rhs, sc)), b, sc)(k))
      case op =>
        expr(b.lhs, sc)(l =>
          expr(b.rhs, sc)(r =>
            (op, l.tpe) match
              case (_, _: CType.Slot)                                        => slotOp(b, List(l, r), sc)(k)
              case (Add | Sub | Mul | Div | Mod, CType.Boxed | _: CType.Imm) => slotOp(b, List(l, r), sc)(k)
              case (Eq | Neq, CType.Boxed | _: CType.Imm)                    =>
                val (v, t) = (fresh("eq", CType.Bool), typeOf(b.lhs, sc))
                def result = if op == Eq then k(v) else bind(Rhs.Prim(PrimOp.Not, List(v)), b, sc)(k)
                equality(t, l, r).fold(unsupported(b.span, s"`${op.symbol}` on ${symbols.render(t)}", k))(
                  Expr.Let(v, _, result)
                )
              case (Lt | Le | Gt | Ge, CType.Boxed) if isStringType(typeOf(b.lhs, sc)) =>
                stringOrder(l, r)(c => bind(Rhs.Prim(PrimOp.of(op), List(c, zeroOrder)), b, sc)(k))
              case (Lt | Le | Gt | Ge, CType.Boxed | _: CType.Imm) =>
                ordered(typeOf(b.lhs, sc), op, l, r)
                  .fold(unsupported(b.span, s"`${op.symbol}` on boxed values", k))(bind(_, b, sc)(k))
              case (_, CType.Boxed | _: CType.Imm) => unsupported(b.span, s"`${op.symbol}` on data values", k)
              case _                               =>
                ownOp(b, List(l, r), sc)(k).getOrElse(
                  bind(Rhs.Prim(checked(PrimOp.of(op), b, List(l, r)), List(l, r)), b, sc)(k)
                )
          )
        )

  /** `b` on its two operands' values `args`, of a type parameter, through the tables of its bound set (Rule CM4.1):
    * `>` and `>=` are `lt` and `le` with the operands swapped
    * (`docs/plans/phase-4.1-baseline-specialiser.md` §2), `!=` is `eq` negated.
    */
  private def slotOp(b: Trees.BinOp, args: List[Atom], sc: Scope)(k: K): Expr =
    import Trees.BinOperator.*
    val call = (cap: String, member: String, args: List[Atom]) =>
      tableCall(TableCall(typeOf(b.lhs, sc), symbols.prelude(cap), member, args), b, sc)
    b.op match
      case Add => call("Numeric", "add", args)(k)
      case Sub => call("Numeric", "sub", args)(k)
      case Mul => call("Numeric", "mul", args)(k)
      case Div => call("Numeric", "div", args)(k)
      case Mod => call("Numeric", "rem", args)(k)
      case _   =>
        compared(b.op, args).fold(unsupported(b.span, s"`${b.op.symbol}` on a value of parameter type", k)) {
          (cap, member, operands, negate) => call(cap, member, operands)(negated(negate, b, sc)(k))
        }

  /** The member a comparison `op` calls, its operands, and whether its result is negated: `!=` is `eq` negated, `>`
    * and `>=` are `lt` and `le` with the operands swapped; `None` for another operator.
    */
  private def compared(op: Trees.BinOperator, args: List[Atom]): Option[(String, String, List[Atom], Boolean)] =
    import Trees.BinOperator.*
    op match
      case Eq  => Some(("Eq", "eq", args, false))
      case Neq => Some(("Eq", "eq", args, true))
      case Lt  => Some(("StrictPartialOrd", "lt", args, false))
      case Le  => Some(("PartialOrd", "le", args, false))
      case Gt  => Some(("StrictPartialOrd", "lt", args.reverse, false))
      case Ge  => Some(("PartialOrd", "le", args.reverse, false))
      case _   => None

  /** `k` after `!` where `negate`. */
  private def negated(negate: Boolean, b: Trees.BinOp, sc: Scope)(k: K): K =
    if negate then e => bind(Rhs.Prim(PrimOp.Not, List(e)), b, sc)(k) else k

  /** Comparison `b` on two scalars by the program's own body of its member (`spec/stdlib.md` Rule S4.9.f,
    * [[ownScalar]]); `None` for an arithmetic operator or where the program writes no such body.
    */
  private def ownOp(b: Trees.BinOp, args: List[Atom], sc: Scope)(k: K): Option[Expr] =
    compared(b.op, args).flatMap((_, member, operands, negate) =>
      ownScalar(typeOf(b.lhs, sc), member).map(f => bind(f(operands), b, sc)(negated(negate, b, sc)(k)))
    )

  /** `call` through its table; the result is bound as the value of `tree`. A table that holds another
    * member under this name (Optional's `fold` shadows Folding's) does not serve the call ([[declares]]).
    * A member whose entries take a position ([[positioned]]) is passed `tree`'s, last (Rule CM4.6).
    */
  private[backend] def tableCall(call: TableCall, tree: Tree, sc: Scope)(k: K): Expr =
    val TableCall(on, cap, member, args) = call
    val found =
      if isTypeParam(on) then
        boundCaps(on).find(c => Tables.reached(symbols, c).contains(cap) && declares(c, cap, member))
          .map(c => (tableOf(on, c), Tables.members(symbols, c).indexOf(member)))
      else None
    found match
      case Some((table, i)) if i >= 0 =>
        calledEntries(on) += member
        val at = Option.when(positioned(cap, member))(Atom.StrC(position(tree.span)))
        bind(Rhs.CallTable(table, i, args ++ at), tree, sc)(k)
      case _ =>
        written(on, cap, member) match
          case Some((f, ws)) => bind(Rhs.Call(f, ws ++ args, runtime = false), tree, sc)(k)
          case None          =>
            val what = s"`${symbols(cap).name}.$member` on a value of type ${symbols.render(on)}"
            unsupported(tree.span, s"$what without a bound whose table holds it", k)

  /** The body of `cap`'s `member` that data type `on`'s `satisfies` block writes, with its hidden arguments: `a + b` on
    * a program's type that satisfies `Numeric` runs its `add` (`spec/stdlib.md` §4.9).
    */
  private def written(on: Type, cap: SymbolId, member: String): Option[(String, List[Atom])] =
    for
      m <- symbols.membersOf(cap).find(_.name == member)
      (data, dargs) <- dataOf(on)
      f <- satisfactionBody(Type.TypeRef(data, Nil), m.id, dargs, Nil)
    yield f -> bodyHidden(dargs)

  /** Integer literal `l` lowered with value `v`, which includes a leading `-` (but not on `0`, whose
    * negation is a float's `-0.0`), so that at a type parameter `-9223372036854775808` reaches
    * `fromI64` as the most negative `i64` instead of wrapping before it is negated.
    */
  private def intLit(v: BigInt, l: Trees.IntLit, sc: Scope)(k: K): Expr =
    val t = typeOf(l, sc)
    ctype(t, l.span) match
      case f: CType.Float                             => k(Atom.FloatC(BigDecimal(v), f))
      case _: CType.Slot | CType.Boxed | _: CType.Imm =>
        val n = Atom.IntC(v, CType.Int(64, signed = true))
        tableCall(TableCall(t, symbols.prelude("Numeric"), "fromI64", List(n)), l, sc)(k)

      /** In a clone, a literal of a type parameter that does not fit the instance's type: `fromI64` overflows. */
      case CType.Int(bits, signed) if !Arith.fits(v, bits, signed) =>
        val n = Atom.IntC(v, CType.Int(64, signed = true))
        bind(Rhs.Prim(PrimOp.Checked(PrimOp.Convert, position(l.span), true, false), List(n)), l, sc)(k)
      case c => k(Atom.IntC(v, c))

  private def unaryOp(u: Trees.UnaryOp, sc: Scope)(k: K): Expr =
    val op = u.op match
      case Trees.UnaryOperator.Neg => PrimOp.Neg
      case Trees.UnaryOperator.Not => PrimOp.Not
    expr(u.operand, sc)(a =>
      if op == PrimOp.Neg && (a.tpe.slot || dataOf(typeOf(u.operand, sc)).isDefined) then
        tableCall(TableCall(typeOf(u.operand, sc), symbols.prelude("Numeric"), "negate", List(a)), u, sc)(k)
      else bind(Rhs.Prim(checked(op, u, List(a)), List(a)), u, sc)(k)
    )

  /** A call of function `ref` at its type, or of the baseline under polymorphic recursion ([[recursionFrame]]). */
  private def call(name: String, t: Trees.Apply | Trees.Pipe, sc: Scope)(k: K): Expr =
    val (ref, args) = callParts(t)
    val id = decls(name)._1
    val params = symbols.typeParamsOf(id)
    val sigma = solvedAt(id, ref, sc)
    val (declared, ret) = TypeOps.signature(symbols(id).info)
    val argTypes = args.map(typeOf(_, sc))
    val bounds = declared.zip(argTypes).collect {
      case (d, actual: Type.CapRef) if TypeOps.anonymous(d)                => d -> actual
      case (d, actual) if TypeOps.anonymous(d) && dataOf(actual).isDefined => d -> actual
    }.toMap
    val typeArgs = params.map(sigma) ++ declared.flatMap(bounds.get)
    if building.contains(name) then recursed += name
    val version = baselineOf(name, params, declared, ret).map(_.flatMap { typeParams =>
      /** A declared type parameter is keyed by itself; an implicit one by the bound it stands for. */
      val actuals = typeParams.map { (key, p) =>
        if key == p then p -> List(TypeOps.subst(p, sigma))
        else
          val at = declared.zip(argTypes).collect { case (`key`, a) => a } ++ Option.when(key == ret)(typeOf(t, sc))
          p -> at.distinct
      }
      actuals.collectFirst { case (p, as) if as.size > 1 => p } match
        case Some(p) => Left(s"positions bounded by `${symbols.render(implicitBounds(p))}` at different types")
        case None    =>
          val pairs = actuals.map((p, as) => p -> as.head)
          checkEntries(pairs).flatMap(_ => hiddenArgs(pairs)).map(ws => (typeParams.map(_._1).zip(pairs.map(_._2)), ws))
    })
    val (inner, deeper) = recursionFrame(params, symbols(id).info, unit.typeOf(ref))
    version match
      case Some(Left(why)) if typeArgs.exists(typeParamsIn(_).nonEmpty) =>
        unsupported(t.span, s"a call of `$name` at a type parameter, which has no baseline version ($why)", k)
      case Some(Left(why)) if deeper =>
        unsupported(t.span, s"polymorphic recursion of `$name`, which has no baseline version ($why)", k)
      case _ =>
        /** The callee, its hidden arguments, and the bounds to build it at if it is an instance. */
        val (callee, ws, at) = version match
          case Some(Right((keyed, ws))) =>
            (if deeper then None else specialised(name, keyed.map(_._2))) match
              case Some(key) =>
                /** The clone: this function lowered again at the key's types (Rule CM5.1). */
                typeClones(s"$name[$key]") = (name, key)
                (s"$name[$key]", Nil, Some(bounds ++ keyed.filter((d, _) => TypeOps.anonymous(d))))
              case None => (name, ws, None)
          case other =>
            val anonymousArgs = declared.zip(argTypes).collect { case (d, a) if TypeOps.anonymous(d) => a }
            val shown = if typeArgs.isEmpty && other.isDefined then anonymousArgs else typeArgs
            val inst = if shown.isEmpty then name else shown.map(symbols.render(_)).mkString(s"$name[", ",", "]")
            other.foreach(_.left.foreach(instances(inst) = _))
            (inst, Nil, Some(bounds))
        at.foreach(b =>
          frame.withValue(inner)(instance(callee)(function(decls(name), Scope(Map.empty, sigma, b), callee, Nil)))
        )
        all(args, sc)(as => bind(Rhs.Call(callee, ws ++ as, runtime = false), t, sc)(k))

  /** Each type parameter of function `id` at the type its reference `ref` has here; `()` where that does not fix it. */
  private def solvedAt(id: SymbolId, ref: Tree, sc: Scope): Map[SymbolId, Type] =
    val params = symbols.typeParamsOf(id)
    val solved =
      TypeOps.solve(params.toSet, symbols(id).info, typeOf(ref, sc), Map.empty, Members.boundsOf(symbols, _), boundArgs)
    params.map(p => p -> solved.getOrElse(p, Type.UnitType)).toMap

  /** The arguments of `cap` that each declared satisfaction of `t` that writes them all gives. */
  private def boundArgs(t: Type, cap: SymbolId): List[List[Type]] =
    unit.typing.toList.flatMap(s =>
      Satisfaction.provided(s, t, cap).map((si, as) => as.map(si.unifier.zonk)).filter(_.forall(Members.settled))
    )

  /** The frame for a call of a function with type parameters `params` and signature `info`, whose type in
    * its caller is `written`, and whether the call recurses polymorphically, which would lower an endless chain of
    * clones or instances. [[frame]] holds each type parameter of the enclosing clones and instances as the type
    * it derives from; the result adds each of `params` as the type it derives from, or as itself where its
    * argument mentions no type parameter. The call recurses if one of them, as derived or as written, nests a
    * parameter of `params` (`N of A` calling itself at `List of A`). A chain that passes known types (`f`
    * calling `g(7)`, `g` calling `f([b])`) ends, and is not taken for one.
    */
  private def recursionFrame(
      params: List[SymbolId],
      info: Type,
      written: Option[Type]
  ): (Map[SymbolId, Type], Boolean) =
    val source = written.fold(Map.empty[SymbolId, Type])(TypeOps.solve(params.toSet, info, _, Map.empty))
    val own = params.map(Type.TypeRef(_, Nil))
    val types = params.zip(own).map((p, self) =>
      p -> source.get(p).map(TypeOps.subst(_, frame.value)).filter(typeParamsIn(_).nonEmpty).getOrElse(self)
    )
    val nests = (t: Type) => own.exists(q => t != q && TypeOps.mentions(t, q))
    (frame.value ++ types, types.exists((_, t) => nests(t)) || source.values.exists(nests))

  /** That no table among the hidden arguments `pairs` has a null entry ([[Tables.unbuilt]])
    * where the callee's code calls one, or why: such a call then goes to an instance.
    */
  private def checkEntries(pairs: List[(Type, Type)]): Either[String, Unit] =
    pairs.foreach((p, t) => if isTypeParam(t) then calledEntries(t) ++= calledEntries(p))
    val missing =
      for
        (p, t) <- pairs if !isTypeParam(t)
        cap <- boundCaps(p)
        table <- layoutOf(t, cap).toList
        (m, e) <- Tables.members(symbols, cap).zip(table.entries) if e._1.isEmpty && calledEntries(p)(m)
      yield s"`${symbols.render(t)}` has no `${symbols(cap).name}.$m` the backend builds"
    missing.headOption.toLeft(())

  /** Whether a call site of the code being lowered, which asks for baseline version `of` at the
    * type arguments `types`, calls the clone for them: if they are all known, the site requests
    * the clone (Rule CM5.4), and it calls it if the key is chosen. The key is the types' text.
    */
  private[backend] def specialised(of: String, types: List[Type]): Option[String] =
    Option.when(types.nonEmpty && types.forall(typeParamsIn(_).isEmpty))(types.map(symbols.render(_)).mkString(","))
      .flatMap { key =>
        requests += Request(owner.value, of, key)
        Option.when(chosen((of, key)))(key)
      }

  /** For a polymorphic function `name` with type parameters `params`, declared parameter types
    * `declared` and result type `ret`: its baseline version (Rule CM3.1), built once under its own
    * name, or why it has none; `None` for a monomorphic function. With the version come its type
    * parameters that are not phantom, each keyed by itself, or, for an implicit one, by the
    * anonymous bound it stands for.
    *
    * An implicit type parameter stands for each distinct anonymous bound among `declared` and
    * `ret` (`is Folding of String`): a reserved type variable, substituted for the bound as the
    * instance path substitutes the argument type. One for the result makes the result chosen by
    * the caller (Rule CM4.5): a constructor requirement of its bound becomes a call through the
    * table the caller passes. That holds only if every value the function returns has the
    * result's slot form; where one does not (`Optional.none`, which the typer types apart), the
    * version is built again with the result chosen by `Representation`, as in the callee.
    *
    * The version takes a witness per type parameter, each followed by a table per capability of
    * its bound set, the implicit ones after the declared ones ([[Tables.hiddenOf]], Rule CM4.3),
    * except for a phantom type parameter, whose witness and tables the code never uses; a
    * recursive call, made while the version is being built, passes them all ([[building]]). A call
    * whose type arguments have no full table of a bound (an entry the backend does not build) calls
    * an instance.
    */
  private def baselineOf(
      name: String,
      params: List[SymbolId],
      declared: List[Type],
      ret: Type
  ): Option[Either[String, List[(Type, Type)]]] =
    val resultImplicit = TypeOps.anonymous(ret) && !declared.contains(ret)
    def build(callerChosen: Boolean): Either[String, List[(Type, Type)]] =
      val anonymous = (declared ++ Option.when(callerChosen)(ret)).filter(TypeOps.anonymous).distinct
      val implicits = anonymous.map { d =>
        val p = Type.TypeVar(-2 - implicitBounds.size)
        implicitBounds(p) = d
        d -> p
      }
      val all = params.map(p => Type.TypeRef(p, Nil)).map(p => p -> p) ++ implicits
      val hidden = all.flatMap((_, p) => hiddenOf(p))
      val before = fns.keySet.toSet
      building(name) = all
      val built = attempt {
        val _ = instance(name)(function(decls(name), Scope(Map.empty, Map.empty, implicits.toMap), name, hidden))
        if callerChosen then
          fns.values.filterNot(f => before(f.name)).find(f => !Core.returnsAs(f.body, f.ret)).foreach { f =>
            report(s"`${f.name}` returns a value whose slot form differs from its result's")
          }
      }
      val _ = building.remove(name)
      built.map { _ =>
        baselines += name
        val f = fns(name)
        val used = openDeps(
          Core.freeVars(f.body) ++ (f.params ++ Core.lets(f.body).map(_._1)).flatMap(Core.witnessOf) ++
            Core.witnessOf(Atom.Var("result", f.ret))
        )
        val kept = if recursed(name) then all else all.filter((_, p) => hiddenOf(p).exists(used))
        fns(name) = f.copy(params = kept.flatMap((_, p) => hiddenOf(p)) ++ f.params.drop(hidden.size))
        kept
      }
    val polymorphic = params.nonEmpty || declared.exists(TypeOps.anonymous)
    def version = if resultImplicit then build(true).orElse(build(false)) else build(false)
    Option.when(polymorphic)(building.get(name).fold(tried.getOrElseUpdate(name, version))(Right(_)))

  /** A lambda becomes a code function taking the closure first; its captures ([[closure]]) are
    * loaded from the closure on entry. The code of one whose row is empty is in `pureCode`.
    */
  private def lambda(l: Trees.LambdaExpr, sc: Scope)(k: K): Expr =
    val (paramTypes, ret, pure) = typeOf(l, sc) match
      case Type.ArrowType(lhs, r, fx) => (Members.params(lhs), r, fx.effects.forall(emptyRowVariable))
      case _                          => (Nil, Type.UnitType, false)
    val (params, inner) = withParams(l.params.map(_.name).zip(paramTypes.map(ctype(_, l.span))), sc)
    params.zip(paramTypes).foreach((p, t) => typed(p, t, l.span))
    closure(params, tail(l.body, inner), ctype(ret, l.span), pure)(k)

  /** A row variable of a call (`E` in `arithmeticOrNone`'s `with E`) that a callback met and left
    * empty, and that nothing else could extend: no effect.
    */
  private def emptyRowVariable(e: fixed.core.EffectBound): Boolean =
    val empty = (t: Type) =>
      (t, unit.typing) match
        case (Type.TypeVar(id), Some(s)) =>
          !s.unjoined.exists(u => s.unifier.resolve(Type.TypeVar(u)) == t) &&
          s.metRows.exists(m => s.unifier.resolve(Type.TypeVar(m)) == t)
        case _ => false
    symbols(e.sym).kind == SymKind.TypeParam && e.args.nonEmpty && e.args.forall {
      case Type.TupleType(items) => items.forall(empty)
      case other                 => empty(other)
    }

  /** Fresh variables for parameters `named`, and `sc` with them bound. */
  private def withParams(named: List[(String, CType)], sc: Scope): (List[Var], Scope) =
    val params = named.map((n, t) => fresh(n, t))
    (params, named.map(_._1).zip(params).foldLeft(sc)((s, np) => s.bind(np._1, np._2)))

  /** A closure over `body`: a code function taking the closure first, then `params`. Its captures
    * ([[captures]]) are loaded from the closure on entry. With `pure`, its code is in `pureCode`.
    */
  private[backend] def closure(
      params: List[Var],
      body: => Expr,
      ret: CType,
      pure: Boolean = false,
      self: Option[Var] = None
  )(k: Var => Expr): Expr =
    val code = s"lambda.${ids.next()}"
    if pure then pureCode += code
    val lowered = owner.withValue(code)(body)
    val captures = this.captures(lowered, self.toList ++ params)
    val env = self.getOrElse(fresh("env", CType.Boxed))
    val slots = Layout.slots(captures.map(_.ctype), first = Layout.closureCode)
    val loaded = captures.zip(slots).foldRight(lowered)((cs, acc) => Expr.Let(cs._1, Rhs.Field(env, cs._2), acc))
    fns(code) = Fn(code, env :: params, ret, loaded)
    val x = fresh("closure", CType.Boxed)
    Expr.Let(x, Rhs.Closure(code, captures), k(x))

  /** What a function lifted out of `body`, with parameters `params`, takes from its creator: the
    * variables `body` uses but does not bind, and the witnesses of the slots among `params` and the
    * variables `body` binds, through which reference counting may drop them.
    */
  private[backend] def captures(body: Expr, params: List[Var]): List[Var] =
    val bound = params ++ Core.lets(body).map(_._1)

    /** Witnesses first: captures load in order, and copying a slot needs its witness loaded. */
    (Core.freeVars(body) ++ bound.flatMap(Core.witnessOf) -- params).toList.sortBy(v =>
      (v.ctype != CType.Witness, v.name)
    )

  /** A nested `fn` is a closure bound to its name, also in its own body. A generic one takes the hidden parameters of
    * its own type parameters before its declared ones, which each call passes ([[nestedCall]]); it is only called.
    */
  private def nestedFn(f: Trees.FnDecl, sc: Scope)(k: Scope => Expr): Expr =
    unit.resolutionOf(f).collect { case Resolution.NestedFn(id) => symbols(id) } match
      case Some(d) =>
        val ps = symbols.membersOf(d.id).filter(_.kind == SymKind.ValueParam).toList
        val ret = d.info match
          case Type.ArrowType(_, r, _) => concrete(r, sc.sigma, sc.bounds)
          case _                       => Type.UnitType
        val hidden = symbols.typeParamsOf(d.id).flatMap(p => hiddenOf(Type.TypeRef(p, Nil)))

        /** `f`'s name, bound to closure `c` in `in`; in its own body `c` is the closure the code receives. */
        def named(c: Var, in: Scope) =
          val bound = in.bind(f.name, c)
          if hidden.isEmpty then bound else bound.copy(generic = bound.generic.updated(c, d.id))
        val env = fresh("env", CType.Boxed)
        val (params, inner) =
          withParams(ps.map(p => p.name -> ctype(concrete(p.info, sc.sigma, sc.bounds), f.span)), named(env, sc))
        closure(
          hidden ++ params,
          f.body.fold(Expr.Ret(Atom.UnitC))(tail(_, inner)),
          ctype(ret, f.span),
          self = Some(env)
        )(c => k(named(c, sc)))
      case None => unsupportedThen(f.span, s"nested fn `${f.name}`", k(sc.bind(f.name, fresh(f.name, CType.Boxed))))

  /** A call of generic nested function `c`: the hidden arguments of its type parameters at the call's types first. */
  private def nestedCall(c: Var, t: Trees.Apply | Trees.Pipe, sc: Scope)(k: K): Expr =
    val id = sc.generic(c)
    val (ref, args) = callParts(t)
    val sigma = solvedAt(id, ref, sc)
    val pairs = symbols.typeParamsOf(id).map(p => Type.TypeRef(p, Nil) -> sigma(p))
    checkEntries(pairs).flatMap(_ => hiddenArgs(pairs)) match
      case Left(why) => unsupported(t.span, s"a call of nested fn `${symbols(id).name}` ($why)", k)
      case Right(ws) => all(args, sc)(as => bind(Rhs.CallClosure(c, ws ++ as), t, sc)(k))

  /** The constructor and the fields of the auto-flat-struct `t` represents, if it is one. */
  protected def productFields(t: Type): Option[(String, List[(String, Type)])] =
    t match
      case Type.CapRef(c, args) => represent.constructor(c).map(_.name -> represent.fields(c, args))
      case _                    => None

  /** A data type and its arguments: a data reference, a tuple (the prelude's `Tuple`) or an unfold layer. */
  private[backend] def dataOf(t: Type): Option[(SymbolId, List[Type])] =
    t match
      case Type.TypeRef(id, args) if symbols(id).kind == SymKind.Data && !isStringType(t) => Some(id -> args)
      case Type.TupleType(ts)     => symbols.prelude.get("Tuple").map(_ -> ts)
      case Type.Layer(d, args, _) => Some(d -> args)
      case _                      => None

  /** A variant's field types for data arguments `args`; inside a layer, recursive fields hold the seed. */
  private[backend] def fieldTypes(data: SymbolId, args: List[Type], variant: SymbolId): List[Type] =
    val sigma = symbols.typeParamsOf(data).zip(args).toMap
    symbols.fieldsOf(variant).map(f => concrete(f.info, sigma)).toList

  private[backend] def all(ts: List[Tree], sc: Scope)(k: List[Atom] => Expr): Expr =
    ts match
      case Nil       => k(Nil)
      case t :: rest => expr(t, sc)(a => all(rest, sc)(as => k(a :: as)))

  /** Bind `rhs` to a fresh variable of `t`'s type and continue with it. */
  private[backend] def bind(rhs: Rhs, t: Tree, sc: Scope)(k: K): Expr =
    val tt = typeOf(t, sc)
    val x = typed(fresh("t", ctype(tt, t.span)), tt, t.span)
    Expr.Let(x, rhs, k(x))

  /** Record `x`'s typer type and span; returns `x`. */
  private[backend] def typed(x: Var, t: Type, span: Span): Var =
    types(x.name) = t
    spans(x.name) = span
    x

  /** The type of slot `slot` of a value of type `t` (fields in declaration order, `Layout.slots`),
    * when every variant that has the slot agrees on it.
    */
  def slotType(t: Type, slot: Int): Option[Type] =
    dataOf(t).flatMap { (data, args) =>
      val candidates = symbols.variantsOf(data).toList.flatMap(v => fieldTypes(data, args, v.id).lift(slot)).distinct
      candidates match
        case List(only) => Some(only)
        case _          => None
    }

  /** The number of payload slots of variant `tag` of a value of type `t`; none for an immediate,
    * which has no cell to reuse. An open instance has them where its witness says it is a cell; its
    * reuse token is taken only there ([[Rc]]).
    */
  def cellSize(t: Type, tag: Int): Option[Int] =
    dataOf(t).filter(_ => immediate(t).isEmpty).flatMap((data, args) =>
      symbols.variantsOf(data).toList.lift(tag).map(v => fieldTypes(data, args, v.id).size)
    )

  private[backend] def fresh(base: String, t: CType): Var = Var(s"$base.${ids.next()}", t)

  private[backend] def typeOf(t: Tree, sc: Scope): Type = typeAt(unit.typeOf(t).getOrElse(Type.NeverType), sc)

  /** A typer type `t` at the scope's concrete types. */
  private[backend] def typeAt(t: Type, sc: Scope): Type = concrete(t, sc.sigma, sc.bounds)

  /** `t` at the instance's concrete types, with capability bounds replaced by their representation. */
  private def concrete(t: Type, sigma: Sigma, bounds: Map[Type, Type] = Map.empty): Type =
    represent(TypeOps.subst(TypeOps.replaceAll(t, bounds), sigma))

  /** The top-level function that `name` refers to in the scope of the code being lowered. */
  private def fnNamed(name: String): Option[SymbolId] = globals.get(name).filter(symbols(_).kind == SymKind.Fn)

  private[backend] def ctype(t: Type, span: Span): CType =
    Scalars.scalar(t).getOrElse(t match
      /** Pointer or immediate: Rule CM3.5 as [[Immediates]] applies it to the data type. */
      case _ if isStringType(t) || dataOf(t).isDefined =>
        immediate(t).orElse(openData(t).map(_ => CType.Slot(instanceWitness(t).name))).getOrElse(CType.Boxed)
      case _ if isTypeParam(t)                                     => CType.Slot(witnessVar(t).name)
      case _: Type.ArrowType                                       => CType.Boxed
      case Type.CapRef(c, _) if represent.constructor(c).isDefined => CType.Boxed
      case _                                                       =>
        problems += problem(DiagCode.B005, span, s"values of type ${symbols.render(t)} are not supported yet")
        CType.Unit)

  /** Report `what` as a problem of the code being lowered (`B005`). */
  private[backend] def report(what: String): Unit = problems += problem(DiagCode.B005, Span.NoSpan, what)

  private[backend] def unsupportedThen(span: Span, what: String, rest: => Expr): Expr =
    problems += problem(DiagCode.B005, span, s"$what is not supported by the backend slice yet")
    rest

  private[backend] def unsupported(span: Span, what: String, k: K): Expr = unsupportedThen(span, what, k(Atom.UnitC))

  /** A problem in the prelude's code is at its span in the prelude's file; one with no span says
    * where it is.
    */
  private[backend] def problem(code: DiagCode, span: Span, message: String): Diagnostic =
    val where = if inPrelude.value && span == Span.NoSpan then "in the prelude: " else ""
    Diagnostic(Severity.Error, code, span, where + message)
