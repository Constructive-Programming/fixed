package fixed.typer

import scala.collection.mutable

import fixed.ast.{Tree, Trees}
import fixed.core.{SymKind, SymbolId, Type, render}
import fixed.util.{DiagCode, Diagnostic, Severity, Span}

/** Rule 7.4.h: a named function that can reach itself in the static call graph of named functions
  * is recursive, and is accepted only when the recursion is structural or the function has
  * `Diverge` in its row; otherwise it is `T027`. The functions are the top-level and nested `fn`s,
  * the `satisfies` bodies and the default bodies of capabilities, the prelude's among them. An edge
  * is a name that refers to a function (a call or a value, also inside a lambda or a nested `fn`),
  * a member call, a comparison (`==`, `!=`, `<`, `<=`, `>`, `>=`) or an arithmetic operator (`Numeric`'s member) on a
  * receiver of a known type that reaches a body,
  * and the declaration of a nested `fn` by its enclosing function. A call through a bound (a receiver of a type
  * parameter or a bound) is an edge to the bodies of the types the calls of its function pass there, followed through
  * generic callers, or to every body of the member where they are not known. A call through a closure value is not an
  * edge. A call of a member a data type
  * derives from its fields (`show`, `==`, the order) is an edge to the bodies its fields' types give it. The derived
  * members (`fold`, `para`, `unfold`, `map`, `show`, ...) are not named functions of the program:
  * their recursion is the data's own structure (Rule 7.4).
  *
  * Rule 7.4.j: inside a capability's default body (and the nested functions and lambdas in it), a
  * member call, a comparison or an arithmetic operator on a receiver of the capability's `Self` is an edge to that member's
  * default body, if it has one: a *table edge*. A cycle with a table edge is `T028` whatever its
  * arguments or row: neither structural recursion nor `Diverge` admits it.
  *
  * A program's `satisfies` block also runs, for each member it does not write, the capability's default body at its type:
  * that body is walked again as the type's, `Self` and `self` there the type, so that a cycle between a written body
  * and a default is the type's cycle (`T027`). A cycle of those copies alone is the defaults' own, reported by them.
  */
object Totality:

  /** A function's node; a generic function's also at an instantiation of its type parameters (`at`), for the calls that
    * give each a closed type (Rule 7.4.h): its calls through a bound then reach the one body each type gives.
    */
  private enum Node:
    case Fn(id: SymbolId, at: Map[SymbolId, Type] = Map.empty)
    case Body(head: Type, member: SymbolId)
    case Default(member: SymbolId)

  /** A function's code: its node, the name the diagnostic shows, its declaration, and whether it is
    * the prelude's.
    */
  final private case class Code(node: Node, name: String, fn: Trees.FnLike, prelude: Boolean, self: Option[SymbolId]):
    /** Its parameters by position: `self` first in the body of an instance member. */
    def params: List[String] =
      fn match
        case _: Trees.InstanceMethod => "self" :: fn.params.map(_.name)
        case _                       => fn.params.map(_.name)

    /** The types its type parameters stand for: an instantiation's, else none. */
    def at: Map[SymbolId, Type] =
      node match
        case Node.Fn(_, at) => at
        case _              => Map.empty

    /** The symbol whose signature gives its row. */
    def sig: SymbolId =
      node match
        case Node.Fn(id, _)  => id
        case Node.Body(_, m) => m
        case Node.Default(m) => m

  /** What a local name holds: parameter `i` of the function being walked, or a strict sub-value of
    * it (a variable a pattern binds inside a `match` on one of those), or anything else.
    */
  private enum Origin:
    case Arg(i: Int, strict: Boolean)
    case Local

  /** The origin of each local name in scope. */
  private type Env = Map[String, Origin]

  /** A use of function `to` at `span`; `args` are the trees passed to it (the receiver first), and
    * `descent` maps an argument position to the caller's parameter it is a strict sub-value of, `same` to the
    * caller's parameter it passes whole.
    * `call` is false only for the declaration of a nested `fn` by its enclosing function; `table` is
    * true for a call through the table of `Self` in a default body (Rule 7.4.j).
    */
  final private case class Edge(
      to: Node,
      span: Span,
      args: List[Tree],
      descent: Map[Int, Int],
      same: Map[Int, Int],
      call: Boolean,
      table: Boolean
  )

  def check(tree: Tree, s: TyperState): List[Diagnostic] =
    val graph = Graph(s)
    val items = tree match
      case Trees.CompilationUnit(items, _) => items
      case _                               => Nil
    graph.declare(items, prelude = false)
    graph.declare(Stdlib.prelude, prelude = true)
    graph.inherit()

    /** The declared functions first: walking one appends its nested `fn`s to `codes`, and
      * `sequence` walks those itself.
      */
    val declared = graph.codes.toList
    declared.foreach(graph.walkCode)
    graph.walkInstances()
    graph.throughBounds()
    graph.report

  final private class Graph(s: TyperState):
    private val symbols = s.symbols
    val codes = mutable.ArrayBuffer.empty[Code]

    /** The program's `satisfies` blocks: the type and the capability. */
    private val satisfied = mutable.ArrayBuffer.empty[(Type, SymbolId)]
    private val edges = mutable.Map.empty[Node, Vector[Edge]].withDefaultValue(Vector.empty)

    /** The declared functions once [[declare]] has run, and the copies [[inherit]] makes; nested ones are never looked
      * up in it.
      */
    private lazy val known = codes.map(_.node).toSet

    /** The functions `items` declare, in the program's scope or the prelude's. */
    def declare(items: List[Tree], prelude: Boolean): Unit =
      val visible = symbols.scopeFor(prelude)
      items.foreach {
        case f: Trees.FnDecl if f.body.isDefined =>
          visible.get(f.name).filter(symbols(_).kind == SymKind.Fn).foreach { id =>
            codes += Code(Node.Fn(id), f.name, f, prelude, None)
            topLevel += id
          }
        case Trees.SatisfiesDecl(typeName, Trees.CapRef(capName, _, _), methods, _) =>
          val head = dataType(visible, typeName).getOrElse(Type.PrimType(typeName))
          val caps = visible.get(capName).filter(symbols(_).kind == SymKind.Cap).toList
          if !prelude then satisfied ++= caps.map(head -> _)
          for
            cap <- caps
            case fn: Trees.FnLike <- methods if fn.body.isDefined
            entry <-
            (s.members.definedBy(cap, SymKind.Method, fn.name) ++
              s.members.definedBy(cap, SymKind.StaticMethod, fn.name)).headOption
          do
            val body = Node.Body(head, s.members.identity(entry.member.id))
            codes += Code(body, s"${symbols.render(head)}.${fn.name}", fn, prelude, None)
        case Trees.CapDecl(name, _, _, _, members, _) =>
          for
            cap <- visible.get(name).filter(symbols(_).kind == SymKind.Cap).toList
            case fn: Trees.FnLike <- members if fn.body.isDefined
            m <- symbols.membersOf(cap).find(m => m.name == fn.name && m.kind != SymKind.Variant)
          do codes += Code(Node.Default(m.id), s"$name.${fn.name}", fn, prelude, Some(cap))
        case _ => ()
      }

    /** For each of the program's `satisfies` blocks, the default bodies of its capability's members it does not write,
      * as the type's own bodies: a copy keeps the capability as its `self`, and its node is the type's.
      */
    def inherit(): Unit =
      val defaults = codes.collect { case c @ Code(Node.Default(m), _, _, _, Some(_)) => m -> c }.toList
      for
        (head, cap) <- satisfied.toList.distinct
        (m, c) <- defaults
        if s.members.lookup(cap, symbols(m).kind, symbols(m).name).exists(_.member.id == m)
        node = Node.Body(head, s.members.identity(m))
        if !codes.exists(_.node == node)
      do codes += c.copy(node = node, name = s"${symbols.render(head)}.${symbols(m).name}")

    /** The type whose body `c` is, if `c` is a copy [[inherit]] made: a type's body with a capability as its `self`. */
    private def copied(c: Code): Option[Type] =
      c.node match
        case Node.Body(head, _) if c.self.isDefined => Some(head)
        case _                                      => None

    def walkCode(c: Code): Unit =
      c.fn.body.foreach(walk(_, c, arguments(c), Map.empty))

    /** The calls of a member through a bound, each adding its edges once every call has been walked
      * ([[throughBounds]]).
      */
    private val bounded = mutable.ArrayBuffer.empty[() => Unit]

    /** The types the calls of a function pass for each of its type parameters; `None` once a use of the function does
      * not say (a reference to it as a value, an argument whose type is not read).
      */
    private val instances = mutable.Map.empty[SymbolId, Option[Set[Type]]]

    /** The type parameters of the named functions' parameter types: those whose instances [[bind]] follows. */
    private lazy val followed: Set[SymbolId] =
      codes.toList.collect { case Code(Node.Fn(id, _), _, _, _, _) => id }.distinct.flatMap(f =>
        Members.paramTypes(symbols(f).info).flatMap(typeParams)
      ).toSet

    /** A type parameter applied to no arguments. */
    private object Param:
      def unapply(t: Type): Option[SymbolId] =
        t match
          case Type.TypeRef(q, Nil) if symbols(q).kind == SymKind.TypeParam => Some(q)
          case _                                                            => None

    /** Whether type parameter `q` is a data type's or a capability's, whose types this check does not follow. */
    private def ofType(q: SymbolId): Boolean =
      Set(SymKind.Data, SymKind.Cap).contains(symbols(symbols(q).owner).kind)

    /** A data type at any arguments. */
    private object Data:
      def unapply(t: Type): Boolean =
        t match
          case Type.TypeRef(id, _) => symbols(id).kind == SymKind.Data
          case _                   => false

    private def typeParams(t: Type): List[SymbolId] =
      t match
        case Param(q) => List(q)
        case _        => t.children.flatMap(typeParams)

    /** Whether a call on a value of type `t` goes through a capability table: a type parameter or `is C`. */
    private def abstractType(t: Type): Boolean =
      t match
        case Type.TypeRef(q, _) => symbols(q).kind == SymKind.TypeParam
        case _: Type.IsBound    => true
        case _                  => false

    /** The instances of function `f`'s type parameters at a use of it with `args`. */
    private def bind(f: SymbolId, args: List[Tree], from: Code): Unit =
      Members.paramTypes(symbols(f).info).zipWithIndex.foreach { (p, j) =>
        val found = args.lift(j).flatMap(typeAt(from, _)).map(matching(p, _))
        typeParams(p).foreach { q =>
          val at = found.map(_.collect { case (`q`, a) => a }.toSet).filter(_.nonEmpty)
          instances(q) = instances.getOrElse(q, Some(Set.empty)).zip(at).map(_ ++ _)
        }
      }

    /** The type of `x` in `c`, with the types `c`'s instantiation gives its type parameters. */
    private def typeAt(c: Code, x: Tree): Option[Type] =
      s.typeOf(x).map(t => if c.at.isEmpty then t else t.substituted(c.at))

    /** The closed type each type parameter of generic function `f` stands for at a call of it from `from` with `args`,
      * if each has one, of at most [[depth]] levels, and `f` has fewer than [[widest]] instantiations already: the
      * instantiations of a polymorphic recursion end there, at the node for every caller.
      */
    private def instantiation(f: SymbolId, args: List[Tree], from: Code): Option[Map[SymbolId, Type]] =
      val ps = Members.paramTypes(symbols(f).info)
      val found =
        ps.zipWithIndex.flatMap((p, j) => args.lift(j).flatMap(typeAt(from, _)).toList.flatMap(matching(p, _)))
          .groupMap(_._1)(_._2).view.mapValues(_.distinct).toMap
      val qs = ps.flatMap(typeParams).distinct
      val one = (q: SymbolId) => found.get(q).collect { case List(t) if closed(t) && levels(t) <= depth => t }
      Option.when(qs.nonEmpty && qs.forall(one(_).isDefined) && generic(f).exists(_ => instantiations(f) < widest))(
        qs.map(q => q -> one(q).get).toMap
      )

    /** The node of `f` at `at`, its code made and queued to walk the first time. */
    private def instance(f: SymbolId, at: Map[SymbolId, Type]): Node =
      val node = Node.Fn(f, at)
      if !codes.exists(_.node == node) then
        generic(f).foreach { c =>
          val made = c.copy(node = node)
          codes += made
          pending += made
        }
      node

    /** The code of named function `f` for every caller. */
    private def generic(f: SymbolId): Option[Code] = codes.find(_.node == Node.Fn(f))

    private def instantiations(f: SymbolId): Int = codes.count {
      case Code(Node.Fn(`f`, at), _, _, _, _) => at.nonEmpty
      case _                                  => false
    }

    /** The top-level functions: only those are taken per instantiation, a nested one being walked in its scope. */
    private val topLevel = mutable.Set.empty[SymbolId]

    /** The instantiations made but not walked yet. */
    private val pending = mutable.Queue.empty[Code]

    /** Walk the instantiations the calls make, and those their calls make. */
    @annotation.tailrec
    def walkInstances(): Unit =
      if pending.nonEmpty then
        walkCode(pending.dequeue())
        walkInstances()

    /** Whether `t` names no type parameter, unsolved variable or bound. */
    private def closed(t: Type): Boolean =
      t match
        case Type.TypeRef(q, _) if symbols(q).kind == SymKind.TypeParam                      => false
        case _: (Type.TypeVar | Type.AppliedVar | Type.IsBound | Type.CapRef | Type.CapType) => false
        case Type.NeverType                                                                  => false
        case _ => t.children.forall(closed)

    private def levels(t: Type): Int = 1 + t.children.map(levels).maxOption.getOrElse(0)

    /** The most levels of a type an instantiation takes, and the most instantiations of one function. */
    private val (depth, widest) = (4, 32)

    /** The type each type parameter of parameter type `p` stands for in argument type `a`, where their shapes agree. */
    private def matching(p: Type, a: Type): List[(SymbolId, Type)] =
      (p, a) match
        case (Param(q), _)                                                                   => List(q -> a)
        case (Type.TypeRef(x, _), Type.TypeRef(y, _)) if x != y                              => Nil
        case _ if p.productPrefix == a.productPrefix && p.children.sizeIs == a.children.size =>
          p.children.zip(a.children).flatMap(matching(_, _))
        case _ => Nil

    /** Rule 7.4.h: a call through a bound is an edge to the body of each type its callers pass there, followed through
      * generic callers; where that is not known, to every body of the member.
      */
    def throughBounds(): Unit = bounded.foreach(_())

    /** The bodies a call of `member` on a value of type `t` may run; `seen`, the type parameters already followed. */
    private def runs(t: Type, member: SymbolId, seen: mutable.Set[SymbolId]): List[Node] =
      through(t, member).flatMap {
        case Param(q) if !seen.add(q) => Nil
        case Param(q) if ofType(q)    => Nil
        case Param(q) if followed(q)  =>
          instances.getOrElse(q, Some(Set.empty)).fold(every(member))(_.toList.flatMap(runs(_, member, seen)))
        case x @ (_: Type.PrimType | Data()) => reached(x, member, typed = true).toList
        case _                               => every(member)
      }.distinct

    /** Every body a call of `member` may run: each type's, and the defaults. */
    private def every(member: SymbolId): List[Node] =
      bodiesOf(member).flatMap(reached(_, member, typed = true)) ++ throughTable(member)

    private def arguments(c: Code): Env =
      c.params.zipWithIndex.map((p, i) => p -> Origin.Arg(i, strict = false)).toMap

    private def edge(
        from: Code,
        to: Node,
        span: Span,
        args: List[Tree],
        env: Env,
        call: Boolean = true,
        table: Boolean = false,
        derived: Option[(Type, SymbolId)] = None
    ): Unit =
      val target = to match
        case Node.Fn(f, at) if call && at.isEmpty && topLevel(f) =>
          instantiation(f, args, from).fold {
            bind(f, args, from)
            to
          }(instance(f, _))
        case Node.Fn(f, _) if call =>
          bind(f, args, from)
          to
        case _ => to
      val descent = args.zipWithIndex.flatMap((x, j) => strictOf(x, from, env, derived).map(j -> _)).toMap
      val same = args.map(Trees.bare).zipWithIndex.collect { case (Trees.Ident(n, _), j) =>
        env.get(n).map(j -> _)
      }.flatten
        .collect { case (j, Origin.Arg(i, false)) => j -> i }.toMap
      edges(from.node) = edges(from.node) :+ Edge(target, span, args, descent, same, call, table)

    /** The parameter `x` is a strict sub-value of. Where a derived `member` reaches a body for `target` (`derived`),
      * also a constructor or a tuple of a type that derives `member`, whose every argument a derived `member` runs
      * `target`'s body on is one of the same parameter: the derived call descends as a direct call on those would.
      */
    private def strictOf(x: Tree, from: Code, env: Env, derived: Option[(Type, SymbolId)]): Option[Int] =
      Trees.bare(x) match
        case read @ (_: Trees.Ident | _: Trees.MethodCall) if fieldOf(read, env).isDefined =>
          fieldOf(read, env).collect { case Origin.Arg(i, true) => i }
        case _ =>
          derived.flatMap { (target, member) =>
            /** A value whose own body runs is no sub-value however it is built. */
            val parts = Trees.bare(x) match
              case Trees.StructLit(n, fs, _)
                  if dataType(symbols.scopeFor(from.prelude), n).exists(inside(_, member).isDefined) =>
                fs.map(_._2)
              case _ if !typeAt(from, x).exists(inside(_, member).isDefined) => Nil
              case Trees.TupleExpr(es, _)                                    => es
              case sc: Trees.StaticCall if constructor(from, sc)             => sc.args.getOrElse(Nil)
              case _                                                         => Nil

            /** An argument whose type is not known may reach the body. */
            val reaching = parts.filter(p =>
              unreadable(p) || typeAt(from, p).forall(t => !Members.settled(t) || through(t, member).contains(target))
            )
            reaching.map(strictOf(_, from, env, derived)).distinct match
              case List(i @ Some(_)) => i
              case _                 => None
          }

    /** What `x` holds where it is a local name or a field read (`self.k`, `self.k.n`): a field of a single-variant data
      * value (the typer's `Resolution.Field`) is a part of it, so a field of a parameter, or of a strict sub-value of
      * one, is a strict sub-value; `None` for any other expression (Rule 7.4.h, point 1).
      */
    private def fieldOf(x: Tree, env: Env): Option[Origin] =
      Trees.bare(x) match
        case Trees.Ident(n, _)                                                            => env.get(n)
        case m @ Trees.MethodCall(r, _, None, _) if s.types.resolution(m).exists(isField) =>
          fieldOf(r, env).map {
            case a: Origin.Arg => a.copy(strict = true)
            case Origin.Local  => Origin.Local
          }
        case _ => None

    private def isField(r: Resolution): Boolean =
      r match
        case _: Resolution.Field => true
        case _                   => false

    /** Whether `sc` builds a value of a data type in `from`'s scope: `W.W(a)`. */
    private def constructor(from: Code, sc: Trees.StaticCall): Boolean =
      dataType(symbols.scopeFor(from.prelude), sc.qualifier).exists {
        case Type.TypeRef(d, _) => symbols.variantsOf(d).exists(_.name == sc.method)
        case _                  => false
      }

    /** The names pattern `p` binds when it matches a value of origin `of`: a binder inside a
      * variant, tuple or record pattern holds a strict sub-value of an argument, one at the top
      * holds the value itself.
      */
    private def bindings(p: Tree, of: Origin, inside: Boolean = false): Env =
      val sub = of match
        case a: Origin.Arg => a.copy(strict = true)
        case Origin.Local  => Origin.Local
      p match
        case Trees.BinderPat(n, _)                   => Map(n -> (if inside then sub else of))
        case Trees.DataVariantPat(_, _, fields, _)   => fields.toList.flatten.flatMap(bindings(_, of, true)).toMap
        case Trees.TuplePat(es, _)                   => es.flatMap(bindings(_, of, true)).toMap
        case Trees.StructDestructurePat(_, fs, _, _) => fs.flatMap(f => bindings(f._2, of, true)).toMap
        case Trees.OrPat(l, r, _)                    =>
          /** A name is a strict sub-value only if both sides bind it as one. */
          val right = bindings(r, of, inside)
          bindings(l, of, inside).map((n, o) => n -> (if right.get(n).contains(o) then o else Origin.Local))
        case other => locals(other)

    private def locals(p: Tree): Env =
      Trees.subtrees(p).collect {
        case Trees.BinderPat(n, _) => n -> Origin.Local
      }.toMap

    /** The function the name `name` refers to where `env` locals and `nested` functions are in scope. */
    private def named(name: String, c: Code, env: Env, nested: Map[String, Node]): Option[Node] =
      if env.contains(name) then None
      else
        nested.get(name).orElse(
          symbols.scopeFor(c.prelude).get(name).filter(symbols(_).kind == SymKind.Fn).map(Node.Fn(_))
        )

    /** Whether `t` is the `Self` of the capability whose default body `c` is in. */
    private def onSelf(c: Code, t: Type): Boolean =
      t match
        case Type.IsBound(bs) => bs.exists { case Type.CapRef(cap, _) => c.self.contains(cap); case _ => false }
        case _                => false

    /** The default bodies a call of `member` through the table of `Self` may run: its own, and those
      * that extending capabilities restate it with.
      */
    private def throughTable(member: SymbolId): List[Node] =
      (Node.Default(member) :: restated.getOrElse(member, Nil)).filter(known)

    /** The default bodies a call of `member` on the `Self` of `c`'s capability may run: also those of the member of
      * that name the capability itself has, which a derived member of a type around `Self` calls.
      */
    private def selfDefaults(c: Code, member: SymbolId): List[Node] =
      val own = c.self.toList.flatMap(s.members.lookup(_, symbols(member).kind, symbols(member).name).map(_.member.id))
      (member :: own).distinct.flatMap(throughTable).distinct

    /** Each member to the default bodies that capabilities extending its own restate it with: a call
      * of it on `Self` in the base capability may run them (Rule 7.4.j).
      */
    private lazy val restated: Map[SymbolId, List[Node]] =
      codes.toList.collect { case Code(d @ Node.Default(m), _, _, _, Some(cap)) =>
        s.members.lookup(cap, symbols(m).kind, symbols(m).name).map(_.member.id).filterNot(_ == m).map(_ -> d)
      }.flatten.groupMap(_._1)(_._2)

    /** The body a call of capability member `member` on a value of type `t` runs, if `t` is known: a body is keyed
      * by the member's identity, so that one written for a member a child restates is found (Rule 6.2.c).
      */
    private def reached(t: Type, member: SymbolId, typed: Boolean = false): Option[Node] =
      t match
        case Type.TypeRef(id, _) if symbols(id).kind == SymKind.Data => body(Type.TypeRef(id, Nil), member, typed)
        case p: Type.PrimType                                        => body(p, member, typed)
        case _                                                       => None

    private def body(head: Type, member: SymbolId, typed: Boolean): Option[Node] =
      List(Node.Body(head, s.members.identity(member)), Node.Default(member)).find(seen(typed))

    /** The copies [[inherit]] made. */
    private lazy val copies = codes.filter(copied(_).isDefined).map(_.node).toSet

    /** Whether a call reaches `n`: a copy only from a type's body, written or copied, the default itself from elsewhere. */
    private def seen(typed: Boolean)(n: Node): Boolean = known(n) && (typed || !copies(n))

    /** Whether `c` is a type's body, so that its calls on the type reach the defaults it runs as its own. */
    private def typed(c: Code): Boolean =
      c.node match
        case _: Node.Body => true
        case _            => false

    /** The types whose body for `member` a call of it on a value of type `t` runs: `t`, or, where `t` derives the member
      * from its fields (`show`, `==` and the order, Rule 7.4) and writes no body for it, those of its fields and a tuple's
      * elements, each type once: a call of a type's own member through a derived member of a type around it is a cycle
      * as a direct one is, unless it descends on the constructor's arguments ([[strictOf]]). At most [[around]] types
      * are walked.
      */
    private def through(t: Type, member: SymbolId): List[Type] =
      val walked = mutable.Set.empty[Type]
      val runs = mutable.LinkedHashSet.empty[Type]
      def go(x: Type): Unit =
        if walked.size < around && walked.add(x) then
          inside(x, member) match
            case Some(ts) => ts.foreach(go)
            case None     => runs += x
      go(t)
      runs.toList

    /** The types a derived `member` of `t` runs it on: a tuple's elements, or the fields of a data type that writes no
      * body for it; `None` where `t`'s own body runs.
      */
    private def inside(t: Type, member: SymbolId): Option[List[Type]] =
      t match
        case _ if !derived(member)                                                            => None
        case Type.TupleType(es)                                                               => Some(es)
        case Type.TypeRef(id, args) if symbols(id).kind == SymKind.Data && !writes(t, member) =>
          val sigma = symbols.typeParamsOf(id).zip(args).toMap
          Some(symbols.variantsOf(id).toList.flatMap(v => symbols.fieldsOf(v.id).map(_.info.substituted(sigma))))
        case _ => None

    /** The most types [[through]] walks. */
    private val around = 256

    private def derived(member: SymbolId): Boolean = Satisfaction.fromFields(symbols.preludeName(symbols(member).owner))

    /** Whether data type `t` writes a body for `member` or, for one of the order's members, any of them: `<` on a type
      * that writes `compare` runs its `compare`.
      */
    private def writes(t: Type, member: SymbolId): Boolean =
      val order = derivedNamed("lt", "le", "compare")
      val family = if order.contains(member) then order else List(member)
      family.exists(m => reached(t, m).nonEmpty)

    /** The data type `name` names in `visible`, at no arguments. */
    private def dataType(visible: Map[String, SymbolId], name: String): Option[Type] =
      visible.get(name).collect { case id if symbols(id).kind == SymKind.Data => Type.TypeRef(id, Nil) }

    /** The body static member `method` of the type `qualifier` names in `c` runs: found, as the
      * typer finds it, among the capabilities that type satisfies; their `satisfies` body for the
      * type, else the capability's default body.
      */
    private def static(c: Code, qualifier: String, method: String): Option[Node] =
      val ownName = copied(c).isDefined && c.self.exists(symbols.scopeFor(c.prelude).get(qualifier).contains)
      val head = (qualifier, c.node) match
        case ("Self", Node.Body(h, _))       => Some(h)
        case (_, Node.Body(h, _)) if ownName => Some(h)
        case _                               => dataType(symbols.scopeFor(c.prelude), qualifier)
      head.flatMap { h =>
        Members.statics(
          s,
          h,
          method
        ).flatMap(m => List(Node.Body(h, s.members.identity(m)), Node.Default(m))).find(seen(typed(c)))
      }

    /** In a default body of capability `C`, the default body of the static member `C.method` or `Self.method`
      * (Rule 7.4.j): a call by the capability's own name or `Self`, which goes through a table of `C`.
      * ponytail: taken as a call on `Self` whatever its expected type; narrow it to calls the typer
      * resolves through `Self` if a default body ever needs `C.m` at another type.
      */
    private def ownStatic(c: Code, qualifier: String, method: String): List[Node] =
      c.self.filter(cap =>
        copied(c).isEmpty && (qualifier == "Self" || symbols.scopeFor(c.prelude).get(qualifier).contains(cap))
      ).toList.flatMap {
        cap =>
          s.members.lookup(cap, SymKind.StaticMethod, method).flatMap(e => throughTable(e.member.id)).distinct
      }

    /** Whether the typer left `x` unread: untyped, or holding a struct literal, which it types `Never` (`T005`). A call
      * on it may run any body of the member, and a part of it may reach the body being defined.
      */
    private def unreadable(x: Tree): Boolean =
      s.typeOf(x).forall(Members.mentions(_, Type.NeverType)) ||
        Trees.subtrees(x).exists { case _: Trees.StructLit => true; case _ => false }

    /** The types that write a body for `member`. */
    private def bodiesOf(member: SymbolId): List[Type] =
      val id = s.members.identity(member)
      codes.toList.collect { case Code(Node.Body(h, `id`), _, _, _, _) => h }

    /** The members named `name` that a call the typer left unresolved may be: a derived one, or one with a body. */
    private def membersNamed(name: String): List[SymbolId] =
      derivedNamed(name) ++ codes.toList.collect {
        case Code(Node.Body(_, m), _, _, _, _) if symbols(m).name == name => m
        case Code(Node.Default(m), _, _, _, _) if symbols(m).name == name => m
      }.filter(m => symbols(m).kind != SymKind.Fn)

    /** The derived members (`show`, `eq` and the order's) named among `names`. */
    private def derivedNamed(names: String*): List[SymbolId] =
      List("Show" -> "show", "Eq" -> "eq", "StrictPartialOrd" -> "lt", "PartialOrd" -> "le", "Ord" -> "compare")
        .filter(p => names.contains(p._2)).flatMap(preludeMember)

    private def preludeMember(cap: String, member: String): Option[SymbolId] =
      symbols.prelude.get(cap).flatMap(c => s.members.lookup(c, SymKind.Method, member).headOption).map(_.member.id)

    private def walk(t: Tree, c: Code, env: Env, nested: Map[String, Node]): Unit =
      def go(x: Tree) = walk(x, c, env, nested)

      /** `f` applied to `args` (before its own, for a static call): an edge when `f` names a function. */
      def applied(f: Tree, args: List[Tree]): Unit =
        Trees.bare(f) match
          case Trees.Ident(name, span) => named(name, c, env, nested).foreach(edge(c, _, span, args, env))
          case sc: Trees.StaticCall    =>
            /** `T.n(a)(b)` and `b |> T.n(a)` call `T.n(a)`, then its result on `b`; `b |> T.n` calls `T.n(b)`. */
            val all = sc.args.getOrElse(args)
            ownStatic(c, sc.qualifier, sc.method) match
              case Nil =>
                static(c, sc.qualifier, sc.method).fold(staticThroughBound(sc, all))(edge(c, _, sc.span, all, env))
              case ds => ds.foreach(edge(c, _, sc.span, all, env, table = true))
            sc.args.toList.flatten.foreach(go)
          case other => go(other)

      /** `T.m(…)` that the typer resolved to a capability's static member where no body is found by name: a call
        * through a bound on the type `T` stands for, or on any type where the typer does not say.
        */
      def staticThroughBound(sc: Trees.StaticCall, all: List[Tree]): Unit =
        s.types.resolution(sc).collect { case Resolution.CapMember(_, m) => m }.foreach { m =>
          bounded +=
            (() =>
              s.staticSelf(sc).map(_.substituted(c.at)).fold(every(m))(runs(
                _,
                m,
                mutable.Set.empty
              )).foreach(edge(c, _, sc.span, all, env))
            )
        }

      /** The edge for a call at `span` of capability member `member` on `args` (the receiver first):
        * to the body it runs if the receiver's type is known, or, on the `Self` of the capability
        * whose default body `c` is in, to the member's default body through the table.
        */
      def capMember(member: SymbolId, span: Span, args: List[Tree]): Unit =
        val unread = unreadable(args.head)
        val heads = typeAt(c, args.head).toList.flatMap(through(_, member)) ++
          (if unread then bodiesOf(member) else Nil)
        heads.distinct.foreach { t =>
          if onSelf(c, t) then
            copied(c).fold(selfDefaults(c, member).foreach(edge(c, _, span, args, env, table = true)))(h =>
              reached(h, member, typed = true).foreach(edge(c, _, span, args, env))
            )
          else
            val to = (n: Node) => edge(c, n, span, args, env, derived = Some(t -> member))
            if abstractType(t) then bounded += (() => runs(t, member, mutable.Set.empty).foreach(to))
            else reached(t, member, typed(c) || c.at.nonEmpty).foreach(to)
        }
        if unread && known(Node.Default(member)) then edge(c, Node.Default(member), span, args, env)
      t match
        case sc: Trees.StaticCall    => s.types.qualified(sc).fold(applied(t, Nil))(go)
        case _: Trees.Ident          => applied(t, Nil)
        case Trees.Apply(f, args, _) =>
          applied(f, args)
          args.foreach(go)
        case Trees.Pipe(lhs, rhs, _) =>
          /** `x |> f(a)` is `f(x, a)`, and `x |> f` is `f(x)`. */
          rhs match
            case Trees.Apply(f, args, _) =>
              applied(f, lhs :: args)
              args.foreach(go)
            case other => applied(other, List(lhs))
          go(lhs)
        case Trees.Block(stmts, _)         => sequence(stmts, c, env, nested)
        case Trees.DoExpr(stmts, _)        => sequence(stmts, c, env, nested)
        case Trees.LambdaExpr(ps, body, _) =>
          ps.flatMap(_.default).foreach(go)
          walk(body, c, env ++ ps.map(_.name -> Origin.Local), nested)
        case Trees.MatchExpr(scrutinee, cases, _) =>
          go(scrutinee)
          val of = fieldOf(scrutinee, env).getOrElse(Origin.Local)
          cases.foreach { k =>
            val inner = env ++ bindings(k.pattern, of)
            k.guard.foreach(walk(_, c, inner, nested))
            walk(k.body, c, inner, nested)
          }
        case Trees.OperationClause(_, _, ps, body, _) => walk(body, c, env ++ ps.flatMap(locals), nested)
        case Trees.ReturnClause(p, body, _)           => walk(body, c, env ++ locals(p), nested)
        case m: Trees.MethodCall                      =>
          val args = m.receiver :: m.args.getOrElse(Nil)
          (s.types.resolution(m), m.receiver) match
            case (Some(Resolution.CapMember(_, m1)), _) => capMember(m1, m.span, args)
            case (None, r) if unreadable(r) => membersNamed(m.method).distinct.foreach(capMember(_, m.span, args))
            case _                          => ()
          Trees.children(m).foreach(go)
        case b @ Trees.BinOp(op, lhs, rhs, _) =>
          import Trees.BinOperator.*

          /** A comparison is `StrictPartialOrd`'s or `PartialOrd`'s member, which a satisfaction of `Ord` takes from `compare`;
            * an arithmetic operator is `Numeric`'s member (Rule 7.4.h).
            */
          val members = op match
            case Eq | Neq => derivedNamed("eq")
            case Lt | Gt  => derivedNamed("lt", "compare")
            case Le | Ge  => derivedNamed("le", "compare")
            case Add      => preludeMember("Numeric", "add").toList
            case Sub      => preludeMember("Numeric", "sub").toList
            case Mul      => preludeMember("Numeric", "mul").toList
            case Div      => preludeMember("Numeric", "div").toList
            case Mod      => preludeMember("Numeric", "rem").toList
            case And | Or => Nil

          /** `l > r` and `l >= r` compare `r` with `l`. */
          val operands = if op == Gt || op == Ge then List(rhs, lhs) else List(lhs, rhs)

          members.foreach(capMember(_, b.span, operands))
          go(lhs)
          go(rhs)

        /** `-1` is a literal (`fromI64(-1)`), as the backend builds it, not a negation. */
        case u @ Trees.UnaryOp(Trees.UnaryOperator.Neg, operand, _) if !operand.match
              case l: Trees.IntLit => l.value != 0
              case _               => false
            =>
          preludeMember("Numeric", "negate").foreach(capMember(_, u.span, List(operand)))
          go(operand)
        case _ => Trees.children(t).foreach(go)

    /** The statements of a block in order: a `let` binds for the statements after it, and a
      * nested `fn` is a function of its own that its enclosing function reaches.
      */
    private def sequence(stmts: List[Tree], c: Code, env: Env, nested: Map[String, Node]): Unit =
      val _ = stmts.foldLeft((env, nested)) { case ((e, n), st) =>
        st match
          case Trees.LetExpr(p, init, _) =>
            walk(init, c, e, n)
            (e ++ locals(p), n)
          case Trees.DoBind(p, x, _) =>
            walk(x, c, e, n)
            (e ++ locals(p), n)
          case f: Trees.FnDecl =>
            s.types.resolution(f) match
              case Some(Resolution.NestedFn(id)) =>
                /** In a type's body, written or a copy of a default it runs, the nested function is the type's too. */
                val node = c.node match
                  case Node.Body(head, _) => Node.Body(head, id)
                  case _                  => Node.Fn(id, c.at)
                val inner = Code(node, f.name, f, c.prelude, c.self)
                val (e1, n1) = (e - f.name, n + (f.name -> inner.node))
                edge(c, inner.node, f.span, Nil, e, call = false)

                /** Once: a nested function is walked once for each function that runs it. */
                if !codes.exists(_.node == inner.node) then
                  codes += inner

                  /** The enclosing function's parameters are plain captures here. */
                  val captured = e1.view.mapValues(_ => Origin.Local).toMap
                  f.body.foreach(walk(_, inner, captured ++ arguments(inner), n1))
                (e1, n1)
              case _ => (e, n)
          case other =>
            walk(other, c, e, n)
            (e, n)
      }

    private def reach(from: Node): Set[Node] =
      val seen = mutable.Set.empty[Node]
      def visit(n: Node): Unit = edges(n).foreach(e => if seen.add(e.to) then visit(e.to))
      visit(from)
      seen.toSet

    /** Whether `c`'s row has the prelude's `Diverge`. */
    private def diverges(c: Code): Boolean =
      symbols(c.sig).info match
        case Type.ArrowType(_, _, row) => row.effects.exists(e => symbols.prelude.get("Diverge").contains(e.sym))
        case _                         => false

    /** Whether a position of each function of `cycle` decreases around it (size-change termination along one line of
      * parameters): each call passes, in the callee's position, a strict sub-value of the caller's position (smaller)
      * or that position whole (equal), and the equal calls alone close no cycle, so every way round has a smaller
      * call. The declaration of a nested `fn` runs nothing, so it is not one of the calls: each use of the nested `fn` is
      * its own edge. `None` where the assignments of
      * positions are more than [[assignments]], a limit of the compiler.
      * ponytail: tries every assignment of positions; a search that prunes would lift the limit.
      */
    private def structural(cycle: List[Code]): Option[Boolean] =
      val inCycle = cycle.map(_.node).toSet
      val calls = cycle.flatMap(c => edges(c.node).filter(e => e.call && inCycle(e.to)).map(c.node -> _))
      def ok(pos: Map[Node, Int]): Boolean =
        def smaller(from: Node, e: Edge) = e.descent.get(pos(e.to)).contains(pos(from))
        def equal(from: Node, e: Edge) = e.same.get(pos(e.to)).contains(pos(from))
        calls.forall((from, e) => smaller(from, e) || equal(from, e)) &&
        acyclic(calls.collect { case (from, e) if !smaller(from, e) => from -> e.to })
      Option.when(cycle.map(c => BigInt(c.params.size)).product <= assignments) {
        cycle.foldLeft(List(Map.empty[Node, Int]))((acc, c) =>
          acc.flatMap(m => c.params.indices.map(i => m + (c.node -> i)))
        )
          .exists(ok)
      }

    /** Whether the arcs close no cycle: removing every node no arc enters, again and again, removes them all. */
    private def acyclic(arcs: List[(Node, Node)]): Boolean =
      arcs.isEmpty || {
        val entered = arcs.map(_._2).toSet
        val rest = arcs.filter((from, _) => entered(from))
        rest.size < arcs.size && acyclic(rest)
      }

    /** The most assignments of positions [[structural]] tries. */
    private val assignments = 65536

    def report: List[Diagnostic] =
      val reaches = codes.map(c => c.node -> reach(c.node)).toMap
      val done = mutable.Set.empty[Node]

      /** An instantiation in its function's place, so that a cycle is named and reported as the declarations go. */
      val ordered = codes.toList.sortBy(c => codes.indexWhere(o => (o.fn eq c.fn) && o.name == c.name))
      ordered.flatMap { c =>
        if done(c.node) || !reaches(c.node)(c.node) then None
        else
          val cycle = ordered.filter(o => reaches(c.node)(o.node) && reaches(o.node)(c.node))
          done ++= cycle.map(_.node)
          val inCycle = cycle.map(_.node).toSet
          val throughSelf = cycle.exists(o => edges(o.node).exists(e => e.table && inCycle(e.to)))
          lazy val decreases = structural(cycle)
          if cycle.forall(copied(_).isDefined) then None
          else if throughSelf then Some(selfCycle(cycle, inCycle))
          else if cycle.forall(diverges) || decreases.contains(true) then None
          else if decreases.isEmpty then
            val msg =
              s"${naming(cycle, "")}: the check of structural recursion tries at most $assignments assignments" +
                " of their parameters, and they have more (a limit of the compiler)"
            Some(Diagnostic(
              Severity.Error,
              DiagCode.T005,
              c.fn.span,
              msg,
              Some("or declare `with Diverge` (Rule 7.4.h)")
            ))
          else
            val calls = edges(c.node).filter(e => inCycle(e.to))
            val at = calls.find(_.call).getOrElse(calls.head).span
            Some(Diagnostic(Severity.Error, DiagCode.T027, at, naming(cycle, ""), Some(Shape(s, c, calls).hint)))
      }.distinct

    /** "`f` calls itself", or "`f` and `g` call each other", then `how`. */
    private def naming(cycle: List[Code], how: String): String =
      val names = cycle.map(o => s"`${o.name}`").distinct
      if names.sizeIs == 1 then s"${names.head} calls itself$how"
      else s"${names.init.mkString(", ")} and ${names.last} call each other$how"

    /** `T028` (Rule 7.4.j) for a cycle through the table of `Self`, at the first table call on it. */
    private def selfCycle(cycle: List[Code], inCycle: Set[Node]): Diagnostic =
      val message = naming(cycle, " through `self`")
      val at = cycle.view.flatMap(o => edges(o.node).find(e => e.table && inCycle(e.to))).head.span
      val defaults = cycle.collect { case Code(Node.Default(_), n, _, _, _) => s"`$n`" }.distinct
      val hint =
        "a default body may not reach itself through members of its capability, whatever its arguments " +
          s"or row (`with Diverge` does not admit it): leave ${defaults.mkString(" or ")} without a default " +
          "body, so that each satisfaction gives one, or write the default with members that do not call " +
          "back, or with `fold` or `para` of the data the capability exposes"
      Diagnostic(Severity.Error, DiagCode.T028, at, message, Some(hint))

  /** The ways out of `T027` for code `c` (Rule 7.4.h), the one that fits the shape of its recursive
    * `calls` first: `fold` when every call is on a value reached from a parameter through a pattern
    * or a lambda of a member call on one (`ks.map((k) -> f(k))`) and only the call's result uses it;
    * `para` when the body also uses that value; a `match` on the parameter when a call passes a
    * value computed from a parameter or recurses inside a callback of the parameter's derived
    * `fold`; `unfold` when the function builds data; `with Diverge` otherwise.
    */
  final private class Shape(s: TyperState, c: Code, calls: Vector[Edge]):
    private val symbols = s.symbols
    private val body = c.fn.body.toList.flatMap(Trees.subtrees)
    private val params = c.params.toSet

    /** Each binder inside a pattern of a `match` on a parameter, with that `match`. */
    private val direct: Map[String, Trees.MatchExpr] =
      body.collect { case m @ Trees.MatchExpr(Trees.Ident(p, _), _, _) if params(p) => m }
        .flatMap(m =>
          m.cases.flatMap(k =>
            k.pattern match
              case _: Trees.BinderPat => Nil
              case p                  => Trees.subtrees(p).collect { case Trees.BinderPat(n, _) => n -> m }
          )
        ).toMap

    /** Each parameter of a lambda passed to a member of a binder of [[direct]], with that binder. */
    private val through: Map[String, String] =
      body.collect {
        case Trees.MethodCall(Trees.Ident(f, _), _, Some(args), _) if direct.contains(f) =>
          args.collect { case l: Trees.LambdaExpr => l.params.map(_.name -> f) }.flatten
      }.flatten.toMap

    /** [[direct]] and [[through]], each with its `match`. */
    private val fields: Map[String, Trees.MatchExpr] = direct ++ through.view.mapValues(direct).toMap

    /** The field each call recurses on, if every call has one. */
    private val recursedOn: Option[List[String]] =
      /** A field passed back in the position of the parameter its `match` is on. */
      val on = calls.map(_.args.zipWithIndex.collectFirst {
        case (Trees.Ident(n, _), j) if fields.get(n).exists(m => scrutinee(m) == c.params.lift(j)) => n
      })
      Option.when(calls.nonEmpty && on.forall(_.isDefined))(on.flatten.toList)

    private def scrutinee(m: Trees.MatchExpr): Option[String] =
      Trees.bare(m.scrutinee) match
        case Trees.Ident(p, _) => Some(p)
        case _                 => None

    private val (fold, para, matching, unfold, diverge) =
      ("`fold`", "`para`", "a `match` on the parameter", "`unfold`", "`with Diverge`")

    /** The way out that fits first, then the others. */
    def hint: String =
      val (first, text) = recursedOn match
        case Some(on) =>
          val uses = (n: String) => body.count { case Trees.Ident(`n`, _) => true; case _ => false }
          val asArgs = (n: String) => calls.count(_.args.exists { case Trees.Ident(`n`, _) => true; case _ => false })
          val usesField = on.distinct.exists(n => uses(n) > asArgs(n) || through.get(n).exists(uses(_) > 1))
          (if usesField then para else fold, sketch(fields(on.head), usesField))
        case None if calls.forall(_.args.exists { case Trees.Ident(n, _) => fields.contains(n); case _ => false }) =>
          (
            diverge,
            s"`${c.fn.name}` passes the parts it matched in other positions than the parameters they come from: " +
              "pass each part back in its own parameter's position, or declare `with Diverge`"
          )
        case None if calls.exists(e => computed(e) || unfolded(e)) =>
          (
            matching,
            s"`${c.fn.name}` recurses on a value it does not take from a parameter by a pattern: match on the " +
              "parameter and pass the variable the pattern binds, which makes the recursion structural"
          )
        case None =>
          built match
            case Some(d) =>
              val name = symbols(d).name
              (
                unfold,
                s"`${c.fn.name}` builds a `$name` from a seed: write it with `unfold`, whose step returns one " +
                  s"layer with the next seed in each recursive field: `$name.unfold(seed, (s) -> …)`"
              )
            case None =>
              val where = c.node match
                case Node.Fn(_, _) => "in its row (and its callers')"
                case _             =>
                  "in the row of a function that does the recursion (a capability member's row is the capability's)"
              (
                diverge,
                s"`${c.fn.name}` does not recurse on a part of a parameter: declare `with Diverge` $where if it " +
                  "may not return, or count down a `Nat` matched by its pattern"
              )
      s"$text. Other ways out: ${List(fold, para, matching, unfold, diverge).filterNot(_ == first).mkString(", ")}"

    /** Whether call `e` passes a member of a parameter or of a value matched from one (`t.rest`, `xs.tail()`). */
    private def computed(e: Edge): Boolean =
      e.args.exists {
        case Trees.MethodCall(Trees.Ident(p, _), _, _, _) => params(p) || fields.contains(p)
        case _                                            => false
      }

    /** Whether call `e` is inside a callback of a parameter's derived `fold` or `para`. */
    private def unfolded(e: Edge): Boolean =
      body.exists {
        case m @ Trees.MethodCall(Trees.Ident(p, _), _, Some(args), _) =>
          params(p) && s.types.resolution(m).exists { case _: Resolution.DerivedFold => true; case _ => false } &&
          args.exists { case l: Trees.LambdaExpr => l.span.contains(e.span.start); case _ => false }
        case _ => false
      }

    /** The recursive data type `c` returns, if it is one. */
    private def built: Option[SymbolId] =
      symbols(c.sig).info match
        case Type.ArrowType(_, Type.TypeRef(d, _), _) if symbols(d).kind == SymKind.Data =>
          Option.when(symbols.variantsOf(d).exists(v => symbols.fieldsOf(v.id).exists(recursive(d, _))))(d)
        case _ => None

    /** Whether field `f` of `d` is one its derived `fold` folds. */
    private def recursive(d: SymbolId, f: fixed.core.Denotation): Boolean =
      Members.foldedSelf(symbols, d, f.info, Type.UnitType) != f.info

    /** `p.fold(…)` or `p.para(…)` for the `match` on parameter `p`: one callback per variant, with
      * the case's binder names where it has them.
      */
    private def sketch(m: Trees.MatchExpr, keep: Boolean): String =
      val Trees.Ident(p, _) = m.scrutinee: @unchecked
      val member = if keep then "para" else "fold"
      val callbacks = s.typeOf(m.scrutinee) match
        case Some(Type.TypeRef(d, _)) if symbols(d).kind == SymKind.Data =>
          symbols.variantsOf(d).toList.map { v =>
            val written = m.cases.collectFirst {
              case Trees.MatchCase(Trees.DataVariantPat(_, v.name, Some(ps), _), _, _, _) => ps
            }
            val fs = symbols.fieldsOf(v.id).toList.zipWithIndex.flatMap { (f, i) =>
              val n = written.flatMap(_.lift(i)).collect { case Trees.BinderPat(b, _) => b }.getOrElse(f.name)
              if keep && recursive(d, f) then List(n, s"${n}Folded") else List(n)
            }
            s"(${fs.mkString(", ")}) -> …"
          }
        case _ => List("…")
      val why =
        if keep then
          "the body also uses the value it recurses on, and `para` passes each recursive field as it is and " +
            "then folded"
        else "every recursive call is on a field of the matched value and only its result is used"
      s"$why: write `${c.fn.name}` with `$member`, each recursive field folded by the callbacks: " +
        s"`$p.$member(${callbacks.mkString(", ")})`"
