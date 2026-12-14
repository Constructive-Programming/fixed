package fixed.typer

import scala.collection.mutable

import fixed.ast.{Tree, Trees}
import fixed.core.{SymKind, SymbolId, Type, render}
import fixed.util.{Diagnostic, Span}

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
    * give each a closed type (Rule 7.4.h): its calls through a bound then reach the one body each type gives. A nested
    * function in a type's body is a `Body` of the type, its instantiations too.
    */
  private[typer] enum Node:
    case Fn(id: SymbolId, at: Map[SymbolId, Type] = Map.empty)
    case Body(head: Type, member: SymbolId, at: Map[SymbolId, Type] = Map.empty)
    case Default(member: SymbolId)

  /** A function's code: its node, the name the diagnostic shows, its declaration, and whether it is
    * the prelude's.
    */
  final private[typer] case class Code(
      node: Node,
      name: String,
      fn: Trees.FnLike,
      prelude: Boolean,
      self: Option[SymbolId]
  ):
    /** Its parameters by position: `self` first in the body of an instance member. */
    def params: List[String] =
      fn match
        case _: Trees.InstanceMethod => "self" :: fn.params.map(_.name)
        case _                       => fn.params.map(_.name)

    /** The types its type parameters stand for: an instantiation's, else none. */
    def at: Map[SymbolId, Type] =
      node match
        case Node.Fn(_, at)      => at
        case Node.Body(_, _, at) => at
        case _                   => Map.empty

    /** The symbol whose signature gives its row. */
    def sig: SymbolId =
      node match
        case Node.Fn(id, _)     => id
        case Node.Body(_, m, _) => m
        case Node.Default(m)    => m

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
  final private[typer] case class Edge(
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
        case Node.Body(head, _, _) if c.self.isDefined => Some(head)
        case _                                         => None

    def walkCode(c: Code): Unit =
      val (env, nested) = scopes.getOrElse(c.node, (Map.empty, Map.empty))
      c.fn.body.foreach(walk(_, c, env ++ arguments(c), nested))

    /** What a nested function's body sees of its enclosing one, by its node and its instantiations': the enclosing
      * function's names, captured, and the nested functions in scope.
      */
    private val scopes = mutable.Map.empty[Node, (Env, Map[String, Node])]

    /** The nested functions. */
    private val nestedFns = mutable.Set.empty[SymbolId]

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
      (codes.toList.collect { case Code(Node.Fn(id, _), _, _, _, _) => id } ++ nestedFns).distinct.flatMap(f =>
        (Members.paramTypes(symbols(f).info) ++ returned(f)).flatMap(typeParams)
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

    /** Function `f`'s parameter types, each with the trees at a use of it that pass a type there: the argument at its
      * position, and for its result the call itself (`result`), whose type is the one its context expects.
      */
    private def passing(f: SymbolId, args: List[Tree], result: Option[Tree]): List[(Type, Option[Tree])] =
      Members.paramTypes(symbols(f).info).zipWithIndex.map((p, j) => p -> args.lift(j)) ++
        returned(f).map(_ -> result)

    /** Function `f`'s result type. */
    private def returned(f: SymbolId): Option[Type] =
      symbols(f).info match
        case Type.ArrowType(_, r, _) => Some(r)
        case _                       => None

    /** The instances of a function's type parameters at a use of it that passes `ps` ([[passing]]). */
    private def bind(ps: List[(Type, Option[Tree])], from: Code): Unit =
      ps.foreach { (p, x) =>
        val found = x.flatMap(typeAt(from, _)).map(matching(p, _))
        typeParams(p).foreach { q =>
          val at = found.map(_.collect { case (`q`, a) => a }.toSet).filter(_.nonEmpty)
          instances(q) = instances.getOrElse(q, Some(Set.empty)).zip(at).map(_ ++ _)
        }
      }

    /** The type of `x` in `c`, with the types `c`'s instantiation gives its type parameters. */
    private def typeAt(c: Code, x: Tree): Option[Type] =
      s.typeOf(x).map(t => if c.at.isEmpty then t else t.substituted(c.at))

    /** The closed type each type parameter of generic function `f` stands for at a call of it from `from` passing `ps`,
      * if each has one, of at most [[depth]] levels, and `f` has fewer than [[widest]] instantiations already: the
      * instantiations of a polymorphic recursion end there, at the node for every caller.
      */
    private def instantiation(
        f: SymbolId,
        ps: List[(Type, Option[Tree])],
        from: Code,
        base: Node
    ): Option[Map[SymbolId, Type]] =
      val found =
        ps.flatMap((p, x) => x.flatMap(typeAt(from, _)).toList.flatMap(matching(p, _)))
          .groupMap(_._1)(_._2).view.mapValues(_.distinct).toMap
      val qs = ps.flatMap((p, _) => typeParams(p)).distinct
      val one = (q: SymbolId) => found.get(q).collect { case List(t) if closed(t) && levels(t) <= depth => t }
      Option.when(qs.nonEmpty && qs.forall(one(_).isDefined) && made(base) && instantiations(f) < widest)(
        qs.map(q => q -> one(q).get).toMap
      )

    /** The node of the function whose node for every caller is `base`, at `own`, its code made and queued to walk the
      * first time.
      */
    private def instance(base: Node, own: Map[SymbolId, Type]): Node =
      val node = base match
        case Node.Fn(f, at)      => Node.Fn(f, at ++ own)
        case Node.Body(h, m, at) => Node.Body(h, m, at ++ own)
        case other               => other
      if !made(node) then
        codes.find(_.node == base).foreach { c =>
          val made = c.copy(node = node)
          codes += made
          scopes.get(base).foreach(scopes(node) = _)
          pending += made
        }
      node

    /** Whether `n`'s code is made already. */
    private def made(n: Node): Boolean = codes.exists(_.node == n)

    private def instantiations(f: SymbolId): Int = codes.count(c => c.sig == f && c.at.nonEmpty)

    /** The function a call of `to` calls where `to` is its node for every caller: a top-level one, or a nested one. */
    private def callee(to: Node): Option[SymbolId] =
      to match
        case Node.Fn(f, at) if at.isEmpty && topLevel(f) => Some(f)
        case Node.Fn(f, _) if nestedFns(f)               => Some(f)
        case Node.Body(_, f, _) if nestedFns(f)          => Some(f)
        case _                                           => None

    /** The top-level functions. */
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
        derived: Option[(Type, SymbolId)] = None,
        result: Option[Tree] = None
    ): Unit =
      val target = callee(to).filter(_ => call).fold(to) { f =>
        val ps = passing(f, args, result)
        instantiation(f, ps, from, to).fold {
          bind(ps, from)
          to
        }(instance(to, _))
      }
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
        case ("Self", Node.Body(h, _, _))       => Some(h)
        case (_, Node.Body(h, _, _)) if ownName => Some(h)
        case _                                  => dataType(symbols.scopeFor(c.prelude), qualifier)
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
      codes.toList.collect { case Code(Node.Body(h, `id`, _), _, _, _, _) => h }

    /** The members named `name` that a call the typer left unresolved may be: a derived one, or one with a body. */
    private def membersNamed(name: String): List[SymbolId] =
      derivedNamed(name) ++ codes.toList.collect {
        case Code(Node.Body(_, m, _), _, _, _, _) if symbols(m).name == name => m
        case Code(Node.Default(m), _, _, _, _) if symbols(m).name == name    => m
      }.filter(m => symbols(m).kind != SymKind.Fn)

    /** The derived members (`show`, `eq` and the order's) named among `names`. */
    private def derivedNamed(names: String*): List[SymbolId] =
      List("Show" -> "show", "Eq" -> "eq", "StrictPartialOrd" -> "lt", "PartialOrd" -> "le", "Ord" -> "compare")
        .filter(p => names.contains(p._2)).flatMap(preludeMember)

    /** `Numeric`'s static `fromI64`, which an integer literal calls at its type. */
    private lazy val fromI64 =
      symbols.prelude.get("Numeric").flatMap(s.members.lookup(_, SymKind.StaticMethod, "fromI64").headOption)
        .map(_.member.id)

    private def preludeMember(cap: String, member: String): Option[SymbolId] =
      symbols.prelude.get(cap).flatMap(c => s.members.lookup(c, SymKind.Method, member).headOption).map(_.member.id)

    private def walk(t: Tree, c: Code, env: Env, nested: Map[String, Node]): Unit =
      def go(x: Tree) = walk(x, c, env, nested)

      /** `f` applied to `args` (before its own, for a static call) in `call`: an edge when `f` names a function. */
      def applied(f: Tree, args: List[Tree], call: Option[Tree]): Unit =
        Trees.bare(f) match
          case Trees.Ident(name, span) =>
            named(name, c, env, nested).foreach(edge(c, _, span, args, env, result = call))
          case sc: Trees.StaticCall =>
            /** `T.n(a)(b)` and `b |> T.n(a)` call `T.n(a)`, then its result on `b`; `b |> T.n` calls `T.n(b)`. */
            val all = sc.args.getOrElse(args)
            val result = if sc.args.isDefined then Some(sc) else call
            ownStatic(c, sc.qualifier, sc.method) match
              case Nil =>
                static(c, sc.qualifier, sc.method).fold(staticThroughBound(sc, all))(
                  edge(c, _, sc.span, all, env, result = result)
                )
              case ds => ds.foreach(edge(c, _, sc.span, all, env, table = true, result = result))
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
        case sc: Trees.StaticCall    => s.types.qualified(sc).fold(applied(t, Nil, None))(go)
        case _: Trees.Ident          => applied(t, Nil, None)
        case Trees.Apply(f, args, _) =>
          applied(f, args, Some(t))
          args.foreach(go)
        case Trees.Pipe(lhs, rhs, _) =>
          /** `x |> f(a)` is `f(x, a)`, and `x |> f` is `f(x)`. */
          rhs match
            case Trees.Apply(f, args, _) =>
              applied(f, lhs :: args, Some(t))
              args.foreach(go)
            case other => applied(other, List(lhs), Some(t))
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
            /** `f64.pi`, `u64.parse(s)`: the static member of the primitive type the receiver names, not another type's. */
            case (r, Trees.Ident(p, _)) if Satisfaction.primitives(p) && !env.contains(p) =>
              val members = r.collect { case Resolution.CapMember(_, m1) => m1 }.fold(membersNamed(m.method))(List(_))
              members.flatMap(reached(
                Type.PrimType(p),
                _,
                typed = true
              )).foreach(edge(c, _, m.span, m.args.getOrElse(Nil), env))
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

        /** An integer literal at a program's type that satisfies `Numeric`, or at a type parameter, is its `fromI64`. */
        case l: Trees.IntLit if !typeAt(c, l).exists { case _: Type.PrimType => true; case _ => false } =>
          fromI64.foreach(capMember(_, l.span, List(l)))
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
                  case Node.Body(head, _, _) => Node.Body(head, id, c.at)
                  case _                     => Node.Fn(id, c.at)
                val inner = Code(node, f.name, f, c.prelude, c.self)
                val (e1, n1) = (e - f.name, n + (f.name -> inner.node))
                nestedFns += id
                edge(c, inner.node, f.span, Nil, e, call = false)

                /** Once: a nested function is walked once for each function that runs it, and once for each
                  * instantiation its calls make (Rule 7.4.h), as a top-level one.
                  */
                if !made(inner.node) then
                  codes += inner

                  /** The enclosing function's parameters are plain captures here. */
                  scopes(inner.node) = (e1.view.mapValues(_ => Origin.Local).toMap, n1)
                  walkCode(inner)
                (e1, n1)
              case _ => (e, n)
          case other =>
            walk(other, c, e, n)
            (e, n)
      }

    /** The cycles of the graph and their diagnostics ([[TotalityReport]]). */
    def report: List[Diagnostic] = TotalityReport(s, codes.toList, edges, inherited).report

    /** The type whose body `c` is, if [[inherit]] copied it: not an instantiation of a nested function there, which
      * the default it is copied from need not reach, so that a cycle through it is the type's.
      */
    private def inherited(c: Code): Option[Type] = copied(c).filterNot(_ => nestedFns(c.sig) && c.at.nonEmpty)
