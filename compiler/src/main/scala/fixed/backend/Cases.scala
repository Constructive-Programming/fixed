package fixed.backend

import fixed.ast.{Tree, Trees}
import fixed.core.{SymbolId, Type, render}
import fixed.source.Span
import fixed.typer.Patterns

/** `match` (`spec/pattern_matching.md` §3–§4): the cases are tried in order, and a case is taken
  * when its pattern matches. A literal matches a value equal to it by the type's equality
  * ([[equalValues]]); a variant pattern on a data value is decided by a `Switch` on the variant,
  * whose branch tries the cases that cover that variant in order.
  */
private[backend] trait Cases extends Tables:
  this: Lower =>

  /** `match` on `m.scrutinee` as a decision tree ([[Decision]]): on a data value, one `Switch` branch per variant; on any
    * other value, the tree under an `If` on `true`, which joins its results into one value.
    */
  private[backend] def matchExpr(m: Trees.MatchExpr, sc: Scope)(k: K): Expr =
    val t = typeOf(m.scrutinee, sc)
    val rows =
      m.cases.zipWithIndex.flatMap((c, i) => Patterns.alternatives(c.pattern).map(p => Row(List(p), Nil, c, i)))
    val shapes = rows.map(r => Cases.Shape(r.pats, r.c.guard.isDefined, r.id))
    val byRows = Cases.leaves(shapes, Cases.budget.value, read, literalKey(_, sc)) > Cases.budget.value
    expr(m.scrutinee, sc) { a =>
      val s = Scrutinee(a, t)
      dataOf(t) match
        case Some((data, _)) if m.cases.exists(c => foreign(retarget(c.pattern, data), data)) =>
          unsupported(m.span, represented(t), k)
        case None if m.cases.exists(c => variantPattern(c.pattern)) =>
          /** A variant pattern on a type not known here (a function's bounded parameter in its baseline): only an
            * instance at a known type can tell the variants apart.
            */
          unsupported(m.span, s"a variant pattern on a value of type ${symbols.render(t)}", k)
        case data if byRows => bind(rowByRow(m, s, data, sc), m, sc)(k)
        case data           =>
          val tree = Decision(ctype(typeOf(m, sc), m.span), sc)
          val top = List(Occ.Here(s))
          val rhs = data.fold(Rhs.If(Atom.BoolC(true), tree(rows, top), Expr.Ret(Atom.UnitC)))(of =>
            Rhs.Switch(a, tree.variants(At(0, s), rows, top, of))
          )
          bind(rhs, m, sc)(k)
    }

  /** Match the literal at the field's precision. A program's own Eq on a raw float cannot
    * change structural matching inside Ordered (Rule M3.4.d).
    */
  private[backend] def testLiteral(l: Tree, s: Scrutinee, sc: Scope)(k: K): Expr =
    (l, s.value.tpe) match
      case (f: Trees.FloatLit, t: CType.Float) =>
        val flag = fresh("eq", CType.Bool)
        Expr.Let(flag, Rhs.Prim(PrimOp.Eq, List(s.value, Atom.FloatC(f.value, t))), k(flag))
      case (f: Trees.FloatLit, _) => unsupported(f.span, "a float literal pattern outside f32 or f64", k)
      case _                      => expr(l, sc)(v => equalValues(s.tpe, s.value, v)(k))

  /** Group rows using the same rounding as EmitLLVM, including when a guard falls through. */
  private def literalKey(l: Tree, sc: Scope): Option[Any] = l match
    case f: Trees.FloatLit =>
      ctype(typeOf(f, sc), f.span) match
        case CType.Float(32) => Some(f.value.toFloat)
        case CType.Float(64) => Some(f.value.toDouble)
        case _               => None
    case _ => Cases.key(l)

  /** Pattern `p` as [[Cases.leaves]] reads it: a struct pattern in its fields' declared order, and the number of variants
    * of the type a variant pattern names (2 where it names none the program or the prelude declares).
    */
  private[backend] def read(p: Tree): (Tree, Int) =
    def data(name: String) =
      globals.get(name).orElse(symbols.prelude.get(name)).filter(symbols(_).kind == fixed.core.SymKind.Data)
    p match
      case Trees.DataVariantPat(q, _, _, _)       => p -> q.flatMap(data).fold(2)(symbols.variantsOf(_).size)
      case Trees.StructDestructurePat(n, _, _, _) => data(n).fold(p)(d => positional(p, Type.TypeRef(d, Nil))) -> 1
      case _                                      => p -> 1

  /** A value the tree tests or binds: one in a variable, or a field of one, loaded where a path first needs it. */
  private[backend] enum Occ:
    case Here(s: Scrutinee, field: Option[(String, Atom)] = None)
    case Pending(of: Scrutinee, f: FieldPat, name: String)

  /** A case as the tree sees it: one alternative's patterns at the occurrences, the binders already met (a binder at an
    * occurrence the tree took apart), the case, and its index, which the alternatives of an or-pattern share.
    */
  final private[backend] case class Row(pats: List[Tree], bound: List[(String, Occ)], c: Trees.MatchCase, id: Int)

  /** The decision tree of a `match` whose result has Core type `rt` (Maranget 2008, without backtracking): the first row
    * left is taken where its patterns are irrefutable; else the occurrence of its first refutable pattern is decided
    * once, by a `Switch` on a data value's variant or an equality test on a literal, and each branch goes on with the
    * rows that may still match there, in order. A cell is taken apart once per path and a field loaded only where a
    * test or the row taken needs it, so a field that row uses is moved out of its cell (Rule PR6.1.a at every level)
    * and nothing is counted to read a tag. A branch with no row left is excluded by the typer's exhaustiveness check
    * ([[never]]). A guarded row runs its guard in a branch, which borrows what lives after it (Rule PR5.4.a); if it is
    * false, the rows after it go on with every cell whole, without the other alternatives of its case (Rule M5.7).
    *
    * ponytail: a body reached on several paths is emitted on each, a wildcard row after specific ones once per column
    * they test (measured: seven columns tested pairwise, the last body 7 times, the function 13% more IR, the same
    * text after clang); share it in a local function of its binders if a program grows too much.
    */
  final private[backend] class Decision(rt: CType, sc: Scope):

    def apply(rows: List[Row], occs: List[Occ]): Expr =
      rows match
        case Nil         => never(rt)
        case row :: rest =>
          row.pats.indexWhere(p => Patterns.hasLiteral(p) || variantPattern(p)) match
            case -1 => leaf(row, rest, occs)
            case i  => split(i, rows, occs)

    /** The row `row` taken, its guard first if it has one; `rest` the rows after it. */
    private def leaf(row: Row, rest: List[Row], occs: List[Occ]): Expr =
      row.c.guard match
        case None    => bindRow(row, occs)(caseTail(row.c, _, rt))
        case Some(g) =>
          val (fired, out) = (fresh("guard", CType.Bool), fresh("case", rt))
          val taken =
            Rhs.If(Atom.BoolC(true), bindRow(row, occs, drops = false)(tail(g, _)), Expr.Ret(Atom.BoolC(false)))
          val next = apply(rest.filterNot(_.id == row.id), occs)
          Expr.Let(fired, taken, joined(out, Rhs.If(fired, bindRow(row, occs)(caseTail(row.c, _, rt)), next)))

    /** `body` under the binders of `row`: those it met, and those of its irrefutable patterns left. A field loaded with
      * its cell's other fields that the row does not use is let go here: a diagnostic names it as that field, at the
      * row's `_` where it has one. Where the row is taken (`drops`; not for its guard), a `_` that drops an owned part
      * releases it, with the row's other owned parts protected ([[Lower.fields]]): all are loaded first.
      */
    private def bindRow(row: Row, occs: List[Occ], drops: Boolean = true)(body: Scope => Expr): Expr =
      row.pats.zip(occs).foreach {
        case (p, Occ.Here(Scrutinee(v: Atom.Var, _), Some(field))) if Cases.wildcard(p) =>
          fieldOf(v.name) = field
          if p.span != Span.NoSpan then spans(v.name) = p.span
        case _ => ()
      }
      val pairs = row.bound.map((n, o) => (Trees.BinderPat(n, row.c.span): Tree) -> o) ++ row.pats.zip(occs)
      if !drops || !pairs.exists((p, _) => dropsWithin(p)) then
        val binding = pairs.filter((p, _) => binds(p))
        binding.foldRight(body)((po, inner) =>
          scope => force(po._2)(x => bindPattern(po._1, x, scope, drops = drops)(inner))
        )(sc)
      else
        val binding = pairs.filter((p, _) => binds(p) || dropsWithin(p))
        def loadAll(ps: List[(Tree, Occ)], acc: List[(Tree, Scrutinee)]): Expr = ps match
          case Nil            => bindEach(acc.reverse, Nil, sc)
          case (p, o) :: more => force(o)(x => loadAll(more, (p, x) :: acc))
        def bindEach(ps: List[(Tree, Scrutinee)], done: List[Cleanups.Pending], scope: Scope): Expr = ps match
          case Nil            => body(scope)
          case (p, x) :: more =>
            val later = more.map((q, y) => Cleanups.Pending(q, Nil, y.value, y.tpe))
            bindPattern(p, x, scope, held = siblings(done ++ later, scope))(bound =>
              bindEach(more, done ++ boundOwners(p, bound), bound)
            )
        loadAll(binding, Nil)

    /** Decide occurrence `i`, which the first row's pattern tests. A field is loaded with every field of its cell that
      * a row left still tests or binds, so that the cell, taken apart before the test branches, moves them all.
      */
    private def split(i: Int, rows: List[Row], occs: List[Occ]): Expr =
      val siblings = occs.indices.filter { j =>
        j == i ||
        ((occs(j), occs(i)) match
          case (Occ.Pending(a, _, _), Occ.Pending(b, _, _)) => a.value == b.value &&
            rows.exists(r => !Cases.wildcard(r.pats(j)))
          case _ => false)
      }
      forceAll(siblings.toList, occs) { loaded =>
        val here = loaded
        val s = here(i) match
          case Occ.Here(x, _) => x
          case _              => sys.error("internal: an occurrence the tree tests is not loaded")
        rows.head.pats(i) match
          case Trees.LiteralPat(l, _) => literal(At(i, s), l, rows, here)
          case p                      =>
            dataOf(s.tpe) match
              case Some((data, dargs)) =>
                variants(At(i, s), rows, here, (data, dargs)) match
                  case List((_, only)) => only
                  case several         => joined(fresh("case", rt), Rhs.Switch(s.value, several))
              case None =>
                unsupportedThen(p.span, s"a variant pattern on a value of type ${symbols.render(s.tpe)}", never(rt))
      }

    /** A branch per variant of the data type `of`, at `at`: each row specialised to the variant's fields. */
    private[backend] def variants(
        at: At,
        rows: List[Row],
        occs: List[Occ],
        of: (SymbolId, List[Type])
    ): List[(Int, Expr)] =
      val (At(i, s), (data, dargs)) = (at, of)
      val foreigner = rows.map(_.pats(i)).find(p => foreign(retarget(p, data), data))
      byVariant(data, dargs) { (v, types) =>
        foreigner.fold(specialised(at, rows, occs, (data, v, types)))(p =>
          unsupportedThen(p.span, represented(s.tpe), never(rt))
        )
      }

    /** The rows that may match `variant` (its data type, name and field types) at `at`, specialised to its fields. */
    private def specialised(at: At, rows: List[Row], occs: List[Occ], variant: (SymbolId, String, List[Type])) =
      val (At(i, s), (data, v, types)) = (at, variant)
      locally {
        val subs = rows.map(r =>
          positional(retarget(r.pats(i), data), s.tpe) match
            case Trees.DataVariantPat(_, w, ps, _) => Option.when(w == v)(ps.getOrElse(Nil))
            case Trees.TuplePat(ps, _)             => Some(ps)
            case _                                 => Some(Nil)
        )

        /** The fields are occurrences only where a row looks into them: their slots need their layouts. */
        val width = if subs.flatten.flatten.forall(Cases.wildcard) then 0 else types.size
        val specialised = rows.zip(subs).collect { case (r, Some(ps)) =>
          val pats = Cases.spread(r.pats, i, ps, width)
          r.pats(i) match
            case Trees.BinderPat(n, _) => r.copy(pats = pats, bound = r.bound :+ (n -> Occ.Here(s)))
            case _                     => r.copy(pats = pats)
        }

        /** A field's position: its pattern's in the first row that writes one, else that row's pattern's. */
        val known = (spans: List[Span]) => spans.find(_ != Span.NoSpan)
        val at = rows.map(_.pats(i).span)
        val wilds = types.indices.toList.map(j =>
          Trees.WildcardPat(known(subs.flatten.flatMap(_.lift(j).map(_.span))).orElse(known(at)).getOrElse(Span.NoSpan))
        )
        val fields = if width == 0 then Nil else fieldPats(wilds, types, s.tpe, v, Span.NoSpan)
        val names = symbols.variantsOf(data).find(_.name == v).toList.flatMap(d => symbols.fieldsOf(d.id).map(_.name))
        val pending = fields.zip(names.padTo(fields.size, "f")).map((f, n) => Occ.Pending(s, f, n))
        apply(specialised, occs.patch(i, pending, 1))
      }

    /** Decide literal `l` at `at`: the rows that may match it, else the rows that may not. */
    private def literal(at: At, l: Tree, rows: List[Row], occs: List[Occ]): Expr =
      val At(i, s) = at
      val head = rows.head.pats(i)
      val same = (p: Tree) =>
        p match
          case Trees.LiteralPat(q, _) => (p eq head) || literalKey(q, sc).exists(literalKey(l, sc).contains)
          case _                      => false
      val wild = Trees.WildcardPat(Span.NoSpan)
      val yes = rows.flatMap { r =>
        r.pats(i) match
          case p if same(p)          => Some(r.copy(pats = r.pats.updated(i, wild)))
          case _: Trees.LiteralPat   => None
          case Trees.BinderPat(n, _) =>
            Some(r.copy(pats = r.pats.updated(i, wild), bound = r.bound :+ (n -> Occ.Here(s))))
          case _ => Some(r)
      }
      val no = rows.filterNot(r => same(r.pats(i)))
      testLiteral(l, s, sc) {
        case Atom.BoolC(true) => apply(yes, occs)
        case flag             => joined(fresh("case", rt), Rhs.If(flag, apply(yes, occs), apply(no, occs)))
      }

    /** `x` bound to `rhs`, a branch, and returned. */
    private def joined(x: Atom.Var, rhs: Rhs): Expr = Expr.Let(x, rhs, Expr.Ret(x))

  /** The occurrence a tree decides: its index among the occurrences, and its value. */
  final private[backend] case class At(i: Int, s: Scrutinee)

  /** Whether pattern `p` binds a name. */
  private def binds(p: Tree): Boolean =
    Trees.subtrees(p).exists {
      case _: Trees.BinderPat => true
      case _                  => false
    }

  /** `k` given `occs` with those at `is` loaded. */
  private def forceAll(is: List[Int], occs: List[Occ])(k: List[Occ] => Expr): Expr =
    is match
      case Nil       => k(occs)
      case i :: rest =>
        val field = occs(i) match
          case Occ.Pending(of, _, name) => Some(name -> of.value)
          case _                        => None
        force(occs(i))(s => forceAll(rest, occs.updated(i, Occ.Here(s, field)))(k))

  /** `k` given occurrence `o` in a variable, its field loaded first if it is pending. */
  private def force(o: Occ)(k: Scrutinee => Expr): Expr =
    o match
      case Occ.Here(s, _)        => k(s)
      case Occ.Pending(of, f, _) => loadField(of.value, f)(k)

  /** A `Switch` branch per variant of `data` at `dargs`: its tag, and `branch` of its name and field types. */
  private[backend] def byVariant(
      data: SymbolId,
      dargs: List[Type]
  )(branch: (String, List[Type]) => Expr): List[(Int, Expr)] =
    symbols.variantsOf(data).toList.zipWithIndex.map((v, tag) => tag -> branch(v.name, fieldTypes(data, dargs, v.id)))

  private[backend] def represented(t: Type): String =
    s"a variant pattern of another type on a value represented by ${symbols.render(t)}"

  private[backend] def variantPattern(p: Tree): Boolean = Cases.nested(p)

  /** Pattern `p` at a value of data type `data`, with a variant pattern of another type that satisfies a capability
    * `data` satisfies (`Parsed.Ok` where the program's own `Result` type represents the value, `spec/stdlib.md` Rule
    * S4.9.d) read as the variant of `data` that implements the same constructor requirement (`ok`), where the
    * capability pairs all the variants of the two types ([[fixed.core.SymbolTable.counterparts]]).
    */
  private[backend] def retarget(p: Tree, data: SymbolId): Tree =
    p match
      case v: Trees.DataVariantPat => retargeted(v, data)
      case Trees.OrPat(l, r, span) => Trees.OrPat(retarget(l, data), retarget(r, data), span)
      case other                   => other

  private[backend] def retargeted(p: Trees.DataVariantPat, data: SymbolId): Trees.DataVariantPat =
    val name = symbols(data).name
    p.qualifier
      .filter(_ != name)
      .flatMap(q => globals.get(q).orElse(symbols.prelude.get(q)))
      .flatMap(from => symbols.counterparts(from, data).flatMap(_.get(p.variant)))
      .fold(p)(w => p.copy(qualifier = Some(name), variant = w))

  /** Whether case pattern `p` (or a side of it) is a variant pattern that is not of `data`: a value
    * typed only by capabilities is represented by one type ([[Representation]]), and a pattern of
    * another type that satisfies them, `Parsed.Ok` where the program's own `Result` type is chosen,
    * would read its cell as the wrong type.
    */
  private[backend] def foreign(p: Tree, data: SymbolId): Boolean =
    p match
      case Trees.DataVariantPat(q, v, _, _) =>
        q.exists(_ != symbols(data).name) || !symbols.variantsOf(data).exists(_.name == v)
      case Trees.OrPat(l, r, _) => foreign(l, data) || foreign(r, data)
      case _                    => false

  /** A struct pattern as the variant pattern of the one variant of its type (Rule M3.6.b, which the typer checks),
    * its fields in declared order and `_` for those it leaves out; any other pattern as it is.
    */
  private[backend] def positional(p: Tree, t: Type): Tree =
    (p, dataOf(t)) match
      case (Trees.StructDestructurePat(_, fs, _, span), Some((data, _))) =>
        val v = symbols.variantsOf(data).next()
        val pats = symbols.fieldsOf(v.id).toList.map(f => fs.find(_._1 == f.name).fold(Trees.WildcardPat(span))(_._2))
        Trees.DataVariantPat(None, v.name, Some(pats), span)
      case _ => p

  /** `body` given the field of `obj` that `f` meets, loaded into a fresh variable. */
  private[backend] def loadField(obj: Atom, f: FieldPat)(body: Scrutinee => Expr): Expr =
    val x = typed(fresh("f", ctype(f.tpe, f.pat.span)), f.tpe, f.pat.span)
    Expr.Let(x, Layout.read(obj, f.at), body(Scrutinee(x, f.tpe)))

private[backend] object Cases:

  /** The most leaves a `match`'s decision tree may have; a `match` over it is lowered row by row ([[RowByRow]]). The
    * largest `match` of the examples, the benchmarks and the test programs has 14 (2026-12-16).
    *
    * ponytail: a tree without join points emits a body once per path, exponential in the worst case; past the budget a
    * `match` keeps the row-by-row lowering and its counts (under `fip` it may be refused where the tree would pass).
    * Join points in Core, a body emitted once and reached from each path, would lift the ceiling.
    */
  val defaultBudget = 64

  /** The budget in force: [[defaultBudget]], which tests change to run a `match` through both lowerings. */
  private[backend] val budget = scala.util.DynamicVariable(defaultBudget)

  /** The bases of the variables lowering makes, which a diagnostic does not name. */
  private[backend] val made = Set("t", "f", "copy", "cell", "case", "res", "r", "y", "env", "s")

  /** A row as the count sees it: its patterns, whether it has a guard, and its case's index. */
  final case class Shape(pats: List[Tree], guarded: Boolean, id: Int)

  /** The leaves of the decision tree of `rows` ([[Cases.Decision]]), from the patterns alone, counted until they pass
    * `cap`; `read` gives a pattern in declared order and the number of variants of its type, each variant its patterns
    * do not name a branch of the rows that do not name one.
    */
  def leaves(rows: List[Shape], cap: Int, read: Tree => (Tree, Int), literalKey: Tree => Option[Any] = key): Int =
    rows match
      case Nil         => 1
      case row :: rest =>
        row.pats.indexWhere(p => Patterns.hasLiteral(p) || nested(p)) match
          case -1 => if row.guarded then 1 + leaves(rest.filterNot(_.id == row.id), cap - 1, read, literalKey) else 1
          case i  => sum(branches(i, rows, read, literalKey), cap, read, literalKey)

  /** The rows of each branch of the decision of column `i`, as [[Cases.Decision]] specialises them. */
  private def branches(
      i: Int,
      rows: List[Shape],
      read: Tree => (Tree, Int),
      literalKey: Tree => Option[Any]
  ): List[List[Shape]] =
    rows.head.pats(i) match
      case Trees.LiteralPat(l, _) =>
        def at(r: Shape) = r.pats(i) match
          case Trees.LiteralPat(q, _) => Some((q eq l) || literalKey(q).exists(literalKey(l).contains))
          case _                      => None
        val matching = rows.filter(r => at(r).forall(identity))
        val yes = matching.map(r =>
          if at(r).isDefined then r.copy(pats = r.pats.updated(i, Trees.WildcardPat(Span.NoSpan))) else r
        )
        List(yes, rows.filterNot(r => at(r).contains(true)))
      case _ =>
        val column = rows.map(r => read(r.pats(i)))
        val named = column.flatMap(c => fields(c._1).map(_._1)).distinct
        val unnamed = column.map(_._2).max - named.size
        (named.map(Some(_)) ++ List.fill(unnamed max 0)(None)).map { v =>
          val subs = column.map(c =>
            fields(c._1) match
              case Some((w, ps)) => Option.when(v.contains(w))(ps)
              case None          => Some(Nil)
          )
          val all = subs.flatten
          val width = if all.flatten.forall(wildcard) then 0 else all.map(_.size).maxOption.getOrElse(0)
          rows.zip(subs).collect { case (r, Some(ps)) =>
            r.copy(pats = spread(r.pats, i, ps, width))
          }
        }

  /** A pattern's variant (a tuple's or a struct's is its only one) and its field patterns; none for `_` or a binder. */
  private def fields(p: Tree): Option[(String, List[Tree])] =
    p match
      case Trees.DataVariantPat(_, v, ps, _)       => Some(v -> ps.getOrElse(Nil))
      case Trees.TuplePat(ps, _)                   => Some("" -> ps)
      case Trees.StructDestructurePat(_, fs, _, _) => Some("" -> fs.map(_._2))
      case _                                       => None

  /** The leaves of the trees of `branches`, counted until they pass `cap`. */
  private def sum(
      branches: List[List[Shape]],
      cap: Int,
      read: Tree => (Tree, Int),
      literalKey: Tree => Option[Any]
  ): Int =
    branches.foldLeft(0)((n, b) => if n > cap then n else n + leaves(b, cap - n, read, literalKey))

  /** `pats` with the pattern at `i` replaced by `width` field patterns, `ps` padded with `_`. */
  private[backend] def spread(pats: List[Tree], i: Int, ps: List[Tree], width: Int): List[Tree] =
    pats.patch(i, ps.take(width).padTo(width, Trees.WildcardPat(Span.NoSpan)), 1)

  private[backend] def nested(p: Tree): Boolean =
    Trees.subtrees(p).exists {
      case _: Trees.DataVariantPat => true
      case _                       => false
    }

  private[backend] def wildcard(p: Tree): Boolean =
    p match
      case _: Trees.WildcardPat => true
      case _                    => false

  /** The value of literal `l` as a `match` compares it with another; none for one it does not compare. */
  private[backend] def key(l: Tree): Option[Any] =
    l match
      case Trees.IntLit(v, _)    => Some(v)
      case Trees.StringLit(v, _) => Some("s" + v)
      case Trees.CharLit(v, _)   => Some(v)
      case Trees.BoolLit(v, _)   => Some(v)
      case Trees.UnitLit(_)      => Some(())
      case _                     => None
