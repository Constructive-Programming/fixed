package fixed.backend

import fixed.backend.Atom.Var

/** The code of several packages as that of one program, from the Core that they ship (`spec/compilation_model.md` Rules
  * CM7.3, CM8.7): a release link may then see every caller of a function, which [[Loans]] needs. It is done only for
  * programs whose Core alone says all that the passes after it ask. For any other, the link joins the packages' LLVM IR.
  *
  * ponytail: no handlers, closures or capability tables. Tables need their entries renamed and made one; closures, the
  * calls that [[ClosureLink]] writes.
  */
object Relink:

  /** What package `pkg` ships: its functions, each with the symbol that other packages call it by, and [[origins]]. */
  final case class Part(pkg: String, fns: List[(String, Fn)], origins: Map[String, String])

  /** The functions of a program, and in which cell each constructor of `reused` builds: its package's types said so, and
    * [[Demands]] knows no types here.
    */
  final case class Program(fns: List[Fn], reused: Map[(String, String), String])

  /** Each clone and copy of `a`, whose LLVM IR is `ir`, with the function it was made from, which has the same meaning:
    * shipped Core calls them, but has only the functions. None where a link needs more than that to compile the package
    * again: `fip` marks, the identities of failures, the printers of payloads, which functions may not end, the laws by
    * which a loop forks, or, for a clone that owns more than a cell, types: without, it would test each count again.
    * The lanes that fill an array need none of these. None, too, where `main` runs what [[apply]] does not take.
    */
  def origins(a: Analysed, ir: String): Option[Map[String, String]] =
    val plain = a.flat && a.fips.isEmpty && a.nested.isEmpty && a.arithmetic.isEmpty && a.diagnosticWitnesses.isEmpty &&
      a.failureKeys.isEmpty && a.diverging.isEmpty && !forks(ir) && !a.fns.exists(f => Versions.byParts(f.name))
    val made = a.fns.map(f => f.name -> Kept.origin(f.instance)).filter(_ != _).toMap
    val shipped = a.fns.filter(f => f.name == f.instance).map(_.name).toSet -- made.keySet
    Option.when(plain && takes(a.fns, linked = false) && made.values.forall(shipped))(made)

  /** The functions that `main` runs, of all `parts`, with no clones and under names of their own; None if they are not all
    * there, or hold what this does not take.
    */
  def apply(shipped: List[Part]): Option[Program] =
    val parts = shipped.map(p => p.copy(fns = p.fns.filterNot((_, f) => p.origins.contains(f.name))))
    val (root, others) = parts.partition(_.fns.exists(_._2.name == "main"))
    val all = root.map(Names(_, "")) ++ others.zipWithIndex.map((p, i) => Names(p, s".p${i + 1}"))
    val symbols = all.flatMap(n => n.part.fns.map((symbol, f) => symbol -> n.fn(f.name)))
    val fns = all.flatMap(n => n.part.fns.map((_, f) => n.renamed(f, symbols.toMap)))
    val run = reached(fns)
    val names = fns.map(_.name).toSet
    Option.when(
      root.sizeIs == 1 && names.size == fns.size && symbols.toMap.size == symbols.size && run.forall(names)
    )(fns.filter(f => run(f.name))).filter(takes(_, linked = true))
      .map(Program(_, all.flatMap(_.reused).toMap))

  /** Whether LLVM IR `ir` forks ([[Forks]]). */
  def forks(ir: String): Boolean = ir.contains("@fx_fork(")

  private def reached(fns: List[Fn]): Set[String] = Core.reach(Set("main"), fns.map(f => f.name -> f).toMap)

  /** Whether this takes all that `main` runs of `fns`; once `linked`, no call into another package is left. */
  private def takes(fns: List[Fn], linked: Boolean): Boolean =
    val run = reached(fns)
    fns.forall(f => !run(f.name) || Core.lets(f.body).forall((_, r) => takes(r, linked)))

  private def takes(r: Rhs, linked: Boolean): Boolean =
    val code = r match
      case _: Rhs.Catch | _: Rhs.Closure | _: Rhs.CallClosure | _: Rhs.CallTable => false
      case Rhs.Call(f, _, true) => !(linked && Exports.imported(f)) && !LocalClauses.machinery(f)
      case _                    => true
    code && Core.atoms(r).forall { case _: Atom.StaticTable | _: Atom.DynTable => false; case _ => true }

  /** The names of `part` in the program. Facts about memory are kept by the name of a variable, so those of two packages
    * must differ: `mark` ends a variable's name and stands in a function's before its last part and the keys of copies,
    * which passes read.
    */
  final private class Names(val part: Part, mark: String):
    def fn(name: String): String =
      val (base, keys) = name.span(c => c != '@' && c != '#')
      val at = if base.contains('.') then base.lastIndexOf('.') else base.length
      if mark.isEmpty then name else s"${base.take(at)}:${part.pkg.replace('.', '/')}${base.drop(at)}$keys"

    /** What [[Demands]] found with the package's types: the cell that each constructor takes. */
    def reused: List[((String, String), String)] =
      part.fns.flatMap((_, f) => Core.lets(f.body).map(f.name -> _)).collect {
        case (f, (x, Rhs.Reuse(c: Var, _, _, _))) =>
          (fn(f), x.name + mark) -> (c.name + mark)
      }

    private def tpe(t: CType): CType = t match
      case CType.Slot(w)   => CType.Slot(w + mark)
      case CType.Words(ts) => CType.Words(ts.map(tpe))
      case f: CType.Flat   => f.copy(variants = f.variants.map(_.map(tpe)), laid = f.laid.map(tpe))
      case other           => other

    private def variable(x: Var): Var = Var(x.name + mark, tpe(x.ctype))

    private def atom(a: Atom): Atom = a match
      case x: Var               => variable(x)
      case Atom.IntC(v, t)      => Atom.IntC(v, tpe(t))
      case Atom.FloatC(v, t)    => Atom.FloatC(v, tpe(t))
      case Atom.DynTable(l, cs) => Atom.DynTable(l, cs.map(atom))
      case other                => other

    /** A call goes to what a clone was made from, and a cell is built anew: [[Versions]] then makes both again, for the
      * callers it sees now.
      */
    private def expr(e: Expr, symbols: Map[String, String]): Expr =
      def own(f: String) = fn(part.origins.getOrElse(f, f))
      e match
        case Expr.Let(x, r, b) =>
          val to = r.mapAtoms(atom).mapBranches(expr(_, symbols)) match
            case Rhs.Call(f, as, false) => Rhs.Call(own(f), as, runtime = false)
            case Rhs.Call(f, as, true)  => symbols.get(f).fold(Rhs.Call(f, as, runtime = true))(Rhs.Call(_, as, false))
            case Rhs.Catch(f, as)       => Rhs.Catch(own(f), as)
            case Rhs.Reuse(_, tag, fs, _) => Rhs.Con(tag, fs)
            case other                    => other
          Expr.Let(variable(x), to, expr(b, symbols))
        case Expr.Ret(a)     => Expr.Ret(atom(a))
        case Expr.Dup(x, b)  => Expr.Dup(variable(x), expr(b, symbols))
        case Expr.Drop(x, b) => Expr.Drop(variable(x), expr(b, symbols))

    def renamed(f: Fn, symbols: Map[String, String]): Fn =
      val body = Needs.renamed(expr(f.body, symbols), x => Some(x + mark))
      Fn(fn(f.name), f.params.map(variable), tpe(f.ret), body)
