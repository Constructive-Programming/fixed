package fixed.backend

/** Which entries of a capability table that a function is passed its code may call. */
object TableUse:

  /** Parameter `param` of function `fn`. */
  type At = (fn: String, param: Int)

  /** The entries that may be called of the table that `at` is: by the function itself or by one of `fns` it passes the
    * table on to; `known` says so for a function of another package. `None` if any may be: the table is kept in a closure
    * or in another table, or goes to code that is not known.
    */
  def entries(at: At, fns: collection.Map[String, Fn], known: At => Option[Set[Int]]): Option[Set[Int]] =
    @annotation.tailrec
    def go(todo: List[At], seen: Set[At], found: Set[Int]): Option[Set[Int]] =
      todo match
        case Nil                       => Some(found)
        case a :: rest if seen(a)      => go(rest, seen, found)
        case (a @ (fn, param)) :: rest =>
          val uses = fns.get(fn).fold(known(a).map((_, Nil)))(f => direct(f.body, f.params(param)))
          uses match
            case None               => None
            case Some((es, passed)) => go(passed ++ rest, seen + a, found ++ es)
    go(List(at), Set.empty, Set.empty)

  /** The entries `e` calls of `table` itself, and the parameters it passes it as; `None` if it uses it otherwise. */
  private def direct(e: Expr, table: Atom.Var): Option[(Set[Int], List[At])] =
    val reads = (a: Atom) => Core.vars(a).contains(table)
    def passed(fn: String, args: List[Atom]) =
      Option.when(args.forall(a => a == table || !reads(a))):
        (Set.empty[Int], args.zipWithIndex.collect { case (`table`, i) => (fn, i) })
    val uses = Core.lets(e).map(_._2).filter(Core.atoms(_).exists(reads)).map {
      case Rhs.CallTable(`table`, entry, args, _) if !args.exists(reads) => Some((Set(entry), Nil))
      case Rhs.Call(fn, args, _)                                         => passed(fn, args)
      case Rhs.Catch(fn, args)                                           => passed(fn, args)
      case _                                                             => None
    }
    Option.when(uses.forall(_.isDefined))((uses.flatten.flatMap(_._1).toSet, uses.flatten.flatMap(_._2)))
