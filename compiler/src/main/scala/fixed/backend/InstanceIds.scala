package fixed.backend

import java.nio.charset.StandardCharsets.UTF_8
import java.security.MessageDigest

import fixed.core.{SymKind, SymbolId, SymbolTable, Type}

/** Run-time identities of effect instances (`spec/effects.md` Rule E4.2) that every module agrees on.
  *
  * A failure id holds an effect part in its low 32 bits and an instance tag in its high 32. Both are read from names,
  * never from the order in which one compilation meets them: modules compiled apart (a package and the program that
  * imports it) then give one instance one id. A name is package-qualified ([[qualified]]), so two types of one name
  * in two packages are two instances. The parts are hashes, so two names may share one: the compiler refuses that
  * within a module (`Handlers.keyed`) and the linker across the modules it links ([[collisions]]), from the
  * `; fx.failure <id> <name>` lines each module's IR carries ([[lines]]).
  */
object InstanceIds:

  /** The package-qualified name of `sym`: its dependency package's, a standard module's, the prelude's, or else the
    * module being compiled (`pkg`; none for a program).
    */
  def qualified(symbols: SymbolTable, pkg: Option[String])(sym: SymbolId): String =
    val name = symbols(sym).name
    symbols.ownerPackage(sym) match
      case Some(p) => s"$p::$name"
      case None    =>
        val std = symbols.modules.collectFirst { case (m, names) if names.get(name).contains(sym) => m }
        val prelude = symbols.preludeName(sym)
        std.map(m => s"$m::$name").getOrElse(if prelude.nonEmpty then s"prelude::$prelude"
        else s"${pkg.getOrElse("")}::$name")

  /** The canonical spelling of a closed type: every symbol package-qualified, a parameterless alias as the type it
    * names (Rule E4.5), an arrow's effects in one order, without the variable of an unnamed row, which only a signature has. None for a form with no portable spelling (a refinement, a
    * bound, a layer, an unsolved variable), which a package must not give an instance id from module-local symbols.
    */
  def canonical(symbols: SymbolTable, pkg: Option[String])(t: Type): Option[String] =
    val q = qualified(symbols, pkg)
    def all(ts: List[Type]): Option[List[String]] =
      ts.foldRight(Option(List.empty[String]))((t, acc) => acc.flatMap(r => go(t).map(_ :: r)))
    def named(sym: SymbolId, args: List[Type]) =
      all(args).map(as => q(sym) + (if as.isEmpty then "" else as.mkString("[", ",", "]")))
    def go(t: Type): Option[String] = t match
      case Type.TypeRef(sym, Nil) if symbols(sym).kind == SymKind.TypeAlias => go(symbols(sym).info)
      case Type.TypeRef(sym, _) if symbols(sym).kind == SymKind.TypeParam   => None
      case Type.TypeRef(sym, args)                                          => named(sym, args)
      case Type.CapRef(sym, args, _)                                        => named(sym, args)
      case Type.PrimType(n)                                                 => Some(n)
      case Type.UnitType                                                    => Some("()")
      case Type.NeverType                                                   => Some("Never")
      case Type.TupleType(es)                                               => all(es).map(_.mkString("(", ",", ")"))
      case Type.ArrowType(l, r, fx)                                         =>
        for
          ls <- go(l); rs <- go(r)
          es <- symbols.writtenRow(fx).foldRight(Option(List.empty[String]))((e, acc) =>
            acc.flatMap(r => named(e.sym, e.args).map(_ :: r))
          )
        yield s"($ls->$rs with ${es.sorted.distinct.mkString("{", ",", "}")})"
      case _ => None
    go(t)

  private def hash31(domain: String, key: String): Long =
    val d = MessageDigest.getInstance("SHA-256").digest(s"$domain\u0000$key".getBytes(UTF_8))
    ((d(0) & 0x7fL) << 24) | ((d(1) & 0xffL) << 16) | ((d(2) & 0xffL) << 8) | (d(3) & 0xffL)

  /** The effect part of a failure id for an effect that is not the prelude's: bit 31 set, so it is never a prelude
    * effect's symbol, which is below it.
    */
  def effectCode(qualifiedName: String): Long = 0x80000000L | hash31("effect", qualifiedName)

  /** The instance tag of a canonical instance spelling: never 0, which means "instance not known". */
  def tag(canonicalInstance: String): Long = hash31("instance", canonicalInstance).max(1L)

  def show(id: BigInt): String = s"0x${id.toString(16)}"

  private val prefix = "; fx.failure "

  /** The lines that carry a module's failure ids and names into its IR, for [[collisions]]. */
  def lines(keys: Iterable[(BigInt, String)]): String =
    keys.map((id, key) => s"$prefix$id $key\n").mkString

  /** The failure ids that two of the given IR texts give to different names, and lines that do not hold an id and
    * a name, as messages.
    */
  def collisions(irs: Iterable[String]): List[String] =
    val lines = irs.iterator.flatMap(_.linesIterator).filter(_.startsWith(prefix)).map(_.drop(prefix.length)).toList
    val parsed = lines.map { l =>
      l.split(" ", 2) match
        case Array(id, key) if key.nonEmpty => id.toLongOption.map(n => BigInt(n) -> key).toRight(l)
        case _                              => Left(l)
    }
    val malformed = parsed.collect { case Left(l) => s"malformed effect instance identity `$prefix$l`" }
    val clashes = parsed.collect { case Right(p) => p }.distinct.groupMap(_._1)(_._2).toList.sortBy(_._1).collect {
      case (id, keys) if keys.size > 1 =>
        s"the effect instances ${keys.sorted.map(k => s"`$k`").mkString(" and ")} have the same run-time identity ${show(id)}"
    }
    malformed.distinct ++ clashes
