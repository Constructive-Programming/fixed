package fixed.backend

import java.nio.file.{Files, Path}

import fixed.util.SourceFile
import fixed.{CompilationUnit, Compiler}

/** The reference-counted Core of a program as text, for the checker in `formal/Fixed/Counting` (`formal/README.md`,
  * "Counted code"): what the code generator is given, with the operands that hold no reference left out. `main` writes the
  * programs under the given paths, in the build modes that place counts differently, to the file named first.
  *
  * The format is a list of words, each construct a letter and its parts, a list its length first. A variable is its class
  * (`b` a reference, `s` a slot, `h` a hole's address, `o` none of these) and its name. A place is 0, the heap, 1, the
  * function's own frame, or 2, its destination; a `#frame` clone builds in one, its caller's frame at every call.
  */
object CountedCore:
  import Atom.Var

  private val modes = List(
    "default" -> Mode.Default,
    "plain" -> Mode.NoSpecialise,
    "cells" -> Mode.NoSpecialise.copy(scalar = false, fusion = false),
    "heap" -> Mode.Default.copy(frames = false, scalar = false)
  )

  def main(args: Array[String]): Unit =
    val files = args.toList.tail.flatMap(p =>
      scala.util.Using.resource(Files.walk(Path.of(p)))(
        _.toArray.toList.map(_.toString).filter(_.endsWith(".fixed")).sorted
      )
    )
    val pool = java.util.concurrent.Executors.newFixedThreadPool(8)
    val out =
      try files.map(f => pool.submit(() => source(f))).flatMap(_.get)
      finally pool.shutdown()
    val _ = Files.writeString(Path.of(args.head), out.mkString("", "\n", "\n"))

  /** The program of `file` in each mode, or a comment where it has errors. */
  private def source(file: String): List[String] =
    val u = Compiler.compile(CompilationUnit(SourceFile.fromString(file, Files.readString(Path.of(file)))))
    if u.hasErrors then List(s"# $file: ${u.diagnostics.headOption.fold("")(_.message.takeWhile(_ != '\n'))}")
    else modes.map((m, mode) => program(s"$file:$m", u, mode))

  /** `u` built in `mode`: its functions, or a comment where the back end refuses it. */
  def program(name: String, u: CompilationUnit, mode: Mode): String =
    Backend.analyse(u, mode.budget, mode.ownership, mode.fusion, mode.scalar, mode.steps, selections = mode.selections)
      .fold(
        ds => s"# $name: ${ds.headOption.fold("")(_.message.takeWhile(_ != '\n'))}",
        a =>
          val built = Lending(a, mode.frames, Backend.rc)
          val text = Printer(built, a.arithmetic.isDefined)
          val indirect = Core.indirectEntries(built.counted).toList.sorted.map(word)
          s"program ${word(name)} ${indirect.size} ${indirect.mkString(" ")} ${built.counted.size}\n" +
            built.counted.map(text.fn).mkString("\n")
      )

  private def word(s: String): String = s.replaceAll("\\s", "_")

  final private case class Printer(built: Lending.Prepared, arithmetic: Boolean):

    private def cls(t: CType): String =
      t match
        case CType.Boxed   => "b"
        case _: CType.Slot => "s"
        case CType.Hole    => "h"
        case _             => "o"

    private def v(x: Var): String = cls(x.ctype) + word(x.name)

    private def atom(a: Atom): String =
      a match
        case x: Var        => v(x)
        case Atom.BoolC(b) => if b then "+" else "-"
        case _: Atom.StrC  => "\""
        case _             => "_"

    private def list(xs: List[String]): String = (xs.size.toString :: xs).mkString(" ")

    private def atoms(as: List[Atom]): String = list(as.map(atom))

    private def bit(b: Boolean): String = if b then "1" else "0"

    def fn(f: Fn): String =
      val lent = built.lent(f.name)
      val ps = f.params.zipWithIndex.map((p, i) => s"${v(p)} ${bit(lent(i))}")
      val (kind, place) = if cloned(f.name) then ("fd", "2") else ("fn", "1")
      val bumped = built.placed.bumped.getOrElse(f.name, Set.empty)
      s"$kind ${word(f.name)} ${list(ps)}\n${expr(f.body, x => if bumped(x) then place else "0")}"

    private def cloned(f: String): Boolean = f.endsWith(Frames.suffix)

    private def expr(e: Expr, place: String => String): String =
      e match
        case Expr.Ret(a)         => s"R ${atom(a)}"
        case Expr.Dup(x, b)      => s"D ${v(x)} ${expr(b, place)}"
        case Expr.Drop(x, b)     => s"X ${v(x)} ${expr(b, place)}"
        case Expr.Let(x, rhs, b) => s"L ${v(x)} ${right(x, rhs, place)}\n${expr(b, place)}"

    private def right(x: Var, rhs: Rhs, place: String => String): String =
      rhs match
        case Rhs.Move(a)            => s"m ${atom(a)}"
        case Rhs.Prim(op, as)       => s"p ${bit(arithmetic && Aborts.checks(op))} ${atoms(as)}"
        case Rhs.Call(f, as, false) => s"${if cloned(f) then "d 1" else "c"} ${word(f)} ${atoms(as)}"
        case Rhs.Catch(f, as)       => s"t ${word(f)} ${atoms(as)}"
        case Rhs.Call(f, as, true)  =>
          s"r ${word(f)} ${bit(Aborts.records(f))} ${bit(RuntimeCalls.borrows(f))} ${mask(as)} ${atoms(as)}"
        case Rhs.If(c, t, e)                     => s"i ${atom(c)}\n${expr(t, place)}\n${expr(e, place)}"
        case Rhs.Con(_, as) if x.ctype.immediate => s"p 0 ${atoms(as)}"
        case Rhs.Con(_, as)                      => s"k ${place(x.name)} ${atoms(as)}"
        case Rhs.Field(o, slot)                  => s"g ${atom(o)} $slot"
        case Rhs.Switch(s, cases)                => s"s ${atom(s)} ${list(cases.map((_, c) => "\n" + expr(c, place)))}"
        case Rhs.Closure(c, as, only)            =>
          s"l ${list(List(c, only).filter(_.nonEmpty).map(word))} ${place(x.name)} ${atoms(as)}"
        case Rhs.CallClosure(c, as, _)  => s"v ${atoms(c :: as)}"
        case Rhs.CallTable(_, _, as, _) => s"v ${atoms(as)}"
        case Rhs.Reuse(c, _, as, _)     => s"u ${atom(c)} ${atoms(as)}"
        case Rhs.Hole(c, slot)          => s"h ${atom(c)} $slot"
        case Rhs.Fill(h, a)             => s"f ${atom(h)} ${atom(a)}"
        case _: Rhs.Panic               => "P"

    /** The mask of moved fields a call that ends a cell taken apart names, else 0. */
    private def mask(as: List[Atom]): BigInt =
      as match
        case List(_: Var, Atom.IntC(m, CType.Int(32, false))) => m
        case _                                                => BigInt(0)
