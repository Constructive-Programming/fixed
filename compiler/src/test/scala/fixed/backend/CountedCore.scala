package fixed.backend

import java.nio.file.{Files, Path}

import fixed.driver.{CompilationUnit, Compiler}
import fixed.source.SourceFile

/** The reference-counted Core of a program as text, for the checker in `formal/Fixed/Counting` (`formal/README.md`,
  * "Counted code"): what the code generator is given, with the operands that hold no reference left out. `main` writes the
  * programs under the given paths, in the build modes that place counts differently, to the file named first. It fails
  * where a function built does more with a parameter than it was compiled for ([[CopyNeeds]]).
  *
  * The format is a list of words, each construct a letter and its parts, a list its length first. A variable is its class
  * (`b` a reference, `s` a slot, `h` a hole's address, `w` several words, `o` none of these) and its name. A place is 0, the heap, 1, the
  * function's own frame, or 2, its destination ([[Frames.Area]]). A function begins with `fn`, with `fd` if it has a
  * destination, and with `fl` if it lends its result ([[Results]]). A cell that borrows has the mask of what it does
  * ([[Loans]]). A word of several that are lent is written as a field.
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
    val _ = Files.writeString(Path.of(args.head), out.map(_._1).mkString("", "\n", "\n"))
    val needs = out.flatMap((_, r) => r)
    println(
      s"demands inferred again: ${needs.size} programs, ${needs.map(_.params).sum} parameters unused or only read, " +
        s"${needs.map(_.copies).sum} of them of copies; ${needs.map(_.spare).sum} spare"
    )
    val excess = needs.flatMap(_.excess)
    excess.foreach(e => Console.err.println(e))
    if excess.nonEmpty then sys.exit(1)

  /** The program of `file` in each mode, or a comment where it has errors. */
  private def source(file: String): List[(String, Option[CopyNeeds.Report])] =
    val u = Compiler.compile(CompilationUnit(SourceFile.fromString(file, Files.readString(Path.of(file)))))
    if u.hasErrors then List(s"# $file: ${u.diagnostics.headOption.fold("")(_.message.takeWhile(_ != '\n'))}" -> None)
    else modes.map((m, mode) => program(s"$file:$m", u, mode))

  /** `u` built in `mode`: its functions, or a comment where the back end refuses it; and what [[CopyNeeds]] finds. */
  private def program(name: String, u: CompilationUnit, mode: Mode): (String, Option[CopyNeeds.Report]) =
    Backend.analyse(u, mode.budget, mode.ownership, mode.fusion, mode.scalar, mode.steps, selections = mode.selections)
      .fold(
        ds => s"# $name: ${ds.headOption.fold("")(_.message.takeWhile(_ != '\n'))}" -> None,
        a =>
          val lent = Lending(a, mode.frames)
          val built =
            if mode.parallel then
              Reductions(lent, Aborts.total(lent.placed.fns, a.arithmetic.isDefined)).p
            else lent
          val text = Printer(built, a.arithmetic.isDefined)
          val indirect = Core.indirectEntries(built.counted).toList.sorted.map(word)
          val fns = built.counted.map(text.fn)
          val code = s"program ${word(name)} ${indirect.size} ${indirect.mkString(" ")} ${fns.size}\n" +
            fns.mkString("\n")
          code -> Some(CopyNeeds(a, built.built))
      )

  private def word(s: String): String = s.replaceAll("\\s", "_")

  final private case class Printer(built: Lending.Prepared, arithmetic: Boolean):

    private def cls(t: CType): String =
      t match
        case CType.Boxed    => "b"
        case _: CType.Slot  => "s"
        case CType.Hole     => "h"
        case _: CType.Words => "w"
        case _              => "o"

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
      val kind = if built.placed.takes(f.name) then "fd" else if built.lends(f.name).nonEmpty then "fl" else "fn"
      s"$kind ${word(f.name)} ${list(ps)}\n${expr(f.body, f.name)}"

    /** Where `f` builds `x`. */
    private def place(f: String, x: String): String =
      built.placed.area(f, x).fold("0")(a => if a == Frames.Area.Own then "1" else "2")

    private def borrows(f: String, x: String): Boolean = built.placed.borrowing.get(f).exists(_(x))

    /** The mask of the fields that a cell which borrows holds a reference in: it takes over none ([[Rc]]). */
    private def loans(as: List[Atom]): BigInt =
      as.zipWithIndex.collect { case (x: Var, i) if x.ctype.counted => BigInt(1) << i }.sum

    private def expr(e: Expr, in: String): String =
      e match
        case Expr.Ret(a)                  => s"R ${atom(a)}"
        case Expr.Dup(x, b)               => s"D ${v(x)} ${expr(b, in)}"
        case Expr.Drop(x, b)              => s"X ${v(x)} ${expr(b, in)}"
        case Expr.Let(_, _: Rhs.Needs, b) => expr(b, in)
        case Expr.Let(x, rhs, b)          => s"L ${v(x)} ${right(x, rhs, in)}\n${expr(b, in)}"

    private def right(x: Var, rhs: Rhs, in: String): String =
      rhs match
        case Rhs.Move(a)                      => s"m ${atom(a)}"
        case _: Rhs.Static                    => "m \""
        case Rhs.Call(Variants.mark, _, true) => "m \""
        case Rhs.Prim(op, as)                 => s"p ${bit(arithmetic && Aborts.checks(op))} ${atoms(as)}"
        case Rhs.Call(f, as, false)           =>
          val to = place(in, x.name)
          s"${if to == "0" then "c" else s"d $to"} ${word(f)} ${atoms(as)}"
        case Rhs.Call(FlatValues.wordLent, List(o, Atom.IntC(i, _)), true) => s"g ${atom(o)} $i"
        case Rhs.Catch(f, as)                                              => s"t ${word(f)} ${atoms(as)}"
        case Rhs.Call(f, as, true)                                         =>
          s"r ${word(f)} ${bit(Aborts.records(f))} ${lent(f, as)} ${mask(f, as)} ${atoms(as)}"
        case Rhs.If(c, t, e)                       => s"i ${atom(c)}\n${expr(t, in)}\n${expr(e, in)}"
        case Rhs.Con(_, as) if x.ctype.immediate   => s"p 0 ${atoms(as)}"
        case Rhs.Con(_, as) if borrows(in, x.name) => s"b ${loans(as)} ${atoms(as)}"
        case Rhs.Con(_, as)                        => s"k ${place(in, x.name)} ${atoms(as)}"
        case Rhs.Field(o, slot, _)                 => s"g ${atom(o)} $slot"
        case Rhs.Switch(s, cases)                  => s"s ${atom(s)} ${list(cases.map((_, c) => "\n" + expr(c, in)))}"
        case Rhs.Closure(c, as, only)              =>
          s"l ${list(List(c, only).filter(_.nonEmpty).map(word))} ${place(in, x.name)} ${atoms(as)}"
        case Rhs.CallClosure(c, as, _)   => s"v ${atoms(c :: as)}"
        case Rhs.CallTable(_, _, as, _)  => s"v ${atoms(as)}"
        case Rhs.Reuse(c, _, as, _)      => s"u ${atom(c)} ${atoms(as)}"
        case Rhs.Hole(c, slot, _)        => s"h ${atom(c)} $slot"
        case Rhs.Fill(h, a)              => s"f ${atom(h)} ${atom(a)}"
        case _: Rhs.Panic | _: Rhs.Needs => "P"

    /** The mask of the arguments that runtime function `f` only borrows. */
    private def lent(f: String, as: List[Atom]): Int = as.indices.filter(RuntimeCalls.lent(f)).map(1 << _).sum

    /** The mask of moved fields a call that ends a cell taken apart names, else 0: each by its slot in [[Rhs.Field]]. */
    private def mask(f: String, as: List[Atom]): BigInt =
      if !Rc.moving(f) then BigInt(0)
      else
        val (still, placed) = Rc.places(as.drop(1))
        placed.foldLeft(still) { case (m, (slot, _)) => m.setBit(slot) }
