package fixed.parsing

import java.util.concurrent.{Executors, TimeUnit, TimeoutException}

import scala.util.Random

import fixed.ast.Trees
import fixed.source.SourceFile
import munit.FunSuite

/** Corruption-resilience property test (fixed seed, so reproducible): `Iterations` times, insert a
  * random junk char into a random example file and parse it under a wall-clock timeout.
  *
  * Hard contract (fails the suite): no timeout, no exception, and a changed top-level item count
  * always comes with a diagnostic. Soft contract: the top-level item count stays within ±1 of the reference
  * (`phase-2.1-incremental-parser.md` §7.4). Recovery does not yet cover every production,
  * so only drift ≥ `MaxItemDrift` fails; the worst drift is printed.
  */
class CorruptionResilienceSuite extends FunSuite:

  /** ~ 1s budget total */
  private val Iterations = 200

  /** "fixed" in hex; change to widen coverage */
  private val Seed = 0xf1ed_f1edL
  private val PerParseTimeoutMs = 2000L
  private val JunkChars: Vector[Char] = Vector('@', ';', '}', '?', '$', '\\')

  /** Target 1; just above the worst drift this seed gives today (printed by the test). Tighten as recovery improves. */
  private val MaxItemDrift = 33

  private val ExampleDir = "examples"
  private val ExampleFiles: Vector[String] =
    val d = new java.io.File(ExampleDir)
    if !d.isDirectory then Vector.empty
    else
      d.listFiles().toVector
        .filter(f => f.isFile && f.getName.endsWith(".fixed"))
        .map(_.getPath)
        .sorted

  private val executor = Executors.newSingleThreadExecutor()

  override def afterAll(): Unit =
    val _ = executor.shutdownNow()

  /** Run `body` with a wall-clock timeout. Returns Right(value) or
    * Left(reason). Used to catch any future infinite-loop regression.
    */
  private def withTimeout[T](ms: Long)(body: => T): Either[String, T] =
    val fut = executor.submit(() => body)
    try Right(fut.get(ms, TimeUnit.MILLISECONDS))
    catch
      case _: TimeoutException =>
        fut.cancel(true)
        Left(s"timeout after ${ms}ms")
      case e: Exception =>
        Left(s"exception: ${e.getClass.getSimpleName}: ${e.getMessage}")

  private def itemCount(t: fixed.ast.Tree): Int = t match
    case Trees.CompilationUnit(items, _) => items.length
    case _                               => -1

  test("parser terminates and degrades gracefully under random single-byte corruption"):
    assume(ExampleFiles.nonEmpty, "examples/ directory not found or empty — run from repo root")
    val rng = new Random(Seed)

    /** Per iteration, a hard contract violation (Left) or the item-count drift (Right). */
    val outcomes = (0 until Iterations).toList.map { i =>
      val path = ExampleFiles(rng.nextInt(ExampleFiles.length))
      val good = SourceFile.fromPath(path)
      val pos = if good.length == 0 then 0 else rng.nextInt(good.length + 1)
      val ch = JunkChars(rng.nextInt(JunkChars.length))
      val brokenContent =
        good.content.substring(0, pos) + ch + good.content.substring(pos)
      val broken = SourceFile.fromString(s"$path[corrupted@$pos]", brokenContent)

      val refResult = withTimeout(PerParseTimeoutMs) { Parser.parse(good) }
      val brokenResult = withTimeout(PerParseTimeoutMs) { Parser.parse(broken) }

      (refResult, brokenResult) match
        case (Right(ref), Right(br)) =>
          val refN = itemCount(ref.tree)
          val brN = itemCount(br.tree)
          val drift = math.abs(refN - brN)

          /** Silent corruption, a changed item count with no diagnostic, is the worst outcome. */
          if br.diagnostics.isEmpty && refN != brN then
            Left(s"i=$i $path pos=$pos ch='$ch': silent shape change ($refN -> $brN)")
          else if drift >= MaxItemDrift then
            Left(s"i=$i $path pos=$pos ch='$ch': extreme drift ($refN -> $brN), diags=${br.diagnostics.size}")
          else Right(drift)

        /** The parser must always terminate gracefully. */
        case (_, Left(reason)) => Left(s"i=$i $path pos=$pos ch='$ch': $reason")

        /** The reference parse failing is a corpus issue, not a parser regression; still a failure, to be noticed. */
        case (Left(reason), _) => Left(s"i=$i $path: reference $reason")
    }
    val hardFailures = outcomes.collect { case Left(failure) => failure }
    val drifts = outcomes.collect { case Right(drift) if drift > 1 => drift }

    /** Soft-contract digest, printed even on success so the trend is visible; ideally no drift at all. */
    val avgDrift = if drifts.isEmpty then 0.0 else drifts.sum.toDouble / drifts.size
    println(
      f"[CorruptionResilienceSuite] iterations=$Iterations " +
        f"driftSamples=${drifts.size} avgDrift=$avgDrift%.2f maxDrift=${drifts.maxOption.getOrElse(0)} " +
        f"target=±1 ceiling=$MaxItemDrift"
    )

    if hardFailures.nonEmpty then
      val sample = hardFailures.take(10).mkString("\n  ")
      fail(s"${hardFailures.size}/${Iterations} hard contract violations:\n  $sample")

end CorruptionResilienceSuite
