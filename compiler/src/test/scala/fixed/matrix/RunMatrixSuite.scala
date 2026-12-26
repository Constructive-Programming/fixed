package fixed.matrix

import fixed.backend.{Backend, EmitHarness, Mode, Native}
import fixed.compileCode

/** The cuts of `docs/feature-matrix.md` about contracts and memory: what the programs print, and what they ask of memory. */
class RunMatrixSuite extends munit.FunSuite, EmitHarness, MatrixTests:

  rows("contracts")((keys, src) => CheckMatrixSuite.ran(src, keys.get("out"), dir.resolve(s"c${src.hashCode.abs}")))

  rows("stack", Some("native")) { (_, src) =>
    val ir = Backend.compile(compileCode(src)).fold(ds => fail(ds.toString), identity)
    val exe = Backend.ship(ir, dir.resolve(s"s${src.hashCode.abs}")).fold(d => fail(d.message), identity)
    MatrixTests.ended(Native.run(exe))
  }

  List("memory", "authored-memory").foreach(rows(_) { (keys, src) =>
    val unit = compileCode(src)
    if unit.hasErrors then CheckMatrixSuite.codes(unit.diagnostics)
    else
      val mode = if keys("mode") == "shared" then Mode.NoSpecialise else Mode.Default
      val (code, _, err) = run(s"m${src.hashCode.abs}", src, "", mode)
      val counts = Native.counters(err)
      if code != 0 then "wrong"
      else List("allocs", "frame_allocs", "reuse_excl", "reuse_test_pass", "dups").map(counts).mkString("/")
  })
