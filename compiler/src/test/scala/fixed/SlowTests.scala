package fixed

import scala.concurrent.duration.Duration

/** A suite that compiles or runs many programs: a slow CI runner takes more than `munit`'s 30 s for some of its tests. */
trait SlowTests extends munit.FunSuite:
  override val munitTimeout = Duration(120, "s")
