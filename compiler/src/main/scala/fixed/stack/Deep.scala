package fixed.stack

import java.util.concurrent.atomic.AtomicReference

import scala.util.{Failure, Success, Try}

/** The compiler's stack (decision of 2026-11-24, item 14): lowering recurses as deep as a body is
  * long, so the compiler's entries run on a thread with 256 MiB of stack, committed only as used.
  */
object Deep:
  private val name = "fixed-compiler"

  /** `body` on that thread (here when already on it); what it throws, fatal or not, is rethrown. */
  def run[A](body: => A): A =
    if Thread.currentThread.getName == name then body
    else
      val out = AtomicReference[Try[A]](Failure(IllegalStateException("the compiler's thread was interrupted")))
      val worker = Thread(Thread.currentThread.getThreadGroup, () => out.set(Success(body)), name, 256L << 20)
      worker.setUncaughtExceptionHandler((_, e) => out.set(Failure(e)))
      worker.start()
      worker.join()
      out.get.get
