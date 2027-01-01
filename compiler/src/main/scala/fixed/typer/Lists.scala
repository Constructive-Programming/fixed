package fixed.typer

import cats.Monad

/** Traversals of a list that stop at the first failure, for `Option` and `Either`. Those of cats use `cats.Later`, whose
  * lazy field calls Unsafe and warns on stderr in the native image.
  */
private[typer] object Lists:
  extension [A](xs: List[A])
    def traverse[F[_], B](f: A => F[B])(using m: Monad[F]): F[List[B]] =
      val reversed = xs.foldLeft(m.pure(List.empty[B]))((acc, x) => m.flatMap(acc)(ys => m.map(f(x))(_ :: ys)))
      m.map(reversed)(_.reverse)

    def flatTraverse[F[_], B](f: A => F[List[B]])(using m: Monad[F]): F[List[B]] = m.map(xs.traverse(f))(_.flatten)
