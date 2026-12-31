package fixed.prover

import fixed.source.Span

/** The status of a prop (`spec/properties.md` Rule P7.7): `Proved`; `Assumed`, written with `assume` and neither
  * proved nor refuted; `Open`, undecided; or `Failed`, refuted, with `assume` or without (`E102`). Open and failed are
  * not statuses in the spec's sense, but the verdict line counts them (Rule P7.7.b).
  */
enum PropStatus:
  case Proved, Assumed, Open, Failed

  def word: String = toString.toLowerCase

  /** Whether a facts-lane decision may rest on a prop of this status (Rule P7.8.a): `proved` or `assumed`. */
  def counts: Boolean = this == Proved || this == Assumed

object PropStatus:
  def of(result: Result, assumed: Boolean): PropStatus = result match
    case _: Result.Proved  => Proved
    case _: Result.Refuted => Failed
    case _ if assumed      => Assumed
    case _: Result.Open    => Open

/** What the static prover made of one prop: its qualified name, where it is declared, the result, the key of its line
  * in `props.lock`, whether the result was read from there, whether it is written with `assume`, its status, and the
  * premises its proof rests on (Rule P7.2), and, of an open prop, what the prover did (Rule P7.6.a). A prop outside the
  * fragment is `Open` with the reason and no step.
  */
final case class PropVerdict(
    name: String,
    span: Span,
    result: Result,
    key: String,
    recorded: Boolean,
    assumed: Boolean,
    status: PropStatus,
    premises: List[String] = Nil,
    counterexample: Option[String] = None,
    explained: Option[String] = None
)
