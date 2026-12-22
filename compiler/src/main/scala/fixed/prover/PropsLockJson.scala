package fixed.prover

import fixed.util.ArtifactJson

/** JSON codec for `props.lock`, delegating to [[fixed.util.ArtifactJson]]. */
private[prover] object PropsLockJson:
  export ArtifactJson.{Value, parse, quote, render}
