package fixed.prover

import fixed.util.ArtifactJson

/** JSON codec for `props.lock` version 1, delegating to [[fixed.util.ArtifactJson]]. */
private[prover] object PropsLockJson:
  export ArtifactJson.{Value, parse, quote, render}
