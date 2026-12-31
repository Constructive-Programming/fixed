package fixed.prover

import fixed.json.ArtifactJson

/** JSON codec for `props.lock`, delegating to [[fixed.json.ArtifactJson]]. */
private[fixed] object PropsLockJson:
  export ArtifactJson.{Value, parse, quote, render}
