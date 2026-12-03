module

public import HypercubeC6Turan.CertData

/-!
# Pure-Kernel Clean-`Q₄` Verification Shard: `TwinPathsLow`

Verifies every clean `C₆`-free `Q₄` configuration in the `TwinPathsLow` canonical slice against the
`179/500 = 0.358` integer Kronecker certificate via `decide +kernel`.
-/

set_option autoImplicit false
set_option maxHeartbeats 20000000

@[expose] public section

namespace HypercubeC6Turan

theorem checkShard_TwinPathsLow :
    checkAllP polyAscTbl polyDescTbl sumBiasedTbl q3IdxTbl q3UbTbl q3BaseTbl q3FacesTbl
      147 5816547 hiListTwinPaths pListTwinPathsLow = true := by
  decide +kernel

end HypercubeC6Turan
