module

public import HypercubeC6Turan.CertData

/-!
# Pure-Kernel Clean-`Q₄` Verification Shard: `PathSixHighMid`

Verifies every clean `C₆`-free `Q₄` configuration in the `PathSixHighMid` canonical slice against the
`179/500 = 0.358` integer Kronecker certificate via `decide +kernel`.
-/

set_option autoImplicit false
set_option maxHeartbeats 20000000

@[expose] public section

namespace HypercubeC6Turan

theorem checkShard_PathSixHighMid :
    checkAllP polyAscTbl polyDescTbl sumBiasedTbl q3IdxTbl q3UbTbl q3BaseTbl q3FacesTbl
      173 7183421 hiListPathSix pListPathSixHighMid = true := by
  decide +kernel

end HypercubeC6Turan
