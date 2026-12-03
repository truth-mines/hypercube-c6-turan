module

public import HypercubeC6Turan.CertData

/-!
# Pure-Kernel Clean-`Q₄` Verification Shard: `MinorRoots`

Verifies every clean `C₆`-free `Q₄` configuration in the `MinorRoots` canonical slice against the
`179/500 = 0.358` integer Kronecker certificate via `decide +kernel`.
-/

set_option autoImplicit false
set_option maxHeartbeats 20000000

@[expose] public section

namespace HypercubeC6Turan

theorem checkShard_SplitPaths :
    checkAllP polyAscTbl polyDescTbl sumBiasedTbl q3IdxTbl q3UbTbl q3BaseTbl q3FacesTbl
      200 4799450 hiListSplitPaths pListSplitPaths = true := by
  decide +kernel
theorem checkShard_DoublePathThree :
    checkAllP polyAscTbl polyDescTbl sumBiasedTbl q3IdxTbl q3UbTbl q3BaseTbl q3FacesTbl
      322 4581756 hiListDoublePathThree pListDoublePathThree = true := by
  decide +kernel
theorem checkShard_Claw :
    checkAllP polyAscTbl polyDescTbl sumBiasedTbl q3IdxTbl q3UbTbl q3BaseTbl q3FacesTbl
      134 4565043 hiListClaw pListClaw = true := by
  decide +kernel
theorem checkShard_SkewPaths :
    checkAllP polyAscTbl polyDescTbl sumBiasedTbl q3IdxTbl q3UbTbl q3BaseTbl q3FacesTbl
      156 4520371 hiListSkewPaths pListSkewPaths = true := by
  decide +kernel

end HypercubeC6Turan
