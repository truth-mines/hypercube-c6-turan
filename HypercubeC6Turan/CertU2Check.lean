module

public import HypercubeC6Turan.CertData

/-!
# Pure-Kernel `KroneckerSDP` Verification of `u₂` and Diagonal Bounds

Verifies `M₂(a, b) ≤ u₂(a) + u₂(b)` and `M₂(a, a) ≤ D2_INT` over all 12,339 upper-triangular
`(i ≤ j)` clean `Q₂ → Q₃` pairs (258 diagonal + 12,081 off-diagonal) of Types 0, 1, and 3 via
`HypercubeC6Turan.KroneckerSDP.checkUpperRange`, plus nonnegativity of Type-2 `u₂` values.
-/

set_option autoImplicit false
set_option maxHeartbeats 20000000

@[expose] public section

namespace HypercubeC6Turan

def u2RowsEmpty : List U2CheckRow := mkU2RowsGo f2CompactRows (u2Table.getD 0 []) 1 0 122
def u2RowsSingleEdge : List U2CheckRow := mkU2RowsGo f2CompactRows (u2Table.getD 1 []) 123 0 80
def u2RowsAdjacentPair : List U2CheckRow := mkU2RowsGo f2CompactRows (u2Table.getD 3 []) 203 0 56

theorem cert_u2Bound_empty :
    HypercubeC6Turan.KroneckerSDP.checkUpperRange U2CheckRow.idx checkU2Pair 0 122 u2RowsEmpty = true := by
  decide +kernel

theorem cert_u2Bound_singleEdge :
    HypercubeC6Turan.KroneckerSDP.checkUpperRange U2CheckRow.idx checkU2Pair 0 80 u2RowsSingleEdge = true := by
  decide +kernel

theorem cert_u2Bound_adjacentPair :
    HypercubeC6Turan.KroneckerSDP.checkUpperRange U2CheckRow.idx checkU2Pair 0 56 u2RowsAdjacentPair = true := by
  decide +kernel

theorem cert_u2Nonneg_parallelPair :
    (u2Table.getD 2 []).all (fun u => decide (0 ≤ u)) = true := by
  decide +kernel

end HypercubeC6Turan
