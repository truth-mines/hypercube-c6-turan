module

public import HypercubeC6Turan.KroneckerSDP.Core

/-!
# Zero-Import Pure-Kernel Core for the Clean-`Q₄` Hypercube `C₆` Turán Bound (`≤ 179/500`)

This module imports only `HypercubeC6Turan.KroneckerSDP.Core` so all downstream `decide +kernel` shards
load minimal Lean 4 core and execute via pure GMP `Nat` arithmetic (`Nat.add`, `Nat.sub`, `Nat.mul`,
`Nat.div`, `Nat.mod`, `Nat.pow`).

It defines:
* Certificate parameters (`SCALE_S = 1024`, `DENOM = 100663296`, `TARGET_NUM = 36037459 < 179/500 * DENOM`)
  and `c6Spec : HypercubeC6Turan.KroneckerSDP.PackingSpec`.
* Exact bitwise-free hypercube `Q₂`, `Q₃`, and `Q₄` face/edge incidence tables.
* Clean-`Q₃` predicate, `Q₂ → Q₃` global row indexing, `Q₁ → Q₂` scoring, and `Q₃` upper-bound evaluators.
* Pure-GMP packed-`Nat` table accessors and the unrolled 24-face `KroneckerSDP` leaf checker.
* Table-consistency, symmetry, and branch-and-bound coverage checkers verified in `CertTablesCheck.lean`.
-/

set_option autoImplicit false

@[expose] public section

namespace HypercubeC6Turan

/-! ## Certificate and Kronecker Packing Constants -/

def SCALE_S : Nat := 1024
def SCALE_S2 : Nat := 1048576
def DENOM : Nat := 100663296
def TARGET_NUM : Nat := 36037459
def D2_INT : Nat := 393955
def D1_INT : Nat := 1394529

def Q2_DIM : Nat := 7
def Q2_BIAS : Nat := 544
def Q2_CBASE : Nat := 1088
def Q2_RBASE : Nat := 8388608
def Q2_SHIFTDIV : Nat := 348449143727040986586495598010130648530944
def Q2_DIM_BIAS2 : Nat := 2071552

def VEC_BASE : Nat := 2923003274661805836407369665432566039311865085952
def SUM_BASE : Nat := 8192
def FACE_BASE : Nat := 18014398509481984
def UB_BASE : Nat := 16777216

def CLEAN_Q3_COUNT : Nat := 768
def GLOBAL_ROW_COUNT : Nat := 259

/-- `KroneckerSDP` packing specification for the 7-column clean `Q₂ → Q₃` integer Gram factors. -/
def c6Spec : HypercubeC6Turan.KroneckerSDP.PackingSpec :=
  ⟨Q2_DIM, Q2_BIAS, Q2_CBASE, Q2_RBASE, Q2_SHIFTDIV⟩

/-! ## Bitwise-Free Mask Primitives -/

/-- Extract bit `i` of a `Nat` mask using pure GMP `Nat.div`/`Nat.mod`/`Nat.pow`. -/
def bit (m i : Nat) : Nat :=
  Nat.mod (Nat.div m (Nat.pow 2 i)) 2

/-- Sum bits of `m` over a list of edge indices. -/
def popcountList (m : Nat) : List Nat → Nat
  | [] => 0
  | e :: rest => Nat.add (bit m e) (popcountList m rest)

/-- Popcount of the low `len` bits of `m`. -/
def popcountN : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, m => Nat.add (Nat.mod m 2) (popcountN n (Nat.div m 2))

/-- Extract a submask from `m` along an ordered list of edge indices. -/
def extractMaskGo (m : Nat) : Nat → List Nat → Nat
  | _, [] => 0
  | pow2, e :: rest =>
    Nat.add (Nat.mul (bit m e) pow2) (extractMaskGo m (Nat.mul pow2 2) rest)

def extractMask (m : Nat) (es : List Nat) : Nat :=
  extractMaskGo m 1 es

/-- Permute bit positions of a mask according to an edge permutation list `ep` (`i ↦ ep[i]`). -/
def permMaskGo (m : Nat) : Nat → List Nat → Nat
  | _, [] => 0
  | idx, ni :: rest =>
    Nat.add (Nat.mul (bit m idx) (Nat.pow 2 ni)) (permMaskGo m (Nat.add idx 1) rest)

def permMask (m : Nat) (ep : List Nat) : Nat :=
  permMaskGo m 0 ep

/-- Check whether every edge in `es` is present in `m`. -/
def hasAllEdges (m : Nat) : List Nat → Bool
  | [] => true
  | e :: rest => if Nat.beq (bit m e) 1 then hasAllEdges m rest else false

/-- Combine a 4-bit `Q₂` mask and an 8-bit extension mask into a 12-bit `Q₃` mask. -/
def scatterBitsGo (src : Nat) : Nat → List Nat → Nat
  | _, [] => 0
  | idx, dst :: rest =>
    Nat.add (Nat.mul (bit src idx) (Nat.pow 2 dst)) (scatterBitsGo src (Nat.add idx 1) rest)

/-! ## Canonical Hypercube `Q₂`, `Q₃`, `Q₄` Geometry Tables -/

def q3Edges : List (Nat × Nat) := [(0, 1), (2, 3), (4, 5), (6, 7), (0, 2), (1, 3), (4, 6), (5, 7), (0, 4), (1, 5), (2, 6), (3, 7)]
def q2InQ3 : List Nat := [0, 1, 4, 5]
def extInQ3 : List Nat := [2, 3, 6, 7, 8, 9, 10, 11]
def q2FacesQ3 : List (List Nat) := [[4, 6, 8, 10], [5, 7, 9, 11], [0, 2, 8, 9], [1, 3, 10, 11], [0, 1, 4, 5], [2, 3, 6, 7]]
def q3C6EdgeLists : List (List Nat) := [[1, 2, 4, 5, 8, 9], [0, 3, 6, 7, 8, 9], [0, 1, 5, 6, 8, 10], [2, 3, 4, 7, 8, 10], [0, 2, 4, 6, 9, 10], [1, 2, 5, 6, 9, 10], [0, 3, 4, 7, 9, 10], [1, 3, 5, 7, 9, 10], [1, 3, 4, 6, 8, 11], [0, 3, 5, 6, 8, 11], [1, 2, 4, 7, 8, 11], [0, 2, 5, 7, 8, 11], [2, 3, 5, 6, 9, 11], [0, 1, 4, 7, 9, 11], [0, 3, 4, 5, 10, 11], [1, 2, 6, 7, 10, 11]]
def q3FaceExtEdges : List (List Nat × List Nat) := [([4, 6, 8, 10], [5, 7, 9, 11, 0, 1, 2, 3]), ([5, 7, 9, 11], [4, 6, 8, 10, 0, 1, 2, 3]), ([0, 2, 8, 9], [1, 3, 10, 11, 4, 5, 6, 7]), ([1, 3, 10, 11], [0, 2, 8, 9, 4, 5, 6, 7]), ([0, 1, 4, 5], [2, 3, 6, 7, 8, 9, 10, 11]), ([2, 3, 6, 7], [0, 1, 4, 5, 8, 9, 10, 11])]
def q3Q1Pairs : List (Nat × List Nat × List Nat) := [(0, [4, 5, 1], [8, 9, 2]), (1, [4, 5, 0], [10, 11, 3]), (2, [6, 7, 3], [8, 9, 0]), (3, [6, 7, 2], [10, 11, 1]), (4, [0, 1, 5], [8, 10, 6]), (5, [0, 1, 4], [9, 11, 7]), (6, [2, 3, 7], [8, 10, 4]), (7, [2, 3, 6], [9, 11, 5]), (8, [0, 2, 9], [4, 6, 10]), (9, [0, 2, 8], [5, 7, 11]), (10, [1, 3, 11], [4, 6, 8]), (11, [1, 3, 10], [5, 7, 9])]
def q4FacetEdges : List (List Nat) := [[8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30], [9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31], [0, 2, 4, 6, 16, 17, 20, 21, 24, 25, 28, 29], [1, 3, 5, 7, 18, 19, 22, 23, 26, 27, 30, 31], [0, 1, 4, 5, 8, 9, 12, 13, 24, 25, 26, 27], [2, 3, 6, 7, 10, 11, 14, 15, 28, 29, 30, 31], [0, 1, 2, 3, 8, 9, 10, 11, 16, 17, 18, 19], [4, 5, 6, 7, 12, 13, 14, 15, 20, 21, 22, 23]]
def pairings24 : List (Nat × Nat × Nat × Nat) := [(0, 0, 2, 0), (0, 1, 3, 0), (1, 0, 2, 1), (1, 1, 3, 1), (0, 2, 4, 0), (0, 3, 5, 0), (1, 2, 4, 1), (1, 3, 5, 1), (0, 4, 6, 0), (0, 5, 7, 0), (1, 4, 6, 1), (1, 5, 7, 1), (2, 2, 4, 2), (2, 3, 5, 2), (3, 2, 4, 3), (3, 3, 5, 3), (2, 4, 6, 2), (2, 5, 7, 2), (3, 4, 6, 3), (3, 5, 7, 3), (4, 4, 6, 4), (4, 5, 7, 4), (5, 4, 6, 5), (5, 5, 7, 5)]
def loToSide : List (List (Nat × Nat)) := [[(4, 0), (6, 1), (8, 4), (10, 5)], [(5, 0), (7, 1), (9, 4), (11, 5)], [(0, 0), (2, 1), (8, 4), (9, 5)], [(1, 0), (3, 1), (10, 4), (11, 5)], [(0, 0), (1, 1), (4, 4), (5, 5)], [(2, 0), (3, 1), (6, 4), (7, 5)]]
def hiToSide : List (List (Nat × Nat)) := [[(4, 2), (6, 3), (8, 6), (10, 7)], [(5, 2), (7, 3), (9, 6), (11, 7)], [(0, 2), (2, 3), (8, 6), (9, 7)], [(1, 2), (3, 3), (10, 6), (11, 7)], [(0, 2), (1, 3), (4, 6), (5, 7)], [(2, 2), (3, 3), (6, 6), (7, 7)]]
def pilToSide : List (List (Nat × Nat)) := [[(0, 8), (2, 9), (4, 10), (6, 11)], [(1, 8), (3, 9), (5, 10), (7, 11)], [(0, 8), (1, 9), (4, 10), (5, 11)], [(2, 8), (3, 9), (6, 10), (7, 11)], [(0, 8), (1, 9), (2, 10), (3, 11)], [(4, 8), (5, 9), (6, 10), (7, 11)]]

def q2TypeOfList : List Nat := [0, 1, 1, 2, 1, 3, 3, 4, 1, 3, 3, 4, 2, 4, 4, 5]
def q2IsoOfList : List Nat := [0, 0, 4, 0, 1, 0, 3, 0, 5, 2, 6, 2, 1, 1, 3, 0]
def q2AutEdgePerms : List (List Nat) := [[0, 1, 2, 3], [2, 3, 0, 1], [0, 1, 3, 2], [3, 2, 0, 1], [1, 0, 2, 3], [2, 3, 1, 0], [1, 0, 3, 2], [3, 2, 1, 0]]
def q2ExtPerms : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6, 7], [2, 3, 0, 1, 4, 6, 5, 7], [0, 1, 3, 2, 5, 4, 7, 6], [3, 2, 0, 1, 5, 7, 4, 6], [1, 0, 2, 3, 6, 7, 4, 5], [2, 3, 1, 0, 6, 4, 7, 5], [1, 0, 3, 2, 7, 6, 5, 4], [3, 2, 1, 0, 7, 5, 6, 4]]
def extToGidxTables : List (List Nat) := [[1, 2, 3, 4, 5, 6, 7, 0, 8, 9, 10, 0, 11, 0, 0, 0, 12, 13, 14, 15, 16, 17, 18, 0, 19, 20, 21, 0, 22, 0, 0, 0, 23, 24, 25, 26, 27, 28, 29, 0, 30, 31, 32, 0, 33, 0, 0, 0, 34, 0, 35, 0, 36, 0, 37, 0, 38, 0, 39, 0, 40, 0, 0, 0, 41, 42, 43, 44, 45, 46, 47, 0, 48, 49, 50, 0, 51, 0, 0, 0, 52, 53, 54, 55, 0, 0, 0, 0, 56, 57, 58, 0, 0, 0, 0, 0, 59, 60, 61, 62, 63, 64, 65, 0, 66, 67, 68, 0, 69, 0, 0, 0, 70, 0, 71, 0, 0, 0, 0, 0, 72, 0, 73, 0, 0, 0, 0, 0, 74, 75, 76, 77, 78, 79, 80, 0, 81, 82, 83, 0, 84, 0, 0, 0, 85, 86, 87, 88, 89, 90, 91, 0, 92, 93, 94, 0, 95, 0, 0, 0, 96, 97, 98, 99, 100, 101, 102, 0, 0, 0, 0, 0, 0, 0, 0, 0, 103, 0, 104, 0, 105, 0, 106, 0, 0, 0, 0, 0, 0, 0, 0, 0, 107, 108, 0, 0, 109, 110, 0, 0, 111, 112, 0, 0, 113, 0, 0, 0, 114, 115, 0, 0, 0, 0, 0, 0, 116, 117, 0, 0, 0, 0, 0, 0, 118, 119, 0, 0, 120, 121, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 122, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [123, 124, 125, 126, 127, 128, 129, 0, 130, 131, 132, 0, 133, 0, 0, 0, 134, 0, 135, 0, 136, 0, 137, 0, 138, 0, 139, 0, 140, 0, 0, 0, 141, 0, 142, 0, 143, 0, 144, 0, 145, 0, 146, 0, 147, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 148, 149, 150, 151, 152, 153, 154, 0, 155, 156, 157, 0, 158, 0, 0, 0, 159, 0, 160, 0, 0, 0, 0, 0, 161, 0, 162, 0, 0, 0, 0, 0, 163, 0, 164, 0, 165, 0, 166, 0, 167, 0, 168, 0, 169, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 170, 171, 172, 173, 174, 175, 176, 0, 177, 178, 179, 0, 180, 0, 0, 0, 181, 0, 182, 0, 183, 0, 184, 0, 185, 0, 186, 0, 187, 0, 0, 0, 188, 0, 189, 0, 190, 0, 191, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 192, 193, 0, 0, 194, 195, 0, 0, 196, 197, 0, 0, 198, 0, 0, 0, 199, 0, 0, 0, 0, 0, 0, 0, 200, 0, 0, 0, 0, 0, 0, 0, 201, 0, 0, 0, 202, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [203, 204, 205, 206, 207, 208, 209, 0, 210, 211, 212, 0, 213, 0, 0, 0, 214, 0, 215, 0, 0, 0, 0, 0, 216, 0, 217, 0, 0, 0, 0, 0, 218, 0, 219, 0, 220, 0, 221, 0, 222, 0, 223, 0, 224, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 225, 226, 227, 228, 0, 0, 0, 0, 229, 230, 231, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 232, 0, 233, 0, 0, 0, 0, 0, 234, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 235, 236, 237, 238, 239, 240, 241, 0, 242, 243, 244, 0, 245, 0, 0, 0, 246, 0, 247, 0, 0, 0, 0, 0, 248, 0, 249, 0, 0, 0, 0, 0, 250, 0, 251, 0, 252, 0, 253, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 254, 255, 0, 0, 0, 0, 0, 0, 256, 257, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 258, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
def extToLocalTables : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6, 255, 7, 8, 9, 255, 10, 255, 255, 255, 11, 12, 13, 14, 15, 16, 17, 255, 18, 19, 20, 255, 21, 255, 255, 255, 22, 23, 24, 25, 26, 27, 28, 255, 29, 30, 31, 255, 32, 255, 255, 255, 33, 255, 34, 255, 35, 255, 36, 255, 37, 255, 38, 255, 39, 255, 255, 255, 40, 41, 42, 43, 44, 45, 46, 255, 47, 48, 49, 255, 50, 255, 255, 255, 51, 52, 53, 54, 255, 255, 255, 255, 55, 56, 57, 255, 255, 255, 255, 255, 58, 59, 60, 61, 62, 63, 64, 255, 65, 66, 67, 255, 68, 255, 255, 255, 69, 255, 70, 255, 255, 255, 255, 255, 71, 255, 72, 255, 255, 255, 255, 255, 73, 74, 75, 76, 77, 78, 79, 255, 80, 81, 82, 255, 83, 255, 255, 255, 84, 85, 86, 87, 88, 89, 90, 255, 91, 92, 93, 255, 94, 255, 255, 255, 95, 96, 97, 98, 99, 100, 101, 255, 255, 255, 255, 255, 255, 255, 255, 255, 102, 255, 103, 255, 104, 255, 105, 255, 255, 255, 255, 255, 255, 255, 255, 255, 106, 107, 255, 255, 108, 109, 255, 255, 110, 111, 255, 255, 112, 255, 255, 255, 113, 114, 255, 255, 255, 255, 255, 255, 115, 116, 255, 255, 255, 255, 255, 255, 117, 118, 255, 255, 119, 120, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 121, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255], [0, 1, 2, 3, 4, 5, 6, 255, 7, 8, 9, 255, 10, 255, 255, 255, 11, 255, 12, 255, 13, 255, 14, 255, 15, 255, 16, 255, 17, 255, 255, 255, 18, 255, 19, 255, 20, 255, 21, 255, 22, 255, 23, 255, 24, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 25, 26, 27, 28, 29, 30, 31, 255, 32, 33, 34, 255, 35, 255, 255, 255, 36, 255, 37, 255, 255, 255, 255, 255, 38, 255, 39, 255, 255, 255, 255, 255, 40, 255, 41, 255, 42, 255, 43, 255, 44, 255, 45, 255, 46, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 47, 48, 49, 50, 51, 52, 53, 255, 54, 55, 56, 255, 57, 255, 255, 255, 58, 255, 59, 255, 60, 255, 61, 255, 62, 255, 63, 255, 64, 255, 255, 255, 65, 255, 66, 255, 67, 255, 68, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 69, 70, 255, 255, 71, 72, 255, 255, 73, 74, 255, 255, 75, 255, 255, 255, 76, 255, 255, 255, 255, 255, 255, 255, 77, 255, 255, 255, 255, 255, 255, 255, 78, 255, 255, 255, 79, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255], [0, 1, 2, 3, 4, 5, 6, 255, 7, 8, 9, 255, 10, 255, 255, 255, 11, 255, 12, 255, 13, 255, 14, 255, 15, 255, 16, 255, 17, 255, 255, 255, 18, 255, 19, 255, 20, 255, 21, 255, 22, 255, 23, 255, 24, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 25, 26, 255, 255, 27, 28, 255, 255, 29, 30, 255, 255, 31, 255, 255, 255, 32, 255, 255, 255, 255, 255, 255, 255, 33, 255, 255, 255, 255, 255, 255, 255, 34, 255, 255, 255, 35, 255, 255, 255, 36, 255, 255, 255, 37, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 38, 39, 255, 255, 40, 41, 255, 255, 42, 43, 255, 255, 44, 255, 255, 255, 45, 255, 255, 255, 46, 255, 255, 255, 47, 255, 255, 255, 48, 255, 255, 255, 49, 255, 255, 255, 50, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255], [0, 1, 2, 3, 4, 5, 6, 255, 7, 8, 9, 255, 10, 255, 255, 255, 11, 255, 12, 255, 255, 255, 255, 255, 13, 255, 14, 255, 255, 255, 255, 255, 15, 255, 16, 255, 17, 255, 18, 255, 19, 255, 20, 255, 21, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 22, 23, 24, 25, 255, 255, 255, 255, 26, 27, 28, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 29, 255, 30, 255, 255, 255, 255, 255, 31, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 32, 33, 34, 35, 36, 37, 38, 255, 39, 40, 41, 255, 42, 255, 255, 255, 43, 255, 44, 255, 255, 255, 255, 255, 45, 255, 46, 255, 255, 255, 255, 255, 47, 255, 48, 255, 49, 255, 50, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 51, 52, 255, 255, 255, 255, 255, 255, 53, 54, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 55, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255]]
def q1ToIdxTables : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6, 255], [0, 1, 2, 255, 3, 255, 255, 255]]

def combineQ2Ext (m2 em : Nat) : Nat :=
  Nat.add (scatterBitsGo m2 0 q2InQ3) (scatterBitsGo em 0 extInQ3)

def allFacesAtMostTwo (m : Nat) : List (List Nat) → Bool
  | [] => true
  | f :: rest => if Nat.ble (popcountList m f) 2 then allFacesAtMostTwo m rest else false

def noC6InList (m : Nat) : List (List Nat) → Bool
  | [] => true
  | c :: rest => if hasAllEdges m c then false else noC6InList m rest

/-- True iff the 12-bit `Q₃` subgraph mask `m` has all 6 `Q₂`-faces of size `≤ 2` and no `C₆`. -/
def isCleanQ3 (m : Nat) : Bool :=
  if allFacesAtMostTwo m q2FacesQ3 then noC6InList m q3C6EdgeLists else false

def q2TypeOf (m2 : Nat) : Nat := q2TypeOfList.getD m2 5
def q2IsoOf (m2 : Nat) : Nat := q2IsoOfList.getD m2 0
def extPerm (g em : Nat) : Nat := permMask em (q2ExtPerms.getD g [])
def q2Perm (g m2 : Nat) : Nat := permMask m2 (q2AutEdgePerms.getD g [])

/-- Global `F₂` row index `∈ [0, 258]` for `(m2, em)`; returns `0` (the zero row) for dirty or
Type-2 extensions. -/
def f2GlobalIdx (m2 em : Nat) : Nat :=
  let t := q2TypeOf m2
  if Nat.ble 4 t then 0
  else
    let g := q2IsoOf m2
    let em' := extPerm g em
    (extToGidxTables.getD t []).getD em' 0

/-- Local clean extension index for `(m2, em)` used to index `u₂`; returns `255` when dirty. -/
def f2LocalIdx (m2 em : Nat) : Nat :=
  let t := q2TypeOf m2
  if Nat.ble 4 t then 255
  else
    let g := q2IsoOf m2
    let em' := extPerm g em
    (extToLocalTables.getD t []).getD em' 255

/-- Side-facet contribution from a `Q₃` mask `m` (or 8-bit pillar mask) along a list of `(src, dst)` pairs. -/
def sideContrib (m : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (src, dst) :: rest =>
    Nat.add (Nat.mul (bit m src) (Nat.pow 2 dst)) (sideContrib m rest)

/-- Signed integer dot product of two equal-length integer lists. -/
def listDotInt : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | x :: xs, y :: ys => x * y + listDotInt xs ys

/-- Clean `Q₁ → Q₂` Gram matrix entry `M₁[b](extA, extB)`; `0` when either extension is dirty. -/
def m1Entry (f1Empty f1Edge : List (List Int)) (b extA extB : Nat) : Int :=
  let tbl := q1ToIdxTables.getD b []
  let ia := tbl.getD extA 255
  let ib := tbl.getD extB 255
  if Nat.ble 255 ia then 0
  else if Nat.ble 255 ib then 0
  else
    let rows := if Nat.beq b 0 then f1Empty else f1Edge
    listDotInt (rows.getD ia []) (rows.getD ib [])

/-- Sum of `M₁` over the 12 `Q₁`-pairs of a `Q₃` mask `m`. -/
def q1ScoreQ3Go (f1Empty f1Edge : List (List Int)) (m : Nat) :
    List (Nat × List Nat × List Nat) → Int
  | [] => 0
  | (eb, eA, eB) :: rest =>
    m1Entry f1Empty f1Edge (bit m eb) (extractMask m eA) (extractMask m eB) +
      q1ScoreQ3Go f1Empty f1Edge m rest

def q1ScoreQ3 (f1Empty f1Edge : List (List Int)) (m : Nat) : Int :=
  q1ScoreQ3Go f1Empty f1Edge m q3Q1Pairs

/-- Exact integer `Q₃` base score `S² * |E(m)| + q1ScoreQ3(m)`. -/
def q3BaseInt (f1Empty f1Edge : List (List Int)) (m : Nat) : Int :=
  Int.ofNat (Nat.mul SCALE_S2 (popcountN 12 m)) + q1ScoreQ3 f1Empty f1Edge m

/-- Sum of `u₂` over the 6 `Q₂`-faces of a clean `Q₃` mask `m`. -/
def q3U2SumGo (u2Tbl : List (List Int)) (m : Nat) : List (List Nat × List Nat) → Int
  | [] => 0
  | (eQ2, eExt) :: rest =>
    let m2 := extractMask m eQ2
    let em := extractMask m eExt
    let t := q2TypeOf m2
    let loc := f2LocalIdx m2 em
    (u2Tbl.getD t []).getD loc 0 + q3U2SumGo u2Tbl m rest

def q3UbInt (f1Empty f1Edge : List (List Int)) (u2Tbl : List (List Int)) (m : Nat) : Int :=
  q3BaseInt f1Empty f1Edge m + 4 * q3U2SumGo u2Tbl m q3FaceExtEdges

/-- Pack the 6 face global indices of `Q₃` mask `m` into a 54-bit `Nat`. -/
def q3FacesPackedGo (m : Nat) : Nat → List (List Nat × List Nat) → Nat
  | _, [] => 0
  | mult, (eQ2, eExt) :: rest =>
    let g := f2GlobalIdx (extractMask m eQ2) (extractMask m eExt)
    Nat.add (Nat.mul g mult) (q3FacesPackedGo m (Nat.mul mult 512) rest)

def q3FacesPacked (m : Nat) : Nat :=
  q3FacesPackedGo m 1 q3FaceExtEdges

/-! ## Pure-GMP Packed-`Nat` Accessors and Unrolled Clean-`Q₄` Checker -/

def getQ3Idx (q3IdxTbl m : Nat) : Nat :=
  Nat.mod (Nat.div q3IdxTbl (Nat.pow 1024 m)) 1024

def getQ3Ub (q3UbTbl c : Nat) : Nat :=
  Nat.mod (Nat.div q3UbTbl (Nat.pow UB_BASE c)) UB_BASE

def getQ3Base (q3BaseTbl c : Nat) : Nat :=
  Nat.mod (Nat.div q3BaseTbl (Nat.pow UB_BASE c)) UB_BASE

def getQ3Faces (q3FacesTbl c : Nat) : Nat :=
  Nat.mod (Nat.div q3FacesTbl (Nat.pow FACE_BASE c)) FACE_BASE

/-- Fast pure-GMP `KroneckerSDP` signed-parts inner product with zero-row short-circuit (`ga = 0` or `gb = 0`). -/
def kdotPartsFast (polyAscTbl polyDescTbl sumBiasedTbl ga gb : Nat) : Nat × Nat :=
  if Nat.beq ga 0 then (0, 0)
  else if Nat.beq gb 0 then (0, 0)
  else
    let pa := Nat.mod (Nat.div polyAscTbl (Nat.pow VEC_BASE ga)) VEC_BASE
    let pd := Nat.mod (Nat.div polyDescTbl (Nat.pow VEC_BASE gb)) VEC_BASE
    let sa := Nat.mod (Nat.div sumBiasedTbl (Nat.pow SUM_BASE ga)) SUM_BASE
    let sb := Nat.mod (Nat.div sumBiasedTbl (Nat.pow SUM_BASE gb)) SUM_BASE
    HypercubeC6Turan.KroneckerSDP.kdotSignedParts c6Spec ⟨pa, 0, sa⟩ ⟨0, pd, sb⟩

/-- Exact unrolled 24-face Kronecker check for a tight clean `Q₄` leaf. -/
def checkTightLeaf (polyAscTbl polyDescTbl sumBiasedTbl q3BaseTbl q3FacesTbl
    c0 c1 c2 c3 c4 c5 cLo cHi : Nat) : Bool :=
  let baseSum :=
    Nat.add (getQ3Base q3BaseTbl c0) (Nat.add (getQ3Base q3BaseTbl c1)
      (Nat.add (getQ3Base q3BaseTbl c2) (Nat.add (getQ3Base q3BaseTbl c3)
        (Nat.add (getQ3Base q3BaseTbl c4) (Nat.add (getQ3Base q3BaseTbl c5)
          (Nat.add (getQ3Base q3BaseTbl cLo) (getQ3Base q3BaseTbl cHi)))))))
  let fl0 := getQ3Faces q3FacesTbl c0
  let fl1 := getQ3Faces q3FacesTbl c1
  let fl2 := getQ3Faces q3FacesTbl c2
  let fl3 := getQ3Faces q3FacesTbl c3
  let fl4 := getQ3Faces q3FacesTbl c4
  let fl5 := getQ3Faces q3FacesTbl c5
  let flLo := getQ3Faces q3FacesTbl cLo
  let flHi := getQ3Faces q3FacesTbl cHi
  let (p0, n0) := kdotPartsFast polyAscTbl polyDescTbl sumBiasedTbl (Nat.mod fl0 512) (Nat.mod fl2 512)
  let (p1, n1) := kdotPartsFast polyAscTbl polyDescTbl sumBiasedTbl (Nat.mod (Nat.div fl0 512) 512) (Nat.mod fl3 512)
  let (p2, n2) := kdotPartsFast polyAscTbl polyDescTbl sumBiasedTbl (Nat.mod fl1 512) (Nat.mod (Nat.div fl2 512) 512)
  let (p3, n3) := kdotPartsFast polyAscTbl polyDescTbl sumBiasedTbl (Nat.mod (Nat.div fl1 512) 512) (Nat.mod (Nat.div fl3 512) 512)
  let (p4, n4) := kdotPartsFast polyAscTbl polyDescTbl sumBiasedTbl (Nat.mod (Nat.div fl0 262144) 512) (Nat.mod fl4 512)
  let (p5, n5) := kdotPartsFast polyAscTbl polyDescTbl sumBiasedTbl (Nat.mod (Nat.div fl0 134217728) 512) (Nat.mod fl5 512)
  let (p6, n6) := kdotPartsFast polyAscTbl polyDescTbl sumBiasedTbl (Nat.mod (Nat.div fl1 262144) 512) (Nat.mod (Nat.div fl4 512) 512)
  let (p7, n7) := kdotPartsFast polyAscTbl polyDescTbl sumBiasedTbl (Nat.mod (Nat.div fl1 134217728) 512) (Nat.mod (Nat.div fl5 512) 512)
  let (p8, n8) := kdotPartsFast polyAscTbl polyDescTbl sumBiasedTbl (Nat.mod (Nat.div fl0 68719476736) 512) (Nat.mod flLo 512)
  let (p9, n9) := kdotPartsFast polyAscTbl polyDescTbl sumBiasedTbl (Nat.mod (Nat.div fl0 35184372088832) 512) (Nat.mod flHi 512)
  let (p10, n10) := kdotPartsFast polyAscTbl polyDescTbl sumBiasedTbl (Nat.mod (Nat.div fl1 68719476736) 512) (Nat.mod (Nat.div flLo 512) 512)
  let (p11, n11) := kdotPartsFast polyAscTbl polyDescTbl sumBiasedTbl (Nat.mod (Nat.div fl1 35184372088832) 512) (Nat.mod (Nat.div flHi 512) 512)
  let (p12, n12) := kdotPartsFast polyAscTbl polyDescTbl sumBiasedTbl (Nat.mod (Nat.div fl2 262144) 512) (Nat.mod (Nat.div fl4 262144) 512)
  let (p13, n13) := kdotPartsFast polyAscTbl polyDescTbl sumBiasedTbl (Nat.mod (Nat.div fl2 134217728) 512) (Nat.mod (Nat.div fl5 262144) 512)
  let (p14, n14) := kdotPartsFast polyAscTbl polyDescTbl sumBiasedTbl (Nat.mod (Nat.div fl3 262144) 512) (Nat.mod (Nat.div fl4 134217728) 512)
  let (p15, n15) := kdotPartsFast polyAscTbl polyDescTbl sumBiasedTbl (Nat.mod (Nat.div fl3 134217728) 512) (Nat.mod (Nat.div fl5 134217728) 512)
  let (p16, n16) := kdotPartsFast polyAscTbl polyDescTbl sumBiasedTbl (Nat.mod (Nat.div fl2 68719476736) 512) (Nat.mod (Nat.div flLo 262144) 512)
  let (p17, n17) := kdotPartsFast polyAscTbl polyDescTbl sumBiasedTbl (Nat.mod (Nat.div fl2 35184372088832) 512) (Nat.mod (Nat.div flHi 262144) 512)
  let (p18, n18) := kdotPartsFast polyAscTbl polyDescTbl sumBiasedTbl (Nat.mod (Nat.div fl3 68719476736) 512) (Nat.mod (Nat.div flLo 134217728) 512)
  let (p19, n19) := kdotPartsFast polyAscTbl polyDescTbl sumBiasedTbl (Nat.mod (Nat.div fl3 35184372088832) 512) (Nat.mod (Nat.div flHi 134217728) 512)
  let (p20, n20) := kdotPartsFast polyAscTbl polyDescTbl sumBiasedTbl (Nat.mod (Nat.div fl4 68719476736) 512) (Nat.mod (Nat.div flLo 68719476736) 512)
  let (p21, n21) := kdotPartsFast polyAscTbl polyDescTbl sumBiasedTbl (Nat.mod (Nat.div fl4 35184372088832) 512) (Nat.mod (Nat.div flHi 68719476736) 512)
  let (p22, n22) := kdotPartsFast polyAscTbl polyDescTbl sumBiasedTbl (Nat.mod (Nat.div fl5 68719476736) 512) (Nat.mod (Nat.div flLo 35184372088832) 512)
  let (p23, n23) := kdotPartsFast polyAscTbl polyDescTbl sumBiasedTbl (Nat.mod (Nat.div fl5 35184372088832) 512) (Nat.mod (Nat.div flHi 35184372088832) 512)
  let posSum := p0 + p1 + p2 + p3 + p4 + p5 + p6 + p7 + p8 + p9 + p10 + p11 + p12 + p13 + p14 + p15 + p16 + p17 + p18 + p19 + p20 + p21 + p22 + p23
  let negSum := n0 + n1 + n2 + n3 + n4 + n5 + n6 + n7 + n8 + n9 + n10 + n11 + n12 + n13 + n14 + n15 + n16 + n17 + n18 + n19 + n20 + n21 + n22 + n23
  Nat.ble (Nat.add baseSum (Nat.mul 4 posSum)) (Nat.add TARGET_NUM (Nat.mul 4 negSum))

/-- Precomputed side-facet contributions of a candidate top `Q₃` facet `hi`. -/
structure HiEntry where
  cHi : Nat
  ubHi : Nat
  h0 : Nat
  h1 : Nat
  h2 : Nat
  h3 : Nat
  h4 : Nat
  h5 : Nat

/-- Precomputed side-facet contributions of a canonical pillar mask `p` paired with root `lo`. -/
structure PEntry where
  pMask : Nat
  b0 : Nat
  b1 : Nat
  b2 : Nat
  b3 : Nat
  b4 : Nat
  b5 : Nat

/-- Check one `(pe, he)` pair for root `(cLo, ubLo)`: prune if any side facet is dirty, exceeds
`ubLo`, or total `ub ≤ TARGET_NUM`; otherwise verify via `checkTightLeaf`. -/
def checkOnePair (polyAscTbl polyDescTbl sumBiasedTbl q3IdxTbl q3UbTbl q3BaseTbl q3FacesTbl
    cLo ubLo : Nat) (pe : PEntry) (he : HiEntry) : Bool :=
  let c0 := getQ3Idx q3IdxTbl (Nat.add pe.b0 he.h0)
  if Nat.ble CLEAN_Q3_COUNT c0 then true else
  let u0 := getQ3Ub q3UbTbl c0
  if Nat.blt ubLo u0 then true else
  let c1 := getQ3Idx q3IdxTbl (Nat.add pe.b1 he.h1)
  if Nat.ble CLEAN_Q3_COUNT c1 then true else
  let u1 := getQ3Ub q3UbTbl c1
  if Nat.blt ubLo u1 then true else
  let c2 := getQ3Idx q3IdxTbl (Nat.add pe.b2 he.h2)
  if Nat.ble CLEAN_Q3_COUNT c2 then true else
  let u2 := getQ3Ub q3UbTbl c2
  if Nat.blt ubLo u2 then true else
  let c3 := getQ3Idx q3IdxTbl (Nat.add pe.b3 he.h3)
  if Nat.ble CLEAN_Q3_COUNT c3 then true else
  let u3 := getQ3Ub q3UbTbl c3
  if Nat.blt ubLo u3 then true else
  let c4 := getQ3Idx q3IdxTbl (Nat.add pe.b4 he.h4)
  if Nat.ble CLEAN_Q3_COUNT c4 then true else
  let u4 := getQ3Ub q3UbTbl c4
  if Nat.blt ubLo u4 then true else
  let c5 := getQ3Idx q3IdxTbl (Nat.add pe.b5 he.h5)
  if Nat.ble CLEAN_Q3_COUNT c5 then true else
  let u5 := getQ3Ub q3UbTbl c5
  if Nat.blt ubLo u5 then true else
  let totUb := Nat.add ubLo (Nat.add he.ubHi
    (Nat.add u0 (Nat.add u1 (Nat.add u2 (Nat.add u3 (Nat.add u4 u5))))))
  if Nat.ble totUb TARGET_NUM then true
  else checkTightLeaf polyAscTbl polyDescTbl sumBiasedTbl q3BaseTbl q3FacesTbl
    c0 c1 c2 c3 c4 c5 cLo he.cHi

def checkAllHi (polyAscTbl polyDescTbl sumBiasedTbl q3IdxTbl q3UbTbl q3BaseTbl q3FacesTbl
    cLo ubLo : Nat) (pe : PEntry) : List HiEntry → Bool
  | [] => true
  | h :: hs =>
    if checkOnePair polyAscTbl polyDescTbl sumBiasedTbl q3IdxTbl q3UbTbl q3BaseTbl q3FacesTbl
      cLo ubLo pe h
    then checkAllHi polyAscTbl polyDescTbl sumBiasedTbl q3IdxTbl q3UbTbl q3BaseTbl q3FacesTbl
      cLo ubLo pe hs
    else false

def checkAllP (polyAscTbl polyDescTbl sumBiasedTbl q3IdxTbl q3UbTbl q3BaseTbl q3FacesTbl
    cLo ubLo : Nat) (his : List HiEntry) : List PEntry → Bool
  | [] => true
  | p :: ps =>
    if checkAllHi polyAscTbl polyDescTbl sumBiasedTbl q3IdxTbl q3UbTbl q3BaseTbl q3FacesTbl
      cLo ubLo p his
    then checkAllP polyAscTbl polyDescTbl sumBiasedTbl q3IdxTbl q3UbTbl q3BaseTbl q3FacesTbl
      cLo ubLo his ps
    else false

/-! ## Table-Consistency, `KroneckerSDP` `u₂`, Invariance, and Coverage Checkers -/

/-- Row record for `HypercubeC6Turan.KroneckerSDP.checkUpperRange` verification of `M₂ ≤ u₂(a) + u₂(b)`. -/
structure U2CheckRow where
  idx : Nat
  gidx : Nat
  u2Val : Int
  packed : HypercubeC6Turan.KroneckerSDP.PackedVec

/-- Check `M₂(a, b) ≤ u₂(a) + u₂(b)` (and `M₂(a, a) ≤ D2_INT` on the diagonal) via `KroneckerSDP`. -/
def checkU2Pair (r1 r2 : U2CheckRow) : Bool :=
  let dot := HypercubeC6Turan.KroneckerSDP.kdotSigned c6Spec r1.packed r2.packed
  let okU2 := decide (dot ≤ r1.u2Val + r2.u2Val)
  let okDiag := if Nat.beq r1.idx r2.idx then decide (dot ≤ Int.ofNat D2_INT) else true
  okU2 && okDiag

/-- Build `U2CheckRow` list from compact rows and `u₂` values for a `Q₂` type. -/
def mkU2RowsGo (compactRows : List Nat) (u2Vals : List Int) (gOff idx : Nat) : Nat → List U2CheckRow
  | 0 => []
  | rem + 1 =>
    let g := Nat.add gOff idx
    let c := compactRows.getD g 0
    let u := u2Vals.getD idx 0
    ⟨idx, g, u, HypercubeC6Turan.KroneckerSDP.unpackRow c6Spec c Q2_DIM⟩ ::
      mkU2RowsGo compactRows u2Vals gOff (Nat.add idx 1) rem

/-- Verify `q3IdxTbl` matches `isCleanQ3` and `cleanQ3Masks` for all `m ∈ [lo, hi)`. -/
def checkQ3IdxRange (q3IdxTbl : Nat) (cleanQ3Masks : List Nat) : Nat → Nat → Bool
  | 0, _ => true
  | rem + 1, m =>
    let idx := getQ3Idx q3IdxTbl m
    let cl := isCleanQ3 m
    let ok :=
      if cl then
        Nat.blt idx CLEAN_Q3_COUNT && Nat.beq (cleanQ3Masks.getD idx 9999) m
      else
        Nat.ble CLEAN_Q3_COUNT idx
    if ok then checkQ3IdxRange q3IdxTbl cleanQ3Masks rem (Nat.add m 1) else false

/-- Verify `q3BaseTbl`, `q3UbTbl`, and `q3FacesTbl` against exact definitions for all 768 clean `Q₃`s. -/
def checkQ3TablesGo (f1Empty f1Edge : List (List Int)) (u2Tbl : List (List Int))
    (q3BaseTbl q3UbTbl q3FacesTbl : Nat) : Nat → List Nat → Bool
  | _, [] => true
  | c, m :: rest =>
    let bInt := q3BaseInt f1Empty f1Edge m
    let uInt := q3UbInt f1Empty f1Edge u2Tbl m
    let okBase := decide (Int.ofNat (getQ3Base q3BaseTbl c) = bInt)
    let okUb := decide (Int.ofNat (getQ3Ub q3UbTbl c) = uInt)
    let okFaces := Nat.beq (getQ3Faces q3FacesTbl c) (q3FacesPacked m)
    if okBase && okUb && okFaces then
      checkQ3TablesGo f1Empty f1Edge u2Tbl q3BaseTbl q3UbTbl q3FacesTbl (Nat.add c 1) rest
    else false

/-- Verify packed `polyAscTbl`, `polyDescTbl`, `sumBiasedTbl` match `unpackRow c6Spec`. -/
def checkPackedVecTblGo (polyAscTbl polyDescTbl sumBiasedTbl : Nat) : Nat → List Nat → Bool
  | _, [] => true
  | g, compact :: rest =>
    let pv := HypercubeC6Turan.KroneckerSDP.unpackRow c6Spec compact Q2_DIM
    let pa := Nat.mod (Nat.div polyAscTbl (Nat.pow VEC_BASE g)) VEC_BASE
    let pd := Nat.mod (Nat.div polyDescTbl (Nat.pow VEC_BASE g)) VEC_BASE
    let sb := Nat.mod (Nat.div sumBiasedTbl (Nat.pow SUM_BASE g)) SUM_BASE
    if Nat.beq pa pv.polyAsc && Nat.beq pd pv.polyDesc && Nat.beq sb pv.sumBiased then
      checkPackedVecTblGo polyAscTbl polyDescTbl sumBiasedTbl (Nat.add g 1) rest
    else false

/-- Verify that every entry `0..6` of `compactRow` at index `0` decodes to `0`. -/
def checkZeroCompactRow (compactRows : List Nat) : Bool :=
  let c0 := compactRows.getD 0 0
  (List.finRange Q2_DIM).all fun k =>
    decide (HypercubeC6Turan.KroneckerSDP.unpackEntry c6Spec c0 Q2_DIM k = 0)

/-- Signed column permutation check for one `(t, g, colPerm, colSign)` stabilizer certificate. -/
def checkStabColCert (compactRows : List Nat) (t g : Nat) (colPerm : List Nat) (colSign : List Int)
    (cleanExtsT : List Nat) : Bool :=
  let permOk := (List.range Q2_DIM).all fun k => colPerm.contains k
  let signOk := colSign.length == Q2_DIM && colSign.all fun s => decide (s = 1 ∨ s = -1)
  if !(permOk && signOk && colPerm.length == Q2_DIM) then false
  else
    let gTbl := extToGidxTables.getD t []
    cleanExtsT.all fun em =>
      let g1 := gTbl.getD em 0
      let g2 := gTbl.getD (extPerm g em) 0
      let c1 := compactRows.getD g1 0
      let c2 := compactRows.getD g2 0
      (List.finRange Q2_DIM).all fun k =>
        let pk := colPerm.getD k.1 0
        if h : pk < Q2_DIM then
          let s := colSign.getD k.1 0
          decide (HypercubeC6Turan.KroneckerSDP.unpackEntry c6Spec c2 Q2_DIM k =
            s * HypercubeC6Turan.KroneckerSDP.unpackEntry c6Spec c1 Q2_DIM ⟨pk, h⟩)
        else false

/-- Verify `F₁` `ℤ₂`-invariance (swap bits 0 and 1 of 3-bit extension) and diagonal bound `≤ D1_INT`. -/
def swapExt3 (m : Nat) : Nat :=
  Nat.add (Nat.mul (bit m 0) 2) (Nat.add (bit m 1) (Nat.mul (bit m 2) 4))

def checkF1InvAndDiag (f1Empty f1Edge : List (List Int)) : Bool :=
  let okDiag := (List.range 2).all fun b =>
    (List.range 8).all fun a =>
      decide (m1Entry f1Empty f1Edge b a a ≤ Int.ofNat D1_INT)
  let okInv := (List.range 2).all fun b =>
    (List.range 8).all fun a =>
      (List.range 8).all fun c =>
        decide (m1Entry f1Empty f1Edge b (swapExt3 a) (swapExt3 c) = m1Entry f1Empty f1Edge b a c)
  okDiag && okInv

/-- Verify every non-surviving canonical clean `Q₃` satisfies `8 * ub ≤ TARGET_NUM`. -/
def checkPrunedRoots (q3IdxTbl q3UbTbl : Nat) (canonQ3Masks survivingMasks : List Nat) : Bool :=
  canonQ3Masks.all fun m =>
    if survivingMasks.contains m then true
    else Nat.ble (Nat.mul 8 (getQ3Ub q3UbTbl (getQ3Idx q3IdxTbl m))) TARGET_NUM

/-- Check whether `(lo, p)` has no dirty side `Q₂`-face (all 12 edges satisfy `lo[e] + p[u] + p[v] ≤ 2`). -/
def isCleanLoP (lo p : Nat) : Bool :=
  let rec go (idx : Nat) : List (Nat × Nat) → Bool
    | [] => true
    | (u, v) :: rest =>
      if Nat.ble (Nat.add (bit lo idx) (Nat.add (bit p u) (bit p v))) 2 then
        go (Nat.add idx 1) rest
      else false
  go 0 q3Edges

end HypercubeC6Turan
