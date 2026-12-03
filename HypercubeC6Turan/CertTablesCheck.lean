module

public import HypercubeC6Turan.CertData

/-!
# Pure-Kernel Verification of Certificate Tables, Symmetry Laws, and Coverage

Checks all finite table-consistency, `Stab(t)` signed-column-permutation invariance, `Aut(Q₂)`
group-reduction law, `F₁` `ℤ₂`-invariance, `Aut(Q₃)` generator invariance, pruned-root bounds,
structural hypercube geometry checks, and linear-time canonical/stabilizer coverage theorems
via `decide +kernel`.
-/

set_option autoImplicit false
set_option maxHeartbeats 20000000

@[expose] public section

namespace HypercubeC6Turan

def q3GenEdgePerms : List (List Nat) := [[4, 5, 6, 7, 0, 1, 2, 3, 8, 10, 9, 11], [0, 2, 1, 3, 8, 9, 10, 11, 4, 5, 6, 7], [0, 1, 2, 3, 5, 4, 7, 6, 9, 8, 11, 10]]
def canonQ3Bitset : Nat := 97773887831168232836780525251333059100959246170821905879554132958261253460074186309675426512044967656758446547290548073628768669437066433308986410843054494678107726201800845014002830322377210959325592570161596568454876235405494954315948750207067840822176286719882350203509448057597963070488654068197437286034564039226890782086466585539462814019491228258809324079649502097814543197676154690264463887237860280032715204638510430170405547030178003336961341838834439594451260615820550689022062788811
def q3C6VertCycles : List (List Nat) := [[0, 2, 3, 1, 5, 4], [0, 1, 5, 7, 6, 4], [0, 1, 3, 2, 6, 4], [0, 2, 6, 7, 5, 4], [0, 1, 5, 4, 6, 2], [1, 3, 2, 6, 4, 5], [0, 1, 5, 7, 6, 2], [1, 3, 2, 6, 7, 5], [0, 2, 3, 7, 6, 4], [0, 1, 3, 7, 6, 4], [0, 2, 3, 7, 5, 4], [0, 1, 3, 7, 5, 4], [1, 3, 7, 6, 4, 5], [0, 1, 5, 7, 3, 2], [0, 1, 3, 7, 6, 2], [2, 3, 7, 5, 4, 6]]

/-- Build a pure-`Nat` bitset from a list of indices. -/
def mkBitset : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.add (Nat.pow 2 x) (mkBitset xs)

/-- Linear-time sorted check that `hiList` covers every `c < 768` with `ub c ≤ ubLo` and
`7 * ubLo + ub c > TARGET_NUM`, with exact precomputed fields. -/
def checkRootHiCoverGo (ubLo : Nat) : Nat → List Nat → List HiEntry → Bool
  | _, [], [] => true
  | _, [], _ :: _ => false
  | c, hi :: restMasks, his =>
    let u := getQ3Ub q3UbTbl c
    let need := !(Nat.blt ubLo u) && !(Nat.ble (Nat.add (Nat.mul 7 ubLo) u) TARGET_NUM)
    match his with
    | [] => if need then false else checkRootHiCoverGo ubLo (Nat.add c 1) restMasks []
    | he :: restHis =>
      if Nat.beq he.cHi c then
        let okEntry :=
          Nat.beq he.ubHi u &&
          Nat.beq he.h0 (sideContrib hi (hiToSide.getD 0 [])) &&
          Nat.beq he.h1 (sideContrib hi (hiToSide.getD 1 [])) &&
          Nat.beq he.h2 (sideContrib hi (hiToSide.getD 2 [])) &&
          Nat.beq he.h3 (sideContrib hi (hiToSide.getD 3 [])) &&
          Nat.beq he.h4 (sideContrib hi (hiToSide.getD 4 [])) &&
          Nat.beq he.h5 (sideContrib hi (hiToSide.getD 5 []))
        if okEntry then checkRootHiCoverGo ubLo (Nat.add c 1) restMasks restHis else false
      else
        if need then false else checkRootHiCoverGo ubLo (Nat.add c 1) restMasks his

def checkRootHiCoverFast (ubLo : Nat) (hiList : List HiEntry) : Bool :=
  checkRootHiCoverGo ubLo 0 cleanQ3Masks hiList

/-- Fast `O(256)` bitset check that `pList` covers every clean `p ∈ 0..255` up to `Stab(lo)`. -/
def checkRootPCoverFast (lo : Nat) (pList : List PEntry) : Bool :=
  let entriesOk := pList.all fun pe =>
    Nat.beq pe.b0 (Nat.add (sideContrib lo (loToSide.getD 0 [])) (sideContrib pe.pMask (pilToSide.getD 0 []))) &&
    Nat.beq pe.b1 (Nat.add (sideContrib lo (loToSide.getD 1 [])) (sideContrib pe.pMask (pilToSide.getD 1 []))) &&
    Nat.beq pe.b2 (Nat.add (sideContrib lo (loToSide.getD 2 [])) (sideContrib pe.pMask (pilToSide.getD 2 []))) &&
    Nat.beq pe.b3 (Nat.add (sideContrib lo (loToSide.getD 3 [])) (sideContrib pe.pMask (pilToSide.getD 3 []))) &&
    Nat.beq pe.b4 (Nat.add (sideContrib lo (loToSide.getD 4 [])) (sideContrib pe.pMask (pilToSide.getD 4 []))) &&
    Nat.beq pe.b5 (Nat.add (sideContrib lo (loToSide.getD 5 [])) (sideContrib pe.pMask (pilToSide.getD 5 [])))
  let stabsV := (List.zip q3AutEdgePerms q3AutVertPerms).filterMap fun (ep, vp) =>
    if Nat.beq (permMask lo ep) lo then some vp else none
  let pBitset := mkBitset (pList.map PEntry.pMask)
  let coverOk := (List.range 256).all fun p =>
    if !(isCleanLoP lo p) then true
    else stabsV.any fun vp => Nat.beq (bit pBitset (permMask p vp)) 1
  entriesOk && coverOk

/-- Fast check that every `m ∈ cleanQ3Masks` has an `Aut(Q₃)` image in `canonQ3Bitset`. -/
def checkCanonCoverFast : Bool :=
  cleanQ3Masks.all fun m =>
    q3AutEdgePerms.any fun ep => Nat.beq (bit canonQ3Bitset (permMask m ep)) 1

/-- Check `canonQ3Bitset` matches `canonQ3Masks`. -/
def checkBitsetsMatch : Bool :=
  Nat.beq canonQ3Bitset (mkBitset canonQ3Masks)

/-- Fast check that `getQ3Ub` is invariant under the 3 generators of `Aut(Q₃)`. -/
def checkQ3UbGenInv : Bool :=
  cleanQ3Masks.all fun m =>
    let c := getQ3Idx q3IdxTbl m
    let u := getQ3Ub q3UbTbl c
    q3GenEdgePerms.all fun ep =>
      let c' := getQ3Idx q3IdxTbl (permMask m ep)
      Nat.blt c' CLEAN_Q3_COUNT && Nat.beq (getQ3Ub q3UbTbl c') u

/-- Check that `q2AutEdgePerms` and `q2ExtPerms` reduce every `Aut(Q₂)` action on `f2GlobalIdx`
to a certified stabilizer element in `stabColCerts`. -/
def checkQ2AutStabLaw : Bool :=
  (List.range 16).all fun m2 =>
    let t := q2TypeOf m2
    let g1 := q2IsoOf m2
    let ep1 := q2ExtPerms.getD g1 []
    (List.range 8).all fun h =>
      let m2' := q2Perm h m2
      let t' := q2TypeOf m2'
      if !(Nat.beq t' t) then false
      else if Nat.beq t 2 || Nat.ble 4 t then true
      else
        let g2 := q2IsoOf m2'
        let ep2 := q2ExtPerms.getD g2 []
        let eph := q2ExtPerms.getD h []
        stabColCerts.any fun (tc, s, _, _) =>
          if !(Nat.beq tc t) then false
          else
            let eps := q2ExtPerms.getD s []
            (List.range 8).all fun i =>
              Nat.beq (ep2.getD (eph.getD i 0) 0) (eps.getD (ep1.getD i 0) 0)

/-- Fast bitset check that `extPerm s` preserves `cleanExtsByType[t]` for every stabilizer cert. -/
def checkStabPreservesCleanGo (cleanBits : Nat) (s : Nat) : Nat → List Nat → Bool
  | _, [] => true
  | em, g :: rest =>
    let inClean := Nat.beq (bit cleanBits em) 1
    let inClean' := Nat.beq (bit cleanBits (extPerm s em)) 1
    let gOk := if inClean then Nat.blt 0 g else Nat.beq g 0
    if (inClean == inClean') && gOk then checkStabPreservesCleanGo cleanBits s (Nat.add em 1) rest
    else false

def checkStabPreservesClean : Bool :=
  stabColCerts.all fun (t, s, _, _) =>
    let cleanBits := mkBitset (cleanExtsByType.getD t [])
    let gTbl := extToGidxTables.getD t []
    Nat.beq gTbl.length 256 && checkStabPreservesCleanGo cleanBits s 0 gTbl

/-- Verify exact consistency between `extToGidxTables`, `extToLocalTables`, `u2Table`, and
`f2CompactRows` offsets `[1, 123, 0, 203]` with type sizes `[122, 80, 51, 56]`. -/
def checkExtIdxConsistentGo (t gOff cnt : Nat) : List Nat → List Nat → Bool
  | [], [] => true
  | g :: gs, l :: ls =>
    let ok :=
      if Nat.beq t 2 then
        Nat.beq g 0 && (Nat.blt l cnt || Nat.beq l 255)
      else if Nat.blt l cnt then
        Nat.beq g (Nat.add gOff l)
      else
        Nat.beq l 255 && Nat.beq g 0
    if ok then checkExtIdxConsistentGo t gOff cnt gs ls else false
  | _, _ => false

def checkExtIdxConsistent : Bool :=
  Nat.beq f2CompactRows.length GLOBAL_ROW_COUNT &&
  Nat.beq (u2Table.getD 0 []).length 122 &&
  Nat.beq (u2Table.getD 1 []).length 80 &&
  Nat.beq (u2Table.getD 2 []).length 51 &&
  Nat.beq (u2Table.getD 3 []).length 56 &&
  checkExtIdxConsistentGo 0 1 122 (extToGidxTables.getD 0 []) (extToLocalTables.getD 0 []) &&
  checkExtIdxConsistentGo 1 123 80 (extToGidxTables.getD 1 []) (extToLocalTables.getD 1 []) &&
  checkExtIdxConsistentGo 2 0 51 (extToGidxTables.getD 2 []) (extToLocalTables.getD 2 []) &&
  checkExtIdxConsistentGo 3 203 56 (extToGidxTables.getD 3 []) (extToLocalTables.getD 3 [])

/-- Verify every face of every clean `Q₃` has a valid `Q₂` type `< 4` and clean local index. -/
def checkCleanQ3FacesValid : Bool :=
  let lens : List Nat := [122, 80, 51, 56]
  cleanQ3Masks.all fun m =>
    q3FaceExtEdges.all fun (eQ2, eExt) =>
      let m2 := extractMask m eQ2
      let em := extractMask m eExt
      let t := q2TypeOf m2
      let loc := f2LocalIdx m2 em
      Nat.blt t 4 && Nat.blt loc (lens.getD t 0)

/-- Verify each entry of `q3C6VertCycles` is a 6-vertex simple cycle in `Q₃` whose edge set
is exactly the corresponding list in `q3C6EdgeLists`. -/
def edgeIdxQ3 (u v : Nat) : Nat :=
  let rec go (idx : Nat) : List (Nat × Nat) → Nat
    | [] => 99
    | (a, b) :: rest =>
      if (Nat.beq a u && Nat.beq b v) || (Nat.beq a v && Nat.beq b u) then idx
      else go (Nat.add idx 1) rest
  go 0 q3Edges

def checkQ3C6Cycles : Bool :=
  Nat.beq q3C6VertCycles.length q3C6EdgeLists.length &&
  (List.zip q3C6VertCycles q3C6EdgeLists).all fun (vs, es) =>
    let okLen := Nat.beq vs.length 6 && Nat.beq es.length 6
    let distinct := (List.range 6).all fun i =>
      (List.range 6).all fun j =>
        if Nat.beq i j then true else !(Nat.beq (vs.getD i 99) (vs.getD j 98))
    let edgesOk := (List.range 6).all fun i =>
      let u := vs.getD i 99
      let v := vs.getD (Nat.mod (Nat.add i 1) 6) 99
      let ei := edgeIdxQ3 u v
      Nat.blt ei 12 && es.contains ei
    okLen && distinct && edgesOk

theorem cert_zeroCompactRow : checkZeroCompactRow f2CompactRows = true := by decide +kernel
theorem cert_bitsetsMatch : checkBitsetsMatch = true := by decide +kernel
theorem cert_q3IdxTbl_lo : checkQ3IdxRange q3IdxTbl cleanQ3Masks 2048 0 = true := by decide +kernel
theorem cert_q3IdxTbl_hi : checkQ3IdxRange q3IdxTbl cleanQ3Masks 2048 2048 = true := by decide +kernel
theorem cert_q3Tables :
    checkQ3TablesGo f1EmptyRows f1EdgeRows u2Table q3BaseTbl q3UbTbl q3FacesTbl 0 cleanQ3Masks = true := by
  decide +kernel
theorem cert_packedVecTbl :
    checkPackedVecTblGo polyAscTbl polyDescTbl sumBiasedTbl 0 f2CompactRows = true := by
  decide +kernel
theorem cert_f2StabInvariance :
    stabColCerts.all (fun (t, g, cp, cs) =>
      checkStabColCert f2CompactRows t g cp cs (cleanExtsByType.getD t [])) = true := by
  decide +kernel
theorem cert_q2AutStabLaw : checkQ2AutStabLaw = true := by decide +kernel
theorem cert_stabPreservesClean : checkStabPreservesClean = true := by decide +kernel
theorem cert_extIdxConsistent : checkExtIdxConsistent = true := by decide +kernel
theorem cert_cleanQ3FacesValid : checkCleanQ3FacesValid = true := by decide +kernel
theorem cert_f1InvAndDiag : checkF1InvAndDiag f1EmptyRows f1EdgeRows = true := by decide +kernel
theorem cert_q3UbGenInv : checkQ3UbGenInv = true := by decide +kernel
theorem cert_canonCoverage : checkCanonCoverFast = true := by decide +kernel
theorem cert_prunedRoots : checkPrunedRoots q3IdxTbl q3UbTbl canonQ3Masks survivingRootMasks = true := by
  decide +kernel
theorem cert_q3C6Cycles : checkQ3C6Cycles = true := by decide +kernel

theorem rootPCover_DoubleClaw : checkRootPCoverFast rootMaskDoubleClaw pListDoubleClaw = true := by decide +kernel
theorem rootHiCover_DoubleClaw : checkRootHiCoverFast rootUbDoubleClaw hiListDoubleClaw = true := by decide +kernel
theorem rootPCover_PathSix : checkRootPCoverFast rootMaskPathSix pListPathSix = true := by decide +kernel
theorem rootHiCover_PathSix : checkRootHiCoverFast rootUbPathSix hiListPathSix = true := by decide +kernel
theorem rootPCover_ClawPath : checkRootPCoverFast rootMaskClawPath pListClawPath = true := by decide +kernel
theorem rootHiCover_ClawPath : checkRootHiCoverFast rootUbClawPath hiListClawPath = true := by decide +kernel
theorem rootPCover_TwinPaths : checkRootPCoverFast rootMaskTwinPaths pListTwinPaths = true := by decide +kernel
theorem rootHiCover_TwinPaths : checkRootHiCoverFast rootUbTwinPaths hiListTwinPaths = true := by decide +kernel
theorem rootPCover_PathFive : checkRootPCoverFast rootMaskPathFive pListPathFive = true := by decide +kernel
theorem rootHiCover_PathFive : checkRootHiCoverFast rootUbPathFive hiListPathFive = true := by decide +kernel
theorem rootPCover_ClawEdge : checkRootPCoverFast rootMaskClawEdge pListClawEdge = true := by decide +kernel
theorem rootHiCover_ClawEdge : checkRootHiCoverFast rootUbClawEdge hiListClawEdge = true := by decide +kernel
theorem rootPCover_CherryEdge : checkRootPCoverFast rootMaskCherryEdge pListCherryEdge = true := by decide +kernel
theorem rootHiCover_CherryEdge : checkRootHiCoverFast rootUbCherryEdge hiListCherryEdge = true := by decide +kernel
theorem rootPCover_PathFiveEdge : checkRootPCoverFast rootMaskPathFiveEdge pListPathFiveEdge = true := by decide +kernel
theorem rootHiCover_PathFiveEdge : checkRootHiCoverFast rootUbPathFiveEdge hiListPathFiveEdge = true := by decide +kernel
theorem rootPCover_SplitPaths : checkRootPCoverFast rootMaskSplitPaths pListSplitPaths = true := by decide +kernel
theorem rootHiCover_SplitPaths : checkRootHiCoverFast rootUbSplitPaths hiListSplitPaths = true := by decide +kernel
theorem rootPCover_DoublePathThree : checkRootPCoverFast rootMaskDoublePathThree pListDoublePathThree = true := by decide +kernel
theorem rootHiCover_DoublePathThree : checkRootHiCoverFast rootUbDoublePathThree hiListDoublePathThree = true := by decide +kernel
theorem rootPCover_Claw : checkRootPCoverFast rootMaskClaw pListClaw = true := by decide +kernel
theorem rootHiCover_Claw : checkRootHiCoverFast rootUbClaw hiListClaw = true := by decide +kernel
theorem rootPCover_SkewPaths : checkRootPCoverFast rootMaskSkewPaths pListSkewPaths = true := by decide +kernel
theorem rootHiCover_SkewPaths : checkRootHiCoverFast rootUbSkewPaths hiListSkewPaths = true := by decide +kernel

end HypercubeC6Turan
