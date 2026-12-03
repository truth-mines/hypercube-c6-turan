module

/-!
# Zero-Import Pure-Kernel Kronecker Packing and Range Checkers

This module has zero `import` statements so downstream `decide +kernel` verification shards load
only Lean 4 core and keep kernel memory usage minimal.

It provides:
* `PackingSpec` and `PackedVec`: radix parameters and packed Kronecker polynomial representations
  for biased integer rows.
* `unpackEntry` and `unpackBiased`: signed and biased coordinate decoders supporting both
  lower-triangular (`len = i + 1`) and full rectangular (`len = spec.dim`) rows.
* `unpackExtract`, `unpackPad`, `unpackBuildP`, `unpackRow`: pure-`Nat` Horner unpacking from a
  compact radix-`cBase` integer into ascending and descending radix-`rBase` polynomials plus
  biased entry sum.
* `kdotBiased`, `kdotSignedParts`, `kdotSigned`: single-multiplication Kronecker dot products
  using GMP `Nat.mul`, `Nat.div`, and `Nat.mod`.
* `checkRowVs`, `checkUpperRange`, `checkListRange`: polymorphic pure-kernel range checkers for
  sharded `decide +kernel` verification.

Soundness theorems linking these definitions to exact integer inner products and PSD quadratic
forms live in `HypercubeC6Turan.KroneckerSDP.Sound`.
-/

set_option autoImplicit false

@[expose] public section

namespace HypercubeC6Turan.KroneckerSDP

/-- Parameters for compact radix-`cBase` row storage and radix-`rBase` Kronecker dot products. -/
structure PackingSpec where
  /-- Vector dimension (column count or Cholesky rank `r`). -/
  dim : Nat
  /-- Bias added to signed entries so every biased digit lies in `[0, cBase)`. -/
  bias : Nat
  /-- Compact storage radix for biased entries. -/
  cBase : Nat
  /-- Kronecker polynomial radix, chosen strictly larger than `dim * cBase * cBase`. -/
  rBase : Nat
  /-- Precomputed shift divisor `rBase ^ (dim - 1)` for extracting the middle product slot. -/
  shiftDiv : Nat

/-- A biased length-`dim` vector in ascending/descending Kronecker polynomial form. -/
structure PackedVec where
  /-- Ascending polynomial `∑ k, a_k * rBase ^ k`. -/
  polyAsc : Nat
  /-- Descending polynomial `∑ k, a_k * rBase ^ (dim - 1 - k)`. -/
  polyDesc : Nat
  /-- Sum of biased coordinates `∑ k, a_k`. -/
  sumBiased : Nat

/-- Decode the `k`-th signed integer entry from a compact row with `len` stored entries.
Entries with `len ≤ k` decode to `0`, supporting both lower-triangular (`len = i + 1`) and
rectangular (`len = spec.dim`) factors. -/
def unpackEntry (spec : PackingSpec) (compact len : Nat) (k : Fin spec.dim) : Int :=
  if k.1 < len then
    Int.ofNat ((compact / spec.cBase ^ k.1) % spec.cBase) - Int.ofNat spec.bias
  else 0

/-- Biased `Nat` coordinate `unpackEntry spec compact len k + spec.bias`, lying in `[0, cBase)`. -/
def unpackBiased (spec : PackingSpec) (compact len k : Nat) : Nat :=
  if k < len then (compact / spec.cBase ^ k) % spec.cBase else spec.bias

/-- Extract `len` base-`cBase` digits by Horner recursion into a reversed digit list,
descending radix-`rBase` polynomial accumulator, and biased-coordinate sum. -/
def unpackExtract (cBase rBase : Nat) :
    Nat → Nat → List Nat → Nat → Nat → List Nat × Nat × Nat
  | 0, _, rev, qAcc, sAcc => (rev, qAcc, sAcc)
  | rem + 1, cur, rev, qAcc, sAcc =>
    let digit := Nat.mod cur cBase
    unpackExtract cBase rBase rem (Nat.div cur cBase) (digit :: rev)
      (Nat.add (Nat.mul qAcc rBase) digit) (Nat.add sAcc digit)

/-- Pad trailing entries beyond `len` with `bias` in both descending and ascending accumulators. -/
def unpackPad (rBase bias : Nat) : Nat → Nat → Nat → Nat × Nat
  | 0, qAcc, pAcc => (qAcc, pAcc)
  | rem + 1, qAcc, pAcc =>
    unpackPad rBase bias rem (Nat.add (Nat.mul qAcc rBase) bias)
      (Nat.add (Nat.mul pAcc rBase) bias)

/-- Finish building the ascending radix-`rBase` polynomial by Horner folding the reversed digits. -/
def unpackBuildP (rBase : Nat) (pAcc : Nat) : List Nat → Nat
  | [] => pAcc
  | digit :: rest => unpackBuildP rBase (Nat.add (Nat.mul pAcc rBase) digit) rest

/-- Unpack a compact row with `len` stored entries into `PackedVec` Kronecker form.
Requires `len ≤ spec.dim` (enforced by `unpackRow_spec`, `kdotSignedParts_eq`, and `kdotSigned_eq`). -/
def unpackRow (spec : PackingSpec) (compact len : Nat) : PackedVec :=
  let cBase := spec.cBase
  let rBase := spec.rBase
  let bias := spec.bias
  let (rev, qHead, sHead) := unpackExtract cBase rBase len compact [] 0 0
  let padCount := Nat.sub spec.dim len
  let (fullQ, pPad) := unpackPad rBase bias padCount qHead 0
  let fullP := unpackBuildP rBase pPad rev
  let fullS := Nat.add sHead (Nat.mul padCount bias)
  ⟨fullP, fullQ, fullS⟩

/-- Biased Kronecker dot product `∑ k, a_k * b_k` extracted from `u.polyAsc * v.polyDesc`. -/
def kdotBiased (spec : PackingSpec) (u v : PackedVec) : Nat :=
  Nat.mod (Nat.div (Nat.mul u.polyAsc v.polyDesc) spec.shiftDiv) spec.rBase

/-- Pure-`Nat` positive/negative split `(pos, neg)` of the signed inner product `∑ k, x_k * y_k`,
satisfying `(pos : Int) - (neg : Int) = ∑ k, x_k * y_k`. -/
def kdotSignedParts (spec : PackingSpec) (u v : PackedVec) : Nat × Nat :=
  let pos := Nat.add (kdotBiased spec u v)
    (Nat.mul spec.dim (Nat.mul spec.bias spec.bias))
  let neg := Nat.mul spec.bias (Nat.add u.sumBiased v.sumBiased)
  (pos, neg)

/-- Signed integer inner product `∑ k, x_k * y_k` decoded from two `PackedVec` rows. -/
def kdotSigned (spec : PackingSpec) (u v : PackedVec) : Int :=
  let (pos, neg) := kdotSignedParts spec u v
  Int.ofNat pos - Int.ofNat neg

/-- Check `pred row other = true` for every element `other` in `rows`. -/
def checkRowVs {α : Type} (pred : α → α → Bool) (row : α) : List α → Bool
  | [] => true
  | other :: rest => if pred row other then checkRowVs pred row rest else false

/-- Check `pred row other = true` for every upper-triangular pair `(row, other)` in `rows` whose
left element satisfies `lo ≤ idxOf row < hi`, stopping early once `hi ≤ idxOf row`.
Requires `rows` to be ordered with consecutive indices `idxOf rows[m] = m` (or more generally
nondecreasing `idxOf` values; enforced by `checkUpperRange_sound`). -/
def checkUpperRange {α : Type} (idxOf : α → Nat) (pred : α → α → Bool) (lo hi : Nat) :
    List α → Bool
  | [] => true
  | row :: rest =>
    if Nat.ble hi (idxOf row) then true
    else if Nat.ble lo (idxOf row) then
      if checkRowVs pred row (row :: rest) then checkUpperRange idxOf pred lo hi rest else false
    else checkUpperRange idxOf pred lo hi rest

/-- Indexed loop backing `checkListRange`. -/
def checkListRangeGo {α : Type} (pred : α → Bool) (lo hi cur : Nat) : List α → Bool
  | [] => true
  | item :: rest =>
    if Nat.ble hi cur then true
    else if Nat.ble lo cur then
      if pred item then checkListRangeGo pred lo hi (Nat.add cur 1) rest else false
    else checkListRangeGo pred lo hi (Nat.add cur 1) rest

/-- Check `pred item = true` for every list element at index `cur` with `lo ≤ cur < hi`. -/
def checkListRange {α : Type} (pred : α → Bool) (lo hi : Nat) : List α → Bool :=
  checkListRangeGo pred lo hi 0

end HypercubeC6Turan.KroneckerSDP
