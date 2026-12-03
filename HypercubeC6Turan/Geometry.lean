module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.Perm.Basic
public import HypercubeC6Turan.CertMath
public import HypercubeC6Turan.Defs
public import HypercubeC6Turan.ZeroDensity

/-!
# Hypercube `Q₄` Graph-to-Mask Bridge, Coordinate Expansions, and `Aut(Q₄)` Invariance

Bridges abstract `SimpleGraph (QVert d)` subgraphs and `OrientedSubcube` embeddings from
`Defs.lean`/`ZeroDensity.lean` to the bitmask evaluators in `Core.lean`/`CertMath.lean`:
* Canonical vertex/edge encodings `natToVert`, `vertToNat`, `q2Mask`, `q3Mask`, `q4Mask`.
* Exact facet/face/edge subcube embeddings (`facetSubcube`, `face2Subcube4`, `edge1Subcube3`,
  `extendQ2ToQ3`, `extQ2Mask`, `f2RowOfExt`, `q1Bit`, `extQ1Mask`) with coordinate-expansion
  identities for `edgeCount`, `dirtyQ2Count4`, `q1ScoreQ3`, and `q4Q2Score`.
* Full `Aut(Q₄) = S₄ ⋉ (ℤ/2ℤ)⁴` invariance of `IsC6Free`, `dirtyQ2Count4`, and `psiQ4`.
-/

set_option autoImplicit false

@[expose] public section

namespace HypercubeC6Turan

/-! ## Vertex & Edge Mask Encodings on `QVert d` -/

/-- Decode a natural number `x < 2 ^ d` into a hypercube vertex `QVert d` (LSB = coordinate `0`). -/
def natToVert (d x : ℕ) : QVert d :=
  fun i => decide ((x / 2 ^ i.1) % 2 = 1)

/-- Encode a hypercube vertex `v : QVert d` into a natural number `< 2 ^ d`. -/
def vertToNat {d : ℕ} (v : QVert d) : ℕ :=
  ∑ i : Fin d, if v i then 2 ^ i.1 else 0

lemma vertToNat_lt {d : ℕ} (v : QVert d) : vertToNat v < 2 ^ d := by
  have h : vertToNat v = ∑ i : Fin d, (if v i then 1 else 0) * 2 ^ i.1 := by
    unfold vertToNat
    refine Finset.sum_congr rfl fun i _ => by cases v i <;> simp
  rw [h]
  exact sum_bit_mul_pow_lt d (fun i => if v i then 1 else 0) (fun i => by cases v i <;> decide)

lemma natToVert_vertToNat {d : ℕ} (v : QVert d) : natToVert d (vertToNat v) = v := by
  ext i
  have h : vertToNat v = ∑ j : Fin d, (if v j then 1 else 0) * 2 ^ j.1 := by
    unfold vertToNat
    refine Finset.sum_congr rfl fun j _ => by cases v j <;> simp
  have hb := sum_bit_mul_pow_eq_bit d (fun j => if v j then 1 else 0)
    (fun j => by cases v j <;> decide) i.1
  rw [dite_eq_left i.2, bit_eq] at hb
  unfold natToVert
  rw [h, hb]
  cases v i <;> decide

lemma vertToNat_natToVert {d x : ℕ} (hx : x < 2 ^ d) : vertToNat (natToVert d x) = x := by
  have hgo : ∀ (n y : ℕ), y < 2 ^ n →
      (∑ i : Fin n, if decide ((y / 2 ^ i.1) % 2 = 1) then 2 ^ i.1 else 0) = y := by
    intro n
    induction n with
    | zero => intro y hy; simp; omega
    | succ n ih =>
      intro y hy
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, Nat.div_one, Fin.val_succ]
      have hshift :
          (∑ i : Fin n, if decide ((y / 2 ^ (i.1 + 1)) % 2 = 1) then 2 ^ (i.1 + 1) else 0) =
          2 * ∑ i : Fin n, if decide (((y / 2) / 2 ^ i.1) % 2 = 1) then 2 ^ i.1 else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [pow_succ', ← Nat.div_div_eq_div_mul]
        split_ifs <;> ring
      rw [hshift, ih (y / 2) (by rw [pow_succ'] at hy; omega)]
      have hrem : (if decide (y % 2 = 1) = true then 1 else 0) = y % 2 := by
        by_cases h1 : y % 2 = 1
        · simp [h1]
        · simp [h1]; omega
      omega
  exact hgo d x hx

lemma natToVert_inj {d x y : ℕ} (hx : x < 2 ^ d) (hy : y < 2 ^ d)
    (h : natToVert d x = natToVert d y) : x = y := by
  have := congrArg vertToNat h
  rwa [vertToNat_natToVert hx, vertToNat_natToVert hy] at this

/-- Canonical edge list of `Q₂` (`4` edges). -/
def q2Edges : List (ℕ × ℕ) :=
  [(0, 1), (2, 3), (0, 2), (1, 3)]

/-- Canonical edge list of `Q₄` (`32` edges: axes 0, 1, 2, 3 in order). -/
def q4Edges : List (ℕ × ℕ) :=
  [(0, 1), (2, 3), (4, 5), (6, 7), (8, 9), (10, 11), (12, 13), (14, 15),
   (0, 2), (1, 3), (4, 6), (5, 7), (8, 10), (9, 11), (12, 14), (13, 15),
   (0, 4), (1, 5), (2, 6), (3, 7), (8, 12), (9, 13), (10, 14), (11, 15),
   (0, 8), (1, 9), (2, 10), (3, 11), (4, 12), (5, 13), (6, 14), (7, 15)]

/-- Bitmask of edges of `K` along an explicit vertex-pair list `es`. -/
def graphMaskOfEdges {d : ℕ} (K : SimpleGraph (QVert d)) [DecidableRel K.Adj]
    (es : List (ℕ × ℕ)) : ℕ :=
  ∑ i : Fin es.length,
    if K.Adj (natToVert d (es.getD i.1 (0, 0)).1) (natToVert d (es.getD i.1 (0, 0)).2)
    then 2 ^ i.1 else 0

lemma graphMaskOfEdges_lt {d : ℕ} (K : SimpleGraph (QVert d)) [DecidableRel K.Adj]
    (es : List (ℕ × ℕ)) : graphMaskOfEdges K es < 2 ^ es.length := by
  have h : graphMaskOfEdges K es =
      ∑ i : Fin es.length,
        (if K.Adj (natToVert d (es.getD i.1 (0, 0)).1) (natToVert d (es.getD i.1 (0, 0)).2)
         then 1 else 0) * 2 ^ i.1 := by
    unfold graphMaskOfEdges
    refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
  rw [h]
  exact sum_bit_mul_pow_lt es.length _ (fun i => by split_ifs <;> decide)

lemma bit_graphMaskOfEdges {d : ℕ} (K : SimpleGraph (QVert d)) [DecidableRel K.Adj]
    (es : List (ℕ × ℕ)) (k : ℕ) :
    bit (graphMaskOfEdges K es) k =
      if k < es.length then
        if K.Adj (natToVert d (es.getD k (0, 0)).1) (natToVert d (es.getD k (0, 0)).2)
        then 1 else 0
      else 0 := by
  have h : graphMaskOfEdges K es =
      ∑ i : Fin es.length,
        (if K.Adj (natToVert d (es.getD i.1 (0, 0)).1) (natToVert d (es.getD i.1 (0, 0)).2)
         then 1 else 0) * 2 ^ i.1 := by
    unfold graphMaskOfEdges
    refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
  rw [h, sum_bit_mul_pow_eq_bit es.length _ (fun i => by split_ifs <;> decide) k]
  split_ifs <;> rfl

/-- Canonical 4-bit `Q₂`, 12-bit `Q₃`, and 32-bit `Q₄` edge masks. -/
def q2Mask (K : SimpleGraph (QVert 2)) [DecidableRel K.Adj] : ℕ := graphMaskOfEdges K q2Edges
def q3Mask (K : SimpleGraph (QVert 3)) [DecidableRel K.Adj] : ℕ := graphMaskOfEdges K q3Edges
def q4Mask (K : SimpleGraph (QVert 4)) [DecidableRel K.Adj] : ℕ := graphMaskOfEdges K q4Edges

lemma q2Mask_lt (K : SimpleGraph (QVert 2)) [DecidableRel K.Adj] : q2Mask K < 16 :=
  graphMaskOfEdges_lt K q2Edges

lemma q3Mask_lt (K : SimpleGraph (QVert 3)) [DecidableRel K.Adj] : q3Mask K < 4096 :=
  graphMaskOfEdges_lt K q3Edges

lemma q4Mask_lt (K : SimpleGraph (QVert 4)) [DecidableRel K.Adj] : q4Mask K < 2 ^ 32 :=
  graphMaskOfEdges_lt K q4Edges

/-- Two natural numbers `< 2 ^ n` with identical bits `0..n-1` are equal. -/
lemma eq_of_bit_eq {n x y : ℕ} (hx : x < 2 ^ n) (hy : y < 2 ^ n)
    (h : ∀ k < n, bit x k = bit y k) : x = y := by
  have hx' := vertToNat_natToVert hx
  have hy' := vertToNat_natToVert hy
  rw [← hx', ← hy']
  congr 1
  ext i
  unfold natToVert
  have hbi := h i.1 i.2
  rw [bit_eq, bit_eq] at hbi
  rw [hbi]

/-! ## Canonical Subcube Embeddings inside `Q₃` and `Q₄` -/

/-- Delete axis `df` from `Fin 4` in increasing order. -/
def rem3Of4 (df : Fin 4) : Fin 3 ↪ Fin 4 :=
  ⟨fun i => if i.1 < df.1 then ⟨i.1, by omega⟩ else ⟨i.1 + 1, by omega⟩, by
    intro a b hab
    dsimp only at hab
    split_ifs at hab <;> (have := congrArg Fin.val hab; dsimp only at this; exact Fin.ext (by omega))⟩

lemma rem3Of4_val (df : Fin 4) (i : Fin 3) :
    (rem3Of4 df i).1 = if i.1 < df.1 then i.1 else i.1 + 1 := by
  change (if i.1 < df.1 then (⟨i.1, by omega⟩ : Fin 4) else ⟨i.1 + 1, by omega⟩).1 = _
  split_ifs <;> rfl

/-- The `f`-th `Q₃`-facet (`f = 2 * df + b`) of `Q₄` as an `OrientedSubcube 3 4`. -/
def facetSubcube (f : Fin 8) : OrientedSubcube 3 4 where
  dirs := rem3Of4 ⟨f.1 / 2, by omega⟩
  base := fun j => decide (j.1 = f.1 / 2 ∧ f.1 % 2 = 1)
  base_false := by
    intro i
    change decide ((rem3Of4 ⟨f.1 / 2, by omega⟩ i).1 = f.1 / 2 ∧ f.1 % 2 = 1) = false
    rw [rem3Of4_val]
    dsimp only
    split_ifs <;> simp <;> omega

/-- Check that `facetSubcube f` maps `q3Edges[k]` to `q4Edges[q4FacetEdges[f][k]]` (as unordered pairs). -/
private lemma facetSubcube_edges_match (f : Fin 8) (k : Fin 12) :
    let e3 := q3Edges.getD k.1 (0, 0)
    let u := vertToNat ((facetSubcube f).vertex (natToVert 3 e3.1))
    let v := vertToNat ((facetSubcube f).vertex (natToVert 3 e3.2))
    let e4 := q4Edges.getD ((q4FacetEdges.getD f.1 []).getD k.1 0) (0, 0)
    (u = e4.1 ∧ v = e4.2) ∨ (u = e4.2 ∧ v = e4.1) := by
  -- Note: `(facetSubcube f).vertex` uses `Classical.choose`, so compute explicitly via `base/dirs`!
  have hvert : ∀ (x : QVert 3),
      (facetSubcube f).vertex x = fun j : Fin 4 =>
        if h : j.1 = f.1 / 2 then decide (f.1 % 2 = 1)
        else if hlt : j.1 < f.1 / 2 then x ⟨j.1, by omega⟩
        else x ⟨j.1 - 1, by omega⟩ := by
    intro x
    ext j
    by_cases hj : j.1 = f.1 / 2
    · rw [dite_eq_left hj]
      rw [(facetSubcube f).vertex_other x (by
        intro i hi
        have hv := congrArg Fin.val hi
        change (rem3Of4 ⟨f.1 / 2, by omega⟩ i).1 = j.1 at hv
        rw [rem3Of4_val] at hv
        dsimp only at hv
        split_ifs at hv <;> omega)]
      simp [facetSubcube, hj]
    · rw [dite_eq_right hj]
      by_cases hlt : j.1 < f.1 / 2
      · rw [dite_eq_left hlt]
        have heq : (facetSubcube f).dirs ⟨j.1, by omega⟩ = j := by
          apply Fin.ext
          change (rem3Of4 ⟨f.1 / 2, by omega⟩ ⟨j.1, by omega⟩).1 = j.1
          rw [rem3Of4_val]; dsimp only; rw [ite_eq_left hlt]
        conv_lhs => rw [← heq]
        rw [(facetSubcube f).vertex_dirs]
      · rw [dite_eq_right hlt]
        have heq : (facetSubcube f).dirs ⟨j.1 - 1, by omega⟩ = j := by
          apply Fin.ext
          change (rem3Of4 ⟨f.1 / 2, by omega⟩ ⟨j.1 - 1, by omega⟩).1 = j.1
          rw [rem3Of4_val]; dsimp only; rw [ite_eq_right (by omega)]; omega
        conv_lhs => rw [← heq]
        rw [(facetSubcube f).vertex_dirs]
  dsimp only
  rw [hvert, hvert]
  fin_cases f <;> fin_cases k <;> decide

/-- `facetMask (q4Mask K) f` equals `q3Mask ((facetSubcube f).pullback K)` for every `f : Fin 8`. -/
theorem facetMask_q4Mask_eq (K : SimpleGraph (QVert 4)) [DecidableRel K.Adj] (f : Fin 8) :
    facetMask (q4Mask K) f = q3Mask ((facetSubcube f).pullback K) := by
  refine eq_of_bit_eq (facetMask_lt _ f) (show q3Mask ((facetSubcube f).pullback K) < 2 ^ 12 from q3Mask_lt _) fun k hk => ?_
  have hlen : (q4FacetEdges.getD f.1 []).length = 12 := by fin_cases f <;> decide
  have he4_lt : (q4FacetEdges.getD f.1 []).getD k 0 < 32 := by
    have hk' : k < 12 := hk
    generalize hf' : f = f0
    fin_cases f0 <;> interval_cases k <;> decide
  rw [facetMask, bit_extractMask, ite_eq_left (by omega), q4Mask, bit_graphMaskOfEdges,
    ite_eq_left (show _ < q4Edges.length from he4_lt), q3Mask, bit_graphMaskOfEdges,
    ite_eq_left (show k < q3Edges.length from hk)]
  have hm := facetSubcube_edges_match f ⟨k, hk⟩
  dsimp only at hm
  set e3 := q3Edges.getD k (0, 0)
  set e4 := q4Edges.getD ((q4FacetEdges.getD f.1 []).getD k 0) (0, 0)
  have hu_eq : (facetSubcube f).vertex (natToVert 3 e3.1) =
      natToVert 4 (vertToNat ((facetSubcube f).vertex (natToVert 3 e3.1))) :=
    (natToVert_vertToNat _).symm
  have hv_eq : (facetSubcube f).vertex (natToVert 3 e3.2) =
      natToVert 4 (vertToNat ((facetSubcube f).vertex (natToVert 3 e3.2))) :=
    (natToVert_vertToNat _).symm
  change (if K.Adj (natToVert 4 e4.1) (natToVert 4 e4.2) then 1 else 0) =
    if K.Adj ((facetSubcube f).vertex (natToVert 3 e3.1)) ((facetSubcube f).vertex (natToVert 3 e3.2))
    then 1 else 0
  rw [hu_eq, hv_eq]
  rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2]
    by_cases hadj : K.Adj (natToVert 4 e4.1) (natToVert 4 e4.2)
    · rw [ite_eq_left hadj, ite_eq_left (K.adj_symm hadj)]
    · rw [ite_eq_right hadj, ite_eq_right (fun h => hadj (K.adj_symm h))]

/-! ## Edge Count, `Q₂`-Extension, and `Q₁`-Extension Coordinate Identities -/

private lemma q4Edges_flip_match :
    ∀ i : Fin 32,
      vertToNat (flipCoord (natToVert 4 (q4Edges.getD i.1 (0, 0)).1) ⟨i.1 / 8, by omega⟩) =
        (q4Edges.getD i.1 (0, 0)).2 ∧
      (q4Edges.getD i.1 (0, 0)).2 < 16 := by
  decide

private lemma q4Edges_dir_fst_inj :
    ∀ a b : Fin 32,
      a.1 / 8 = b.1 / 8 →
      (q4Edges.getD a.1 (0, 0)).1 = (q4Edges.getD b.1 (0, 0)).1 →
      a = b := by
  decide

lemma ite_adj_symm {V : Type*} (G : SimpleGraph V) (a b : V)
    [Decidable (G.Adj a b)] [Decidable (G.Adj b a)] :
    (if G.Adj a b then (1 : ℕ) else 0) = if G.Adj b a then 1 else 0 := by
  by_cases h : G.Adj a b
  · rw [ite_eq_left h, ite_eq_left (G.adj_symm h)]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (G.adj_symm h'))]

/-- Exact edge count of `K ≤ hypercubeGraph 4` equals `popcountN 32 (q4Mask K)`. -/
theorem popcount_q4Mask_eq_edgeCount {K : SimpleGraph (QVert 4)} [DecidableRel K.Adj]
    (hK : K ≤ hypercubeGraph 4) :
    popcountN 32 (q4Mask K) = edgeCount K := by
  rw [edgeCount_eq_card_oriented1 hK, popcountN_eq_sum_bit]
  -- Bijection between `Fin 32` and `OrientedSubcube 1 4`: edge `i = (u, v)` has `u = base`, `v = flip u dir`
  let edgeToSub1 : Fin 32 → OrientedSubcube 1 4 := fun i =>
    let e := q4Edges.getD i.1 (0, 0)
    let dir : Fin 4 := ⟨i.1 / 8, by omega⟩
    { dirs := ⟨fun _ => dir, fun a b _ => Subsingleton.elim a b⟩
      base := natToVert 4 e.1
      base_false := fun _ => by
        change natToVert 4 (q4Edges.getD i.1 (0, 0)).1 ⟨i.1 / 8, _⟩ = false
        have h : ∀ j : Fin 32, natToVert 4 (q4Edges.getD j.1 (0, 0)).1 ⟨j.1 / 8, by omega⟩ = false := by decide
        exact h i }
  have hflip : ∀ i : Fin 32,
      flipCoord (edgeToSub1 i).base ((edgeToSub1 i).dirs 0) =
        natToVert 4 (q4Edges.getD i.1 (0, 0)).2 := by
    intro i
    apply (natToVert_vertToNat _).symm.trans
    change natToVert 4 (vertToNat (flipCoord (natToVert 4 (q4Edges.getD i.1 (0, 0)).1) ⟨i.1 / 8, by omega⟩)) = _
    rw [(q4Edges_flip_match i).1]
  have hinj : Function.Injective edgeToSub1 := by
    intro a b hab
    have hd : (edgeToSub1 a).dirs 0 = (edgeToSub1 b).dirs 0 := congrArg (fun E => E.dirs 0) hab
    have hb : (edgeToSub1 a).base = (edgeToSub1 b).base := congrArg OrientedSubcube.base hab
    have hbv : vertToNat (edgeToSub1 a).base = vertToNat (edgeToSub1 b).base := congrArg vertToNat hb
    have hlt16 : ∀ j : Fin 32, (q4Edges.getD j.1 (0, 0)).1 < 16 := by decide
    have h1 : a.1 / 8 = b.1 / 8 := congrArg Fin.val hd
    have h2 : (q4Edges.getD a.1 (0, 0)).1 = (q4Edges.getD b.1 (0, 0)).1 := by
      have ha : vertToNat (edgeToSub1 a).base = (q4Edges.getD a.1 (0, 0)).1 :=
        vertToNat_natToVert (hlt16 a)
      have hbb : vertToNat (edgeToSub1 b).base = (q4Edges.getD b.1 (0, 0)).1 :=
        vertToNat_natToVert (hlt16 b)
      rw [← ha, ← hbb, hbv]
    exact q4Edges_dir_fst_inj a b h1 h2
  have hcard : Fintype.card (OrientedSubcube 1 4) = 32 := by
    rw [card_orientedSubcube]; decide
  have hbij : Function.Bijective edgeToSub1 :=
    (Fintype.bijective_iff_injective_and_card edgeToSub1).mpr ⟨hinj, by rw [Fintype.card_fin, hcard]⟩
  let eqv : Fin 32 ≃ OrientedSubcube 1 4 := Equiv.ofBijective edgeToSub1 hbij
  rw [Finset.card_filter]
  refine Fintype.sum_equiv eqv _ _ fun i => ?_
  rw [q4Mask, bit_graphMaskOfEdges, ite_eq_left (show i.1 < q4Edges.length from i.2)]
  dsimp only [eqv]
  rw [Equiv.ofBijective_apply, hflip i]

/-- Summing `popcountN 12` over the 8 facets of `Q₄` counts every edge of `Q₄` exactly 3 times. -/
theorem sum_facet_popcount_eq_three (m4 : ℕ) :
    ∑ f : Fin 8, popcountN 12 (facetMask m4 f) = 3 * popcountN 32 m4 := by
  have hmult : ∀ e : Fin 32,
      (∑ f : Fin 8, if e.1 ∈ q4FacetEdges.getD f.1 [] then (1 : ℕ) else 0) = 3 := by
    intro e
    fin_cases e <;> decide
  have hnodup : ∀ f : Fin 8, (q4FacetEdges.getD f.1 []).Nodup := by
    intro f; fin_cases f <;> decide
  have hlen : ∀ f : Fin 8, (q4FacetEdges.getD f.1 []).length = 12 := by
    intro f; fin_cases f <;> decide
  have hlt32 : ∀ f : Fin 8, ∀ k : Fin 12, (q4FacetEdges.getD f.1 []).getD k.1 0 < 32 := by
    intro f k; fin_cases f <;> fin_cases k <;> decide
  have hfacet_sum' : ∀ f : Fin 8,
      popcountN 12 (facetMask m4 f) =
        ∑ e : Fin 32, if e.1 ∈ q4FacetEdges.getD f.1 [] then bit m4 e.1 else 0 := by
    intro f
    set xs := q4FacetEdges.getD f.1 []
    have hxs_len : xs.length = 12 := hlen f
    have hxs_nd : xs.Nodup := hnodup f
    rw [popcountN_eq_sum_bit, ← Finset.sum_filter]
    refine Finset.sum_bij (fun k _ => ⟨xs.getD k.1 0, hlt32 f k⟩) ?_ ?_ ?_ ?_
    · intro k _
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      dsimp only
      have hk : k.1 < xs.length := by rw [hxs_len]; exact k.2
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
      exact List.getElem_mem hk
    · intro a _ b _ hab
      have hval : xs.getD a.1 0 = xs.getD b.1 0 := congrArg Fin.val hab
      have ha : a.1 < xs.length := by rw [hxs_len]; exact a.2
      have hb : b.1 < xs.length := by rw [hxs_len]; exact b.2
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha, Option.getD_some,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb, Option.getD_some] at hval
      exact Fin.ext ((List.Nodup.getElem_inj_iff hxs_nd).mp hval)
    · intro e he
      rw [Finset.mem_filter] at he
      obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp he.2
      refine ⟨⟨i, hxs_len ▸ hi⟩, Finset.mem_univ _, Fin.ext ?_⟩
      dsimp only
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      exact hget
    · intro k _
      unfold facetMask
      rw [bit_extractMask, ite_eq_left (by rw [hxs_len]; exact k.2)]
  simp_rw [hfacet_sum']
  rw [Finset.sum_comm, popcountN_eq_sum_bit, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  have h1 : (∑ f : Fin 8, if e.1 ∈ q4FacetEdges.getD f.1 [] then bit m4 e.1 else 0) =
      (∑ f : Fin 8, if e.1 ∈ q4FacetEdges.getD f.1 [] then (1 : ℕ) else 0) * bit m4 e.1 := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun f _ => by split_ifs <;> simp
  rw [h1, hmult e]

/-! ## `Q₂ → Q₃` Extension Mask and `Q₁ → Q₂` Extension Mask in Arbitrary `Qₙ` -/

/-- Extend an oriented `Q₂` subcube `E2` in `Qₙ` along direction `c` into a `Q₃` vertex map
(`x 2 = false` gives `E2`, `x 2 = true` flips coordinate `c`). -/
noncomputable def extendQ2ToQ3 {n : ℕ} (E2 : OrientedSubcube 2 n) (c : Fin n) (x : QVert 3) :
    QVert n :=
  let v := E2.vertex (fun i => x ⟨i.1, by omega⟩)
  if x 2 then flipCoord v c else v

/-- The 8-bit `Q₂ → Q₃` extension mask of `G` on oriented `Q₂` subcube `E2` along direction `c`. -/
noncomputable def extQ2Mask {n : ℕ} (G : SimpleGraph (QVert n)) [DecidableRel G.Adj]
    (E2 : OrientedSubcube 2 n) (c : Fin n) : ℕ :=
  ∑ k : Fin 8,
    let e := q3Edges.getD (extInQ3.getD k.1 0) (0, 0)
    if G.Adj (extendQ2ToQ3 E2 c (natToVert 3 e.1)) (extendQ2ToQ3 E2 c (natToVert 3 e.2))
    then 2 ^ k.1 else 0

lemma extQ2Mask_lt {n : ℕ} (G : SimpleGraph (QVert n)) [DecidableRel G.Adj]
    (E2 : OrientedSubcube 2 n) (c : Fin n) : extQ2Mask G E2 c < 256 := by
  have h : extQ2Mask G E2 c =
      ∑ k : Fin 8,
        (let e := q3Edges.getD (extInQ3.getD k.1 0) (0, 0)
         if G.Adj (extendQ2ToQ3 E2 c (natToVert 3 e.1)) (extendQ2ToQ3 E2 c (natToVert 3 e.2))
         then 1 else 0) * 2 ^ k.1 := by
    unfold extQ2Mask
    refine Finset.sum_congr rfl fun k _ => by dsimp only; split_ifs <;> simp
  rw [h]
  exact sum_bit_mul_pow_lt 8 _ (fun k => by dsimp only; split_ifs <;> decide)

lemma bit_extQ2Mask {n : ℕ} (G : SimpleGraph (QVert n)) [DecidableRel G.Adj]
    (E2 : OrientedSubcube 2 n) (c : Fin n) (k : Fin 8) :
    let e := q3Edges.getD (extInQ3.getD k.1 0) (0, 0)
    bit (extQ2Mask G E2 c) k.1 =
      if G.Adj (extendQ2ToQ3 E2 c (natToVert 3 e.1)) (extendQ2ToQ3 E2 c (natToVert 3 e.2))
      then 1 else 0 := by
  have h : extQ2Mask G E2 c =
      ∑ i : Fin 8,
        (let e := q3Edges.getD (extInQ3.getD i.1 0) (0, 0)
         if G.Adj (extendQ2ToQ3 E2 c (natToVert 3 e.1)) (extendQ2ToQ3 E2 c (natToVert 3 e.2))
         then 1 else 0) * 2 ^ i.1 := by
    unfold extQ2Mask
    refine Finset.sum_congr rfl fun i _ => by dsimp only; split_ifs <;> simp
  rw [h, sum_bit_mul_pow_eq_bit 8 _ (fun i => by dsimp only; split_ifs <;> decide) k.1, dite_eq_left k.2]

/-- Global `F₂` row index for extending `E2 : OrientedSubcube 2 n` in direction `c`. -/
noncomputable def f2RowOfExt {n : ℕ} (G : SimpleGraph (QVert n)) [DecidableRel G.Adj]
    (E2 : OrientedSubcube 2 n) (c : Fin n) : ℕ :=
  f2GlobalIdx (q2Mask (E2.pullback G)) (extQ2Mask G E2 c)

lemma f2RowOfExt_lt {n : ℕ} (G : SimpleGraph (QVert n)) [DecidableRel G.Adj]
    (E2 : OrientedSubcube 2 n) (c : Fin n) : f2RowOfExt G E2 c < GLOBAL_ROW_COUNT :=
  f2GlobalIdx_lt (q2Mask (E2.pullback G)) (extQ2Mask G E2 c) (q2Mask_lt _)

/-- Base bit (`0` or `1`) of an oriented `Q₁` subcube `E1` in `G`. -/
def q1Bit {n : ℕ} (G : SimpleGraph (QVert n)) [DecidableRel G.Adj]
    (E1 : OrientedSubcube 1 n) : ℕ :=
  if G.Adj E1.base (flipCoord E1.base (E1.dirs 0)) then 1 else 0

lemma q1Bit_lt {n : ℕ} (G : SimpleGraph (QVert n)) [DecidableRel G.Adj]
    (E1 : OrientedSubcube 1 n) : q1Bit G E1 < 2 := by
  unfold q1Bit; split_ifs <;> decide

/-- The 3-bit `Q₁ → Q₂` extension mask of `G` on oriented `Q₁` subcube `E1` along direction `c`. -/
def extQ1Mask {n : ℕ} (G : SimpleGraph (QVert n)) [DecidableRel G.Adj]
    (E1 : OrientedSubcube 1 n) (c : Fin n) : ℕ :=
  let u := E1.base
  let v := flipCoord u (E1.dirs 0)
  (if G.Adj u (flipCoord u c) then 1 else 0) +
  (if G.Adj v (flipCoord v c) then 2 else 0) +
  (if G.Adj (flipCoord u c) (flipCoord v c) then 4 else 0)

lemma extQ1Mask_lt {n : ℕ} (G : SimpleGraph (QVert n)) [DecidableRel G.Adj]
    (E1 : OrientedSubcube 1 n) (c : Fin n) : extQ1Mask G E1 c < 8 := by
  unfold extQ1Mask; dsimp only; split_ifs <;> omega

/-! ## Exact `Q₂`-Face and `Q₁`-Pair Coordinate Identities on `Q₄` and `Q₃` -/

/-- The 6 pairs `(d1, d2)` with `d1 < d2` in `Fin 4`, matching `pairings24` order. -/
def fixedAxisPairs4 : List (Fin 4 × Fin 4) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

/-- The remaining two active axes `(r0, r1)` (`r0 < r1`) complementary to `fixedAxisPairs4[k]`. -/
def activeAxisPairs4 : List (Fin 4 × Fin 4) :=
  [(2, 3), (1, 3), (1, 2), (0, 3), (0, 2), (0, 1)]

private lemma activeAxisPairs4_ne_fin (idx : Fin 24) :
    (activeAxisPairs4.getD (idx.1 / 4) (2, 3)).1 ≠ (activeAxisPairs4.getD (idx.1 / 4) (2, 3)).2 := by
  revert idx; decide

lemma face2Subcube4_base_false_aux :
    ∀ (idx : Fin 24) (i : Fin 2),
      let pairIdx := idx.1 / 4
      let b1 := decide ((idx.1 / 2) % 2 = 1)
      let b2 := decide (idx.1 % 2 = 1)
      let fx := fixedAxisPairs4.getD pairIdx (0, 1)
      let ac := activeAxisPairs4.getD pairIdx (2, 3)
      let j := if i.1 = 0 then ac.1 else ac.2
      (if j = fx.1 then b1 else if j = fx.2 then b2 else false) = false := by
  decide

/-- The `idx`-th canonically oriented `Q₂`-face of `Q₄` (`idx : Fin 24`, matching `pairings24`). -/
def face2Subcube4 (idx : Fin 24) : OrientedSubcube 2 4 :=
  let pairIdx := idx.1 / 4
  let b1 := decide ((idx.1 / 2) % 2 = 1)
  let b2 := decide (idx.1 % 2 = 1)
  let fx := fixedAxisPairs4.getD pairIdx (0, 1)
  let ac := activeAxisPairs4.getD pairIdx (2, 3)
  { dirs := ⟨fun i => if i.1 = 0 then ac.1 else ac.2, by
      intro a b hab
      have hne := activeAxisPairs4_ne_fin idx
      fin_cases a <;> fin_cases b
      · rfl
      · exact absurd hab hne
      · exact absurd hab.symm hne
      · rfl⟩
    base := fun j => if j = fx.1 then b1 else if j = fx.2 then b2 else false
    base_false := fun i => face2Subcube4_base_false_aux idx i }

/-- The two perpendicular directions `(d1, d2)` (`d1 < d2`) of `face2Subcube4 idx`. -/
def face2FixedDirs (idx : Fin 24) : Fin 4 × Fin 4 :=
  fixedAxisPairs4.getD (idx.1 / 4) (0, 1)

/-- Explicit vertex formula for `face2Subcube4 idx` (avoids `Classical.choose` in `decide`). -/
def face2Vertex4 (idx : Fin 24) (x : QVert 2) : QVert 4 :=
  let pairIdx := idx.1 / 4
  let b1 := decide ((idx.1 / 2) % 2 = 1)
  let b2 := decide (idx.1 % 2 = 1)
  let fx := fixedAxisPairs4.getD pairIdx (0, 1)
  let ac := activeAxisPairs4.getD pairIdx (2, 3)
  fun j => if j = ac.1 then x 0 else if j = ac.2 then x 1 else if j = fx.1 then b1 else b2

lemma face2Subcube4_vertex_eq (idx : Fin 24) (x : QVert 2) :
    (face2Subcube4 idx).vertex x = face2Vertex4 idx x := by
  ext j
  have hdisj :
      let ac := activeAxisPairs4.getD (idx.1 / 4) (2, 3)
      let fx := fixedAxisPairs4.getD (idx.1 / 4) (0, 1)
      ac.1 ≠ ac.2 ∧ fx.1 ≠ ac.1 ∧ fx.1 ≠ ac.2 ∧ fx.2 ≠ ac.1 ∧ fx.2 ≠ ac.2 ∧ fx.1 ≠ fx.2 := by
    revert idx; decide
  have hcov : j = (face2Subcube4 idx).dirs 0 ∨ j = (face2Subcube4 idx).dirs 1 ∨
      j = (face2FixedDirs idx).1 ∨ j = (face2FixedDirs idx).2 := by
    revert idx j; decide
  have hd0 : (face2Subcube4 idx).dirs 0 = (activeAxisPairs4.getD (idx.1 / 4) (2, 3)).1 := rfl
  have hd1 : (face2Subcube4 idx).dirs 1 = (activeAxisPairs4.getD (idx.1 / 4) (2, 3)).2 := rfl
  dsimp only at hdisj
  rcases hcov with rfl | rfl | rfl | rfl
  · rw [(face2Subcube4 idx).vertex_dirs, hd0]
    dsimp only [face2Vertex4]
    simp only [↓reduceIte]
  · rw [(face2Subcube4 idx).vertex_dirs, hd1]
    dsimp only [face2Vertex4]
    simp only [hdisj.1.symm, ↓reduceIte]
  · rw [(face2Subcube4 idx).vertex_other x (by
      intro i; fin_cases i
      · exact hdisj.2.1.symm
      · exact hdisj.2.2.1.symm)]
    dsimp only [face2Vertex4, face2Subcube4, face2FixedDirs]
    simp only [hdisj.2.1, hdisj.2.2.1, ↓reduceIte]
  · rw [(face2Subcube4 idx).vertex_other x (by
      intro i; fin_cases i
      · exact hdisj.2.2.2.1.symm
      · exact hdisj.2.2.2.2.1.symm)]
    dsimp only [face2Vertex4, face2Subcube4, face2FixedDirs]
    simp only [hdisj.2.2.2.1, hdisj.2.2.2.2.1, hdisj.2.2.2.2.2.symm, ↓reduceIte]

/-- Explicit `extendQ2ToQ3` vertex formula for `face2Subcube4 idx`. -/
private def face2ExtVertex4 (idx : Fin 24) (c : Fin 4) (x : QVert 3) : QVert 4 :=
  let v := face2Vertex4 idx (fun i => x ⟨i.1, by omega⟩)
  if x 2 then flipCoord v c else v

private lemma extendQ2ToQ3_face2_eq (idx : Fin 24) (c : Fin 4) (x : QVert 3) :
    extendQ2ToQ3 (face2Subcube4 idx) c x = face2ExtVertex4 idx c x := by
  simp [extendQ2ToQ3, face2ExtVertex4, face2Subcube4_vertex_eq]

/-- Check `q2Mask` and `extQ2Mask` on `face2Subcube4 idx` match `pairings24[idx]` bit-for-bit. -/
lemma pairings24_face2_q2_match (idx : Fin 24) (k : Fin 4) :
    let p := pairings24.getD idx.1 (0, 0, 0, 0)
    let e2 := q2Edges.getD k.1 (0, 0)
    let u := vertToNat (face2Vertex4 idx (natToVert 2 e2.1))
    let v := vertToNat (face2Vertex4 idx (natToVert 2 e2.2))
    let eA_idx := (q4FacetEdges.getD (p.1 % 8) []).getD ((q3FaceExtEdges.getD (p.2.1 % 6) ([], [])).1.getD k.1 0) 0
    let eB_idx := (q4FacetEdges.getD (p.2.2.1 % 8) []).getD ((q3FaceExtEdges.getD (p.2.2.2 % 6) ([], [])).1.getD k.1 0) 0
    let eA := q4Edges.getD eA_idx (0, 0)
    eA_idx = eB_idx ∧ ((u = eA.1 ∧ v = eA.2) ∨ (u = eA.2 ∧ v = eA.1)) := by
  fin_cases idx <;> fin_cases k <;> decide

private lemma pairings24_face2_extA_match (idx : Fin 24) (k : Fin 8) :
    let p := pairings24.getD idx.1 (0, 0, 0, 0)
    let e3 := q3Edges.getD (extInQ3.getD k.1 0) (0, 0)
    let u := vertToNat (face2ExtVertex4 idx (face2FixedDirs idx).2 (natToVert 3 e3.1))
    let v := vertToNat (face2ExtVertex4 idx (face2FixedDirs idx).2 (natToVert 3 e3.2))
    let eA_idx := (q4FacetEdges.getD (p.1 % 8) []).getD ((q3FaceExtEdges.getD (p.2.1 % 6) ([], [])).2.getD k.1 0) 0
    let eA := q4Edges.getD eA_idx (0, 0)
    (u = eA.1 ∧ v = eA.2) ∨ (u = eA.2 ∧ v = eA.1) := by
  fin_cases idx <;> fin_cases k <;> decide

private lemma pairings24_face2_extB_match (idx : Fin 24) (k : Fin 8) :
    let p := pairings24.getD idx.1 (0, 0, 0, 0)
    let e3 := q3Edges.getD (extInQ3.getD k.1 0) (0, 0)
    let u := vertToNat (face2ExtVertex4 idx (face2FixedDirs idx).1 (natToVert 3 e3.1))
    let v := vertToNat (face2ExtVertex4 idx (face2FixedDirs idx).1 (natToVert 3 e3.2))
    let eB_idx := (q4FacetEdges.getD (p.2.2.1 % 8) []).getD ((q3FaceExtEdges.getD (p.2.2.2 % 6) ([], [])).2.getD k.1 0) 0
    let eB := q4Edges.getD eB_idx (0, 0)
    (u = eB.1 ∧ v = eB.2) ∨ (u = eB.2 ∧ v = eB.1) := by
  fin_cases idx <;> fin_cases k <;> decide

/-- Exact coordinate expansion of `q4Q2Score (q4Mask K)` in terms of `face2Subcube4` and `f2RowOfExt`. -/
theorem q4Q2Score_eq_sum_face2 (K : SimpleGraph (QVert 4)) [DecidableRel K.Adj] :
    q4Q2Score (q4Mask K) =
      ∑ idx : Fin 24,
        M2 (f2RowOfExt K (face2Subcube4 idx) (face2FixedDirs idx).2)
           (f2RowOfExt K (face2Subcube4 idx) (face2FixedDirs idx).1) := by
  unfold q4Q2Score
  refine Finset.sum_congr rfl fun idx _ => ?_
  dsimp only
  set p := pairings24.getD idx.1 (0, 0, 0, 0)
  set fa : Fin 8 := ⟨p.1 % 8, Nat.mod_lt _ (by decide)⟩
  set lfa : Fin 6 := ⟨p.2.1 % 6, Nat.mod_lt _ (by decide)⟩
  set fb : Fin 8 := ⟨p.2.2.1 % 8, Nat.mod_lt _ (by decide)⟩
  set lfb : Fin 6 := ⟨p.2.2.2 % 6, Nat.mod_lt _ (by decide)⟩
  -- Show base Q2 masks match
  have hm2A : extractMask (facetMask (q4Mask K) fa) (q3FaceExtEdges.getD lfa.1 ([], [])).1 =
      q2Mask ((face2Subcube4 idx).pullback K) := by
    have hlen4 : (q3FaceExtEdges.getD lfa.1 ([], [])).1.length = 4 := by
      have : ∀ l : Fin 6, (q3FaceExtEdges.getD l.1 ([], [])).1.length = 4 := fun l => by
        fin_cases l <;> decide
      exact this lfa
    refine eq_of_bit_eq (by rw [← hlen4]; exact extractMask_lt _ _)
      (show q2Mask ((face2Subcube4 idx).pullback K) < 2 ^ 4 from q2Mask_lt _) fun k hk => ?_
    have hlen12 : (q4FacetEdges.getD fa.1 []).length = 12 := by
      have : ∀ f : Fin 8, (q4FacetEdges.getD f.1 []).length = 12 := fun f => by fin_cases f <;> decide
      exact this fa
    have hk12 : (q3FaceExtEdges.getD lfa.1 ([], [])).1.getD k 0 < 12 := by
      have : ∀ (l : Fin 6) (j : Fin 4), (q3FaceExtEdges.getD l.1 ([], [])).1.getD j.1 0 < 12 :=
        fun l j => by fin_cases l <;> fin_cases j <;> decide
      exact this lfa ⟨k, hk⟩
    have he32 : (q4FacetEdges.getD fa.1 []).getD ((q3FaceExtEdges.getD lfa.1 ([], [])).1.getD k 0) 0 < 32 := by
      have : ∀ (f : Fin 8) (j : Fin 12), (q4FacetEdges.getD f.1 []).getD j.1 0 < 32 :=
        fun f j => by fin_cases f <;> fin_cases j <;> decide
      exact this fa ⟨_, hk12⟩
    rw [bit_extractMask, ite_eq_left (by omega), facetMask, bit_extractMask, ite_eq_left (by omega),
      q4Mask, bit_graphMaskOfEdges, ite_eq_left (show _ < q4Edges.length from he32),
      q2Mask, bit_graphMaskOfEdges, ite_eq_left (show k < q2Edges.length from hk)]
    have hm := (pairings24_face2_q2_match idx ⟨k, hk⟩).2
    dsimp only at hm
    change (if K.Adj _ _ then 1 else 0) =
      if K.Adj ((face2Subcube4 idx).vertex (natToVert 2 (q2Edges.getD k (0, 0)).1))
               ((face2Subcube4 idx).vertex (natToVert 2 (q2Edges.getD k (0, 0)).2)) then 1 else 0
    rw [face2Subcube4_vertex_eq, face2Subcube4_vertex_eq]
    have hu := natToVert_vertToNat (face2Vertex4 idx (natToVert 2 (q2Edges.getD k (0, 0)).1))
    have hv := natToVert_vertToNat (face2Vertex4 idx (natToVert 2 (q2Edges.getD k (0, 0)).2))
    rw [← hu, ← hv]
    rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2]; exact ite_adj_symm K _ _
  have hm2B : extractMask (facetMask (q4Mask K) fb) (q3FaceExtEdges.getD lfb.1 ([], [])).1 =
      q2Mask ((face2Subcube4 idx).pullback K) := by
    rw [← hm2A]
    have hlen4A : (q3FaceExtEdges.getD lfa.1 ([], [])).1.length = 4 := by
      have : ∀ l : Fin 6, (q3FaceExtEdges.getD l.1 ([], [])).1.length = 4 := fun l => by fin_cases l <;> decide
      exact this lfa
    have hlen4B : (q3FaceExtEdges.getD lfb.1 ([], [])).1.length = 4 := by
      have : ∀ l : Fin 6, (q3FaceExtEdges.getD l.1 ([], [])).1.length = 4 := fun l => by fin_cases l <;> decide
      exact this lfb
    refine eq_of_bit_eq (show extractMask (facetMask (q4Mask K) fb) (q3FaceExtEdges.getD lfb.1 ([], [])).1 < 2 ^ 4 by
        rw [← hlen4B]; exact extractMask_lt _ _)
      (show extractMask (facetMask (q4Mask K) fa) (q3FaceExtEdges.getD lfa.1 ([], [])).1 < 2 ^ 4 by
        rw [← hlen4A]; exact extractMask_lt _ _) fun k hk => ?_
    have hlen12A : (q4FacetEdges.getD fa.1 []).length = 12 := by
      have : ∀ f : Fin 8, (q4FacetEdges.getD f.1 []).length = 12 := fun f => by fin_cases f <;> decide
      exact this fa
    have hlen12B : (q4FacetEdges.getD fb.1 []).length = 12 := by
      have : ∀ f : Fin 8, (q4FacetEdges.getD f.1 []).length = 12 := fun f => by fin_cases f <;> decide
      exact this fb
    have hk12A : (q3FaceExtEdges.getD lfa.1 ([], [])).1.getD k 0 < 12 := by
      have : ∀ (l : Fin 6) (j : Fin 4), (q3FaceExtEdges.getD l.1 ([], [])).1.getD j.1 0 < 12 :=
        fun l j => by fin_cases l <;> fin_cases j <;> decide
      exact this lfa ⟨k, hk⟩
    have hk12B : (q3FaceExtEdges.getD lfb.1 ([], [])).1.getD k 0 < 12 := by
      have : ∀ (l : Fin 6) (j : Fin 4), (q3FaceExtEdges.getD l.1 ([], [])).1.getD j.1 0 < 12 :=
        fun l j => by fin_cases l <;> fin_cases j <;> decide
      exact this lfb ⟨k, hk⟩
    rw [bit_extractMask, ite_eq_left (by omega), facetMask, bit_extractMask, ite_eq_left (by omega),
      bit_extractMask, ite_eq_left (by omega), facetMask, bit_extractMask, ite_eq_left (by omega)]
    have heq := (pairings24_face2_q2_match idx ⟨k, hk⟩).1
    dsimp only at heq
    rw [heq]
  -- Show extension masks match
  have hemA : extractMask (facetMask (q4Mask K) fa) (q3FaceExtEdges.getD lfa.1 ([], [])).2 =
      extQ2Mask K (face2Subcube4 idx) (face2FixedDirs idx).2 := by
    have hlen8 : (q3FaceExtEdges.getD lfa.1 ([], [])).2.length = 8 := by
      have : ∀ l : Fin 6, (q3FaceExtEdges.getD l.1 ([], [])).2.length = 8 := fun l => by fin_cases l <;> decide
      exact this lfa
    refine eq_of_bit_eq (by rw [← hlen8]; exact extractMask_lt _ _)
      (show extQ2Mask K (face2Subcube4 idx) (face2FixedDirs idx).2 < 2 ^ 8 from extQ2Mask_lt _ _ _) fun k hk => ?_
    have hlen12 : (q4FacetEdges.getD fa.1 []).length = 12 := by
      have : ∀ f : Fin 8, (q4FacetEdges.getD f.1 []).length = 12 := fun f => by fin_cases f <;> decide
      exact this fa
    have hk12 : (q3FaceExtEdges.getD lfa.1 ([], [])).2.getD k 0 < 12 := by
      have : ∀ (l : Fin 6) (j : Fin 8), (q3FaceExtEdges.getD l.1 ([], [])).2.getD j.1 0 < 12 :=
        fun l j => by fin_cases l <;> fin_cases j <;> decide
      exact this lfa ⟨k, hk⟩
    have he32 : (q4FacetEdges.getD fa.1 []).getD ((q3FaceExtEdges.getD lfa.1 ([], [])).2.getD k 0) 0 < 32 := by
      have : ∀ (f : Fin 8) (j : Fin 12), (q4FacetEdges.getD f.1 []).getD j.1 0 < 32 :=
        fun f j => by fin_cases f <;> fin_cases j <;> decide
      exact this fa ⟨_, hk12⟩
    rw [bit_extractMask, ite_eq_left (by omega), facetMask, bit_extractMask, ite_eq_left (by omega),
      q4Mask, bit_graphMaskOfEdges, ite_eq_left (show _ < q4Edges.length from he32),
      bit_extQ2Mask K (face2Subcube4 idx) _ ⟨k, hk⟩,
      extendQ2ToQ3_face2_eq, extendQ2ToQ3_face2_eq]
    have hm := pairings24_face2_extA_match idx ⟨k, hk⟩
    dsimp only at hm
    have hu := natToVert_vertToNat (face2ExtVertex4 idx (face2FixedDirs idx).2
      (natToVert 3 (q3Edges.getD (extInQ3.getD k 0) (0, 0)).1))
    have hv := natToVert_vertToNat (face2ExtVertex4 idx (face2FixedDirs idx).2
      (natToVert 3 (q3Edges.getD (extInQ3.getD k 0) (0, 0)).2))
    dsimp only
    rw [← hu, ← hv]
    rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2]; exact ite_adj_symm K _ _
  have hemB : extractMask (facetMask (q4Mask K) fb) (q3FaceExtEdges.getD lfb.1 ([], [])).2 =
      extQ2Mask K (face2Subcube4 idx) (face2FixedDirs idx).1 := by
    have hlen8 : (q3FaceExtEdges.getD lfb.1 ([], [])).2.length = 8 := by
      have : ∀ l : Fin 6, (q3FaceExtEdges.getD l.1 ([], [])).2.length = 8 := fun l => by fin_cases l <;> decide
      exact this lfb
    refine eq_of_bit_eq (by rw [← hlen8]; exact extractMask_lt _ _)
      (show extQ2Mask K (face2Subcube4 idx) (face2FixedDirs idx).1 < 2 ^ 8 from extQ2Mask_lt _ _ _) fun k hk => ?_
    have hlen12 : (q4FacetEdges.getD fb.1 []).length = 12 := by
      have : ∀ f : Fin 8, (q4FacetEdges.getD f.1 []).length = 12 := fun f => by fin_cases f <;> decide
      exact this fb
    have hk12 : (q3FaceExtEdges.getD lfb.1 ([], [])).2.getD k 0 < 12 := by
      have : ∀ (l : Fin 6) (j : Fin 8), (q3FaceExtEdges.getD l.1 ([], [])).2.getD j.1 0 < 12 :=
        fun l j => by fin_cases l <;> fin_cases j <;> decide
      exact this lfb ⟨k, hk⟩
    have he32 : (q4FacetEdges.getD fb.1 []).getD ((q3FaceExtEdges.getD lfb.1 ([], [])).2.getD k 0) 0 < 32 := by
      have : ∀ (f : Fin 8) (j : Fin 12), (q4FacetEdges.getD f.1 []).getD j.1 0 < 32 :=
        fun f j => by fin_cases f <;> fin_cases j <;> decide
      exact this fb ⟨_, hk12⟩
    rw [bit_extractMask, ite_eq_left (by omega), facetMask, bit_extractMask, ite_eq_left (by omega),
      q4Mask, bit_graphMaskOfEdges, ite_eq_left (show _ < q4Edges.length from he32),
      bit_extQ2Mask K (face2Subcube4 idx) _ ⟨k, hk⟩,
      extendQ2ToQ3_face2_eq, extendQ2ToQ3_face2_eq]
    have hm := pairings24_face2_extB_match idx ⟨k, hk⟩
    dsimp only at hm
    have hu := natToVert_vertToNat (face2ExtVertex4 idx (face2FixedDirs idx).1
      (natToVert 3 (q3Edges.getD (extInQ3.getD k 0) (0, 0)).1))
    have hv := natToVert_vertToNat (face2ExtVertex4 idx (face2FixedDirs idx).1
      (natToVert 3 (q3Edges.getD (extInQ3.getD k 0) (0, 0)).2))
    dsimp only
    rw [← hu, ← hv]
    rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2]; exact ite_adj_symm K _ _
  unfold faceGidx f2RowOfExt
  dsimp only
  rw [hm2A, hm2B, hemA, hemB]

/-- Dirty `Q₂`-face count of `K` on `Q₄` across the 24 unoriented `Q₂`-faces `face2Subcube4`. -/
def dirtyQ2Count4 (K : SimpleGraph (QVert 4)) [DecidableRel K.Adj] : ℕ :=
  (Finset.univ.filter fun idx : Fin 24 => 3 ≤ q2EdgeCount K (face2Subcube4 idx)).card

/-- The `idx`-th oriented `Q₁` edge of `Q₃` (`idx : Fin 12`, matching `q3Q1Pairs`). -/
def edge1Subcube3 (idx : Fin 12) : OrientedSubcube 1 3 where
  dirs := ⟨fun _ => ⟨idx.1 / 4, by omega⟩, fun a b _ => Subsingleton.elim a b⟩
  base := natToVert 3 (q3Edges.getD idx.1 (0, 0)).1
  base_false := fun _ => by
    change natToVert 3 (q3Edges.getD idx.1 (0, 0)).1 ⟨idx.1 / 4, _⟩ = false
    fin_cases idx <;> decide

/-- The two perpendicular directions `(r0, r1)` (`r0 < r1`) of `edge1Subcube3 idx` in `Q₃`. -/
def edge1OtherDirs3 (idx : Fin 12) : Fin 3 × Fin 3 :=
  if idx.1 / 4 = 0 then (1, 2) else if idx.1 / 4 = 1 then (0, 2) else (0, 1)

private lemma q3Q1Pairs_match (idx : Fin 12) :
    let item := q3Q1Pairs.getD idx.1 (0, [], [])
    let E1 := edge1Subcube3 idx
    let u := E1.base
    let v := flipCoord u (E1.dirs 0)
    let dirs := edge1OtherDirs3 idx
    let e0 := q3Edges.getD item.1 (0, 0)
    let eA0 := q3Edges.getD (item.2.1.getD 0 0) (0, 0)
    let eA1 := q3Edges.getD (item.2.1.getD 1 0) (0, 0)
    let eA2 := q3Edges.getD (item.2.1.getD 2 0) (0, 0)
    let eB0 := q3Edges.getD (item.2.2.getD 0 0) (0, 0)
    let eB1 := q3Edges.getD (item.2.2.getD 1 0) (0, 0)
    let eB2 := q3Edges.getD (item.2.2.getD 2 0) (0, 0)
    let uA := flipCoord u dirs.1
    let vA := flipCoord v dirs.1
    let uB := flipCoord u dirs.2
    let vB := flipCoord v dirs.2
    ((vertToNat u = e0.1 ∧ vertToNat v = e0.2) ∨ (vertToNat u = e0.2 ∧ vertToNat v = e0.1)) ∧
    ((vertToNat u = eA0.1 ∧ vertToNat uA = eA0.2) ∨ (vertToNat u = eA0.2 ∧ vertToNat uA = eA0.1)) ∧
    ((vertToNat v = eA1.1 ∧ vertToNat vA = eA1.2) ∨ (vertToNat v = eA1.2 ∧ vertToNat vA = eA1.1)) ∧
    ((vertToNat uA = eA2.1 ∧ vertToNat vA = eA2.2) ∨ (vertToNat uA = eA2.2 ∧ vertToNat vA = eA2.1)) ∧
    ((vertToNat u = eB0.1 ∧ vertToNat uB = eB0.2) ∨ (vertToNat u = eB0.2 ∧ vertToNat uB = eB0.1)) ∧
    ((vertToNat v = eB1.1 ∧ vertToNat vB = eB1.2) ∨ (vertToNat v = eB1.2 ∧ vertToNat vB = eB1.1)) ∧
    ((vertToNat uB = eB2.1 ∧ vertToNat vB = eB2.2) ∨ (vertToNat uB = eB2.2 ∧ vertToNat vB = eB2.1)) ∧
    item.1 < 12 ∧ item.2.1.length = 3 ∧ item.2.2.length = 3 ∧
    (∀ k < 3, item.2.1.getD k 0 < 12) ∧ (∀ k < 3, item.2.2.getD k 0 < 12) := by
  fin_cases idx <;> decide

private lemma adj_iff_of_vertToNat_pair {d : ℕ} (K : SimpleGraph (QVert d))
    {a b : QVert d} {x y : ℕ}
    (h : (vertToNat a = x ∧ vertToNat b = y) ∨ (vertToNat a = y ∧ vertToNat b = x)) :
    K.Adj a b ↔ K.Adj (natToVert d x) (natToVert d y) := by
  rw [← natToVert_vertToNat a, ← natToVert_vertToNat b]
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Iff.rfl
  · exact ⟨fun h1 => K.adj_symm h1, fun h1 => K.adj_symm h1⟩

/-- Exact coordinate expansion of `q1ScoreQ3 (q3Mask K3)` in terms of `edge1Subcube3`. -/
theorem q1ScoreQ3_eq_sum_edge1 (K3 : SimpleGraph (QVert 3)) [DecidableRel K3.Adj] :
    q1ScoreQ3 f1EmptyRows f1EdgeRows (q3Mask K3) =
      ∑ idx : Fin 12,
        M1 (q1Bit K3 (edge1Subcube3 idx))
           (extQ1Mask K3 (edge1Subcube3 idx) (edge1OtherDirs3 idx).1)
           (extQ1Mask K3 (edge1Subcube3 idx) (edge1OtherDirs3 idx).2) := by
  have hgo : q1ScoreQ3 f1EmptyRows f1EdgeRows (q3Mask K3) =
      ∑ idx : Fin 12,
        let item := q3Q1Pairs.getD idx.1 (0, [], [])
        M1 (bit (q3Mask K3) item.1)
           (extractMask (q3Mask K3) item.2.1)
           (extractMask (q3Mask K3) item.2.2) := by
    simp only [q1ScoreQ3, q1ScoreQ3Go, q3Q1Pairs, M1, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    rfl
  rw [hgo]
  refine Finset.sum_congr rfl fun idx _ => ?_
  have hm := q3Q1Pairs_match idx
  rcases hm with ⟨h0, hA0, hA1, hA2, hB0, hB1, hB2, hi12, hlenA, hlenB, hAlt, hBlt⟩
  set item := q3Q1Pairs.getD idx.1 (0, [], [])
  have hbit0 : bit (q3Mask K3) item.1 = q1Bit K3 (edge1Subcube3 idx) := by
    rw [q3Mask, bit_graphMaskOfEdges, ite_eq_left (show item.1 < q3Edges.length from hi12), q1Bit]
    have hiff := adj_iff_of_vertToNat_pair K3 h0
    by_cases h : K3.Adj (edge1Subcube3 idx).base (flipCoord (edge1Subcube3 idx).base ((edge1Subcube3 idx).dirs 0))
    · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (hiff.mpr h'))]
  have hextA : extractMask (q3Mask K3) item.2.1 =
      extQ1Mask K3 (edge1Subcube3 idx) (edge1OtherDirs3 idx).1 := by
    rw [extractMask_eq_sum]
    have hsum3 : ∑ k : Fin item.2.1.length, bit (q3Mask K3) (item.2.1.getD k.1 0) * 2 ^ k.1 =
        bit (q3Mask K3) (item.2.1.getD 0 0) +
        2 * bit (q3Mask K3) (item.2.1.getD 1 0) +
        4 * bit (q3Mask K3) (item.2.1.getD 2 0) := by
      have heq := Fintype.sum_equiv (finCongr hlenA)
        (fun k : Fin item.2.1.length => bit (q3Mask K3) (item.2.1.getD k.1 0) * 2 ^ k.1)
        (fun k : Fin 3 => bit (q3Mask K3) (item.2.1.getD k.1 0) * 2 ^ k.1)
        (fun k => rfl)
      rw [heq, Fin.sum_univ_three]
      dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two]
      ring
    rw [hsum3, q3Mask, bit_graphMaskOfEdges, ite_eq_left (show _ < q3Edges.length from hAlt 0 (by decide)),
      bit_graphMaskOfEdges, ite_eq_left (show _ < q3Edges.length from hAlt 1 (by decide)),
      bit_graphMaskOfEdges, ite_eq_left (show _ < q3Edges.length from hAlt 2 (by decide))]
    unfold extQ1Mask; dsimp only
    have hi0 := adj_iff_of_vertToNat_pair K3 hA0
    have hi1 := adj_iff_of_vertToNat_pair K3 hA1
    have hi2 := adj_iff_of_vertToNat_pair K3 hA2
    simp only [← hi0, ← hi1, ← hi2]
    split_ifs <;> omega
  have hextB : extractMask (q3Mask K3) item.2.2 =
      extQ1Mask K3 (edge1Subcube3 idx) (edge1OtherDirs3 idx).2 := by
    rw [extractMask_eq_sum]
    have hsum3 : ∑ k : Fin item.2.2.length, bit (q3Mask K3) (item.2.2.getD k.1 0) * 2 ^ k.1 =
        bit (q3Mask K3) (item.2.2.getD 0 0) +
        2 * bit (q3Mask K3) (item.2.2.getD 1 0) +
        4 * bit (q3Mask K3) (item.2.2.getD 2 0) := by
      have heq := Fintype.sum_equiv (finCongr hlenB)
        (fun k : Fin item.2.2.length => bit (q3Mask K3) (item.2.2.getD k.1 0) * 2 ^ k.1)
        (fun k : Fin 3 => bit (q3Mask K3) (item.2.2.getD k.1 0) * 2 ^ k.1)
        (fun k => rfl)
      rw [heq, Fin.sum_univ_three]
      dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two]
      ring
    rw [hsum3, q3Mask, bit_graphMaskOfEdges, ite_eq_left (show _ < q3Edges.length from hBlt 0 (by decide)),
      bit_graphMaskOfEdges, ite_eq_left (show _ < q3Edges.length from hBlt 1 (by decide)),
      bit_graphMaskOfEdges, ite_eq_left (show _ < q3Edges.length from hBlt 2 (by decide))]
    unfold extQ1Mask; dsimp only
    have hi0 := adj_iff_of_vertToNat_pair K3 hB0
    have hi1 := adj_iff_of_vertToNat_pair K3 hB1
    have hi2 := adj_iff_of_vertToNat_pair K3 hB2
    simp only [← hi0, ← hi1, ← hi2]
    split_ifs <;> omega
  dsimp only
  rw [hbit0, hextA, hextB]

/-! ## `Aut(Q_d)` Action and Full `Aut(Q₄)` Invariance of `psiQ4` -/

/-- Automorphism group of `Q_d`: coordinate permutation `π` together with coordinate flip vector `flip`. -/
@[ext]
structure AutQ (d : ℕ) where
  perm : Equiv.Perm (Fin d)
  flip : QVert d

/-- Apply `g : AutQ d` to a vertex `v : QVert d`: `(g.apply v) i = xor (v (g.perm i)) (g.flip i)`. -/
def AutQ.apply {d : ℕ} (g : AutQ d) (v : QVert d) : QVert d :=
  fun i => xor (v (g.perm i)) (g.flip i)

/-- Inverse automorphism of `g : AutQ d`. -/
def AutQ.inv {d : ℕ} (g : AutQ d) : AutQ d where
  perm := g.perm.symm
  flip := fun i => g.flip (g.perm.symm i)

lemma AutQ.apply_inv_apply {d : ℕ} (g : AutQ d) (v : QVert d) :
    g.inv.apply (g.apply v) = v := by
  ext i
  simp only [AutQ.apply, AutQ.inv, Equiv.apply_symm_apply]
  cases v i <;> cases g.flip (g.perm.symm i) <;> rfl

lemma AutQ.apply_apply_inv {d : ℕ} (g : AutQ d) (v : QVert d) :
    g.apply (g.inv.apply v) = v := by
  ext i
  simp only [AutQ.apply, AutQ.inv, Equiv.symm_apply_apply]
  cases v i <;> cases g.flip i <;> rfl

def AutQ.equiv {d : ℕ} (g : AutQ d) : QVert d ≃ QVert d where
  toFun := g.apply
  invFun := g.inv.apply
  left_inv := g.apply_inv_apply
  right_inv := g.apply_apply_inv

lemma AutQ.apply_flipCoord {d : ℕ} (g : AutQ d) (v : QVert d) (i : Fin d) :
    g.apply (flipCoord v i) = flipCoord (g.apply v) (g.perm.symm i) := by
  ext j
  by_cases h : j = g.perm.symm i
  · subst h
    simp only [AutQ.apply, flipCoord_apply_self, Equiv.apply_symm_apply]
    cases v i <;> cases g.flip (g.perm.symm i) <;> rfl
  · have hne : g.perm j ≠ i := fun heq => h (by rw [← heq, Equiv.symm_apply_apply])
    simp only [AutQ.apply, flipCoord_apply_ne _ h, flipCoord_apply_ne _ hne]

/-- Pullback of a graph `K` on `Q_d` along `g : AutQ d`. -/
def AutQ.comap {d : ℕ} (g : AutQ d) (K : SimpleGraph (QVert d)) : SimpleGraph (QVert d) where
  Adj u v := K.Adj (g.apply u) (g.apply v)
  symm := ⟨fun _ _ h => K.adj_symm h⟩
  loopless := ⟨fun _ h => K.loopless.irrefl _ h⟩

instance AutQ.comap_decidableRel {d : ℕ} (g : AutQ d) (K : SimpleGraph (QVert d))
    [DecidableRel K.Adj] : DecidableRel (g.comap K).Adj :=
  fun u v => inferInstanceAs (Decidable (K.Adj (g.apply u) (g.apply v)))

lemma AutQ.comap_isC6Free {d : ℕ} (g : AutQ d) {K : SimpleGraph (QVert d)}
    (hK : IsC6Free K) : IsC6Free (g.comap K) := by
  refine ⟨?_, ?_⟩
  · intro u v hxy
    rcases hK.1 hxy with ⟨i, hi⟩
    refine ⟨g.perm i, g.equiv.injective ?_⟩
    change g.apply v = g.apply (flipCoord u (g.perm i))
    rw [g.apply_flipCoord, Equiv.symm_apply_apply, hi]
  · rintro ⟨f, hf⟩
    exact hK.2 ⟨f.trans g.equiv.toEmbedding, fun k => hf k⟩

lemma AutQ.comap_edgeCount {d : ℕ} (g : AutQ d) (K : SimpleGraph (QVert d)) [DecidableRel K.Adj] :
    edgeCount (g.comap K) = edgeCount K := by
  unfold edgeCount
  refine Finset.card_bij (fun e _ => Sym2.map g.equiv e) ?_ ?_ ?_
  · intro e he
    rw [SimpleGraph.mem_edgeFinset] at he ⊢
    induction e using Sym2.ind with
    | _ u v => simpa [AutQ.comap, AutQ.equiv] using he
  · intro e1 _ e2 _ heq
    exact Sym2.map.injective g.equiv.injective heq
  · intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    refine ⟨Sym2.map g.equiv.symm e, ?_, ?_⟩
    · rw [SimpleGraph.mem_edgeFinset]
      induction e using Sym2.ind with
      | _ u v => simpa [AutQ.comap, AutQ.equiv, AutQ.apply_apply_inv] using he
    · induction e using Sym2.ind with
      | _ u v => simp

/-- Action of `g : AutQ d` on `OrientedSubcube k d`: maps `dirs` via `g.perm.symm` and resets
the active coordinates of `g.apply E.base` to `false`. -/
def AutQ.actSubcube {k d : ℕ} (g : AutQ d) (E : OrientedSubcube k d) : OrientedSubcube k d where
  dirs := E.dirs.trans g.perm.symm.toEmbedding
  base := fun j => if j ∈ Set.range (E.dirs.trans g.perm.symm.toEmbedding) then false else g.apply E.base j
  base_false := fun i => by simp

lemma AutQ.actSubcube_inv_act {k d : ℕ} (g : AutQ d) (E : OrientedSubcube k d) :
    g.inv.actSubcube (g.actSubcube E) = E := by
  refine OrientedSubcube.ext ?_ ?_
  · ext i; simp [AutQ.actSubcube, AutQ.inv]
  · ext j
    dsimp only [AutQ.actSubcube, AutQ.inv]
    by_cases hj : j ∈ Set.range E.dirs
    · rcases hj with ⟨i, rfl⟩
      have hmem : E.dirs i ∈ Set.range ((E.dirs.trans g.perm.symm.toEmbedding).trans g.perm.symm.symm.toEmbedding) :=
        ⟨i, by simp⟩
      rw [ite_eq_left hmem, E.base_false i]
    · have hmem1 : j ∉ Set.range ((E.dirs.trans g.perm.symm.toEmbedding).trans g.perm.symm.symm.toEmbedding) := by
        rintro ⟨i, hi⟩; simp at hi; exact hj ⟨i, hi⟩
      rw [ite_eq_right hmem1]
      have hmem2 : g.perm.symm j ∉ Set.range (E.dirs.trans g.perm.symm.toEmbedding) := by
        rintro ⟨i, hi⟩; simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding] at hi
        exact hj ⟨i, g.perm.symm.injective hi⟩
      simp only [AutQ.apply, ite_eq_right hmem2, Equiv.apply_symm_apply]
      cases E.base j <;> cases g.flip (g.perm.symm j) <;> rfl

def AutQ.actSubcubeEquiv {k d : ℕ} (g : AutQ d) : OrientedSubcube k d ≃ OrientedSubcube k d where
  toFun := g.actSubcube
  invFun := g.inv.actSubcube
  left_inv := g.actSubcube_inv_act
  right_inv := fun E => by
    have h := g.inv.actSubcube_inv_act E
    have hinv2 : g.inv.inv = g := by
      cases g with | mk p fl =>
      unfold AutQ.inv; congr 1
      ext i; simp
    rwa [hinv2] at h

/-- Key equivariance identity: `g.apply (E.vertex x)` equals `(g.actSubcube E).vertex` at `x`
flipped on coordinates `i` where `g.flip (g.perm.symm (E.dirs i)) = true`. -/
lemma AutQ.apply_vertex_eq {k d : ℕ} (g : AutQ d) (E : OrientedSubcube k d) (x : QVert k) :
    g.apply (E.vertex x) =
      (g.actSubcube E).vertex (fun i => xor (x i) (g.flip (g.perm.symm (E.dirs i)))) := by
  ext j
  by_cases h : ∃ i : Fin k, g.perm.symm (E.dirs i) = j
  · rcases h with ⟨i, rfl⟩
    have hd : (g.actSubcube E).dirs i = g.perm.symm (E.dirs i) := rfl
    conv_rhs => rw [← hd]
    rw [(g.actSubcube E).vertex_dirs]
    simp only [AutQ.apply, Equiv.apply_symm_apply, E.vertex_dirs]
  · push Not at h
    have hnot_act : ∀ i : Fin k, (g.actSubcube E).dirs i ≠ j := h
    rw [(g.actSubcube E).vertex_other _ hnot_act]
    have hnot_range : j ∉ Set.range (E.dirs.trans g.perm.symm.toEmbedding) := by
      rintro ⟨i, hi⟩; exact h i hi
    dsimp only [AutQ.actSubcube]
    rw [ite_eq_right hnot_range]
    have hnot_E : ∀ i : Fin k, E.dirs i ≠ g.perm j := fun i hi =>
      h i (by rw [hi, Equiv.symm_apply_apply])
    simp only [AutQ.apply, E.vertex_other x hnot_E]

/-! ### `Aut(Q₂)` Flip Action Index and `f2RowOfExt` Equivariance -/

/-- Index `∈ Fin 8` inside `q2AutEdgePerms` / `q2ExtPerms` for a `Q₂` flip `(f0, f1)` (no axis swap). -/
def q2FlipIdx (f0 f1 : Bool) : Fin 8 :=
  match f0, f1 with
  | false, false => ⟨0, by decide⟩
  | true, false => ⟨2, by decide⟩
  | false, true => ⟨4, by decide⟩
  | true, true => ⟨6, by decide⟩

/-- Index `∈ Fin 8` for pure axis swap `(0 ↔ 1)` with no flips (`[2, 3, 0, 1]`). -/
def q2SwapIdx : Fin 8 := ⟨1, by decide⟩

private lemma q2Flip_edge_match (f0 f1 : Bool) (k : Fin 4) :
    let h := q2FlipIdx f0 f1
    let e := q2Edges.getD k.1 (0, 0)
    let fl : QVert 2 → QVert 2 := fun x i => xor (x i) (if i.1 = 0 then f0 else f1)
    let u := vertToNat (fl (natToVert 2 e.1))
    let v := vertToNat (fl (natToVert 2 e.2))
    let e' := q2Edges.getD ((q2AutEdgePerms.getD h.1 []).getD k.1 0) (0, 0)
    (u = e'.1 ∧ v = e'.2) ∨ (u = e'.2 ∧ v = e'.1) := by
  cases f0 <;> cases f1 <;> fin_cases k <;> decide

private lemma q2Flip_ext_match (f0 f1 : Bool) (k : Fin 8) :
    let h := q2FlipIdx f0 f1
    let e := q3Edges.getD (extInQ3.getD k.1 0) (0, 0)
    let fl : QVert 3 → QVert 3 := fun x i =>
      if i.1 = 0 then xor (x 0) f0 else if i.1 = 1 then xor (x 1) f1 else x 2
    let u := vertToNat (fl (natToVert 3 e.1))
    let v := vertToNat (fl (natToVert 3 e.2))
    let e' := q3Edges.getD (extInQ3.getD ((q2ExtPerms.getD h.1 []).getD k.1 0) 0) (0, 0)
    (u = e'.1 ∧ v = e'.2) ∨ (u = e'.2 ∧ v = e'.1) := by
  cases f0 <;> cases f1 <;> fin_cases k <;> decide

private lemma q2Swap_edge_match (k : Fin 4) :
    let e := q2Edges.getD k.1 (0, 0)
    let sw : QVert 2 → QVert 2 := fun x i => x ⟨1 - i.1, by omega⟩
    let u := vertToNat (sw (natToVert 2 e.1))
    let v := vertToNat (sw (natToVert 2 e.2))
    let e' := q2Edges.getD ((q2AutEdgePerms.getD q2SwapIdx.1 []).getD k.1 0) (0, 0)
    (u = e'.1 ∧ v = e'.2) ∨ (u = e'.2 ∧ v = e'.1) := by
  fin_cases k <;> decide

private lemma q2Swap_ext_match (k : Fin 8) :
    let e := q3Edges.getD (extInQ3.getD k.1 0) (0, 0)
    let sw : QVert 3 → QVert 3 := fun x i =>
      if i.1 = 0 then x 1 else if i.1 = 1 then x 0 else x 2
    let u := vertToNat (sw (natToVert 3 e.1))
    let v := vertToNat (sw (natToVert 3 e.2))
    let e' := q3Edges.getD (extInQ3.getD ((q2ExtPerms.getD q2SwapIdx.1 []).getD k.1 0) 0) (0, 0)
    (u = e'.1 ∧ v = e'.2) ∨ (u = e'.2 ∧ v = e'.1) := by
  fin_cases k <;> decide

/-- `M2` on `(E2, c1, c2)` is invariant under swapping the two axes of `E2`. -/
def swapOrientedQ2 {n : ℕ} (E2 : OrientedSubcube 2 n) : OrientedSubcube 2 n where
  dirs := ⟨fun i => E2.dirs ⟨1 - i.1, by omega⟩, fun a b hab => by
    have := E2.dirs.injective hab; fin_cases a <;> fin_cases b <;> simp_all⟩
  base := E2.base
  base_false := fun i => E2.base_false ⟨1 - i.1, by omega⟩

lemma swapOrientedQ2_vertex {n : ℕ} (E2 : OrientedSubcube 2 n) (x : QVert 2) :
    (swapOrientedQ2 E2).vertex x = E2.vertex (fun i => x ⟨1 - i.1, by omega⟩) := by
  ext j
  by_cases h : ∃ i : Fin 2, E2.dirs i = j
  · rcases h with ⟨i, rfl⟩
    have hd : (swapOrientedQ2 E2).dirs ⟨1 - i.1, by omega⟩ = E2.dirs i := by
      fin_cases i <;> rfl
    conv_lhs => rw [← hd]
    rw [(swapOrientedQ2 E2).vertex_dirs, E2.vertex_dirs]
  · push Not at h
    rw [(swapOrientedQ2 E2).vertex_other _ (fun i => h ⟨1 - i.1, by omega⟩), E2.vertex_other _ h]
    rfl

private lemma q2FlipIdx_edge_perm (f0 f1 : Bool) :
    (q2AutEdgePerms.getD (q2FlipIdx f0 f1).1 []).length = 4 ∧
    ∀ k < 4, k ∈ q2AutEdgePerms.getD (q2FlipIdx f0 f1).1 [] := by
  cases f0 <;> cases f1 <;> decide

private lemma q2FlipIdx_ext_perm (f0 f1 : Bool) :
    (q2ExtPerms.getD (q2FlipIdx f0 f1).1 []).length = 8 ∧
    ∀ k < 8, k ∈ q2ExtPerms.getD (q2FlipIdx f0 f1).1 [] := by
  cases f0 <;> cases f1 <;> decide

private lemma popcount4_q2FlipIdx (f0 f1 : Bool) (m : Fin 16) :
    popcountN 4 (q2Perm (q2FlipIdx f0 f1).1 m.1) = popcountN 4 m.1 := by
  revert f0 f1 m; decide

lemma M2_f2RowOfExt_swap {n : ℕ} (G : SimpleGraph (QVert n)) [DecidableRel G.Adj]
    (E2 : OrientedSubcube 2 n) (c1 c2 : Fin n) :
    M2 (f2RowOfExt G (swapOrientedQ2 E2) c1) (f2RowOfExt G (swapOrientedQ2 E2) c2) =
      M2 (f2RowOfExt G E2 c1) (f2RowOfExt G E2 c2) := by
  have hp2 : (q2AutEdgePerms.getD q2SwapIdx.1 []).length = 4 ∧
      ∀ k < 4, k ∈ q2AutEdgePerms.getD q2SwapIdx.1 [] := by decide
  have hpe : (q2ExtPerms.getD q2SwapIdx.1 []).length = 8 ∧
      ∀ k < 8, k ∈ q2ExtPerms.getD q2SwapIdx.1 [] := by decide
  have hm2 : q2Perm q2SwapIdx.1 (q2Mask ((swapOrientedQ2 E2).pullback G)) = q2Mask (E2.pullback G) := by
    refine eq_of_bit_eq (permMask_perm_spec hp2.1 hp2.2 _).1
      (show q2Mask (E2.pullback G) < 2 ^ 4 from q2Mask_lt _) fun j hj => ?_
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp (hp2.2 j hj)
    have hk4 : k < 4 := hp2.1 ▸ hk
    have hkd : (q2AutEdgePerms.getD q2SwapIdx.1 []).getD k 0 = j := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]; exact hget
    rw [← hkd]
    unfold q2Perm
    rw [(permMask_perm_spec hp2.1 hp2.2 _).2 ⟨k, hk4⟩, q2Mask, bit_graphMaskOfEdges,
      ite_eq_left (show (⟨k, hk4⟩ : Fin 4).1 < q2Edges.length from hk4),
      q2Mask, bit_graphMaskOfEdges,
      ite_eq_left (show (q2AutEdgePerms.getD q2SwapIdx.1 []).getD k 0 < q2Edges.length from by change _ < 4; omega)]
    have hm := q2Swap_edge_match ⟨k, hk4⟩
    dsimp only at hm
    change (if G.Adj ((swapOrientedQ2 E2).vertex _) ((swapOrientedQ2 E2).vertex _) then 1 else 0) =
      if G.Adj (E2.vertex _) (E2.vertex _) then 1 else 0
    rw [swapOrientedQ2_vertex, swapOrientedQ2_vertex]
    have hu := natToVert_vertToNat (fun i : Fin 2 => natToVert 2 (q2Edges.getD k (0, 0)).1 ⟨1 - i.1, by omega⟩)
    have hv := natToVert_vertToNat (fun i : Fin 2 => natToVert 2 (q2Edges.getD k (0, 0)).2 ⟨1 - i.1, by omega⟩)
    rw [← hu, ← hv]
    rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2]; exact ite_adj_symm G _ _
  have hext : ∀ c : Fin n, extPerm q2SwapIdx.1 (extQ2Mask G (swapOrientedQ2 E2) c) = extQ2Mask G E2 c := by
    intro c
    refine eq_of_bit_eq (permMask_perm_spec hpe.1 hpe.2 _).1
      (show extQ2Mask G E2 c < 2 ^ 8 from extQ2Mask_lt _ _ _) fun j hj => ?_
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp (hpe.2 j hj)
    have hk8 : k < 8 := hpe.1 ▸ hk
    have hkd : (q2ExtPerms.getD q2SwapIdx.1 []).getD k 0 = j := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]; exact hget
    rw [← hkd]
    unfold extPerm
    rw [(permMask_perm_spec hpe.1 hpe.2 _).2 ⟨k, hk8⟩,
      bit_extQ2Mask G (swapOrientedQ2 E2) c ⟨k, hk8⟩,
      bit_extQ2Mask G E2 c ⟨_, by omega⟩]
    have hm := q2Swap_ext_match ⟨k, hk8⟩
    dsimp only at hm
    have hsw : ∀ x : QVert 3, extendQ2ToQ3 (swapOrientedQ2 E2) c x =
        extendQ2ToQ3 E2 c (fun i => if i.1 = 0 then x 1 else if i.1 = 1 then x 0 else x 2) := by
      intro x
      unfold extendQ2ToQ3
      dsimp only
      rw [swapOrientedQ2_vertex]
      have harg : (fun i : Fin 2 => x ⟨(⟨1 - i.1, by omega⟩ : Fin 2).1, by omega⟩) =
          (fun i : Fin 2 => if i.1 = 0 then x 1 else if i.1 = 1 then x 0 else x 2) := by
        ext i; fin_cases i <;> rfl
      rw [harg]
      by_cases hx2 : x 2 = true
      · simp only [hx2, Fin.val_two, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte]
      · simp only [hx2, Fin.val_two, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, Bool.false_eq_true, ↓reduceIte]
    rw [hsw, hsw]
    have hu := natToVert_vertToNat (fun i : Fin 3 =>
      if i.1 = 0 then natToVert 3 (q3Edges.getD (extInQ3.getD k 0) (0, 0)).1 1
      else if i.1 = 1 then natToVert 3 (q3Edges.getD (extInQ3.getD k 0) (0, 0)).1 0
      else natToVert 3 (q3Edges.getD (extInQ3.getD k 0) (0, 0)).1 2)
    have hv := natToVert_vertToNat (fun i : Fin 3 =>
      if i.1 = 0 then natToVert 3 (q3Edges.getD (extInQ3.getD k 0) (0, 0)).2 1
      else if i.1 = 1 then natToVert 3 (q3Edges.getD (extInQ3.getD k 0) (0, 0)).2 0
      else natToVert 3 (q3Edges.getD (extInQ3.getD k 0) (0, 0)).2 2)
    rw [← hu, ← hv]
    rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2]; exact ite_adj_symm G _ _
  unfold f2RowOfExt
  rw [← hm2, ← hext c1, ← hext c2]
  exact (M2_autQ2_inv (q2Mask_lt _) (by decide : q2SwapIdx.1 < 8)).symm

/-- `M2` on `(E2, c1, c2)` transforms equivariantly under `g : AutQ d` via `g.actSubcube`. -/
lemma M2_f2RowOfExt_comap {d : ℕ} (g : AutQ d) (K : SimpleGraph (QVert d)) [DecidableRel K.Adj]
    (E2 : OrientedSubcube 2 d) (c1 c2 : Fin d) :
    M2 (f2RowOfExt (g.comap K) E2 c1) (f2RowOfExt (g.comap K) E2 c2) =
      M2 (f2RowOfExt K (g.actSubcube E2) (g.perm.symm c1))
         (f2RowOfExt K (g.actSubcube E2) (g.perm.symm c2)) := by
  set f0 := g.flip (g.perm.symm (E2.dirs 0))
  set f1 := g.flip (g.perm.symm (E2.dirs 1))
  set h := q2FlipIdx f0 f1
  have hp2 := q2FlipIdx_edge_perm f0 f1
  have hpe := q2FlipIdx_ext_perm f0 f1
  have hm2 : q2Perm h.1 (q2Mask (E2.pullback (g.comap K))) = q2Mask ((g.actSubcube E2).pullback K) := by
    refine eq_of_bit_eq (permMask_perm_spec hp2.1 hp2.2 _).1
      (show q2Mask ((g.actSubcube E2).pullback K) < 2 ^ 4 from q2Mask_lt _) fun j hj => ?_
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp (hp2.2 j hj)
    have hk4 : k < 4 := hp2.1 ▸ hk
    have hkd : (q2AutEdgePerms.getD h.1 []).getD k 0 = j := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]; exact hget
    rw [← hkd]
    unfold q2Perm
    rw [(permMask_perm_spec hp2.1 hp2.2 _).2 ⟨k, hk4⟩, q2Mask, bit_graphMaskOfEdges,
      ite_eq_left (show (⟨k, hk4⟩ : Fin 4).1 < q2Edges.length from hk4),
      q2Mask, bit_graphMaskOfEdges,
      ite_eq_left (show (q2AutEdgePerms.getD h.1 []).getD k 0 < q2Edges.length from by change _ < 4; omega)]
    have hm := q2Flip_edge_match f0 f1 ⟨k, hk4⟩
    dsimp only at hm
    change (if K.Adj (g.apply (E2.vertex _)) (g.apply (E2.vertex _)) then 1 else 0) =
      if K.Adj ((g.actSubcube E2).vertex _) ((g.actSubcube E2).vertex _) then 1 else 0
    rw [g.apply_vertex_eq, g.apply_vertex_eq]
    have hfl : ∀ x : QVert 2,
        (fun i : Fin 2 => xor (x i) (g.flip (g.perm.symm (E2.dirs i)))) =
        (fun i : Fin 2 => xor (x i) (if i.1 = 0 then f0 else f1)) := fun x => by
      ext i; fin_cases i <;> rfl
    rw [hfl, hfl,
      ← natToVert_vertToNat (fun i : Fin 2 => xor (natToVert 2 (q2Edges.getD k (0, 0)).1 i) (if i.1 = 0 then f0 else f1)),
      ← natToVert_vertToNat (fun i : Fin 2 => xor (natToVert 2 (q2Edges.getD k (0, 0)).2 i) (if i.1 = 0 then f0 else f1))]
    rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2]; exact ite_adj_symm K _ _
  have hext : ∀ c : Fin d,
      extPerm h.1 (extQ2Mask (g.comap K) E2 c) = extQ2Mask K (g.actSubcube E2) (g.perm.symm c) := by
    intro c
    refine eq_of_bit_eq (permMask_perm_spec hpe.1 hpe.2 _).1
      (show extQ2Mask K (g.actSubcube E2) (g.perm.symm c) < 2 ^ 8 from extQ2Mask_lt _ _ _) fun j hj => ?_
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp (hpe.2 j hj)
    have hk8 : k < 8 := hpe.1 ▸ hk
    have hkd : (q2ExtPerms.getD h.1 []).getD k 0 = j := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]; exact hget
    rw [← hkd]
    unfold extPerm
    rw [(permMask_perm_spec hpe.1 hpe.2 _).2 ⟨k, hk8⟩,
      bit_extQ2Mask (g.comap K) E2 c ⟨k, hk8⟩,
      bit_extQ2Mask K (g.actSubcube E2) (g.perm.symm c) ⟨_, by omega⟩]
    have hm := q2Flip_ext_match f0 f1 ⟨k, hk8⟩
    dsimp only at hm
    have hfl3 : ∀ x : QVert 3,
        g.apply (extendQ2ToQ3 E2 c x) =
          extendQ2ToQ3 (g.actSubcube E2) (g.perm.symm c)
            (fun i => if i.1 = 0 then xor (x 0) f0 else if i.1 = 1 then xor (x 1) f1 else x 2) := by
      intro x
      unfold extendQ2ToQ3
      dsimp only
      have harg : (fun i : Fin 2 => xor (x ⟨i.1, by omega⟩) (g.flip (g.perm.symm (E2.dirs i)))) =
          (fun i : Fin 2 => if i.1 = 0 then xor (x 0) f0 else if i.1 = 1 then xor (x 1) f1 else x 2) := by
        ext i; fin_cases i <;> rfl
      by_cases hx2 : x 2 = true
      · simp only [hx2, Fin.val_two, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte,
          g.apply_flipCoord, g.apply_vertex_eq, harg]
      · simp only [hx2, Fin.val_two, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, Bool.false_eq_true,
          ↓reduceIte, g.apply_vertex_eq, harg]
    change (if K.Adj (g.apply (extendQ2ToQ3 E2 c _)) (g.apply (extendQ2ToQ3 E2 c _)) then 1 else 0) = _
    rw [hfl3, hfl3]
    have hu := natToVert_vertToNat (fun i : Fin 3 =>
      if i.1 = 0 then xor (natToVert 3 (q3Edges.getD (extInQ3.getD k 0) (0, 0)).1 0) f0
      else if i.1 = 1 then xor (natToVert 3 (q3Edges.getD (extInQ3.getD k 0) (0, 0)).1 1) f1
      else natToVert 3 (q3Edges.getD (extInQ3.getD k 0) (0, 0)).1 2)
    have hv := natToVert_vertToNat (fun i : Fin 3 =>
      if i.1 = 0 then xor (natToVert 3 (q3Edges.getD (extInQ3.getD k 0) (0, 0)).2 0) f0
      else if i.1 = 1 then xor (natToVert 3 (q3Edges.getD (extInQ3.getD k 0) (0, 0)).2 1) f1
      else natToVert 3 (q3Edges.getD (extInQ3.getD k 0) (0, 0)).2 2)
    rw [← hu, ← hv]
    rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2]; exact ite_adj_symm K _ _
  unfold f2RowOfExt
  rw [← hm2, ← hext c1, ← hext c2]
  exact (M2_autQ2_inv (q2Mask_lt _) h.2).symm

/-- Symmetric `OrientedSubcube 2 4` form of `2 * q4Q2Score` and full `AutQ 4` invariance. -/
def otherDirs2 (E2 : OrientedSubcube 2 4) : Fin 4 × Fin 4 :=
  let s := (List.finRange 4).filter fun d => decide (d ≠ E2.dirs 0 ∧ d ≠ E2.dirs 1)
  (s.getD 0 0, s.getD 1 1)

private lemma otherDirs2_face2 (idx : Fin 24) :
    otherDirs2 (face2Subcube4 idx) = face2FixedDirs idx ∧
    otherDirs2 (swapOrientedQ2 (face2Subcube4 idx)) = face2FixedDirs idx := by
  fin_cases idx <;> decide

private lemma fin4_two_remaining :
    ∀ (x y c d z : Fin 4),
      c ≠ x → c ≠ y → d ≠ x → d ≠ y → c ≠ d → x ≠ y →
      z ≠ x → z ≠ y → z = c ∨ z = d := by
  decide

private lemma otherDirs2_act (g : AutQ 4) (E2 : OrientedSubcube 2 4) :
    (otherDirs2 (g.actSubcube E2) = (g.perm.symm (otherDirs2 E2).1, g.perm.symm (otherDirs2 E2).2)) ∨
    (otherDirs2 (g.actSubcube E2) = (g.perm.symm (otherDirs2 E2).2, g.perm.symm (otherDirs2 E2).1)) := by
  -- Both sides are the two distinct elements of Fin 4 \ {g.perm.symm (E2.dirs 0), g.perm.symm (E2.dirs 1)}!
  have hmem : ∀ (F : OrientedSubcube 2 4),
      (otherDirs2 F).1 ≠ F.dirs 0 ∧ (otherDirs2 F).1 ≠ F.dirs 1 ∧
      (otherDirs2 F).2 ≠ F.dirs 0 ∧ (otherDirs2 F).2 ≠ F.dirs 1 ∧
      (otherDirs2 F).1 ≠ (otherDirs2 F).2 := by
    intro F
    have h01 : F.dirs 0 ≠ F.dirs 1 := fun h => by have := F.dirs.injective h; omega
    generalize hd0 : F.dirs 0 = d0 at h01 ⊢
    generalize hd1 : F.dirs 1 = d1 at h01 ⊢
    unfold otherDirs2
    rw [hd0, hd1]
    fin_cases d0 <;> fin_cases d1 <;> simp_all <;> decide
  have h1 := hmem E2
  have h2 := hmem (g.actSubcube E2)
  set a := (otherDirs2 (g.actSubcube E2)).1
  set b := (otherDirs2 (g.actSubcube E2)).2
  set c := g.perm.symm (otherDirs2 E2).1
  set d := g.perm.symm (otherDirs2 E2).2
  set x := g.perm.symm (E2.dirs 0)
  set y := g.perm.symm (E2.dirs 1)
  have hcx : c ≠ x := fun h => h1.1 (g.perm.symm.injective h)
  have hcy : c ≠ y := fun h => h1.2.1 (g.perm.symm.injective h)
  have hdx : d ≠ x := fun h => h1.2.2.1 (g.perm.symm.injective h)
  have hdy : d ≠ y := fun h => h1.2.2.2.1 (g.perm.symm.injective h)
  have hcd : c ≠ d := fun h => h1.2.2.2.2 (g.perm.symm.injective h)
  have hxy : x ≠ y := fun h => by
    have := E2.dirs.injective (g.perm.symm.injective h); omega
  have hax : a ≠ x := h2.1
  have hay : a ≠ y := h2.2.1
  have hbx : b ≠ x := h2.2.2.1
  have hby : b ≠ y := h2.2.2.2.1
  have hab : a ≠ b := h2.2.2.2.2
  have hfour : ∀ z : Fin 4, z ≠ x → z ≠ y → z = c ∨ z = d :=
    fun z hzx hzy => fin4_two_remaining x y c d z hcx hcy hdx hdy hcd hxy hzx hzy
  rcases hfour a hax hay with ha | ha <;> rcases hfour b hbx hby with hb | hb
  · exact absurd (ha.trans hb.symm) hab
  · left; exact Prod.ext ha hb
  · right; exact Prod.ext ha hb
  · exact absurd (ha.trans hb.symm) hab

lemma face2Pair_inj_decide :
    ∀ (i j : Fin 24) (bi bj : Bool),
      let E1 := if bi then swapOrientedQ2 (face2Subcube4 i) else face2Subcube4 i
      let E2 := if bj then swapOrientedQ2 (face2Subcube4 j) else face2Subcube4 j
      E1.dirs 0 = E2.dirs 0 → E1.dirs 1 = E2.dirs 1 →
      vertToNat E1.base = vertToNat E2.base → i = j ∧ bi = bj := by
  decide

/-- Bijection between `Fin 24 × Bool` and `OrientedSubcube 2 4`: `(idx, false) ↦ face2Subcube4 idx`,
`(idx, true) ↦ swapOrientedQ2 (face2Subcube4 idx)`. -/
noncomputable def face2PairEquiv : Fin 24 × Bool ≃ OrientedSubcube 2 4 := by
  let f : Fin 24 × Bool → OrientedSubcube 2 4 := fun p =>
    if p.2 then swapOrientedQ2 (face2Subcube4 p.1) else face2Subcube4 p.1
  have hinj : Function.Injective f := by
    intro p q hpq
    rcases p with ⟨i, bi⟩
    rcases q with ⟨j, bj⟩
    have hd0 : (f (i, bi)).dirs 0 = (f (j, bj)).dirs 0 := congrArg (fun E => E.dirs 0) hpq
    have hd1 : (f (i, bi)).dirs 1 = (f (j, bj)).dirs 1 := congrArg (fun E => E.dirs 1) hpq
    have hbv : vertToNat (f (i, bi)).base = vertToNat (f (j, bj)).base :=
      congrArg (fun E => vertToNat E.base) hpq
    have h := face2Pair_inj_decide i j bi bj hd0 hd1 hbv
    exact Prod.ext h.1 h.2
  have hcard : Fintype.card (OrientedSubcube 2 4) = 48 := by
    rw [card_orientedSubcube]; decide
  exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hinj, by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, hcard]⟩)

theorem two_mul_q4Q2Score_eq_sum_oriented2 (K : SimpleGraph (QVert 4)) [DecidableRel K.Adj] :
    2 * q4Q2Score (q4Mask K) =
      ∑ E2 : OrientedSubcube 2 4,
        M2 (f2RowOfExt K E2 (otherDirs2 E2).2) (f2RowOfExt K E2 (otherDirs2 E2).1) := by
  rw [← Fintype.sum_equiv face2PairEquiv _ _ (fun _ => rfl), Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, face2PairEquiv, Equiv.ofBijective_apply, ↓reduceIte,
    Bool.false_eq_true, (otherDirs2_face2 _).1, (otherDirs2_face2 _).2,
    M2_f2RowOfExt_swap, q4Q2Score_eq_sum_face2]
  rw [Finset.sum_add_distrib, two_mul]

theorem q4Q2Score_autQ4_inv (g : AutQ 4) (K : SimpleGraph (QVert 4)) [DecidableRel K.Adj] :
    q4Q2Score (q4Mask (g.comap K)) = q4Q2Score (q4Mask K) := by
  have h2 : 2 * q4Q2Score (q4Mask (g.comap K)) = 2 * q4Q2Score (q4Mask K) := by
    rw [two_mul_q4Q2Score_eq_sum_oriented2, two_mul_q4Q2Score_eq_sum_oriented2]
    refine Fintype.sum_equiv g.actSubcubeEquiv _ _ fun E2 => ?_
    dsimp only [AutQ.actSubcubeEquiv, Equiv.coe_fn_mk]
    rw [M2_f2RowOfExt_comap]
    rcases otherDirs2_act g E2 with h | h
    · rw [h]
    · rw [h, M2_symm]
  omega

/-- `dirtyQ2Count4` is `AutQ 4`-invariant. -/
theorem dirtyQ2Count4_autQ4_inv (g : AutQ 4) (K : SimpleGraph (QVert 4)) [DecidableRel K.Adj] :
    dirtyQ2Count4 (g.comap K) = dirtyQ2Count4 K := by
  have hsw0 : ∀ E2 : OrientedSubcube 2 4, (swapOrientedQ2 E2).dirs 0 = E2.dirs 1 := fun _ => rfl
  have hsw1 : ∀ E2 : OrientedSubcube 2 4, (swapOrientedQ2 E2).dirs 1 = E2.dirs 0 := fun _ => rfl
  have hswb : ∀ E2 : OrientedSubcube 2 4, (swapOrientedQ2 E2).base = E2.base := fun _ => rfl
  have hswap_cnt : ∀ (G : SimpleGraph (QVert 4)) [DecidableRel G.Adj] (E2 : OrientedSubcube 2 4),
      q2EdgeCount G (swapOrientedQ2 E2) = q2EdgeCount G E2 := by
    intro G _ E2
    unfold q2EdgeCount
    refine Finset.card_bij (fun s _ =>
        match s with
        | ⟨0, _⟩ => ⟨2, by decide⟩
        | ⟨1, _⟩ => ⟨3, by decide⟩
        | ⟨2, _⟩ => ⟨0, by decide⟩
        | ⟨3, _⟩ => ⟨1, by decide⟩) ?_ ?_ ?_
    · intro s hs
      rw [Finset.mem_filter] at hs ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      fin_cases s <;> simpa [q2EdgeAdj, hsw0, hsw1, hswb, flipCoord_comm] using hs.2
    · intro a _ b _ hab; fin_cases a <;> fin_cases b <;> simp_all
    · intro s hs
      rw [Finset.mem_filter] at hs
      fin_cases s
      · exact ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [q2EdgeAdj, hsw0, hsw1, hswb] using hs.2⟩, rfl⟩
      · exact ⟨3, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [q2EdgeAdj, hsw0, hsw1, hswb, flipCoord_comm] using hs.2⟩, rfl⟩
      · exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [q2EdgeAdj, hsw0, hsw1, hswb] using hs.2⟩, rfl⟩
      · exact ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [q2EdgeAdj, hsw0, hsw1, hswb, flipCoord_comm] using hs.2⟩, rfl⟩
  have hdouble : ∀ (G : SimpleGraph (QVert 4)) [DecidableRel G.Adj],
      2 * dirtyQ2Count4 G =
        (Finset.univ.filter fun E2 : OrientedSubcube 2 4 => 3 ≤ q2EdgeCount G E2).card := by
    intro G _
    rw [Finset.card_filter, ← Fintype.sum_equiv face2PairEquiv _ _ (fun _ => rfl),
      Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, face2PairEquiv, Equiv.ofBijective_apply, ↓reduceIte,
      Bool.false_eq_true, hswap_cnt, dirtyQ2Count4, Finset.card_filter]
    rw [Finset.sum_add_distrib, two_mul]
  have hact_cnt : ∀ E2 : OrientedSubcube 2 4,
      q2EdgeCount (g.comap K) E2 = q2EdgeCount K (g.actSubcube E2) := by
    intro E2
    -- Each edge of E2 maps to an edge of g.actSubcube E2 under flip (f0, f1)
    have hq2_cnt : ∀ (G : SimpleGraph (QVert 4)) [DecidableRel G.Adj] (F : OrientedSubcube 2 4),
        q2EdgeCount G F = popcountN 4 (q2Mask (F.pullback G)) := by
      intro G _ F
      rw [q2EdgeCount, Finset.card_filter, popcountN_eq_sum_bit]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [q2Mask, bit_graphMaskOfEdges, ite_eq_left (show s.1 < q2Edges.length from s.2)]
      have hv0 : F.vertex (natToVert 2 0) = F.base := by
        have : natToVert 2 0 = (fun _ => false) := by ext i; fin_cases i <;> decide
        rw [this, F.vertex_false]
      have hv1 : F.vertex (natToVert 2 1) = flipCoord F.base (F.dirs 0) := by
        have : natToVert 2 1 = flipCoord (fun _ => false) 0 := by ext i; fin_cases i <;> decide
        rw [this, F.vertex_flip, F.vertex_false]
      have hv2 : F.vertex (natToVert 2 2) = flipCoord F.base (F.dirs 1) := by
        have : natToVert 2 2 = flipCoord (fun _ => false) 1 := by ext i; fin_cases i <;> decide
        rw [this, F.vertex_flip, F.vertex_false]
      have hv3 : F.vertex (natToVert 2 3) = flipCoord (flipCoord F.base (F.dirs 0)) (F.dirs 1) := by
        have : natToVert 2 3 = flipCoord (flipCoord (fun _ => false) 0) 1 := by ext i; fin_cases i <;> decide
        rw [this, F.vertex_flip, F.vertex_flip, F.vertex_false]
      fin_cases s <;>
        simp [q2EdgeAdj, q2Edges, OrientedSubcube.pullback, hv0, hv1, hv2, hv3]
    rw [hq2_cnt (g.comap K) E2, hq2_cnt K (g.actSubcube E2)]
    set f0 := g.flip (g.perm.symm (E2.dirs 0))
    set f1 := g.flip (g.perm.symm (E2.dirs 1))
    set h := q2FlipIdx f0 f1
    have hp2 := q2FlipIdx_edge_perm f0 f1
    have hm2 : q2Perm h.1 (q2Mask (E2.pullback (g.comap K))) = q2Mask ((g.actSubcube E2).pullback K) := by
      refine eq_of_bit_eq (permMask_perm_spec hp2.1 hp2.2 _).1
        (show q2Mask ((g.actSubcube E2).pullback K) < 2 ^ 4 from q2Mask_lt _) fun j hj => ?_
      obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp (hp2.2 j hj)
      have hk4 : k < 4 := hp2.1 ▸ hk
      have hkd : (q2AutEdgePerms.getD h.1 []).getD k 0 = j := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]; exact hget
      rw [← hkd]; unfold q2Perm
      rw [(permMask_perm_spec hp2.1 hp2.2 _).2 ⟨k, hk4⟩, q2Mask, bit_graphMaskOfEdges,
        ite_eq_left (show (⟨k, hk4⟩ : Fin 4).1 < q2Edges.length from hk4),
        q2Mask, bit_graphMaskOfEdges,
        ite_eq_left (show (q2AutEdgePerms.getD h.1 []).getD k 0 < q2Edges.length from by change _ < 4; omega)]
      have hm := q2Flip_edge_match f0 f1 ⟨k, hk4⟩
      dsimp only at hm
      change (if K.Adj (g.apply (E2.vertex _)) (g.apply (E2.vertex _)) then 1 else 0) =
        if K.Adj ((g.actSubcube E2).vertex _) ((g.actSubcube E2).vertex _) then 1 else 0
      rw [g.apply_vertex_eq, g.apply_vertex_eq]
      have hfl : ∀ x : QVert 2,
          (fun i : Fin 2 => xor (x i) (g.flip (g.perm.symm (E2.dirs i)))) =
          (fun i : Fin 2 => xor (x i) (if i.1 = 0 then f0 else f1)) := fun x => by
        ext i; fin_cases i <;> rfl
      rw [hfl, hfl,
        ← natToVert_vertToNat (fun i : Fin 2 => xor (natToVert 2 (q2Edges.getD k (0, 0)).1 i) (if i.1 = 0 then f0 else f1)),
        ← natToVert_vertToNat (fun i : Fin 2 => xor (natToVert 2 (q2Edges.getD k (0, 0)).2 i) (if i.1 = 0 then f0 else f1))]
      rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
      · rw [h1, h2]; exact ite_adj_symm K _ _
    rw [← hm2]
    exact (popcount4_q2FlipIdx f0 f1 ⟨q2Mask (E2.pullback (g.comap K)), q2Mask_lt _⟩).symm
  have h2 : 2 * dirtyQ2Count4 (g.comap K) = 2 * dirtyQ2Count4 K := by
    rw [hdouble, hdouble, Finset.card_filter, Finset.card_filter]
    refine Fintype.sum_equiv g.actSubcubeEquiv _ _ fun E2 => ?_
    dsimp only [AutQ.actSubcubeEquiv, Equiv.coe_fn_mk]
    rw [hact_cnt E2]
  omega

/-! ### `Q₁` Score Symmetric Form and `Aut(Q₄)` Invariance of `psiQ4` -/

private noncomputable def q4FacetEdgeSub1 (f : Fin 8) (idx : Fin 12) : OrientedSubcube 1 4 where
  dirs := (edge1Subcube3 idx).dirs.trans (facetSubcube f).dirs
  base := (facetSubcube f).vertex (edge1Subcube3 idx).base
  base_false := fun i => by
    simp only [Function.Embedding.trans_apply, (facetSubcube f).vertex_dirs,
      (edge1Subcube3 idx).base_false]

private noncomputable def q4Q1ToTriple (q : (Fin 8 × Fin 12) × Bool) :
    OrientedSubcube 1 4 × Fin 4 × Fin 4 :=
  let E1 := q4FacetEdgeSub1 q.1.1 q.1.2
  let dA := (facetSubcube q.1.1).dirs (edge1OtherDirs3 q.1.2).1
  let dB := (facetSubcube q.1.1).dirs (edge1OtherDirs3 q.1.2).2
  if q.2 then (E1, dB, dA) else (E1, dA, dB)

private noncomputable def q4Q1ValidTriples : Finset (OrientedSubcube 1 4 × Fin 4 × Fin 4) :=
  Finset.univ.filter fun t => t.2.1 ≠ t.1.dirs 0 ∧ t.2.2 ≠ t.1.dirs 0 ∧ t.2.1 ≠ t.2.2

private lemma q4Q1ToTriple_mem (q : (Fin 8 × Fin 12) × Bool) :
    q4Q1ToTriple q ∈ q4Q1ValidTriples := by
  unfold q4Q1ValidTriples
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  rcases q with ⟨⟨f, idx⟩, sw⟩
  have h1 : (edge1OtherDirs3 idx).1 ≠ (edge1Subcube3 idx).dirs 0 := by fin_cases idx <;> decide
  have h2 : (edge1OtherDirs3 idx).2 ≠ (edge1Subcube3 idx).dirs 0 := by fin_cases idx <;> decide
  have h12 : (edge1OtherDirs3 idx).1 ≠ (edge1OtherDirs3 idx).2 := by fin_cases idx <;> decide
  have hd1 : (facetSubcube f).dirs (edge1OtherDirs3 idx).1 ≠
      (facetSubcube f).dirs ((edge1Subcube3 idx).dirs 0) :=
    fun h => h1 ((facetSubcube f).dirs.injective h)
  have hd2 : (facetSubcube f).dirs (edge1OtherDirs3 idx).2 ≠
      (facetSubcube f).dirs ((edge1Subcube3 idx).dirs 0) :=
    fun h => h2 ((facetSubcube f).dirs.injective h)
  have hd12 : (facetSubcube f).dirs (edge1OtherDirs3 idx).1 ≠
      (facetSubcube f).dirs (edge1OtherDirs3 idx).2 :=
    fun h => h12 ((facetSubcube f).dirs.injective h)
  cases sw
  · exact ⟨hd1, hd2, hd12⟩
  · exact ⟨hd2, hd1, hd12.symm⟩

private lemma q4Q1ToTriple_inj : Function.Injective q4Q1ToTriple := by
  intro q1 q2 heq
  rcases q1 with ⟨⟨f1, idx1⟩, sw1⟩
  rcases q2 with ⟨⟨f2, idx2⟩, sw2⟩
  have hdir : (q4Q1ToTriple ((f1, idx1), sw1)).1.dirs 0 = (q4Q1ToTriple ((f2, idx2), sw2)).1.dirs 0 :=
    congrArg (fun t => t.1.dirs 0) heq
  have hbase : (q4Q1ToTriple ((f1, idx1), sw1)).1.base = (q4Q1ToTriple ((f2, idx2), sw2)).1.base :=
    congrArg (fun t => t.1.base) heq
  have hcA : (q4Q1ToTriple ((f1, idx1), sw1)).2.1 = (q4Q1ToTriple ((f2, idx2), sw2)).2.1 :=
    congrArg (fun t => t.2.1) heq
  have hcB : (q4Q1ToTriple ((f1, idx1), sw1)).2.2 = (q4Q1ToTriple ((f2, idx2), sw2)).2.2 :=
    congrArg (fun t => t.2.2) heq
  have hnot_fac : ∀ (f : Fin 8) (i : Fin 3), (facetSubcube f).dirs i ≠ ⟨f.1 / 2, by omega⟩ := by
    intro f i hi
    have hv := congrArg Fin.val hi
    change (rem3Of4 ⟨f.1 / 2, by omega⟩ i).1 = f.1 / 2 at hv
    rw [rem3Of4_val] at hv
    dsimp only at hv
    split_ifs at hv <;> omega
  have hdf_eq : f1.1 / 2 = f2.1 / 2 := by
    have hmem1 := q4Q1ToTriple_mem ((f1, idx1), sw1)
    unfold q4Q1ValidTriples at hmem1
    rw [Finset.mem_filter] at hmem1
    set d0 := (q4Q1ToTriple ((f1, idx1), sw1)).1.dirs 0
    set dA := (q4Q1ToTriple ((f1, idx1), sw1)).2.1
    set dB := (q4Q1ToTriple ((f1, idx1), sw1)).2.2
    have h1d0 : d0 ≠ ⟨f1.1 / 2, by omega⟩ := by cases sw1 <;> exact hnot_fac f1 _
    have h1dA : dA ≠ ⟨f1.1 / 2, by omega⟩ := by cases sw1 <;> exact hnot_fac f1 _
    have h1dB : dB ≠ ⟨f1.1 / 2, by omega⟩ := by cases sw1 <;> exact hnot_fac f1 _
    have h2d0 : d0 ≠ ⟨f2.1 / 2, by omega⟩ := by rw [hdir]; cases sw2 <;> exact hnot_fac f2 _
    have h2dA : dA ≠ ⟨f2.1 / 2, by omega⟩ := by rw [hcA]; cases sw2 <;> exact hnot_fac f2 _
    have h2dB : dB ≠ ⟨f2.1 / 2, by omega⟩ := by rw [hcB]; cases sw2 <;> exact hnot_fac f2 _
    have hfin : ∀ (a b c x y : Fin 4), a ≠ b → a ≠ c → b ≠ c →
        x ≠ a → x ≠ b → x ≠ c → y ≠ a → y ≠ b → y ≠ c → x = y := by
      decide
    exact congrArg Fin.val (hfin d0 dA dB ⟨f1.1 / 2, by omega⟩ ⟨f2.1 / 2, by omega⟩
      hmem1.2.1.symm hmem1.2.2.1.symm hmem1.2.2.2 h1d0.symm h1dA.symm h1dB.symm h2d0.symm h2dA.symm h2dB.symm)
  have hbase_at : ∀ (f : Fin 8) (idx : Fin 12) (sw : Bool),
      (q4Q1ToTriple ((f, idx), sw)).1.base ⟨f.1 / 2, by omega⟩ = decide (f.1 % 2 = 1) := by
    intro f idx sw
    have hfst : (q4Q1ToTriple ((f, idx), sw)).1 = q4FacetEdgeSub1 f idx := by
      cases sw <;> rfl
    rw [hfst]
    dsimp only [q4FacetEdgeSub1]
    rw [(facetSubcube f).vertex_other _ (hnot_fac f)]
    simp [facetSubcube]
  have hb_eq : f1.1 % 2 = f2.1 % 2 := by
    have hval := congrFun hbase ⟨f1.1 / 2, by omega⟩
    have hother1 := hbase_at f1 idx1 sw1
    have hother2 : (q4Q1ToTriple ((f2, idx2), sw2)).1.base ⟨f1.1 / 2, by omega⟩ = decide (f2.1 % 2 = 1) := by
      have hfin_eq : (⟨f1.1 / 2, by omega⟩ : Fin 4) = ⟨f2.1 / 2, by omega⟩ := Fin.ext hdf_eq
      rw [hfin_eq]
      exact hbase_at f2 idx2 sw2
    rw [hother1, hother2] at hval
    by_cases h1 : f1.1 % 2 = 1 <;> by_cases h2 : f2.1 % 2 = 1
    · omega
    · simp_all
    · simp_all
    · omega
  have hf_eq : f1 = f2 := Fin.ext (by omega)
  subst hf_eq
  have hsw_eq : sw1 = sw2 := by
    have hlt_rem : ∀ (a b : Fin 3), a.1 < b.1 →
        ((facetSubcube f1).dirs a).1 < ((facetSubcube f1).dirs b).1 := by
      intro a b hab
      change (rem3Of4 ⟨f1.1 / 2, by omega⟩ a).1 < (rem3Of4 ⟨f1.1 / 2, by omega⟩ b).1
      rw [rem3Of4_val, rem3Of4_val]
      dsimp only
      split_ifs <;> omega
    have hord : ∀ idx : Fin 12, (edge1OtherDirs3 idx).1.1 < (edge1OtherDirs3 idx).2.1 := by
      intro idx; fin_cases idx <;> decide
    have h1lt := hlt_rem _ _ (hord idx1)
    have h2lt := hlt_rem _ _ (hord idx2)
    cases sw1 <;> cases sw2
    · rfl
    · exfalso
      simp only [q4Q1ToTriple, Bool.false_eq_true, ↓reduceIte] at hcA hcB
      rw [hcA, hcB] at h1lt; omega
    · exfalso
      simp only [q4Q1ToTriple, Bool.false_eq_true, ↓reduceIte] at hcA hcB
      rw [hcA, hcB] at h1lt; omega
    · rfl
  subst hsw_eq
  have hdir3 : (edge1Subcube3 idx1).dirs 0 = (edge1Subcube3 idx2).dirs 0 := by
    apply (facetSubcube f1).dirs.injective
    cases sw1 <;> exact hdir
  have hbase3 : (edge1Subcube3 idx1).base = (edge1Subcube3 idx2).base := by
    apply (facetSubcube f1).vertex_injective
    cases sw1 <;> exact hbase
  have hidx_eq : idx1 = idx2 := by
    have hd12 : idx1.1 / 4 = idx2.1 / 4 := congrArg Fin.val hdir3
    have hbv : vertToNat (edge1Subcube3 idx1).base = vertToNat (edge1Subcube3 idx2).base :=
      congrArg vertToNat hbase3
    have hlt8 : ∀ j : Fin 12, (q3Edges.getD j.1 (0, 0)).1 < 8 := by decide
    have h1 : vertToNat (edge1Subcube3 idx1).base = (q3Edges.getD idx1.1 (0, 0)).1 :=
      vertToNat_natToVert (hlt8 idx1)
    have h2 : vertToNat (edge1Subcube3 idx2).base = (q3Edges.getD idx2.1 (0, 0)).1 :=
      vertToNat_natToVert (hlt8 idx2)
    rw [h1, h2] at hbv
    have hinj3 : ∀ a b : Fin 12, a.1 / 4 = b.1 / 4 →
        (q3Edges.getD a.1 (0, 0)).1 = (q3Edges.getD b.1 (0, 0)).1 → a = b := by decide
    exact hinj3 idx1 idx2 hd12 hbv
  subst hidx_eq
  rfl

private lemma q4Q1ValidTriples_card : q4Q1ValidTriples.card = 192 := by
  have h1 : q4Q1ValidTriples.card =
      ∑ E1 : OrientedSubcube 1 4,
        (Finset.univ.filter fun p : Fin 4 × Fin 4 =>
          p.1 ≠ E1.dirs 0 ∧ p.2 ≠ E1.dirs 0 ∧ p.1 ≠ p.2).card := by
    simp only [q4Q1ValidTriples, Finset.card_filter, Fintype.sum_prod_type]
  have hfib : ∀ E1 : OrientedSubcube 1 4,
      (Finset.univ.filter fun p : Fin 4 × Fin 4 =>
        p.1 ≠ E1.dirs 0 ∧ p.2 ≠ E1.dirs 0 ∧ p.1 ≠ p.2).card = 6 := by
    intro E1
    generalize E1.dirs 0 = d0
    fin_cases d0 <;> decide
  rw [h1]
  simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, card_orientedSubcube]
  decide

private lemma finset_surj_of_inj_card {α β : Type*} [Fintype α]
    (f : α → β) (s : Finset β)
    (hmem : ∀ a, f a ∈ s) (hinj : Function.Injective f) (hcard : s.card ≤ Fintype.card α) :
    ∀ b ∈ s, ∃ a, ∃ (_ : a ∈ (Finset.univ : Finset α)), f a = b := by
  classical
  have himg : Finset.univ.image f = s := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
      exact hmem a
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
      exact hcard
  intro b hb
  rw [← himg] at hb
  rcases Finset.mem_image.mp hb with ⟨a, ha, rfl⟩
  exact ⟨a, ha, rfl⟩

private lemma q4Q1ToTriple_surj :
    ∀ t ∈ q4Q1ValidTriples, ∃ q, ∃ (_ : q ∈ (Finset.univ : Finset ((Fin 8 × Fin 12) × Bool))),
      q4Q1ToTriple q = t :=
  finset_surj_of_inj_card q4Q1ToTriple q4Q1ValidTriples q4Q1ToTriple_mem q4Q1ToTriple_inj (by
    rw [q4Q1ValidTriples_card, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, Fintype.card_bool])

/-- Exact `AutQ 4`-manifestly-invariant expansion of `2 * ∑ f : Fin 8, q1ScoreQ3 (facetMask m f)`. -/
theorem two_mul_q4Q1Score_eq_sum_oriented1 (K : SimpleGraph (QVert 4)) [DecidableRel K.Adj] :
    2 * (∑ f : Fin 8, q1ScoreQ3 f1EmptyRows f1EdgeRows (facetMask (q4Mask K) f)) =
      ∑ E1 : OrientedSubcube 1 4, ∑ cA : Fin 4, ∑ cB : Fin 4,
        if cA ≠ E1.dirs 0 ∧ cB ≠ E1.dirs 0 ∧ cA ≠ cB then
          M1 (q1Bit K E1) (extQ1Mask K E1 cA) (extQ1Mask K E1 cB)
        else 0 := by
  have hlhs :
      ∑ f : Fin 8, q1ScoreQ3 f1EmptyRows f1EdgeRows (facetMask (q4Mask K) f) =
      ∑ f : Fin 8, ∑ idx : Fin 12,
        M1 (q1Bit K (q4FacetEdgeSub1 f idx))
           (extQ1Mask K (q4FacetEdgeSub1 f idx) ((facetSubcube f).dirs (edge1OtherDirs3 idx).1))
           (extQ1Mask K (q4FacetEdgeSub1 f idx) ((facetSubcube f).dirs (edge1OtherDirs3 idx).2)) := by
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [facetMask_q4Mask_eq, q1ScoreQ3_eq_sum_edge1]
    refine Finset.sum_congr rfl fun idx _ => ?_
    have hflip : ∀ (v : QVert 3) (i : Fin 3),
        (facetSubcube f).vertex (flipCoord v i) =
          flipCoord ((facetSubcube f).vertex v) ((facetSubcube f).dirs i) :=
      fun v i => (facetSubcube f).vertex_flip v i
    dsimp only [q1Bit, extQ1Mask, OrientedSubcube.pullback, q4FacetEdgeSub1]
    simp only [Function.Embedding.trans_apply, hflip]
  have hrhs_eq :
      (∑ E1 : OrientedSubcube 1 4, ∑ cA : Fin 4, ∑ cB : Fin 4,
        if cA ≠ E1.dirs 0 ∧ cB ≠ E1.dirs 0 ∧ cA ≠ cB then
          M1 (q1Bit K E1) (extQ1Mask K E1 cA) (extQ1Mask K E1 cB)
        else 0) =
      ∑ t ∈ q4Q1ValidTriples, M1 (q1Bit K t.1) (extQ1Mask K t.1 t.2.1) (extQ1Mask K t.1 t.2.2) := by
    unfold q4Q1ValidTriples
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun E1 _ => ?_
    rw [Fintype.sum_prod_type]
  rw [hlhs, hrhs_eq]
  have hdouble :
      2 * (∑ f : Fin 8, ∑ idx : Fin 12,
        M1 (q1Bit K (q4FacetEdgeSub1 f idx))
           (extQ1Mask K (q4FacetEdgeSub1 f idx) ((facetSubcube f).dirs (edge1OtherDirs3 idx).1))
           (extQ1Mask K (q4FacetEdgeSub1 f idx) ((facetSubcube f).dirs (edge1OtherDirs3 idx).2))) =
      ∑ q : (Fin 8 × Fin 12) × Bool,
        M1 (q1Bit K (q4Q1ToTriple q).1)
           (extQ1Mask K (q4Q1ToTriple q).1 (q4Q1ToTriple q).2.1)
           (extQ1Mask K (q4Q1ToTriple q).1 (q4Q1ToTriple q).2.2) := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun idx _ => ?_
    rw [Fintype.sum_bool, two_mul]
    dsimp only [q4Q1ToTriple]
    simp only [↓reduceIte, Bool.false_eq_true, M1_symm]
  rw [hdouble]
  exact Finset.sum_bij (fun q _ => q4Q1ToTriple q) (fun q _ => q4Q1ToTriple_mem q)
    (fun _ _ _ _ h => q4Q1ToTriple_inj h) q4Q1ToTriple_surj (fun _ _ => rfl)

theorem q4Q1Score_autQ4_inv (g : AutQ 4) (K : SimpleGraph (QVert 4)) [DecidableRel K.Adj] :
    ∑ f : Fin 8, q1ScoreQ3 f1EmptyRows f1EdgeRows (facetMask (q4Mask (g.comap K)) f) =
      ∑ f : Fin 8, q1ScoreQ3 f1EmptyRows f1EdgeRows (facetMask (q4Mask K) f) := by
  have h2 :
      2 * (∑ f : Fin 8, q1ScoreQ3 f1EmptyRows f1EdgeRows (facetMask (q4Mask (g.comap K)) f)) =
      2 * (∑ f : Fin 8, q1ScoreQ3 f1EmptyRows f1EdgeRows (facetMask (q4Mask K) f)) := by
    rw [two_mul_q4Q1Score_eq_sum_oriented1, two_mul_q4Q1Score_eq_sum_oriented1]
    refine Fintype.sum_equiv g.actSubcubeEquiv _ _ fun E1 => ?_
    refine Fintype.sum_equiv g.perm.symm _ _ fun cA => ?_
    refine Fintype.sum_equiv g.perm.symm _ _ fun cB => ?_
    have hact_eq : g.actSubcubeEquiv E1 = g.actSubcube E1 := rfl
    rw [hact_eq]
    have hcond : (cA ≠ E1.dirs 0 ∧ cB ≠ E1.dirs 0 ∧ cA ≠ cB) ↔
        (g.perm.symm cA ≠ (g.actSubcube E1).dirs 0 ∧
         g.perm.symm cB ≠ (g.actSubcube E1).dirs 0 ∧
         g.perm.symm cA ≠ g.perm.symm cB) := by
      simp [AutQ.actSubcube, g.perm.symm.injective.ne_iff]
    by_cases hc : cA ≠ E1.dirs 0 ∧ cB ≠ E1.dirs 0 ∧ cA ≠ cB
    · rw [ite_eq_left hc, ite_eq_left (hcond.mp hc)]
      set E1' := g.actSubcube E1
      set d0' := g.perm.symm (E1.dirs 0)
      have hd0'_eq : E1'.dirs 0 = d0' := rfl
      have hu : g.apply E1.base = if g.flip d0' then flipCoord E1'.base d0' else E1'.base := by
        have h1 := g.apply_vertex_eq E1 (fun _ => false)
        rw [E1.vertex_false] at h1
        rw [h1]
        cases hf : g.flip d0'
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have : (fun i : Fin 1 => xor false (g.flip (g.perm.symm (E1.dirs i)))) = (fun _ => false) := by
            ext i; fin_cases i; simp [d0', hf]
          rw [this, E1'.vertex_false]
        · simp only [↓reduceIte]
          have : (fun i : Fin 1 => xor false (g.flip (g.perm.symm (E1.dirs i)))) =
              flipCoord (fun _ => false) 0 := by
            ext i; fin_cases i; simp [d0', hf, flipCoord]
          rw [this, E1'.vertex_flip, E1'.vertex_false, hd0'_eq]
      have hv : g.apply (flipCoord E1.base (E1.dirs 0)) =
          if g.flip d0' then E1'.base else flipCoord E1'.base d0' := by
        rw [g.apply_flipCoord, hu]
        cases g.flip d0'
        · simp [d0']
        · simp [d0', flipCoord_flipCoord]
      have hbit : q1Bit (g.comap K) E1 = q1Bit K E1' := by
        simp only [q1Bit, AutQ.comap, hu, hv, hd0'_eq]
        cases g.flip d0'
        · rfl
        · simp only [↓reduceIte]
          exact ite_adj_symm K _ _
      have hd0'_def : g.perm.symm (E1.dirs 0) = d0' := rfl
      have hext : ∀ c : Fin 4,
          extQ1Mask (g.comap K) E1 c =
            if g.flip d0' then swapExt3 (extQ1Mask K E1' (g.perm.symm c))
            else extQ1Mask K E1' (g.perm.symm c) := by
        intro c
        simp only [extQ1Mask, AutQ.comap, g.apply_flipCoord, hu, hd0'_eq, hd0'_def]
        cases g.flip d0'
        · simp only [Bool.false_eq_true, ↓reduceIte]
        · simp only [↓reduceIte, flipCoord_flipCoord]
          have hsym : K.Adj (flipCoord (flipCoord E1'.base d0') (g.perm.symm c))
              (flipCoord E1'.base (g.perm.symm c)) ↔
            K.Adj (flipCoord E1'.base (g.perm.symm c))
              (flipCoord (flipCoord E1'.base d0') (g.perm.symm c)) :=
            ⟨K.adj_symm, K.adj_symm⟩
          simp only [hsym]
          by_cases h1 : K.Adj E1'.base (flipCoord E1'.base (g.perm.symm c)) <;>
          by_cases h2 : K.Adj (flipCoord E1'.base d0') (flipCoord (flipCoord E1'.base d0') (g.perm.symm c)) <;>
          by_cases h3 : K.Adj (flipCoord E1'.base (g.perm.symm c)) (flipCoord (flipCoord E1'.base d0') (g.perm.symm c)) <;>
          (simp [h1, h2, h3, swapExt3, bit]; try decide)
      rw [hbit, hext cA, hext cB]
      cases g.flip d0'
      · simp only [Bool.false_eq_true, ↓reduceIte]
      · simp only [↓reduceIte]
        exact M1_swapExt3 (q1Bit_lt K E1') (extQ1Mask_lt K E1' _) (extQ1Mask_lt K E1' _)
    · rw [ite_eq_right hc, ite_eq_right (fun h' => hc (hcond.mpr h'))]
  omega

/-- Full `Aut(Q₄)` invariance of `psiQ4 (q4Mask K)` for every subgraph `K ≤ hypercubeGraph 4`. -/
theorem psiQ4_autQ4_inv (g : AutQ 4) {K : SimpleGraph (QVert 4)} [DecidableRel K.Adj]
    (hK : K ≤ hypercubeGraph 4) :
    psiQ4 (q4Mask (g.comap K)) = psiQ4 (q4Mask K) := by
  have hK' : g.comap K ≤ hypercubeGraph 4 := by
    intro u v hxy
    rcases hK hxy with ⟨i, hi⟩
    refine ⟨g.perm i, g.equiv.injective ?_⟩
    change g.apply v = g.apply (flipCoord u (g.perm i))
    rw [g.apply_flipCoord, Equiv.symm_apply_apply, hi]
  unfold psiQ4 q3BaseInt
  simp only [Finset.sum_add_distrib, Int.ofNat_eq_natCast]
  have hedge :
      (∑ f : Fin 8, ((Nat.mul SCALE_S2 (popcountN 12 (facetMask (q4Mask (g.comap K)) f)) : ℕ) : ℤ)) =
      (∑ f : Fin 8, ((Nat.mul SCALE_S2 (popcountN 12 (facetMask (q4Mask K) f)) : ℕ) : ℤ)) := by
    have h1 : ∀ (G : SimpleGraph (QVert 4)) [DecidableRel G.Adj],
        G ≤ hypercubeGraph 4 →
        (∑ f : Fin 8, ((Nat.mul SCALE_S2 (popcountN 12 (facetMask (q4Mask G) f)) : ℕ) : ℤ)) =
          (SCALE_S2 : ℤ) * (3 * (edgeCount G : ℤ)) := by
      intro G _ hG
      have hterm : ∀ f : Fin 8,
          ((Nat.mul SCALE_S2 (popcountN 12 (facetMask (q4Mask G) f)) : ℕ) : ℤ) =
          (SCALE_S2 : ℤ) * (popcountN 12 (facetMask (q4Mask G) f) : ℤ) := fun f => by
        change ((SCALE_S2 * popcountN 12 (facetMask (q4Mask G) f) : ℕ) : ℤ) = _
        rw [Nat.cast_mul]
      simp_rw [hterm, ← Finset.mul_sum, ← Nat.cast_sum]
      rw [sum_facet_popcount_eq_three, popcount_q4Mask_eq_edgeCount hG, Nat.cast_mul]
      rfl
    rw [h1 (g.comap K) hK', h1 K hK, g.comap_edgeCount K]
  rw [hedge, q4Q1Score_autQ4_inv g K, q4Q2Score_autQ4_inv g K]

end HypercubeC6Turan
