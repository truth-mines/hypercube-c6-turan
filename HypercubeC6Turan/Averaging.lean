module

public import Mathlib.Tactic.FieldSimp
public import HypercubeC6Turan.Sound

/-!
# Oriented-`Q₄` Double-Counting, Kronecker PSD Averaging, and Exact Finite-`n` Density Bound

Averages `any_c6free_q4_psi_le` over all `n(n-1)(n-2)(n-3)·2^{n-4}` oriented `Q₄`-subcubes of `Qₙ`
(`n ≥ 4`), applying `HypercubeC6Turan.KroneckerSDP.gram_quadForm_nonneg` to both the `Q₂ → Q₃` and
`Q₁ → Q₂` integer Gram matrices and `ZeroDensity.dirtyOrientedQ2_density_le` to the dirty-face
penalty, yielding the exact finite-`n` bound:

  `edgeDensity G ≤ 36037459 / 100663296 + 236320301 / (1048576 * (n - 1))`
  `                 + 1394529 / (1048576 * (n - 2)) + 393955 / (1048576 * (n - 3))`

and the clean single-term corollary `edgeDensity G ≤ 179 / 500 + 228 / (n - 3)`.
-/

set_option autoImplicit false

@[expose] public section

namespace HypercubeC6Turan

/-! ## Subcube Composition `OrientedSubcube.comp` -/

/-- Compose an oriented `m`-subcube of `Qₙ` with an oriented `k`-subcube of `Qₘ`. -/
noncomputable def OrientedSubcube.comp {k m n : ℕ}
    (E : OrientedSubcube m n) (F : OrientedSubcube k m) : OrientedSubcube k n where
  dirs := F.dirs.trans E.dirs
  base := E.vertex F.base
  base_false := fun i => by
    simp only [Function.Embedding.trans_apply, E.vertex_dirs, F.base_false]

lemma OrientedSubcube.comp_vertex {k m n : ℕ}
    (E : OrientedSubcube m n) (F : OrientedSubcube k m) (x : QVert k) :
    (E.comp F).vertex x = E.vertex (F.vertex x) := by
  ext j
  by_cases h1 : ∃ i : Fin k, E.dirs (F.dirs i) = j
  · rcases h1 with ⟨i, rfl⟩
    have hd : (E.comp F).dirs i = E.dirs (F.dirs i) := rfl
    conv_lhs => rw [← hd]
    rw [(E.comp F).vertex_dirs, E.vertex_dirs, F.vertex_dirs]
  · push Not at h1
    rw [(E.comp F).vertex_other x h1]
    dsimp only [OrientedSubcube.comp]
    by_cases h2 : ∃ r : Fin m, E.dirs r = j
    · rcases h2 with ⟨r, rfl⟩
      rw [E.vertex_dirs, E.vertex_dirs, F.vertex_other x (fun i hi => h1 i (congrArg E.dirs hi))]
    · push Not at h2
      rw [E.vertex_other F.base h2, E.vertex_other (F.vertex x) h2]

lemma OrientedSubcube.comp_pullback {k m n : ℕ}
    (G : SimpleGraph (QVert n)) (E : OrientedSubcube m n) (F : OrientedSubcube k m) :
    (E.comp F).pullback G = F.pullback (E.pullback G) := by
  ext x y
  simp only [OrientedSubcube.pullback, OrientedSubcube.comp_vertex]

lemma extendQ2ToQ3_comp {m n : ℕ} (E : OrientedSubcube m n) (F : OrientedSubcube 2 m)
    (c : Fin m) (x : QVert 3) :
    extendQ2ToQ3 (E.comp F) (E.dirs c) x = E.vertex (extendQ2ToQ3 F c x) := by
  unfold extendQ2ToQ3
  dsimp only
  rw [OrientedSubcube.comp_vertex]
  by_cases hx2 : x 2 = true
  · simp only [hx2, ↓reduceIte, E.vertex_flip]
  · simp only [hx2, Bool.false_eq_true, ↓reduceIte]

private lemma ite_congr_prop {α : Type*} {p q : Prop} [Decidable p] [Decidable q] {a b : α}
    (h : p ↔ q) : (if p then a else b) = if q then a else b := by
  by_cases hp : p
  · rw [ite_eq_left hp, ite_eq_left (h.mp hp)]
  · rw [ite_eq_right hp, ite_eq_right (fun hq => hp (h.mpr hq))]

lemma f2RowOfExt_comp {m n : ℕ} (G : SimpleGraph (QVert n)) [DecidableRel G.Adj]
    (E : OrientedSubcube m n) (F : OrientedSubcube 2 m) (c : Fin m) :
    f2RowOfExt G (E.comp F) (E.dirs c) = f2RowOfExt (E.pullback G) F c := by
  unfold f2RowOfExt
  congr 1
  · refine eq_of_bit_eq (show q2Mask ((E.comp F).pullback G) < 2 ^ 4 from q2Mask_lt _)
      (show q2Mask (F.pullback (E.pullback G)) < 2 ^ 4 from q2Mask_lt _) fun k hk => ?_
    rw [q2Mask, bit_graphMaskOfEdges, ite_eq_left (show k < q2Edges.length from hk),
      q2Mask, bit_graphMaskOfEdges, ite_eq_left (show k < q2Edges.length from hk)]
    exact ite_congr_prop (by simp only [OrientedSubcube.pullback, OrientedSubcube.comp_vertex])
  · unfold extQ2Mask
    refine Finset.sum_congr rfl fun k _ => ?_
    exact ite_congr_prop (by simp only [OrientedSubcube.pullback, extendQ2ToQ3_comp])

lemma q2EdgeCount_comp {m n : ℕ} (G : SimpleGraph (QVert n)) [DecidableRel G.Adj]
    (E : OrientedSubcube m n) (F : OrientedSubcube 2 m) :
    q2EdgeCount G (E.comp F) = q2EdgeCount (E.pullback G) F := by
  unfold q2EdgeCount
  congr 1
  ext s
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  fin_cases s <;>
    simp only [q2EdgeAdj, OrientedSubcube.comp, OrientedSubcube.pullback,
      Function.Embedding.trans_apply, E.vertex_flip]

lemma q1Bit_comp {m n : ℕ} (G : SimpleGraph (QVert n)) [DecidableRel G.Adj]
    (E : OrientedSubcube m n) (F : OrientedSubcube 1 m) :
    q1Bit G (E.comp F) = q1Bit (E.pullback G) F := by
  simp only [q1Bit, OrientedSubcube.comp, OrientedSubcube.pullback,
    Function.Embedding.trans_apply, E.vertex_flip]

lemma extQ1Mask_comp {m n : ℕ} (G : SimpleGraph (QVert n)) [DecidableRel G.Adj]
    (E : OrientedSubcube m n) (F : OrientedSubcube 1 m) (c : Fin m) :
    extQ1Mask G (E.comp F) (E.dirs c) = extQ1Mask (E.pullback G) F c := by
  unfold extQ1Mask
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · exact ite_congr_prop (by
      simp only [OrientedSubcube.comp, OrientedSubcube.pullback, E.vertex_flip])
  · exact ite_congr_prop (by
      simp only [OrientedSubcube.comp, OrientedSubcube.pullback, Function.Embedding.trans_apply, E.vertex_flip])
  · exact ite_congr_prop (by
      simp only [OrientedSubcube.comp, OrientedSubcube.pullback, Function.Embedding.trans_apply, E.vertex_flip])

/-! ## Bijection 1: `OrientedSubcube 4 n × OrientedSubcube 1 4` -/

private lemma sigma_prod_emb_ext {α β : Type*} {k : ℕ} {P : α → Type*} {a b : α}
    {x1 x2 : β} {y1 : Fin k ↪ P a} {y2 : Fin k ↪ P b}
    (hab : a = b) (hx : x1 = x2) (hy : ∀ i : Fin k, HEq (y1 i) (y2 i)) :
    (⟨a, (x1, y1)⟩ : (t : α) × (β × (Fin k ↪ P t))) = ⟨b, (x2, y2)⟩ := by
  subst hab; subst hx
  congr 2; ext i; exact eq_of_heq (hy i)

private def comp1Other {n : ℕ} (E : OrientedSubcube 4 n) (F : OrientedSubcube 1 4) :
    Fin 3 ↪ {j : Fin n // j ≠ (E.comp F).dirs 0} :=
  ⟨fun i => ⟨E.dirs (rem3Of4 (F.dirs 0) i), fun h => by
    have h1 := congrArg Fin.val (E.dirs.injective h)
    rw [rem3Of4_val] at h1; split_ifs at h1 <;> omega⟩,
   fun a b hab => (rem3Of4 (F.dirs 0)).injective (E.dirs.injective (congrArg Subtype.val hab))⟩

private def comp1Dirs {n : ℕ} (E1 : OrientedSubcube 1 n) (d0 : Fin 4)
    (other : Fin 3 ↪ {j : Fin n // j ≠ E1.dirs 0}) : Fin 4 ↪ Fin n :=
  ⟨fun k =>
    if hk : k = d0 then E1.dirs 0
    else if hlt : k.1 < d0.1 then (other ⟨k.1, by omega⟩).1
    else (other ⟨k.1 - 1, by omega⟩).1,
   by
    intro a b hab
    dsimp only at hab
    by_cases ha : a = d0 <;> by_cases hb : b = d0
    · rw [ha, hb]
    · simp only [ha, hb, ↓reduceDIte] at hab
      split_ifs at hab
      · exact absurd hab.symm (other _).2
      · exact absurd hab.symm (other _).2
    · simp only [ha, hb, ↓reduceDIte] at hab
      split_ifs at hab
      · exact absurd hab (other _).2
      · exact absurd hab (other _).2
    · simp only [ha, hb, ↓reduceDIte] at hab
      have hna : a.1 ≠ d0.1 := fun h => ha (Fin.ext h)
      have hnb : b.1 ≠ d0.1 := fun h => hb (Fin.ext h)
      split_ifs at hab
      · have := congrArg Fin.val (other.injective (Subtype.ext hab)); exact Fin.ext this
      · have := congrArg Fin.val (other.injective (Subtype.ext hab)); dsimp only at this; omega
      · have := congrArg Fin.val (other.injective (Subtype.ext hab)); dsimp only at this; omega
      · have := congrArg Fin.val (other.injective (Subtype.ext hab)); dsimp only at this; exact Fin.ext (by omega)⟩

private noncomputable def comp1To {n : ℕ} (p : OrientedSubcube 4 n × OrientedSubcube 1 4) :
    (E1 : OrientedSubcube 1 n) × (Fin 4 × (Fin 3 ↪ {j : Fin n // j ≠ E1.dirs 0})) :=
  ⟨p.1.comp p.2, (p.2.dirs 0, comp1Other p.1 p.2)⟩

private noncomputable def comp1Inv {n : ℕ}
    (q : (E1 : OrientedSubcube 1 n) × (Fin 4 × (Fin 3 ↪ {j : Fin n // j ≠ E1.dirs 0}))) :
    OrientedSubcube 4 n × OrientedSubcube 1 4 :=
  let dirsE := comp1Dirs q.1 q.2.1 q.2.2
  let E : OrientedSubcube 4 n :=
    { dirs := dirsE
      base := fun j => if j ∈ Set.range dirsE then false else q.1.base j
      base_false := fun i => by simp }
  let F : OrientedSubcube 1 4 :=
    { dirs := ⟨fun _ => q.2.1, fun a b _ => Subsingleton.elim a b⟩
      base := fun k =>
        if hk : k = q.2.1 then false
        else if hlt : k.1 < q.2.1.1 then q.1.base (q.2.2 ⟨k.1, by omega⟩).1
        else q.1.base (q.2.2 ⟨k.1 - 1, by omega⟩).1
      base_false := fun _ => dite_eq_left rfl }
  (E, F)

private lemma comp1_left_inv {n : ℕ} (p : OrientedSubcube 4 n × OrientedSubcube 1 4) :
    comp1Inv (comp1To p) = p := by
  rcases p with ⟨E, F⟩
  dsimp only [comp1Inv, comp1To]
  have hdirsE : comp1Dirs (E.comp F) (F.dirs 0) (comp1Other E F) = E.dirs := by
    refine Function.Embedding.ext fun k => ?_
    change (if hk : k = F.dirs 0 then E.dirs (F.dirs 0)
      else if hlt : k.1 < (F.dirs 0).1 then E.dirs (rem3Of4 (F.dirs 0) ⟨k.1, by omega⟩)
      else E.dirs (rem3Of4 (F.dirs 0) ⟨k.1 - 1, by omega⟩)) = E.dirs k
    split_ifs with hk hlt
    · rw [hk]
    · congr 1; apply Fin.ext; rw [rem3Of4_val]; dsimp only; rw [ite_eq_left hlt]
    · congr 1; apply Fin.ext; rw [rem3Of4_val]; dsimp only
      have hnk : k.1 ≠ (F.dirs 0).1 := fun h => hk (Fin.ext h)
      rw [ite_eq_right (by omega)]; omega
  refine Prod.ext (OrientedSubcube.ext hdirsE ?_)
    (OrientedSubcube.ext (Function.Embedding.ext fun i => by fin_cases i; rfl) ?_)
  · ext j
    dsimp only
    rw [hdirsE]
    by_cases hj : j ∈ Set.range E.dirs
    · rcases hj with ⟨i, rfl⟩; rw [ite_eq_left ⟨i, rfl⟩, E.base_false i]
    · rw [ite_eq_right hj]; dsimp only [OrientedSubcube.comp]
      exact E.vertex_other F.base (fun i hi => hj ⟨i, hi⟩)
  · ext k
    change (if hk : k = F.dirs 0 then false
      else if hlt : k.1 < (F.dirs 0).1 then E.vertex F.base (E.dirs (rem3Of4 (F.dirs 0) ⟨k.1, by omega⟩))
      else E.vertex F.base (E.dirs (rem3Of4 (F.dirs 0) ⟨k.1 - 1, by omega⟩))) = F.base k
    split_ifs with hk hlt
    · rw [hk, F.base_false 0]
    · rw [E.vertex_dirs]
      congr 1; apply Fin.ext; rw [rem3Of4_val]; dsimp only; rw [ite_eq_left hlt]
    · rw [E.vertex_dirs]
      congr 1; apply Fin.ext; rw [rem3Of4_val]; dsimp only
      have hnk : k.1 ≠ (F.dirs 0).1 := fun h => hk (Fin.ext h)
      rw [ite_eq_right (by omega)]; omega

private lemma comp1_right_inv {n : ℕ}
    (q : (E1 : OrientedSubcube 1 n) × (Fin 4 × (Fin 3 ↪ {j : Fin n // j ≠ E1.dirs 0}))) :
    comp1To (comp1Inv q) = q := by
  rcases q with ⟨E1, d0, other⟩
  set dirsE := comp1Dirs E1 d0 other
  set E : OrientedSubcube 4 n := (comp1Inv ⟨E1, (d0, other)⟩).1
  set F : OrientedSubcube 1 4 := (comp1Inv ⟨E1, (d0, other)⟩).2
  have hE1 : E.comp F = E1 := by
    refine OrientedSubcube.ext ?_ ?_
    · refine Function.Embedding.ext fun i => by
        fin_cases i
        change (if hk : d0 = d0 then E1.dirs 0
          else if hlt : d0.1 < d0.1 then (other ⟨d0.1, by omega⟩).1
          else (other ⟨d0.1 - 1, by omega⟩).1) = E1.dirs 0
        exact dite_eq_left rfl
    · ext j
      dsimp only [OrientedSubcube.comp]
      by_cases hj : j ∈ Set.range dirsE
      · rcases hj with ⟨k, rfl⟩
        have hEd : E.dirs = dirsE := rfl
        rw [← hEd, E.vertex_dirs]
        change (if hk : k = d0 then false
          else if hlt : k.1 < d0.1 then E1.base (other ⟨k.1, by omega⟩).1
          else E1.base (other ⟨k.1 - 1, by omega⟩).1) =
          E1.base (if hk : k = d0 then E1.dirs 0
            else if hlt : k.1 < d0.1 then (other ⟨k.1, by omega⟩).1
            else (other ⟨k.1 - 1, by omega⟩).1)
        split_ifs with hk hlt
        · exact (E1.base_false 0).symm
        · rfl
        · rfl
      · have hEd : E.dirs = dirsE := rfl
        rw [E.vertex_other _ (fun k hk => hj ⟨k, hEd ▸ hk⟩)]
        dsimp only [E, comp1Inv]
        exact ite_eq_right hj
  change (⟨E.comp F, (F.dirs 0, comp1Other E F)⟩ :
      (t : OrientedSubcube 1 n) × (Fin 4 × (Fin 3 ↪ {j : Fin n // j ≠ t.dirs 0}))) =
    ⟨E1, (d0, other)⟩
  have hFdir : F.dirs 0 = d0 := rfl
  refine sigma_prod_emb_ext (P := fun t : OrientedSubcube 1 n => {j : Fin n // j ≠ t.dirs 0})
    hE1 hFdir fun i => ?_
  refine (Subtype.heq_iff_coe_eq (fun j => by rw [hE1])).mpr ?_
  change (if hk : rem3Of4 d0 i = d0 then E1.dirs 0
    else if hlt : (rem3Of4 d0 i).1 < d0.1 then (other ⟨(rem3Of4 d0 i).1, by omega⟩).1
    else (other ⟨(rem3Of4 d0 i).1 - 1, by omega⟩).1) = (other i).1
  have hne : rem3Of4 d0 i ≠ d0 := fun h => by
    have hv := congrArg Fin.val h; rw [rem3Of4_val] at hv; split_ifs at hv <;> omega
  rw [dite_eq_right hne]
  by_cases hi : i.1 < d0.1
  · have hlt : (rem3Of4 d0 i).1 < d0.1 := by rw [rem3Of4_val, ite_eq_left hi]; exact hi
    rw [dite_eq_left hlt]
    congr 1; congr 1; apply Fin.ext; dsimp only; rw [rem3Of4_val, ite_eq_left hi]
  · have hge : ¬ ((rem3Of4 d0 i).1 < d0.1) := by rw [rem3Of4_val, ite_eq_right hi]; omega
    rw [dite_eq_right hge]
    congr 1; congr 1; apply Fin.ext; dsimp only; rw [rem3Of4_val, ite_eq_right hi]; omega

/-- Exact bijection decomposing `(E, F) : OrientedSubcube 4 n × OrientedSubcube 1 4` into
`(E1 := E.comp F, d0 := F.dirs 0, other := E.dirs ∘ rem3Of4 d0)`. -/
private noncomputable def compSubcube1Equiv (n : ℕ) :
    (OrientedSubcube 4 n × OrientedSubcube 1 4) ≃
      (E1 : OrientedSubcube 1 n) × (Fin 4 × (Fin 3 ↪ {j : Fin n // j ≠ E1.dirs 0})) where
  toFun := comp1To
  invFun := comp1Inv
  left_inv := comp1_left_inv
  right_inv := comp1_right_inv

/-! ## Bijection 2: `OrientedSubcube 4 n × Fin 24` -/

private lemma face2FixedDirs_disj (idx : Fin 24) :
    (face2FixedDirs idx).1 ≠ (face2Subcube4 idx).dirs 0 ∧
    (face2FixedDirs idx).1 ≠ (face2Subcube4 idx).dirs 1 ∧
    (face2FixedDirs idx).2 ≠ (face2Subcube4 idx).dirs 0 ∧
    (face2FixedDirs idx).2 ≠ (face2Subcube4 idx).dirs 1 ∧
    (face2FixedDirs idx).1 ≠ (face2FixedDirs idx).2 := by
  revert idx; decide

private lemma axisPairs4_part (pairIdx : Fin 6) :
    let ac := activeAxisPairs4.getD pairIdx.1 (2, 3)
    let fx := fixedAxisPairs4.getD pairIdx.1 (0, 1)
    ac.1 ≠ ac.2 ∧ fx.1 ≠ ac.1 ∧ fx.1 ≠ ac.2 ∧ fx.2 ≠ ac.1 ∧ fx.2 ≠ ac.2 ∧ fx.1 ≠ fx.2 ∧
      ∀ k : Fin 4, k = ac.1 ∨ k = ac.2 ∨ k = fx.1 ∨ k = fx.2 := by
  revert pairIdx; decide

private lemma face2_inv_idx_eq (idx : Fin 24) :
    4 * (idx.1 / 4) +
      (if (face2Subcube4 idx).base (face2FixedDirs idx).1 then 2 else 0) +
      (if (face2Subcube4 idx).base (face2FixedDirs idx).2 then 1 else 0) = idx.1 := by
  revert idx; decide

private lemma face2_inv_dir_arg (idx : Fin 24) (k : Fin 4) :
    let pairIdx : Fin 6 := ⟨idx.1 / 4, by omega⟩
    let ac := activeAxisPairs4.getD pairIdx.1 (2, 3)
    let fx := fixedAxisPairs4.getD pairIdx.1 (0, 1)
    (if k = ac.1 then (face2Subcube4 idx).dirs 0
     else if k = ac.2 then (face2Subcube4 idx).dirs 1
     else if k = fx.1 then (face2FixedDirs idx).1
     else (face2FixedDirs idx).2) = k := by
  revert idx k; decide

private lemma fin24_bound (p : Fin 6) (x y : Bool) :
    4 * p.1 + (if x then 2 else 0) + (if y then 1 else 0) < 24 := by
  revert p x y; decide

private def mkDirs4 {n : ℕ} (E2 : OrientedSubcube 2 n) (pairIdx : Fin 6)
    (extDirs : Fin 2 ↪ {j : Fin n // j ∉ Set.range E2.dirs}) : Fin 4 ↪ Fin n :=
  let ac := activeAxisPairs4.getD pairIdx.1 (2, 3)
  let fx := fixedAxisPairs4.getD pairIdx.1 (0, 1)
  let fn : Fin 4 → Fin n := fun k =>
    if k = ac.1 then E2.dirs 0
    else if k = ac.2 then E2.dirs 1
    else if k = fx.1 then (extDirs 0).1
    else (extDirs 1).1
  ⟨fn, by
    intro a b hab
    have hpart := axisPairs4_part pairIdx
    dsimp only [ac, fx] at hpart
    have h01 : E2.dirs 0 ≠ E2.dirs 1 := fun h => by have := E2.dirs.injective h; omega
    have he01 : (extDirs 0).1 ≠ (extDirs 1).1 := fun h => by
      have := extDirs.injective (Subtype.ext h); omega
    have hnot0 : ∀ i : Fin 2, (extDirs 0).1 ≠ E2.dirs i := fun i h => (extDirs 0).2 ⟨i, h.symm⟩
    have hnot1 : ∀ i : Fin 2, (extDirs 1).1 ≠ E2.dirs i := fun i h => (extDirs 1).2 ⟨i, h.symm⟩
    have hf0 : fn ac.1 = E2.dirs 0 := ite_eq_left rfl
    have hf1 : fn ac.2 = E2.dirs 1 := by
      dsimp only [fn]; rw [ite_eq_right hpart.1.symm, ite_eq_left rfl]
    have hf2 : fn fx.1 = (extDirs 0).1 := by
      dsimp only [fn]; rw [ite_eq_right hpart.2.1, ite_eq_right hpart.2.2.1, ite_eq_left rfl]
    have hf3 : fn fx.2 = (extDirs 1).1 := by
      dsimp only [fn]; rw [ite_eq_right hpart.2.2.2.1, ite_eq_right hpart.2.2.2.2.1, ite_eq_right hpart.2.2.2.2.2.1.symm]
    rcases hpart.2.2.2.2.2.2 a with rfl | rfl | rfl | rfl <;>
      rcases hpart.2.2.2.2.2.2 b with rfl | rfl | rfl | rfl
    all_goals first
      | rfl
      | (rw [hf0, hf1] at hab; exact absurd hab h01)
      | (rw [hf1, hf0] at hab; exact absurd hab.symm h01)
      | (rw [hf2, hf3] at hab; exact absurd hab he01)
      | (rw [hf3, hf2] at hab; exact absurd hab.symm he01)
      | (rw [hf0, hf2] at hab; exact absurd hab.symm (hnot0 0))
      | (rw [hf2, hf0] at hab; exact absurd hab (hnot0 0))
      | (rw [hf1, hf2] at hab; exact absurd hab.symm (hnot0 1))
      | (rw [hf2, hf1] at hab; exact absurd hab (hnot0 1))
      | (rw [hf0, hf3] at hab; exact absurd hab.symm (hnot1 0))
      | (rw [hf3, hf0] at hab; exact absurd hab (hnot1 0))
      | (rw [hf1, hf3] at hab; exact absurd hab.symm (hnot1 1))
      | (rw [hf3, hf1] at hab; exact absurd hab (hnot1 1))⟩

private def comp2Ext {n : ℕ} (E : OrientedSubcube 4 n) (idx : Fin 24) :
    Fin 2 ↪ {j : Fin n // j ∉ Set.range (E.comp (face2Subcube4 idx)).dirs} :=
  ⟨fun i =>
    if i.1 = 0 then
      ⟨E.dirs (face2FixedDirs idx).1, by
        rintro ⟨a, ha⟩
        have h := E.dirs.injective ha
        have hd := face2FixedDirs_disj idx
        fin_cases a
        · exact hd.1 h.symm
        · exact hd.2.1 h.symm⟩
    else
      ⟨E.dirs (face2FixedDirs idx).2, by
        rintro ⟨a, ha⟩
        have h := E.dirs.injective ha
        have hd := face2FixedDirs_disj idx
        fin_cases a
        · exact hd.2.2.1 h.symm
        · exact hd.2.2.2.1 h.symm⟩,
   fun a b hab => by
    have hd := face2FixedDirs_disj idx
    fin_cases a <;> fin_cases b <;> try rfl
    · exfalso; exact hd.2.2.2.2 (E.dirs.injective (congrArg Subtype.val hab))
    · exfalso; exact hd.2.2.2.2.symm (E.dirs.injective (congrArg Subtype.val hab))⟩

private noncomputable def comp2To {n : ℕ} (p : OrientedSubcube 4 n × Fin 24) :
    (E2 : OrientedSubcube 2 n) × (Fin 6 × (Fin 2 ↪ {j : Fin n // j ∉ Set.range E2.dirs})) :=
  ⟨p.1.comp (face2Subcube4 p.2), (⟨p.2.1 / 4, by omega⟩, comp2Ext p.1 p.2)⟩

private noncomputable def comp2Inv {n : ℕ}
    (q : (E2 : OrientedSubcube 2 n) × (Fin 6 × (Fin 2 ↪ {j : Fin n // j ∉ Set.range E2.dirs}))) :
    OrientedSubcube 4 n × Fin 24 :=
  let dirsE := mkDirs4 q.1 q.2.1 q.2.2
  let E : OrientedSubcube 4 n :=
    { dirs := dirsE
      base := fun j => if j ∈ Set.range dirsE then false else q.1.base j
      base_false := fun i => by simp }
  let b1 := q.1.base (q.2.2 0).1
  let b2 := q.1.base (q.2.2 1).1
  let idx : Fin 24 := ⟨4 * q.2.1.1 + (if b1 then 2 else 0) + (if b2 then 1 else 0),
    fin24_bound q.2.1 b1 b2⟩
  (E, idx)

private lemma comp2_left_inv {n : ℕ} (p : OrientedSubcube 4 n × Fin 24) :
    comp2Inv (comp2To p) = p := by
  rcases p with ⟨E, idx⟩
  dsimp only [comp2Inv, comp2To]
  have hdirsE : mkDirs4 (E.comp (face2Subcube4 idx)) ⟨idx.1 / 4, by omega⟩ (comp2Ext E idx) = E.dirs := by
    refine Function.Embedding.ext fun k => ?_
    change (if k = (activeAxisPairs4.getD (idx.1 / 4) (2, 3)).1 then E.dirs ((face2Subcube4 idx).dirs 0)
      else if k = (activeAxisPairs4.getD (idx.1 / 4) (2, 3)).2 then E.dirs ((face2Subcube4 idx).dirs 1)
      else if k = (fixedAxisPairs4.getD (idx.1 / 4) (0, 1)).1 then E.dirs (face2FixedDirs idx).1
      else E.dirs (face2FixedDirs idx).2) = E.dirs k
    have harg := face2_inv_dir_arg idx k
    dsimp only at harg
    have hpull :
        (if k = (activeAxisPairs4.getD (idx.1 / 4) (2, 3)).1 then E.dirs ((face2Subcube4 idx).dirs 0)
         else if k = (activeAxisPairs4.getD (idx.1 / 4) (2, 3)).2 then E.dirs ((face2Subcube4 idx).dirs 1)
         else if k = (fixedAxisPairs4.getD (idx.1 / 4) (0, 1)).1 then E.dirs (face2FixedDirs idx).1
         else E.dirs (face2FixedDirs idx).2) =
        E.dirs (if k = (activeAxisPairs4.getD (idx.1 / 4) (2, 3)).1 then (face2Subcube4 idx).dirs 0
         else if k = (activeAxisPairs4.getD (idx.1 / 4) (2, 3)).2 then (face2Subcube4 idx).dirs 1
         else if k = (fixedAxisPairs4.getD (idx.1 / 4) (0, 1)).1 then (face2FixedDirs idx).1
         else (face2FixedDirs idx).2) := by split_ifs <;> rfl
    rw [hpull, harg]
  refine Prod.ext (OrientedSubcube.ext hdirsE ?_) ?_
  · ext j
    dsimp only
    rw [hdirsE]
    by_cases hj : j ∈ Set.range E.dirs
    · rcases hj with ⟨i, rfl⟩; rw [ite_eq_left ⟨i, rfl⟩, E.base_false i]
    · rw [ite_eq_right hj]; dsimp only [OrientedSubcube.comp]
      exact E.vertex_other _ (fun i hi => hj ⟨i, hi⟩)
  · apply Fin.ext
    change 4 * (idx.1 / 4) +
      (if E.vertex (face2Subcube4 idx).base (E.dirs (face2FixedDirs idx).1) then 2 else 0) +
      (if E.vertex (face2Subcube4 idx).base (E.dirs (face2FixedDirs idx).2) then 1 else 0) = idx.1
    rw [E.vertex_dirs, E.vertex_dirs]
    exact face2_inv_idx_eq idx

private lemma comp2_right_inv {n : ℕ}
    (q : (E2 : OrientedSubcube 2 n) × (Fin 6 × (Fin 2 ↪ {j : Fin n // j ∉ Set.range E2.dirs}))) :
    comp2To (comp2Inv q) = q := by
  rcases q with ⟨E2, pairIdx, extDirs⟩
  set fx := fixedAxisPairs4.getD pairIdx.1 (0, 1)
  set ac := activeAxisPairs4.getD pairIdx.1 (2, 3)
  set b1 := E2.base (extDirs 0).1
  set b2 := E2.base (extDirs 1).1
  set idx : Fin 24 := ⟨4 * pairIdx.1 + (if b1 then 2 else 0) + (if b2 then 1 else 0),
    fin24_bound pairIdx b1 b2⟩
  have hpair_back : idx.1 / 4 = pairIdx.1 := by
    have h : ∀ (p : Fin 6) (x y : Bool), (4 * p.1 + (if x then 2 else 0) + (if y then 1 else 0)) / 4 = p.1 := by
      decide
    exact h pairIdx b1 b2
  have hb1_back : decide ((idx.1 / 2) % 2 = 1) = b1 := by
    have h : ∀ (p : Fin 6) (x y : Bool),
        decide (((4 * p.1 + (if x then 2 else 0) + (if y then 1 else 0)) / 2) % 2 = 1) = x := by
      decide
    exact h pairIdx b1 b2
  have hb2_back : decide (idx.1 % 2 = 1) = b2 := by
    have h : ∀ (p : Fin 6) (x y : Bool),
        decide ((4 * p.1 + (if x then 2 else 0) + (if y then 1 else 0)) % 2 = 1) = y := by
      decide
    exact h pairIdx b1 b2
  have hpart := axisPairs4_part pairIdx
  dsimp only [ac, fx] at hpart
  set dirsE := mkDirs4 E2 pairIdx extDirs
  set E : OrientedSubcube 4 n := (comp2Inv ⟨E2, (pairIdx, extDirs)⟩).1
  have hd0 : dirsE ac.1 = E2.dirs 0 := ite_eq_left rfl
  have hd1 : dirsE ac.2 = E2.dirs 1 := by
    change (if ac.2 = ac.1 then E2.dirs 0 else if ac.2 = ac.2 then E2.dirs 1
      else if ac.2 = fx.1 then (extDirs 0).1 else (extDirs 1).1) = E2.dirs 1
    rw [ite_eq_right hpart.1.symm, ite_eq_left rfl]
  have hd2 : dirsE fx.1 = (extDirs 0).1 := by
    change (if fx.1 = ac.1 then E2.dirs 0 else if fx.1 = ac.2 then E2.dirs 1
      else if fx.1 = fx.1 then (extDirs 0).1 else (extDirs 1).1) = (extDirs 0).1
    rw [ite_eq_right hpart.2.1, ite_eq_right hpart.2.2.1, ite_eq_left rfl]
  have hd3 : dirsE fx.2 = (extDirs 1).1 := by
    change (if fx.2 = ac.1 then E2.dirs 0 else if fx.2 = ac.2 then E2.dirs 1
      else if fx.2 = fx.1 then (extDirs 0).1 else (extDirs 1).1) = (extDirs 1).1
    rw [ite_eq_right hpart.2.2.2.1, ite_eq_right hpart.2.2.2.2.1, ite_eq_right hpart.2.2.2.2.2.1.symm]
  have hE2 : E.comp (face2Subcube4 idx) = E2 := by
    refine OrientedSubcube.ext ?_ ?_
    · refine Function.Embedding.ext fun i => ?_
      fin_cases i
      · change dirsE (activeAxisPairs4.getD (idx.1 / 4) (2, 3)).1 = E2.dirs 0
        rw [hpair_back]; exact hd0
      · change dirsE (activeAxisPairs4.getD (idx.1 / 4) (2, 3)).2 = E2.dirs 1
        rw [hpair_back]; exact hd1
    · ext j
      dsimp only [OrientedSubcube.comp]
      by_cases hj : j ∈ Set.range dirsE
      · rcases hj with ⟨k, rfl⟩
        have hEd : E.dirs = dirsE := rfl
        rw [← hEd, E.vertex_dirs, hEd]
        dsimp only [face2Subcube4]
        rw [hpair_back, hb1_back, hb2_back]
        rcases hpart.2.2.2.2.2.2 k with rfl | rfl | rfl | rfl
        · rw [hd0, ite_eq_right hpart.2.1.symm, ite_eq_right hpart.2.2.2.1.symm]; exact (E2.base_false 0).symm
        · rw [hd1, ite_eq_right hpart.2.2.1.symm, ite_eq_right hpart.2.2.2.2.1.symm]; exact (E2.base_false 1).symm
        · rw [hd2, ite_eq_left rfl]
        · rw [hd3, ite_eq_right hpart.2.2.2.2.2.1.symm, ite_eq_left rfl]
      · have hEd : E.dirs = dirsE := rfl
        rw [E.vertex_other _ (fun k hk => hj ⟨k, hEd ▸ hk⟩)]
        dsimp only [E, comp2Inv]
        exact ite_eq_right hj
  change (⟨E.comp (face2Subcube4 idx), ((⟨idx.1 / 4, by omega⟩ : Fin 6), comp2Ext E idx)⟩ :
      (t : OrientedSubcube 2 n) × (Fin 6 × (Fin 2 ↪ {j : Fin n // j ∉ Set.range t.dirs}))) =
    ⟨E2, (pairIdx, extDirs)⟩
  have hpair_fin : (⟨idx.1 / 4, by omega⟩ : Fin 6) = pairIdx := Fin.ext hpair_back
  refine sigma_prod_emb_ext (P := fun t : OrientedSubcube 2 n => {j : Fin n // j ∉ Set.range t.dirs})
    hE2 hpair_fin fun i => ?_
  refine (Subtype.heq_iff_coe_eq (fun j => by rw [hE2])).mpr ?_
  fin_cases i
  · change dirsE (fixedAxisPairs4.getD (idx.1 / 4) (0, 1)).1 = (extDirs 0).1
    rw [hpair_back]; exact hd2
  · change dirsE (fixedAxisPairs4.getD (idx.1 / 4) (0, 1)).2 = (extDirs 1).1
    rw [hpair_back]; exact hd3

/-- Exact bijection decomposing `(E, idx) : OrientedSubcube 4 n × Fin 24` into
`(E2 := E.comp (face2Subcube4 idx), pairIdx := idx / 4, extDirs := (E.dirs d1, E.dirs d2))`. -/
private noncomputable def compFace2Equiv (n : ℕ) :
    (OrientedSubcube 4 n × Fin 24) ≃
      (E2 : OrientedSubcube 2 n) × (Fin 6 × (Fin 2 ↪ {j : Fin n // j ∉ Set.range E2.dirs})) where
  toFun := comp2To
  invFun := comp2Inv
  left_inv := comp2_left_inv
  right_inv := comp2_right_inv

/-! ## Four Exact Averaging Lemmas over `OrientedSubcube 4 n` -/

/-- Exact edge sum over all oriented `Q₄`-subcubes:
`∑ E : OrientedSubcube 4 n, edgeCount (E.pullback G) = 4 * (n-1)(n-2)(n-3) * edgeCount G`. -/
theorem sum_oriented4_edgeCount {n : ℕ} {G : SimpleGraph (QVert n)} [DecidableRel G.Adj]
    (hG : G ≤ hypercubeGraph n) :
    (∑ E : OrientedSubcube 4 n, edgeCount (E.pullback G)) =
      4 * (n - 1).descFactorial 3 * edgeCount G := by
  have heq_in : ∀ E : OrientedSubcube 4 n,
      edgeCount (E.pullback G) =
      ∑ F : OrientedSubcube 1 4,
        if G.Adj (E.comp F).base (flipCoord (E.comp F).base ((E.comp F).dirs 0)) then 1 else 0 := by
    intro E
    have hE_le : E.pullback G ≤ hypercubeGraph 4 := by
      intro x y hxy
      rcases hG hxy with ⟨j, hj⟩
      by_cases hm : ∃ i : Fin 4, E.dirs i = j
      · rcases hm with ⟨i, rfl⟩
        exact ⟨i, E.vertex_injective (by rw [E.vertex_flip, hj])⟩
      · exfalso; push Not at hm
        have h1 := congrFun hj j
        rw [E.vertex_other y hm, flipCoord_apply_self, E.vertex_other x hm] at h1
        cases hb : E.base j <;> simp [hb] at h1
    rw [edgeCount_eq_card_oriented1 hE_le, Finset.card_filter]
    refine Finset.sum_congr rfl fun F _ => ?_
    simp only [OrientedSubcube.comp, OrientedSubcube.pullback, Function.Embedding.trans_apply,
      E.vertex_flip]
  simp_rw [heq_in]
  rw [← Fintype.sum_prod_type', Fintype.sum_equiv (compSubcube1Equiv n)
    (fun p => if G.Adj (p.1.comp p.2).base (flipCoord (p.1.comp p.2).base ((p.1.comp p.2).dirs 0)) then 1 else 0)
    (fun q => if G.Adj q.1.base (flipCoord q.1.base (q.1.dirs 0)) then 1 else 0) (fun _ => rfl)]
  rw [Fintype.sum_sigma]
  have hfib : ∀ E1 : OrientedSubcube 1 n,
      (∑ x : Fin 4 × (Fin 3 ↪ {j : Fin n // j ≠ E1.dirs 0}),
        if G.Adj E1.base (flipCoord E1.base (E1.dirs 0)) then (1 : ℕ) else 0) =
      4 * (n - 1).descFactorial 3 *
        (if G.Adj E1.base (flipCoord E1.base (E1.dirs 0)) then 1 else 0) := by
    intro E1
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_subtype_compl,
      Fintype.card_fin, Fintype.card_unique, smul_eq_mul]
  simp_rw [hfib, ← Finset.mul_sum, ← Finset.card_filter, ← edgeCount_eq_card_oriented1 hG]

/-- Exact dirty `Q₂`-face count sum over all oriented `Q₄`-subcubes:
`∑ E : OrientedSubcube 4 n, dirtyQ2Count4 (E.pullback G) = 6 * (n-2)(n-3) * (dirtyOrientedQ2 G).card`. -/
theorem sum_oriented4_dirtyQ2Count {n : ℕ} (G : SimpleGraph (QVert n)) [DecidableRel G.Adj] :
    (∑ E : OrientedSubcube 4 n, dirtyQ2Count4 (E.pullback G)) =
      6 * (n - 2).descFactorial 2 * (dirtyOrientedQ2 G).card := by
  have heq_in : ∀ E : OrientedSubcube 4 n,
      dirtyQ2Count4 (E.pullback G) =
      ∑ idx : Fin 24, if 3 ≤ q2EdgeCount G (E.comp (face2Subcube4 idx)) then 1 else 0 := by
    intro E
    rw [dirtyQ2Count4, Finset.card_filter]
    refine Finset.sum_congr rfl fun idx _ => by rw [q2EdgeCount_comp]
  simp_rw [heq_in]
  rw [← Fintype.sum_prod_type', Fintype.sum_equiv (compFace2Equiv n)
    (fun p => if 3 ≤ q2EdgeCount G (p.1.comp (face2Subcube4 p.2)) then 1 else 0)
    (fun q => if 3 ≤ q2EdgeCount G q.1 then 1 else 0) (fun _ => rfl)]
  rw [Fintype.sum_sigma]
  have hcard_compl : ∀ E2 : OrientedSubcube 2 n,
      Fintype.card {j : Fin n // j ∉ Set.range E2.dirs} = n - 2 := by
    intro E2
    have hrange : (Finset.univ.image E2.dirs).card = 2 := by
      rw [Finset.card_image_of_injective _ E2.dirs.injective, Finset.card_fin]
    have hfilt : (Finset.univ.filter fun j : Fin n => j ∉ Set.range E2.dirs) =
        Finset.univ \ Finset.univ.image E2.dirs := by
      ext j; simp [Set.mem_range]
    rw [Fintype.card_subtype, hfilt, Finset.card_sdiff, Finset.inter_univ, Finset.card_fin, hrange]
  have hfib : ∀ E2 : OrientedSubcube 2 n,
      (∑ _x : Fin 6 × (Fin 2 ↪ {j : Fin n // j ∉ Set.range E2.dirs}),
        if 3 ≤ q2EdgeCount G E2 then (1 : ℕ) else 0) =
      6 * (n - 2).descFactorial 2 * (if 3 ≤ q2EdgeCount G E2 then 1 else 0) := by
    intro E2
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_embedding_eq, Fintype.card_fin, hcard_compl E2, smul_eq_mul]
  simp_rw [hfib, ← Finset.mul_sum, ← Finset.card_filter]
  rfl

/-- Exact `Q₂ → Q₃` Kronecker PSD lower bound over all oriented `Q₄`-subcubes:
`∑ E : OrientedSubcube 4 n, q4Q2Score (q4Mask (E.pullback G)) ≥ -6 * N₂ * (n - 2) * D2_INT`. -/
theorem sum_oriented4_q4Q2Score_ge {n : ℕ} (G : SimpleGraph (QVert n)) [DecidableRel G.Adj] :
    -(6 * (Fintype.card (OrientedSubcube 2 n) : ℤ) * ((n - 2 : ℕ) : ℤ) * (D2_INT : ℤ)) ≤
      ∑ E : OrientedSubcube 4 n, q4Q2Score (q4Mask (E.pullback G)) := by
  have heq_in : ∀ E : OrientedSubcube 4 n,
      q4Q2Score (q4Mask (E.pullback G)) =
      ∑ idx : Fin 24,
        M2 (f2RowOfExt G (E.comp (face2Subcube4 idx)) (E.dirs (face2FixedDirs idx).2))
           (f2RowOfExt G (E.comp (face2Subcube4 idx)) (E.dirs (face2FixedDirs idx).1)) := by
    intro E
    rw [q4Q2Score_eq_sum_face2]
    refine Finset.sum_congr rfl fun idx _ => by
      rw [f2RowOfExt_comp, f2RowOfExt_comp]
  simp_rw [heq_in]
  rw [← Fintype.sum_prod_type', Fintype.sum_equiv (compFace2Equiv n)
    (fun p => M2 (f2RowOfExt G (p.1.comp (face2Subcube4 p.2)) (p.1.dirs (face2FixedDirs p.2).2))
                 (f2RowOfExt G (p.1.comp (face2Subcube4 p.2)) (p.1.dirs (face2FixedDirs p.2).1)))
    (fun q => M2 (f2RowOfExt G q.1 (q.2.2 1).1) (f2RowOfExt G q.1 (q.2.2 0).1)) (fun _ => rfl)]
  rw [Fintype.sum_sigma]
  have hcard_compl : ∀ E2 : OrientedSubcube 2 n,
      Fintype.card {j : Fin n // j ∉ Set.range E2.dirs} = n - 2 := by
    intro E2
    have hrange : (Finset.univ.image E2.dirs).card = 2 := by
      rw [Finset.card_image_of_injective _ E2.dirs.injective, Finset.card_fin]
    have hfilt : (Finset.univ.filter fun j : Fin n => j ∉ Set.range E2.dirs) =
        Finset.univ \ Finset.univ.image E2.dirs := by
      ext j; simp [Set.mem_range]
    rw [Fintype.card_subtype, hfilt, Finset.card_sdiff, Finset.inter_univ, Finset.card_fin, hrange]
  have hper_E2 : ∀ E2 : OrientedSubcube 2 n,
      -((n - 2 : ℕ) : ℤ) * (D2_INT : ℤ) ≤
        ∑ ext : Fin 2 ↪ {j : Fin n // j ∉ Set.range E2.dirs},
          M2 (f2RowOfExt G E2 (ext 1).1) (f2RowOfExt G E2 (ext 0).1) := by
    intro E2
    set S := {j : Fin n // j ∉ Set.range E2.dirs}
    -- Bijection between `Fin 2 ↪ S` and `{(a, b) : S × S | a ≠ b}`
    have hsum_off :
        ∑ ext : Fin 2 ↪ S, M2 (f2RowOfExt G E2 (ext 1).1) (f2RowOfExt G E2 (ext 0).1) =
        (∑ a : S, ∑ b : S, M2 (f2RowOfExt G E2 b.1) (f2RowOfExt G E2 a.1)) -
        (∑ a : S, M2 (f2RowOfExt G E2 a.1) (f2RowOfExt G E2 a.1)) := by
      have hbij :
          ∑ ext : Fin 2 ↪ S, M2 (f2RowOfExt G E2 (ext 1).1) (f2RowOfExt G E2 (ext 0).1) =
          ∑ p ∈ (Finset.univ : Finset (S × S)).filter (fun p => p.1 ≠ p.2),
            M2 (f2RowOfExt G E2 p.2.1) (f2RowOfExt G E2 p.1.1) := by
        refine Finset.sum_bij (fun ext _ => (ext 0, ext 1)) ?_ ?_ ?_ ?_
        · intro ext _
          rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, fun h => by have := ext.injective h; omega⟩
        · intro e1 _ e2 _ hab
          rcases Prod.mk.inj hab with ⟨h0, h1⟩
          exact Function.Embedding.ext fun i => by fin_cases i; exact h0; exact h1
        · intro p hp
          rw [Finset.mem_filter] at hp
          refine ⟨⟨fun i => if i.1 = 0 then p.1 else p.2, fun a b hab => by
            fin_cases a <;> fin_cases b <;> simp_all⟩, Finset.mem_univ _, rfl⟩
        · intro _ _; rfl
      rw [hbij]
      have hsplit :
          (∑ p ∈ (Finset.univ : Finset (S × S)).filter (fun p => p.1 ≠ p.2),
            M2 (f2RowOfExt G E2 p.2.1) (f2RowOfExt G E2 p.1.1)) +
          (∑ p ∈ (Finset.univ : Finset (S × S)).filter (fun p => p.1 = p.2),
            M2 (f2RowOfExt G E2 p.2.1) (f2RowOfExt G E2 p.1.1)) =
          ∑ a : S, ∑ b : S, M2 (f2RowOfExt G E2 b.1) (f2RowOfExt G E2 a.1) := by
        rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1 h2)]
        have hunion :
            (Finset.univ : Finset (S × S)).filter (fun p => p.1 ≠ p.2) ∪
            (Finset.univ : Finset (S × S)).filter (fun p => p.1 = p.2) = Finset.univ := by
          ext p; simp [em']
        rw [hunion, Fintype.sum_prod_type]
      have hdiag :
          (∑ p ∈ (Finset.univ : Finset (S × S)).filter (fun p => p.1 = p.2),
            M2 (f2RowOfExt G E2 p.2.1) (f2RowOfExt G E2 p.1.1)) =
          ∑ a : S, M2 (f2RowOfExt G E2 a.1) (f2RowOfExt G E2 a.1) := by
        symm
        refine Finset.sum_bij (fun a _ => (a, a))
          (fun a _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
          (fun _ _ _ _ h => (Prod.mk.inj h).1)
          (fun p hp => by
            rw [Finset.mem_filter] at hp
            exact ⟨p.1, Finset.mem_univ _, Prod.ext rfl hp.2⟩)
          (fun _ _ => rfl)
      linarith
    -- Full double sum is `≥ 0` by `HypercubeC6Turan.KroneckerSDP.gram_quadForm_nonneg`!
    have hpsd : (0 : ℤ) ≤ ∑ a : S, ∑ b : S, M2 (f2RowOfExt G E2 b.1) (f2RowOfExt G E2 a.1) := by
      let eqS : S ≃ Fin (Fintype.card S) := Fintype.equivFin S
      have hre :
          (∑ a : S, ∑ b : S, M2 (f2RowOfExt G E2 b.1) (f2RowOfExt G E2 a.1)) =
          ∑ i : Fin (Fintype.card S), ∑ j : Fin (Fintype.card S),
            (1 : ℤ) * (1 : ℤ) * (∑ k : Fin Q2_DIM,
              f2Row (f2RowOfExt G E2 (eqS.symm i).1) k * f2Row (f2RowOfExt G E2 (eqS.symm j).1) k) := by
        rw [Fintype.sum_equiv eqS _ (fun i => ∑ b : S, M2 (f2RowOfExt G E2 b.1) (f2RowOfExt G E2 (eqS.symm i).1))
          (fun a => by simp)]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Fintype.sum_equiv eqS _
          (fun j => (1 : ℤ) * (1 : ℤ) * (∑ k : Fin Q2_DIM,
            f2Row (f2RowOfExt G E2 (eqS.symm i).1) k * f2Row (f2RowOfExt G E2 (eqS.symm j).1) k))
          (fun b => by rw [M2_symm]; simp [M2])]
      rw [hre]
      exact HypercubeC6Turan.KroneckerSDP.gram_quadForm_nonneg
        (fun i k => f2Row (f2RowOfExt G E2 (eqS.symm i).1) k) (fun _ => (1 : ℤ))
    have hdiag_le : ∑ a : S, M2 (f2RowOfExt G E2 a.1) (f2RowOfExt G E2 a.1) ≤
        ((n - 2 : ℕ) : ℤ) * (D2_INT : ℤ) := by
      calc ∑ a : S, M2 (f2RowOfExt G E2 a.1) (f2RowOfExt G E2 a.1)
          ≤ ∑ _a : S, (D2_INT : ℤ) :=
            Finset.sum_le_sum fun a _ => M2_diag_le_D2 _ (f2RowOfExt_lt G E2 a.1)
        _ = (Fintype.card S : ℤ) * (D2_INT : ℤ) := by simp
        _ = ((n - 2 : ℕ) : ℤ) * (D2_INT : ℤ) := by rw [hcard_compl E2]
    linarith
  have hsum_all :
      ∑ E2 : OrientedSubcube 2 n, ∑ _p : Fin 6,
        ∑ ext : Fin 2 ↪ {j : Fin n // j ∉ Set.range E2.dirs},
          M2 (f2RowOfExt G E2 (ext 1).1) (f2RowOfExt G E2 (ext 0).1) ≥
      -(6 * (Fintype.card (OrientedSubcube 2 n) : ℤ) * ((n - 2 : ℕ) : ℤ) * (D2_INT : ℤ)) := by
    calc -(6 * (Fintype.card (OrientedSubcube 2 n) : ℤ) * ((n - 2 : ℕ) : ℤ) * (D2_INT : ℤ))
        = ∑ _E2 : OrientedSubcube 2 n, ∑ _p : Fin 6, -((n - 2 : ℕ) : ℤ) * (D2_INT : ℤ) := by
          simp; ring
      _ ≤ ∑ E2 : OrientedSubcube 2 n, ∑ _p : Fin 6,
            ∑ ext : Fin 2 ↪ {j : Fin n // j ∉ Set.range E2.dirs},
              M2 (f2RowOfExt G E2 (ext 1).1) (f2RowOfExt G E2 (ext 0).1) :=
          Finset.sum_le_sum fun E2 _ => Finset.sum_le_sum fun _ _ => hper_E2 E2
  simpa only [Fintype.sum_prod_type] using hsum_all

private lemma fin3_third (a b : Fin 3) (h : a ≠ b) :
    ∃ c : Fin 3, c ≠ a ∧ c ≠ b ∧ ∀ k : Fin 3, k = a ∨ k = b ∨ k = c := by
  revert a b; decide

/-- Exact `Q₁ → Q₂` Kronecker PSD lower bound over all oriented `Q₄`-subcubes (`n ≥ 4`):
`∑ E, ∑ f, q1ScoreQ3(E|_f) ≥ -12 * (n - 3) * (n - 1) * N₁ * D1_INT`. -/
theorem sum_oriented4_q4Q1Score_ge {n : ℕ} (hn : 4 ≤ n)
    (G : SimpleGraph (QVert n)) [DecidableRel G.Adj] :
    -(12 * ((n - 3 : ℕ) : ℤ) * ((n - 1 : ℕ) : ℤ) * (Fintype.card (OrientedSubcube 1 n) : ℤ) * (D1_INT : ℤ)) ≤
      ∑ E : OrientedSubcube 4 n,
        ∑ f : Fin 8,
          q1ScoreQ3 f1EmptyRows f1EdgeRows (facetMask (q4Mask (E.pullback G)) f) := by
  have h2 :
      2 * (∑ E : OrientedSubcube 4 n, ∑ f : Fin 8,
          q1ScoreQ3 f1EmptyRows f1EdgeRows (facetMask (q4Mask (E.pullback G)) f)) =
      ∑ E : OrientedSubcube 4 n, ∑ F : OrientedSubcube 1 4,
        ∑ cA : Fin 4, ∑ cB : Fin 4,
          if cA ≠ F.dirs 0 ∧ cB ≠ F.dirs 0 ∧ cA ≠ cB then
            M1 (q1Bit G (E.comp F)) (extQ1Mask G (E.comp F) (E.dirs cA)) (extQ1Mask G (E.comp F) (E.dirs cB))
          else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun E _ => ?_
    rw [two_mul_q4Q1Score_eq_sum_oriented1]
    refine Finset.sum_congr rfl fun F _ => Finset.sum_congr rfl fun cA _ =>
      Finset.sum_congr rfl fun cB _ => by
        split_ifs
        · rw [q1Bit_comp, extQ1Mask_comp, extQ1Mask_comp]
        · rfl
  -- Push through `compSubcube1Equiv n`: for fixed `(E1, d0, other)`, the `(cA, cB)` sum is the sum
  -- over all `6` pairs `(iA ≠ iB)` in `Fin 3` of `M1 (q1Bit G E1) (ext (other iA)) (ext (other iB))`!
  have hre :
      (∑ E : OrientedSubcube 4 n, ∑ F : OrientedSubcube 1 4,
        ∑ cA : Fin 4, ∑ cB : Fin 4,
          if cA ≠ F.dirs 0 ∧ cB ≠ F.dirs 0 ∧ cA ≠ cB then
            M1 (q1Bit G (E.comp F)) (extQ1Mask G (E.comp F) (E.dirs cA)) (extQ1Mask G (E.comp F) (E.dirs cB))
          else 0) =
      ∑ E1 : OrientedSubcube 1 n, ∑ _d0 : Fin 4,
        ∑ other : Fin 3 ↪ {j : Fin n // j ≠ E1.dirs 0},
          ∑ iA : Fin 3, ∑ iB : Fin 3,
            if iA ≠ iB then
              M1 (q1Bit G E1) (extQ1Mask G E1 (other iA).1) (extQ1Mask G E1 (other iB).1)
            else 0 := by
    rw [← Fintype.sum_prod_type', Fintype.sum_equiv (compSubcube1Equiv n) _
      (fun q => ∑ iA : Fin 3, ∑ iB : Fin 3,
        if iA ≠ iB then
          M1 (q1Bit G q.1) (extQ1Mask G q.1 (q.2.2 iA).1) (extQ1Mask G q.1 (q.2.2 iB).1)
        else 0)
      (fun p => by
        rcases p with ⟨E, F⟩
        dsimp only [compSubcube1Equiv, comp1To, comp1Other, Equiv.coe_fn_mk]
        -- Bijection between `{c : Fin 4 | c ≠ F.dirs 0}` and `Fin 3` via `rem3Of4 (F.dirs 0)`
        have hrem_bij : ∀ f : Fin 4 → ℤ,
            (∑ c : Fin 4, if c ≠ F.dirs 0 then f c else 0) =
            ∑ i : Fin 3, f (rem3Of4 (F.dirs 0) i) := by
          intro f
          rw [← Finset.sum_filter]
          symm
          refine Finset.sum_bij (fun i _ => rem3Of4 (F.dirs 0) i) ?_ ?_ ?_ (fun _ _ => rfl)
          · intro i _
            rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, fun h => ?_⟩
            have hv := congrArg Fin.val h; rw [rem3Of4_val] at hv; split_ifs at hv <;> omega
          · intro a _ b _ h; exact (rem3Of4 (F.dirs 0)).injective h
          · intro c hc
            rw [Finset.mem_filter] at hc
            have hne : c.1 ≠ (F.dirs 0).1 := fun h => hc.2 (Fin.ext h)
            by_cases hlt : c.1 < (F.dirs 0).1
            · refine ⟨⟨c.1, by omega⟩, Finset.mem_univ _, Fin.ext ?_⟩
              rw [rem3Of4_val]; dsimp only; rw [ite_eq_left hlt]
            · refine ⟨⟨c.1 - 1, by omega⟩, Finset.mem_univ _, Fin.ext ?_⟩
              rw [rem3Of4_val]; dsimp only; rw [ite_eq_right (by omega)]; omega
        have hlhs_rw :
            (∑ cA : Fin 4, ∑ cB : Fin 4,
              if cA ≠ F.dirs 0 ∧ cB ≠ F.dirs 0 ∧ cA ≠ cB then
                M1 (q1Bit G (E.comp F)) (extQ1Mask G (E.comp F) (E.dirs cA)) (extQ1Mask G (E.comp F) (E.dirs cB))
              else 0) =
            ∑ cA : Fin 4, if cA ≠ F.dirs 0 then
              (∑ cB : Fin 4, if cB ≠ F.dirs 0 then
                if cA ≠ cB then
                  M1 (q1Bit G (E.comp F)) (extQ1Mask G (E.comp F) (E.dirs cA)) (extQ1Mask G (E.comp F) (E.dirs cB))
                else 0 else 0) else 0 := by
          refine Finset.sum_congr rfl fun cA _ => ?_
          by_cases hA : cA ≠ F.dirs 0
          · rw [ite_eq_left hA]; refine Finset.sum_congr rfl fun cB _ => by
              by_cases hB : cB ≠ F.dirs 0 <;> simp [hA, hB]
          · rw [ite_eq_right hA]; exact Finset.sum_eq_zero fun cB _ => by simp [hA]
        rw [hlhs_rw, hrem_bij]
        refine Finset.sum_congr rfl fun iA _ => ?_
        rw [hrem_bij]
        refine Finset.sum_congr rfl fun iB _ => ?_
        simp only [(rem3Of4 (F.dirs 0)).injective.ne_iff]
        rfl)]
    simp only [Fintype.sum_sigma, Fintype.sum_prod_type]
  -- Now for each fixed `E1`, swap the `(iA, iB)` and `other` sums!
  have hper_E1 : ∀ E1 : OrientedSubcube 1 n,
      -(6 * ((n - 3 : ℕ) : ℤ) * ((n - 1 : ℕ) : ℤ) * (D1_INT : ℤ)) ≤
        ∑ other : Fin 3 ↪ {j : Fin n // j ≠ E1.dirs 0},
          ∑ iA : Fin 3, ∑ iB : Fin 3,
            if iA ≠ iB then
              M1 (q1Bit G E1) (extQ1Mask G E1 (other iA).1) (extQ1Mask G E1 (other iB).1)
            else 0 := by
    intro E1
    set S := {j : Fin n // j ≠ E1.dirs 0}
    have hcardS : Fintype.card S = n - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    -- For each fixed `(iA ≠ iB)` in `Fin 3`, summing over `other : Fin 3 ↪ S` hits each distinct
    -- pair `(a ≠ b) ∈ S × S` exactly `n - 3` times!
    have hpair_count : ∀ (iA iB : Fin 3), iA ≠ iB →
        (∑ other : Fin 3 ↪ S, M1 (q1Bit G E1) (extQ1Mask G E1 (other iA).1) (extQ1Mask G E1 (other iB).1)) =
        ((n - 3 : ℕ) : ℤ) *
          ∑ p ∈ (Finset.univ : Finset (S × S)).filter (fun p => p.1 ≠ p.2),
            M1 (q1Bit G E1) (extQ1Mask G E1 p.1.1) (extQ1Mask G E1 p.2.1) := by
      intro iA iB hAB
      obtain ⟨iC, hAC, hBC, hcov3⟩ := fin3_third iA iB hAB
      -- Bijection `(Fin 3 ↪ S) ≃ (p : {p : S × S // p.1 ≠ p.2}) × {c : S // c ≠ p.1.1 ∧ c ≠ p.1.2}`
      let eq3 : (Fin 3 ↪ S) ≃ (p : {p : S × S // p.1 ≠ p.2}) × {c : S // c ≠ p.1.1 ∧ c ≠ p.1.2} :=
        { toFun := fun other =>
            ⟨⟨(other iA, other iB), fun h => hAB (other.injective h)⟩,
             ⟨other iC, fun h => hAC (other.injective h), fun h => hBC (other.injective h)⟩⟩
          invFun := fun q =>
            ⟨fun k => if k = iA then q.1.1.1 else if k = iB then q.1.1.2 else q.2.1,
             fun x y hxy => by
              rcases hcov3 x with rfl | rfl | rfl <;> rcases hcov3 y with rfl | rfl | rfl <;>
                simp only [↓reduceIte, hAB.symm, hAC, hBC] at hxy
              all_goals first
                | rfl
                | exact absurd hxy q.1.2
                | exact absurd hxy.symm q.1.2
                | exact absurd hxy.symm q.2.2.1
                | exact absurd hxy q.2.2.1
                | exact absurd hxy.symm q.2.2.2
                | exact absurd hxy q.2.2.2⟩
          left_inv := fun other => by
            ext k; rcases hcov3 k with rfl | rfl | rfl <;> simp [hAB.symm, hAC, hBC]
          right_inv := fun q => by
            rcases q with ⟨⟨⟨a, b⟩, hab⟩, ⟨c, hc⟩⟩
            refine Sigma.ext (Subtype.ext (Prod.ext (by simp) (by simp [hAB.symm]))) ?_
            refine (Subtype.heq_iff_coe_eq (fun x => by simp [hAB.symm])).mpr ?_
            simp [hAC, hBC] }
      rw [Fintype.sum_equiv eq3
        (fun other => M1 (q1Bit G E1) (extQ1Mask G E1 (other iA).1) (extQ1Mask G E1 (other iB).1))
        (fun q => M1 (q1Bit G E1) (extQ1Mask G E1 q.1.1.1.1) (extQ1Mask G E1 q.1.1.2.1))
        (fun _ => rfl), Fintype.sum_sigma]
      have hcard_c : ∀ p : {p : S × S // p.1 ≠ p.2},
          Fintype.card {c : S // c ≠ p.1.1 ∧ c ≠ p.1.2} = n - 3 := by
        intro p
        have hfilt : (Finset.univ.filter fun c : S => c ≠ p.1.1 ∧ c ≠ p.1.2) =
            Finset.univ \ ({p.1.1, p.1.2} : Finset S) := by ext c; simp
        rw [Fintype.card_subtype, hfilt, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
          hcardS, Finset.card_pair p.2]
        omega
      simp_rw [Finset.sum_const, Finset.card_univ, hcard_c, nsmul_eq_mul, ← Finset.mul_sum]
      congr 1
      symm
      exact Finset.sum_subtype (Finset.univ.filter fun p : S × S => p.1 ≠ p.2)
        (fun p => by simp)
        (fun p => M1 (q1Bit G E1) (extQ1Mask G E1 p.1.1) (extQ1Mask G E1 p.2.1))
    -- Swap sums and collect the `6` pairs `(iA ≠ iB)` in `Fin 3 × Fin 3`
    have hswap :
        (∑ other : Fin 3 ↪ S, ∑ iA : Fin 3, ∑ iB : Fin 3,
          if iA ≠ iB then M1 (q1Bit G E1) (extQ1Mask G E1 (other iA).1) (extQ1Mask G E1 (other iB).1) else 0) =
        6 * ((n - 3 : ℕ) : ℤ) *
          ∑ p ∈ (Finset.univ : Finset (S × S)).filter (fun p => p.1 ≠ p.2),
            M1 (q1Bit G E1) (extQ1Mask G E1 p.1.1) (extQ1Mask G E1 p.2.1) := by
      have h1 : ∀ f : (Fin 3 ↪ S) → Fin 3 → Fin 3 → ℤ,
          (∑ other : Fin 3 ↪ S, ∑ iA : Fin 3, ∑ iB : Fin 3, f other iA iB) =
          ∑ iA : Fin 3, ∑ iB : Fin 3, ∑ other : Fin 3 ↪ S, f other iA iB := fun f => by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun iA _ => Finset.sum_comm
      rw [h1]
      have hinner : ∀ iA iB : Fin 3,
          (∑ other : Fin 3 ↪ S,
            if iA ≠ iB then M1 (q1Bit G E1) (extQ1Mask G E1 (other iA).1) (extQ1Mask G E1 (other iB).1) else 0) =
          if iA ≠ iB then
            ((n - 3 : ℕ) : ℤ) *
              ∑ p ∈ (Finset.univ : Finset (S × S)).filter (fun p => p.1 ≠ p.2),
                M1 (q1Bit G E1) (extQ1Mask G E1 p.1.1) (extQ1Mask G E1 p.2.1)
          else 0 := by
        intro iA iB
        by_cases h : iA ≠ iB
        · rw [ite_eq_left h]; simp_rw [ite_eq_left h]; exact hpair_count iA iB h
        · rw [ite_eq_right h]; exact Finset.sum_eq_zero fun _ _ => ite_eq_right h
      simp_rw [hinner, Fin.sum_univ_three]
      rw [ite_eq_right (by decide), ite_eq_left (by decide), ite_eq_left (by decide),
          ite_eq_left (by decide), ite_eq_right (by decide), ite_eq_left (by decide),
          ite_eq_left (by decide), ite_eq_left (by decide), ite_eq_right (by decide)]
      ring
    rw [hswap]
    -- Bound the off-diagonal sum via `HypercubeC6Turan.KroneckerSDP.gram_quadForm_nonneg` + `M1_diag_le_D1`!
    have hoff_ge : -((n - 1 : ℕ) : ℤ) * (D1_INT : ℤ) ≤
        ∑ p ∈ (Finset.univ : Finset (S × S)).filter (fun p => p.1 ≠ p.2),
          M1 (q1Bit G E1) (extQ1Mask G E1 p.1.1) (extQ1Mask G E1 p.2.1) := by
      have hsplit :
          (∑ p ∈ (Finset.univ : Finset (S × S)).filter (fun p => p.1 ≠ p.2),
            M1 (q1Bit G E1) (extQ1Mask G E1 p.1.1) (extQ1Mask G E1 p.2.1)) +
          (∑ a : S, M1 (q1Bit G E1) (extQ1Mask G E1 a.1) (extQ1Mask G E1 a.1)) =
          ∑ a : S, ∑ b : S, M1 (q1Bit G E1) (extQ1Mask G E1 a.1) (extQ1Mask G E1 b.1) := by
        have hdiag :
            (∑ p ∈ (Finset.univ : Finset (S × S)).filter (fun p => p.1 = p.2),
              M1 (q1Bit G E1) (extQ1Mask G E1 p.1.1) (extQ1Mask G E1 p.2.1)) =
            ∑ a : S, M1 (q1Bit G E1) (extQ1Mask G E1 a.1) (extQ1Mask G E1 a.1) := by
          symm
          refine Finset.sum_bij (fun a _ => (a, a))
            (fun a _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
            (fun _ _ _ _ h => (Prod.mk.inj h).1)
            (fun p hp => by rw [Finset.mem_filter] at hp; exact ⟨p.1, Finset.mem_univ _, Prod.ext rfl hp.2⟩)
            (fun _ _ => rfl)
        rw [← hdiag, ← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1 h2)]
        have hunion :
            (Finset.univ : Finset (S × S)).filter (fun p => p.1 ≠ p.2) ∪
            (Finset.univ : Finset (S × S)).filter (fun p => p.1 = p.2) = Finset.univ := by
          ext p; simp [em']
        rw [hunion, Fintype.sum_prod_type]
      have hpsd : (0 : ℤ) ≤ ∑ a : S, ∑ b : S, M1 (q1Bit G E1) (extQ1Mask G E1 a.1) (extQ1Mask G E1 b.1) := by
        let eqS : S ≃ Fin (Fintype.card S) := Fintype.equivFin S
        have hreS :
            (∑ a : S, ∑ b : S, M1 (q1Bit G E1) (extQ1Mask G E1 a.1) (extQ1Mask G E1 b.1)) =
            ∑ i : Fin (Fintype.card S), ∑ j : Fin (Fintype.card S),
              (1 : ℤ) * (1 : ℤ) * (∑ k : Fin 3,
                f1Row (q1Bit G E1) (extQ1Mask G E1 (eqS.symm i).1) k *
                f1Row (q1Bit G E1) (extQ1Mask G E1 (eqS.symm j).1) k) := by
          rw [Fintype.sum_equiv eqS _ (fun i => ∑ b : S, M1 (q1Bit G E1) (extQ1Mask G E1 (eqS.symm i).1) (extQ1Mask G E1 b.1))
            (fun a => by simp)]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Fintype.sum_equiv eqS _
            (fun j => (1 : ℤ) * (1 : ℤ) * (∑ k : Fin 3,
              f1Row (q1Bit G E1) (extQ1Mask G E1 (eqS.symm i).1) k *
              f1Row (q1Bit G E1) (extQ1Mask G E1 (eqS.symm j).1) k))
            (fun b => by
              simp [M1_eq_sum_f1Row (q1Bit_lt G E1) (extQ1Mask_lt G E1 _) (extQ1Mask_lt G E1 _)])]
        rw [hreS]
        exact HypercubeC6Turan.KroneckerSDP.gram_quadForm_nonneg
          (fun i k => f1Row (q1Bit G E1) (extQ1Mask G E1 (eqS.symm i).1) k) (fun _ => (1 : ℤ))
      have hdiag_le : ∑ a : S, M1 (q1Bit G E1) (extQ1Mask G E1 a.1) (extQ1Mask G E1 a.1) ≤
          ((n - 1 : ℕ) : ℤ) * (D1_INT : ℤ) := by
        calc ∑ a : S, M1 (q1Bit G E1) (extQ1Mask G E1 a.1) (extQ1Mask G E1 a.1)
            ≤ ∑ _a : S, (D1_INT : ℤ) :=
              Finset.sum_le_sum fun a _ => M1_diag_le_D1 (q1Bit_lt G E1) (extQ1Mask_lt G E1 a.1)
          _ = (Fintype.card S : ℤ) * (D1_INT : ℤ) := by simp
          _ = ((n - 1 : ℕ) : ℤ) * (D1_INT : ℤ) := by rw [hcardS]
      linarith
    have hcoeff : (0 : ℤ) ≤ 6 * ((n - 3 : ℕ) : ℤ) := by positivity
    nlinarith
  have hsum2 :
      -(24 * ((n - 3 : ℕ) : ℤ) * ((n - 1 : ℕ) : ℤ) * (Fintype.card (OrientedSubcube 1 n) : ℤ) * (D1_INT : ℤ)) ≤
        2 * (∑ E : OrientedSubcube 4 n, ∑ f : Fin 8,
          q1ScoreQ3 f1EmptyRows f1EdgeRows (facetMask (q4Mask (E.pullback G)) f)) := by
    rw [h2, hre]
    calc -(24 * ((n - 3 : ℕ) : ℤ) * ((n - 1 : ℕ) : ℤ) * (Fintype.card (OrientedSubcube 1 n) : ℤ) * (D1_INT : ℤ))
        = ∑ _E1 : OrientedSubcube 1 n, ∑ _d0 : Fin 4,
            -(6 * ((n - 3 : ℕ) : ℤ) * ((n - 1 : ℕ) : ℤ) * (D1_INT : ℤ)) := by simp; ring
      _ ≤ _ := Finset.sum_le_sum fun E1 _ => Finset.sum_le_sum fun _ _ => hper_E1 E1
  linarith

/-! ## Master Finite-`n` Edge Density Inequality (`n ≥ 4`) -/

/-- Exact three-term finite-`n` edge density bound for every `C₆`-free subgraph `G ≤ Qₙ` (`n ≥ 4`):
`edgeDensity G ≤ 36037459 / 100663296 + 236320301 / (1048576 * (n - 1))`
`                 + 1394529 / (1048576 * (n - 2)) + 393955 / (1048576 * (n - 3))`. -/
theorem hypercube_c6_edge_density_exact {n : ℕ} (hn : 4 ≤ n)
    {G : SimpleGraph (QVert n)} [DecidableRel G.Adj] (hG : IsC6Free G) :
    edgeDensity G ≤
      (36037459 : ℝ) / 100663296 +
      (236320301 : ℝ) / (1048576 * ((n : ℝ) - 1)) +
      (1394529 : ℝ) / (1048576 * ((n : ℝ) - 2)) +
      (393955 : ℝ) / (1048576 * ((n : ℝ) - 3)) := by
  suffices hraw : edgeDensity G ≤
      (TARGET_NUM : ℝ) / (DENOM : ℝ) +
      (G_DIRTY : ℝ) / ((SCALE_S2 : ℝ) * ((n : ℝ) - 1)) +
      (D1_INT : ℝ) / ((SCALE_S2 : ℝ) * ((n : ℝ) - 2)) +
      (D2_INT : ℝ) / ((SCALE_S2 : ℝ) * ((n : ℝ) - 3)) by
    have hconst :
        (TARGET_NUM : ℝ) / (DENOM : ℝ) +
        (G_DIRTY : ℝ) / ((SCALE_S2 : ℝ) * ((n : ℝ) - 1)) +
        (D1_INT : ℝ) / ((SCALE_S2 : ℝ) * ((n : ℝ) - 2)) +
        (D2_INT : ℝ) / ((SCALE_S2 : ℝ) * ((n : ℝ) - 3)) =
        (36037459 : ℝ) / 100663296 +
        (236320301 : ℝ) / (1048576 * ((n : ℝ) - 1)) +
        (1394529 : ℝ) / (1048576 * ((n : ℝ) - 2)) +
        (393955 : ℝ) / (1048576 * ((n : ℝ) - 3)) := by
      unfold TARGET_NUM DENOM G_DIRTY SCALE_S2 D1_INT D2_INT
      norm_num
    linarith
  -- Sum `any_c6free_q4_psi_le` over all `E : OrientedSubcube 4 n`
  have hsum_psi :
      (∑ E : OrientedSubcube 4 n, psiQ4 (q4Mask (E.pullback G))) ≤
      (Fintype.card (OrientedSubcube 4 n) : ℤ) * (TARGET_NUM : ℤ) +
      (G_DIRTY : ℤ) * ((∑ E : OrientedSubcube 4 n, dirtyQ2Count4 (E.pullback G) : ℕ) : ℤ) := by
    calc ∑ E : OrientedSubcube 4 n, psiQ4 (q4Mask (E.pullback G))
        ≤ ∑ E : OrientedSubcube 4 n,
            ((TARGET_NUM : ℤ) + (G_DIRTY : ℤ) * (dirtyQ2Count4 (E.pullback G) : ℤ)) :=
          Finset.sum_le_sum fun E _ => any_c6free_q4_psi_le (E.pullback_isC6Free hG)
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            ← Finset.mul_sum, Nat.cast_sum]
  -- Expand LHS of `hsum_psi` into edge + Q₁ + 4*Q₂ terms
  have hsum_expand :
      (∑ E : OrientedSubcube 4 n, psiQ4 (q4Mask (E.pullback G))) =
      (SCALE_S2 : ℤ) * 3 * (4 * ((n - 1).descFactorial 3 : ℤ) * (edgeCount G : ℤ)) +
      (∑ E : OrientedSubcube 4 n, ∑ f : Fin 8,
        q1ScoreQ3 f1EmptyRows f1EdgeRows (facetMask (q4Mask (E.pullback G)) f)) +
      4 * (∑ E : OrientedSubcube 4 n, q4Q2Score (q4Mask (E.pullback G))) := by
    have hper : ∀ E : OrientedSubcube 4 n,
        psiQ4 (q4Mask (E.pullback G)) =
        (SCALE_S2 : ℤ) * 3 * (edgeCount (E.pullback G) : ℤ) +
        (∑ f : Fin 8, q1ScoreQ3 f1EmptyRows f1EdgeRows (facetMask (q4Mask (E.pullback G)) f)) +
        4 * q4Q2Score (q4Mask (E.pullback G)) := by
      intro E
      unfold psiQ4 q3BaseInt
      simp only [Finset.sum_add_distrib, Int.ofNat_eq_natCast]
      have hedge :
          (∑ f : Fin 8, ((Nat.mul SCALE_S2 (popcountN 12 (facetMask (q4Mask (E.pullback G)) f)) : ℕ) : ℤ)) =
          (SCALE_S2 : ℤ) * 3 * (edgeCount (E.pullback G) : ℤ) := by
        have h1 : ∀ f : Fin 8,
            ((Nat.mul SCALE_S2 (popcountN 12 (facetMask (q4Mask (E.pullback G)) f)) : ℕ) : ℤ) =
            (SCALE_S2 : ℤ) * (popcountN 12 (facetMask (q4Mask (E.pullback G)) f) : ℤ) := fun f =>
          Nat.cast_mul SCALE_S2 _
        simp_rw [h1, ← Finset.mul_sum]
        rw [← Nat.cast_sum, sum_facet_popcount_eq_three, popcount_q4Mask_eq_edgeCount (E.pullback_isC6Free hG).1,
          Nat.cast_mul, Nat.cast_ofNat]
        ring
      rw [hedge]
    simp_rw [hper, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 2
    rw [← Nat.cast_sum, sum_oriented4_edgeCount hG.1, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
  have hdirty_eq := sum_oriented4_dirtyQ2Count G
  have hq1_ge := sum_oriented4_q4Q1Score_ge hn G
  have hq2_ge := sum_oriented4_q4Q2Score_ge G
  -- Combine into a single integer inequality and cast to ℝ
  have hint :
      (SCALE_S2 : ℤ) * 12 * ((n - 1).descFactorial 3 : ℤ) * (edgeCount G : ℤ) ≤
      (Fintype.card (OrientedSubcube 4 n) : ℤ) * (TARGET_NUM : ℤ) +
      (G_DIRTY : ℤ) * (6 * ((n - 2).descFactorial 2 : ℤ) * ((dirtyOrientedQ2 G).card : ℤ)) +
      12 * ((n - 3 : ℕ) : ℤ) * ((n - 1 : ℕ) : ℤ) * (Fintype.card (OrientedSubcube 1 n) : ℤ) * (D1_INT : ℤ) +
      24 * (Fintype.card (OrientedSubcube 2 n) : ℤ) * ((n - 2 : ℕ) : ℤ) * (D2_INT : ℤ) := by
    rw [hsum_expand, hdirty_eq, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat] at hsum_psi
    linarith
  have hreal :
      (SCALE_S2 : ℝ) * 12 * (((n - 1).descFactorial 3 : ℕ) : ℝ) * (edgeCount G : ℝ) ≤
      (Fintype.card (OrientedSubcube 4 n) : ℝ) * (TARGET_NUM : ℝ) +
      (G_DIRTY : ℝ) * (6 * (((n - 2).descFactorial 2 : ℕ) : ℝ) * ((dirtyOrientedQ2 G).card : ℝ)) +
      12 * ((n - 3 : ℕ) : ℝ) * ((n - 1 : ℕ) : ℝ) * (Fintype.card (OrientedSubcube 1 n) : ℝ) * (D1_INT : ℝ) +
      24 * (Fintype.card (OrientedSubcube 2 n) : ℝ) * ((n - 2 : ℕ) : ℝ) * (D2_INT : ℝ) := by
    exact_mod_cast hint
  -- Exact cardinality formulas in ℝ
  have hnR : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hn2 : (0 : ℝ) < (n : ℝ) - 2 := by linarith
  have hn3 : (0 : ℝ) < (n : ℝ) - 3 := by linarith
  have hsub1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have hsub2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; simp
  have hsub3 : ((n - 3 : ℕ) : ℝ) = (n : ℝ) - 3 := by rw [Nat.cast_sub (by omega)]; simp
  have hpow1 : (2 : ℝ) ^ (n - 1) = 8 * (2 : ℝ) ^ (n - 4) := by
    have : n - 1 = (n - 4) + 3 := by omega
    rw [this, pow_add]; ring
  have hpow2 : (2 : ℝ) ^ (n - 2) = 4 * (2 : ℝ) ^ (n - 4) := by
    have : n - 2 = (n - 4) + 2 := by omega
    rw [this, pow_add]; ring
  have hdesc2 : (((n - 2).descFactorial 2 : ℕ) : ℝ) = ((n : ℝ) - 2) * ((n : ℝ) - 3) := by
    rw [Nat.descFactorial_succ, Nat.descFactorial_one]
    have : n - 2 - 1 = n - 3 := by omega
    rw [this]; push_cast; rw [hsub2, hsub3]; ring
  have hdesc3 : (((n - 1).descFactorial 3 : ℕ) : ℝ) = ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) := by
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_one]
    have h1 : n - 1 - 1 = n - 2 := by omega
    have h2 : n - 1 - 2 = n - 3 := by omega
    rw [h1, h2]; push_cast; rw [hsub1, hsub2, hsub3]; ring
  have hcard1 : (Fintype.card (OrientedSubcube 1 n) : ℝ) = (n : ℝ) * (8 * (2 : ℝ) ^ (n - 4)) := by
    rw [card_orientedSubcube, Nat.descFactorial_one]; push_cast; rw [hpow1]
  have hcard2 : (Fintype.card (OrientedSubcube 2 n) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * (4 * (2 : ℝ) ^ (n - 4)) := by
    rw [card_orientedSubcube, Nat.descFactorial_succ, Nat.descFactorial_one]
    push_cast; rw [hsub1, hpow2]; ring
  have hcard4 : (Fintype.card (OrientedSubcube 4 n) : ℝ) =
      (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * (2 : ℝ) ^ (n - 4) := by
    rw [card_orientedSubcube, Nat.descFactorial_succ, Nat.descFactorial_succ,
      Nat.descFactorial_succ, Nat.descFactorial_one]
    push_cast; rw [hsub1, hsub2, hsub3]; ring
  -- Apply `dirtyOrientedQ2_density_le` to bound `(dirtyOrientedQ2 G).card`!
  have hdirty_bound : ((dirtyOrientedQ2 G).card : ℝ) ≤
      4 * (n : ℝ) * (4 * (2 : ℝ) ^ (n - 4)) := by
    have hzd := dirtyOrientedQ2_density_le G (by omega) hG
    have hden2 : (0 : ℝ) < (Fintype.card (OrientedSubcube 2 n) : ℝ) := by
      rw [hcard2]; positivity
    rw [div_le_div_iff₀ hden2 hn1] at hzd
    rw [hcard2] at hzd
    have : ((dirtyOrientedQ2 G).card : ℝ) * ((n : ℝ) - 1) ≤
        (4 * (n : ℝ) * (4 * (2 : ℝ) ^ (n - 4))) * ((n : ℝ) - 1) := by linarith
    exact le_of_mul_le_mul_right this hn1
  have hreal2 :
      (SCALE_S2 : ℝ) * 12 * (((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3)) * (edgeCount G : ℝ) ≤
      (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * (2 : ℝ) ^ (n - 4) * (TARGET_NUM : ℝ) +
      (G_DIRTY : ℝ) * (6 * (((n : ℝ) - 2) * ((n : ℝ) - 3)) * (4 * (n : ℝ) * (4 * (2 : ℝ) ^ (n - 4)))) +
      12 * ((n : ℝ) - 3) * ((n : ℝ) - 1) * ((n : ℝ) * (8 * (2 : ℝ) ^ (n - 4))) * (D1_INT : ℝ) +
      24 * ((n : ℝ) * ((n : ℝ) - 1) * (4 * (2 : ℝ) ^ (n - 4))) * ((n : ℝ) - 2) * (D2_INT : ℝ) := by
    rw [hdesc3, hcard4, hdesc2, hsub3, hsub1, hsub2, hcard1, hcard2] at hreal
    have hg_nonneg : (0 : ℝ) ≤ (G_DIRTY : ℝ) * (6 * (((n : ℝ) - 2) * ((n : ℝ) - 3))) := by positivity
    have hdmul := mul_le_mul_of_nonneg_left hdirty_bound hg_nonneg
    linarith
  -- Divide through by `96 * SCALE_S2 * n * (n - 1) * (n - 2) * (n - 3) * 2^(n - 4)`!
  have hden_eq : (DENOM : ℝ) = 96 * (SCALE_S2 : ℝ) := by
    unfold DENOM SCALE_S2; norm_num
  have hS2_pos : (0 : ℝ) < (SCALE_S2 : ℝ) := by unfold SCALE_S2; norm_num
  have hpow4_pos : (0 : ℝ) < (2 : ℝ) ^ (n - 4) := by positivity
  unfold edgeDensity
  rw [hpow1, hden_eq]
  have hcommon_pos :
      (0 : ℝ) < 96 * (SCALE_S2 : ℝ) * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * (2 : ℝ) ^ (n - 4) := by
    positivity
  rw [← mul_le_mul_iff_left₀ hcommon_pos]
  have hlhs_simp :
      (edgeCount G : ℝ) / ((n : ℝ) * (8 * (2 : ℝ) ^ (n - 4))) *
        (96 * (SCALE_S2 : ℝ) * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * (2 : ℝ) ^ (n - 4)) =
      (SCALE_S2 : ℝ) * 12 * (((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3)) * (edgeCount G : ℝ) := by
    field_simp
    ring
  have hrhs_simp :
      ((TARGET_NUM : ℝ) / (96 * (SCALE_S2 : ℝ)) +
       (G_DIRTY : ℝ) / ((SCALE_S2 : ℝ) * ((n : ℝ) - 1)) +
       (D1_INT : ℝ) / ((SCALE_S2 : ℝ) * ((n : ℝ) - 2)) +
       (D2_INT : ℝ) / ((SCALE_S2 : ℝ) * ((n : ℝ) - 3))) *
        (96 * (SCALE_S2 : ℝ) * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * (2 : ℝ) ^ (n - 4)) =
      (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * (2 : ℝ) ^ (n - 4) * (TARGET_NUM : ℝ) +
      (G_DIRTY : ℝ) * (6 * (((n : ℝ) - 2) * ((n : ℝ) - 3)) * (4 * (n : ℝ) * (4 * (2 : ℝ) ^ (n - 4)))) +
      12 * ((n : ℝ) - 3) * ((n : ℝ) - 1) * ((n : ℝ) * (8 * (2 : ℝ) ^ (n - 4))) * (D1_INT : ℝ) +
      24 * ((n : ℝ) * ((n : ℝ) - 1) * (4 * (2 : ℝ) ^ (n - 4))) * ((n : ℝ) - 2) * (D2_INT : ℝ) := by
    field_simp
    ring
  rw [hlhs_simp, hrhs_simp]
  exact hreal2

end HypercubeC6Turan
