module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import HypercubeC6Turan.ChallengeDefs

/-!
# Hypercube `Qₙ`, `C₆`-Free Subgraphs, Edge Density, and Oriented Subcube Embeddings

This module defines the `n`-dimensional hypercube `hypercubeGraph n` on `QVert n := Fin n → Bool`,
`C₆`-free subgraphs `IsC6Free`, edge counts and densities `edgeCount` / `edgeDensity`, and
oriented `k`-subcube embeddings `OrientedSubcube k n` together with their exact cardinalities and
pullback preservation of `IsC6Free`.
-/

set_option autoImplicit false

@[expose] public section

namespace HypercubeC6Turan

lemma flipCoord_apply_self {n : ℕ} (v : QVert n) (i : Fin n) :
    flipCoord v i i = !v i := by
  simp [flipCoord]

lemma flipCoord_apply_ne {n : ℕ} (v : QVert n) {i j : Fin n} (h : j ≠ i) :
    flipCoord v i j = v j := by
  simp [flipCoord, h]

lemma flipCoord_flipCoord {n : ℕ} (v : QVert n) (i : Fin n) :
    flipCoord (flipCoord v i) i = v := by
  ext j
  by_cases h : j = i
  · subst h; simp [flipCoord]
  · simp [flipCoord, h]

lemma flipCoord_comm {n : ℕ} (v : QVert n) (i j : Fin n) :
    flipCoord (flipCoord v i) j = flipCoord (flipCoord v j) i := by
  ext k
  by_cases hki : k = i
  · subst hki
    by_cases hij : k = j
    · subst hij; simp [flipCoord]
    · simp [flipCoord, hij]
  · by_cases hkj : k = j
    · subst hkj; simp [flipCoord, hki]
    · simp [flipCoord, hki, hkj]

lemma flipCoord_ne_self {n : ℕ} (v : QVert n) (i : Fin n) :
    flipCoord v i ≠ v := by
  intro h
  have h1 := congrFun h i
  rw [flipCoord_apply_self] at h1
  cases hv : v i <;> simp [hv] at h1

lemma flipCoord_eq_iff {n : ℕ} (u v : QVert n) (i : Fin n) :
    flipCoord u i = v ↔ flipCoord v i = u := by
  constructor <;> (intro h; rw [← h, flipCoord_flipCoord])

lemma flipCoord_unique {n : ℕ} {u v : QVert n} {i j : Fin n}
    (hi : v = flipCoord u i) (hj : v = flipCoord u j) : i = j := by
  by_contra hne
  have h1 := congrFun (hi.symm.trans hj) i
  rw [flipCoord_apply_self, flipCoord_apply_ne u hne] at h1
  cases hu : u i <;> simp [hu] at h1

instance hypercubeGraph_decidableRel (n : ℕ) : DecidableRel (hypercubeGraph n).Adj := by
  intro u v
  unfold hypercubeGraph
  dsimp only
  infer_instance

/-! ## Oriented `k`-Subcube Embeddings in `Qₙ` -/

/-- An oriented `k`-subcube of `Qₙ`: an injection `dirs : Fin k ↪ Fin n` specifying the `k` active
coordinate axes in order, plus a base vertex `base` that is `false` on all `k` active axes. -/
@[ext]
structure OrientedSubcube (k n : ℕ) where
  dirs : Fin k ↪ Fin n
  base : QVert n
  base_false : ∀ i : Fin k, base (dirs i) = false

instance orientedSubcube_decidableEq (k n : ℕ) : DecidableEq (OrientedSubcube k n) := by
  intro a b
  exact decidable_of_iff (a.dirs = b.dirs ∧ a.base = b.base) (by
    constructor
    · rintro ⟨hd, hb⟩; exact OrientedSubcube.ext hd hb
    · intro h; subst h; exact ⟨rfl, rfl⟩)

/-- Canonical bijection between `OrientedSubcube k n` and pairs of `dirs : Fin k ↪ Fin n` together
with a Boolean assignment on coordinates outside `Set.range dirs`. -/
def orientedSubcubeEquiv (k n : ℕ) :
    OrientedSubcube k n ≃ (dirs : Fin k ↪ Fin n) × ({j : Fin n // j ∉ Set.range dirs} → Bool) where
  toFun E := ⟨E.dirs, fun j => E.base j.1⟩
  invFun p :=
    { dirs := p.1
      base := fun j => if h : j ∈ Set.range p.1 then false else p.2 ⟨j, h⟩
      base_false := fun i => by simp }
  left_inv E := by
    ext j
    · rfl
    · dsimp only
      by_cases h : j ∈ Set.range E.dirs
      · rcases h with ⟨i, rfl⟩
        simp [E.base_false i]
      · simp [h]
  right_inv p := by
    rcases p with ⟨dirs, rest⟩
    ext
    · rfl
    · simp only [heq_eq_eq]
      funext j
      simp [j.2]

noncomputable instance orientedSubcube_fintype (k n : ℕ) : Fintype (OrientedSubcube k n) :=
  Fintype.ofEquiv _ (orientedSubcubeEquiv k n).symm

/-- Exact cardinality of `OrientedSubcube k n`: `n.descFactorial k * 2 ^ (n - k)`. -/
theorem card_orientedSubcube (k n : ℕ) :
    Fintype.card (OrientedSubcube k n) = n.descFactorial k * 2 ^ (n - k) := by
  rw [Fintype.card_congr (orientedSubcubeEquiv k n), Fintype.card_sigma]
  have hfiber : ∀ dirs : Fin k ↪ Fin n,
      Fintype.card ({j : Fin n // j ∉ Set.range dirs} → Bool) = 2 ^ (n - k) := by
    intro dirs
    rw [Fintype.card_fun, Fintype.card_bool]
    congr 1
    have hcard_range : (Finset.univ.image dirs).card = k := by
      rw [Finset.card_image_of_injective _ dirs.injective, Finset.card_fin]
    have hcard_compl : (Finset.univ.filter (fun j : Fin n => j ∉ Set.range dirs)).card = n - k := by
      have hpart : Finset.univ.filter (fun j : Fin n => j ∉ Set.range dirs) =
          Finset.univ \ Finset.univ.image dirs := by
        ext j
        simp [Set.mem_range]
      rw [hpart, Finset.card_sdiff, Finset.inter_univ, Finset.card_fin, hcard_range]
    rw [Fintype.card_subtype, hcard_compl]
  simp_rw [hfiber, Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_embedding_eq,
    Fintype.card_fin]

/-- Map a local vertex `x : QVert k` into `Qₙ` along an oriented subcube `E`. -/
noncomputable def OrientedSubcube.vertex {k n : ℕ} (E : OrientedSubcube k n) (x : QVert k) :
    QVert n :=
  fun j => if h : ∃ i : Fin k, E.dirs i = j then x (Classical.choose h) else E.base j

lemma OrientedSubcube.vertex_dirs {k n : ℕ} (E : OrientedSubcube k n) (x : QVert k) (i : Fin k) :
    E.vertex x (E.dirs i) = x i := by
  unfold OrientedSubcube.vertex
  have hex : ∃ i' : Fin k, E.dirs i' = E.dirs i := ⟨i, rfl⟩
  rw [dite_eq_left hex]
  have hEq : Classical.choose hex = i := E.dirs.injective (Classical.choose_spec hex)
  rw [hEq]

lemma OrientedSubcube.vertex_other {k n : ℕ} (E : OrientedSubcube k n) (x : QVert k)
    {j : Fin n} (hj : ∀ i : Fin k, E.dirs i ≠ j) :
    E.vertex x j = E.base j := by
  unfold OrientedSubcube.vertex
  rw [dite_eq_right (by push Not; exact hj)]

lemma OrientedSubcube.vertex_flip {k n : ℕ} (E : OrientedSubcube k n) (x : QVert k) (i : Fin k) :
    E.vertex (flipCoord x i) = flipCoord (E.vertex x) (E.dirs i) := by
  ext j
  by_cases h : ∃ i' : Fin k, E.dirs i' = j
  · rcases h with ⟨i', rfl⟩
    rw [E.vertex_dirs]
    by_cases hii : i' = i
    · subst hii
      rw [flipCoord_apply_self, flipCoord_apply_self, E.vertex_dirs]
    · have hne : E.dirs i' ≠ E.dirs i := fun heq => hii (E.dirs.injective heq)
      rw [flipCoord_apply_ne x hii, flipCoord_apply_ne _ hne, E.vertex_dirs]
  · push Not at h
    rw [E.vertex_other _ h, flipCoord_apply_ne _ (h i).symm, E.vertex_other _ h]

lemma OrientedSubcube.vertex_injective {k n : ℕ} (E : OrientedSubcube k n) :
    Function.Injective E.vertex := by
  intro x y hxy
  ext i
  have := congrFun hxy (E.dirs i)
  rwa [E.vertex_dirs, E.vertex_dirs] at this

lemma OrientedSubcube.vertex_false {k n : ℕ} (E : OrientedSubcube k n) :
    E.vertex (fun _ => false) = E.base := by
  ext j
  by_cases h : ∃ i : Fin k, E.dirs i = j
  · rcases h with ⟨i, rfl⟩
    rw [E.vertex_dirs, E.base_false]
  · push Not at h
    exact E.vertex_other _ h

/-- Pullback of a graph `G` on `Qₙ` along an oriented `k`-subcube embedding `E`. -/
noncomputable def OrientedSubcube.pullback {k n : ℕ} (G : SimpleGraph (QVert n))
    (E : OrientedSubcube k n) : SimpleGraph (QVert k) where
  Adj x y := G.Adj (E.vertex x) (E.vertex y)
  symm := ⟨fun _ _ h => G.adj_symm h⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h⟩

/-- Canonical `DecidableRel` instance for pulling back a decidable graph along an oriented subcube. -/
noncomputable instance OrientedSubcube.pullback_decidableRel {k n : ℕ} (G : SimpleGraph (QVert n))
    [DecidableRel G.Adj] (E : OrientedSubcube k n) : DecidableRel (E.pullback G).Adj :=
  fun x y => inferInstanceAs (Decidable (G.Adj (E.vertex x) (E.vertex y)))

/-- If `G ≤ Qₙ` is `C₆`-free, then its pullback along any oriented `k`-subcube is `C₆`-free on `Qₖ`. -/
theorem OrientedSubcube.pullback_isC6Free {k n : ℕ} {G : SimpleGraph (QVert n)}
    (hG : IsC6Free G) (E : OrientedSubcube k n) :
    IsC6Free (E.pullback G) := by
  refine ⟨?_, ?_⟩
  · intro x y hxy
    have hadj : (hypercubeGraph n).Adj (E.vertex x) (E.vertex y) := hG.1 hxy
    rcases hadj with ⟨j, hj⟩
    by_cases hmem : ∃ i : Fin k, E.dirs i = j
    · rcases hmem with ⟨i, rfl⟩
      refine ⟨i, E.vertex_injective ?_⟩
      rw [E.vertex_flip, hj]
    · exfalso
      push Not at hmem
      have h1 := congrFun hj j
      rw [E.vertex_other y hmem, flipCoord_apply_self, E.vertex_other x hmem] at h1
      cases hb : E.base j <;> simp [hb] at h1
  · rintro ⟨f, hf⟩
    exact hG.2 ⟨f.trans ⟨E.vertex, E.vertex_injective⟩, fun idx => hf idx⟩

/-! ## Bijection Between `OrientedSubcube 1 n` and Edges of `Qₙ` -/

/-- The undirected edge `{base, flipCoord base (dirs 0)}` associated to an oriented 1-subcube. -/
def OrientedSubcube.toEdge {n : ℕ} (E : OrientedSubcube 1 n) : Sym2 (QVert n) :=
  s(E.base, flipCoord E.base (E.dirs 0))

lemma OrientedSubcube.toEdge_injective {n : ℕ} :
    Function.Injective (@OrientedSubcube.toEdge n) := by
  intro E1 E2 h
  have h1 : E1.base = E2.base ∧ flipCoord E1.base (E1.dirs 0) = flipCoord E2.base (E2.dirs 0) ∨
      E1.base = flipCoord E2.base (E2.dirs 0) ∧ flipCoord E1.base (E1.dirs 0) = E2.base := by
    simpa [OrientedSubcube.toEdge, Sym2.eq_iff] using h
  rcases h1 with ⟨hb, hf⟩ | ⟨hb1, hb2⟩
  · have hdir : E1.dirs 0 = E2.dirs 0 := by
      rw [← hb] at hf
      exact flipCoord_unique hf.symm rfl
    exact OrientedSubcube.ext (by ext i; fin_cases i; exact congrArg Fin.val hdir) hb
  · exfalso
    have hdir : E1.dirs 0 = E2.dirs 0 := by
      have h2 : E2.base = flipCoord E1.base (E2.dirs 0) := by
        rw [hb1, flipCoord_flipCoord]
      exact flipCoord_unique hb2.symm h2
    have hfalse1 := E1.base_false 0
    have hfalse2 := E2.base_false 0
    rw [hb1, hdir, flipCoord_apply_self, hfalse2] at hfalse1
    simp at hfalse1

/-- Exact edge count identity via `OrientedSubcube 1 n`:
for any `G ≤ hypercubeGraph n`, `edgeCount G` equals the number of oriented 1-subcubes whose edge
lies in `G`. -/
theorem edgeCount_eq_card_oriented1 {n : ℕ} {G : SimpleGraph (QVert n)} [DecidableRel G.Adj]
    (hG : G ≤ hypercubeGraph n) :
    edgeCount G =
      (Finset.univ.filter (fun E : OrientedSubcube 1 n =>
        G.Adj E.base (flipCoord E.base (E.dirs 0)))).card := by
  unfold edgeCount
  symm
  refine Finset.card_bij (fun E _ => E.toEdge) ?_ ?_ ?_
  · intro E hE
    rw [Finset.mem_filter] at hE
    rw [SimpleGraph.mem_edgeFinset]
    exact hE.2
  · intro E1 _ E2 _ heq
    exact OrientedSubcube.toEdge_injective heq
  · intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : (hypercubeGraph n).Adj u v := hG he
      rcases hadj with ⟨i, rfl⟩
      by_cases hu : u i = false
      · refine ⟨⟨⟨fun _ => i, fun a b _ => Subsingleton.elim a b⟩, u, fun _ => hu⟩,
          ?_, rfl⟩
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, he⟩
      · have hfu : flipCoord u i i = false := by
          rw [flipCoord_apply_self]; cases h : u i <;> simp_all
        refine ⟨⟨⟨fun _ => i, fun a b _ => Subsingleton.elim a b⟩, flipCoord u i,
            fun _ => hfu⟩, ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          change G.Adj (flipCoord u i) (flipCoord (flipCoord u i) i)
          rw [flipCoord_flipCoord]
          exact G.adj_symm he
        · change s(flipCoord u i, flipCoord (flipCoord u i) i) = s(u, flipCoord u i)
          rw [flipCoord_flipCoord, Sym2.eq_swap]

end HypercubeC6Turan
