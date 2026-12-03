module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Basic.Real.Basic

/-!
# Upper Bound on the Hypercube `C₆` Edge Turán Density

Standalone Lean 4.35.0 challenge statements for Palomar Comparator verification.

For the `n`-dimensional hypercube `Qₙ` (`hypercubeGraph n` on `QVert n := Fin n → Bool`),
let `edgeDensity G = |E(G)| / (n · 2^{n-1})` denote the edge density of a `C₆`-free subgraph
`G ≤ Qₙ`. This challenge states nine theorems establishing the finite-`n` and asymptotic upper
bounds with leading constant `36037459 / 100663296 < 179 / 500 = 0.358`:

1. `HypercubeC6Turan.hypercube_c6_edge_density_exact`
2. `HypercubeC6Turan.hypercube_c6_edge_density_le_exact_const`
3. `HypercubeC6Turan.hypercube_c6_edge_density_le`
4. `HypercubeC6Turan.hypercube_c6_edge_density_lt_baber`
5. `HypercubeC6Turan.hypercube_c6_edge_density_lt_prior_lean`
6. `HypercubeC6Turan.hypercube_c6_edge_density_lt_strict`
7. `HypercubeC6Turan.hypercube_c6_eventually_lt`
8. `HypercubeC6Turan.hypercube_c6_asymptotic_exact_bound`
9. `HypercubeC6Turan.hypercube_c6_asymptotic_bound`
-/

set_option autoImplicit false

@[expose] public section

namespace HypercubeC6Turan

/-- Vertices of the `n`-dimensional hypercube `Qₙ`. -/
abbrev QVert (n : ℕ) := Fin n → Bool

/-- Flip coordinate `i` of hypercube vertex `v`. -/
def flipCoord {n : ℕ} (v : QVert n) (i : Fin n) : QVert n :=
  Function.update v i (!v i)

/-- The `n`-dimensional hypercube graph `Qₙ` on `Fin n → Bool`. -/
def hypercubeGraph (n : ℕ) : SimpleGraph (QVert n) where
  Adj u v := ∃ i : Fin n, v = flipCoord u i
  symm := ⟨fun u _ ⟨i, h⟩ => ⟨i,
    (Eq.symm (funext fun j =>
      if hji : j = i then
        Eq.subst (motive := fun k => flipCoord (flipCoord u i) i k = u k) hji.symm
          (Eq.trans
            (Function.update_self (β := fun _ => Bool) i (!(flipCoord u i i)) (flipCoord u i))
            (Eq.trans
              (congrArg Bool.not (Function.update_self (β := fun _ => Bool) i (!u i) u))
              (Bool.not_not (u i))))
      else
        Eq.trans
          (Function.update_of_ne (β := fun _ => Bool) hji (!(flipCoord u i i)) (flipCoord u i))
          (Function.update_of_ne (β := fun _ => Bool) hji (!u i) u))).trans
      (congrArg (fun w => flipCoord w i) h.symm)⟩⟩
  loopless := ⟨fun u ⟨i, h⟩ =>
    Bool.casesOn (motive := fun b => b = !b → False) (u i)
      (fun h1 => Bool.noConfusion h1)
      (fun h1 => Bool.noConfusion h1)
      (Eq.trans (congrFun h i) (Function.update_self (β := fun _ => Bool) i (!u i) u))⟩

/-- A graph `G` on `Qₙ` contains a 6-cycle `C₆`. -/
def HasC6 {n : ℕ} (G : SimpleGraph (QVert n)) : Prop :=
  ∃ f : Fin 6 ↪ QVert n, ∀ k : Fin 6, G.Adj (f k) (f (k + 1))

/-- A subgraph `G ≤ Qₙ` is `C₆`-free. -/
def IsC6Free {n : ℕ} (G : SimpleGraph (QVert n)) : Prop :=
  G ≤ hypercubeGraph n ∧ ¬ HasC6 G

/-- Number of edges of a finite graph `G` on `Qₙ`. -/
noncomputable def edgeCount {n : ℕ} (G : SimpleGraph (QVert n)) [DecidableRel G.Adj] : ℕ :=
  G.edgeFinset.card

/-- Edge density `|E(G)| / (n · 2^{n-1})` of a subgraph `G ≤ Qₙ`. -/
noncomputable def edgeDensity {n : ℕ} (G : SimpleGraph (QVert n)) [DecidableRel G.Adj] : ℝ :=
  (edgeCount G : ℝ) / ((n : ℝ) * (2 : ℝ) ^ (n - 1))

section HeadlineTheorems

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
  sorry

/-- Exact-constant finite-`n` upper bound: for every `n ≥ 4` and every `C₆`-free subgraph
`G ≤ Qₙ`, `edgeDensity G ≤ 36037459 / 100663296 + 228 / (n - 3)`. -/
theorem hypercube_c6_edge_density_le_exact_const {n : ℕ} (hn : 4 ≤ n)
    {G : SimpleGraph (QVert n)} [DecidableRel G.Adj] (hG : IsC6Free G) :
    edgeDensity G ≤ (36037459 : ℝ) / 100663296 + 228 / ((n : ℝ) - 3) := by
  sorry

/-- Clean finite-`n` upper bound: for every `n ≥ 4` and every `C₆`-free subgraph `G ≤ Qₙ`,
`edgeDensity G ≤ 179 / 500 + 228 / (n - 3)`. -/
theorem hypercube_c6_edge_density_le {n : ℕ} (hn : 4 ≤ n)
    {G : SimpleGraph (QVert n)} [DecidableRel G.Adj] (hG : IsC6Free G) :
    edgeDensity G ≤ (179 : ℝ) / 500 + 228 / ((n : ℝ) - 3) := by
  sorry

/-- Finite-`n` strict improvement over Baber (2012, `arXiv:1201.3587`, Theorem 4.1, `0.36577`):
every `C₆`-free subgraph of `Qₙ` with `n ≥ 29347` has edge density strictly below `36577 / 100000`. -/
theorem hypercube_c6_edge_density_lt_baber {n : ℕ} (hn : 29347 ≤ n)
    {G : SimpleGraph (QVert n)} [DecidableRel G.Adj] (hG : IsC6Free G) :
    edgeDensity G < (36577 : ℝ) / 100000 := by
  sorry

/-- Finite-`n` strict improvement over `3649 / 10000 = 0.3649`: every `C₆`-free subgraph of `Qₙ`
with `n ≥ 33047` has edge density strictly below `3649 / 10000`. -/
theorem hypercube_c6_edge_density_lt_prior_lean {n : ℕ} (hn : 33047 ≤ n)
    {G : SimpleGraph (QVert n)} [DecidableRel G.Adj] (hG : IsC6Free G) :
    edgeDensity G < (3649 : ℝ) / 10000 := by
  sorry

/-- Strict finite-`n` bound below `179 / 500 = 0.358`: because `36037459 / 100663296 < 179 / 500`,
every `C₆`-free subgraph of `Qₙ` with `n ≥ 24000000000` has edge density strictly less than
`179 / 500`. -/
theorem hypercube_c6_edge_density_lt_strict {n : ℕ} (hn : 24000000000 ≤ n)
    {G : SimpleGraph (QVert n)} [DecidableRel G.Adj] (hG : IsC6Free G) :
    edgeDensity G < (179 : ℝ) / 500 := by
  sorry

/-- Eventual strict finite-`n` upper bound `edgeDensity G < 179 / 500 = 0.358`
(for all `n ≥ 24000000000`). -/
theorem hypercube_c6_eventually_lt :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ (G : SimpleGraph (QVert n)) [DecidableRel G.Adj], IsC6Free G →
        edgeDensity G < (179 : ℝ) / 500 := by
  sorry

/-- Exact-constant `ε`-form asymptotic upper bound `π_e(C₆) ≤ 36037459 / 100663296 < 179 / 500`. -/
theorem hypercube_c6_asymptotic_exact_bound :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ (G : SimpleGraph (QVert n)) [DecidableRel G.Adj], IsC6Free G →
        edgeDensity G < (36037459 : ℝ) / 100663296 + ε := by
  sorry

/-- Standard `ε`-form asymptotic upper bound `π_e(C₆) ≤ 179 / 500 = 0.358`. -/
theorem hypercube_c6_asymptotic_bound :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ (G : SimpleGraph (QVert n)) [DecidableRel G.Adj], IsC6Free G →
        edgeDensity G < (179 : ℝ) / 500 + ε := by
  sorry

end HeadlineTheorems

end HypercubeC6Turan
