module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Basic.Real.Basic

/-!
# Upper Bound on the Hypercube `C₆` Edge Turán Density

Standalone Lean 4.35.0 challenge statement for Palomar Comparator verification.

For the `n`-dimensional hypercube `Qₙ` (`hypercubeGraph n` on `QVert n := Fin n → Bool`),
let `edgeDensity G = |E(G)| / (n · 2^{n-1})` denote the edge density of a `C₆`-free subgraph
`G ≤ Qₙ`. This challenge states the exact finite-`n` master bound
`HypercubeC6Turan.hypercube_c6_edge_density_exact` for every `n ≥ 4`, whose leading constant
`36037459 / 100663296 < 179 / 500 = 0.358` immediately yields the asymptotic upper bound
`π_e(C₆) ≤ 36037459 / 100663296 < 179 / 500`.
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

/-- Exact finite-`n` edge density upper bound for every `C₆`-free subgraph `G ≤ Qₙ` (`n ≥ 4`):
`edgeDensity G ≤ 36037459 / 100663296 + 236320301 / (1048576 * (n - 1))`
`                 + 1394529 / (1048576 * (n - 2)) + 393955 / (1048576 * (n - 3))`.
The leading constant satisfies `36037459 / 100663296 < 179 / 500 = 0.358`, immediately implying
the asymptotic bound `π_e(C₆) ≤ 36037459 / 100663296 < 179 / 500`. -/
theorem hypercube_c6_edge_density_exact {n : ℕ} (hn : 4 ≤ n)
    {G : SimpleGraph (QVert n)} [DecidableRel G.Adj] (hG : IsC6Free G) :
    edgeDensity G ≤
      (36037459 : ℝ) / 100663296 +
      (236320301 : ℝ) / (1048576 * ((n : ℝ) - 1)) +
      (1394529 : ℝ) / (1048576 * ((n : ℝ) - 2)) +
      (393955 : ℝ) / (1048576 * ((n : ℝ) - 3)) := by
  sorry

end HypercubeC6Turan
