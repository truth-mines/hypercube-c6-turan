module

public import HypercubeC6Turan.Defs

/-!
# Exact Zero-Density Lemma for Dirty `Q₂`-Faces in `C₆`-Free Hypercube Subgraphs

Every `C₆`-free subgraph `G ≤ Qₙ` (`n ≥ 2`) satisfies the exact pigeonhole bound

  `# { E : OrientedSubcube 2 n | q2EdgeCount G E ≥ 3 } ≤ n · 2ⁿ`,

and consequently the dirty oriented `Q₂`-face density is at most `4 / (n - 1)`.

Proof idea: every oriented `Q₂` with at least `3` edges has at least one edge slot `s : Fin 4`
whose opposite three edges form a length-3 path in `G` between the endpoints of `s`. If two
distinct `Q₂`-faces shared the same hypercube edge `e` and both possessed the opposite length-3
path in `G`, the union of those two paths would form a 6-cycle `C₆` in `G`.
-/

set_option autoImplicit false

@[expose] public section

namespace HypercubeC6Turan

section ZeroDensity

variable {n : ℕ} (G : SimpleGraph (QVert n)) [DecidableRel G.Adj]

/-- The 4 edges of an oriented `Q₂` subcube `E`, ordered as `(0,1), (2,3), (0,2), (1,3)`. -/
def q2EdgeAdj (E : OrientedSubcube 2 n) : Fin 4 → Prop
  | ⟨0, _⟩ => G.Adj E.base (flipCoord E.base (E.dirs 0))
  | ⟨1, _⟩ => G.Adj (flipCoord E.base (E.dirs 1))
      (flipCoord (flipCoord E.base (E.dirs 0)) (E.dirs 1))
  | ⟨2, _⟩ => G.Adj E.base (flipCoord E.base (E.dirs 1))
  | ⟨3, _⟩ => G.Adj (flipCoord E.base (E.dirs 0))
      (flipCoord (flipCoord E.base (E.dirs 0)) (E.dirs 1))

instance q2EdgeAdj_decidable (E : OrientedSubcube 2 n) (s : Fin 4) :
    Decidable (q2EdgeAdj G E s) := by
  rcases s with ⟨val, hlt⟩
  match val with
  | 0 => dsimp [q2EdgeAdj]; infer_instance
  | 1 => dsimp [q2EdgeAdj]; infer_instance
  | 2 => dsimp [q2EdgeAdj]; infer_instance
  | 3 => dsimp [q2EdgeAdj]; infer_instance

/-- Number of edges of `G` inside an oriented `Q₂` subcube `E`. -/
def q2EdgeCount (E : OrientedSubcube 2 n) : ℕ :=
  (Finset.univ.filter fun s : Fin 4 => q2EdgeAdj G E s).card

/-- Predicate that all 3 edges of `E` other than slot `s` are present in `G`. -/
def hasOppositePath3 (E : OrientedSubcube 2 n) (s : Fin 4) : Prop :=
  ∀ t : Fin 4, t ≠ s → q2EdgeAdj G E t

instance hasOppositePath3_decidable (E : OrientedSubcube 2 n) (s : Fin 4) :
    Decidable (hasOppositePath3 G E s) := by
  unfold hasOppositePath3
  infer_instance

lemma exists_oppositePath3_of_ge_three {E : OrientedSubcube 2 n} (h : 3 ≤ q2EdgeCount G E) :
    ∃ s : Fin 4, hasOppositePath3 G E s := by
  by_contra hnone
  unfold hasOppositePath3 at hnone
  push Not at hnone
  -- Every slot s has some t ≠ s where q2EdgeAdj fails, so at least 2 slots fail.
  have hfail : 2 ≤ (Finset.univ.filter fun s : Fin 4 => ¬ q2EdgeAdj G E s).card := by
    obtain ⟨t0, _, ht0⟩ := hnone 0
    obtain ⟨t1, ht1_ne, ht1⟩ := hnone t0
    have hsub : ({t0, t1} : Finset (Fin 4)) ⊆
        Finset.univ.filter (fun s : Fin 4 => ¬ q2EdgeAdj G E s) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Finset.mem_filter]
      rcases hx with rfl | rfl
      · exact ⟨Finset.mem_univ _, ht0⟩
      · exact ⟨Finset.mem_univ _, ht1⟩
    calc 2 = ({t0, t1} : Finset (Fin 4)).card := (Finset.card_pair ht1_ne.symm).symm
      _ ≤ _ := Finset.card_le_card hsub
  have hsum :
      (Finset.univ.filter fun s : Fin 4 => q2EdgeAdj G E s).card +
      (Finset.univ.filter fun s : Fin 4 => ¬ q2EdgeAdj G E s).card = 4 := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_fin]
  unfold q2EdgeCount at h
  omega

/-- Target oriented 1-subcube + axis flag (`false` for `dirs 0`, `true` for `dirs 1`) of slot `s`. -/
def slotToOriented1 (E : OrientedSubcube 2 n) : Fin 4 → OrientedSubcube 1 n × Bool
  | ⟨0, _⟩ =>
    (⟨⟨fun _ => E.dirs 0, fun a b _ => Subsingleton.elim a b⟩, E.base,
      fun _ => E.base_false 0⟩, false)
  | ⟨1, _⟩ =>
    (⟨⟨fun _ => E.dirs 0, fun a b _ => Subsingleton.elim a b⟩, flipCoord E.base (E.dirs 1),
      fun _ => by
        have hne : E.dirs 0 ≠ E.dirs 1 := fun h => by
          have := E.dirs.injective h; omega
        change flipCoord E.base (E.dirs 1) (E.dirs 0) = false
        rw [flipCoord_apply_ne _ hne]; exact E.base_false 0⟩, false)
  | ⟨2, _⟩ =>
    (⟨⟨fun _ => E.dirs 1, fun a b _ => Subsingleton.elim a b⟩, E.base,
      fun _ => E.base_false 1⟩, true)
  | ⟨3, _⟩ =>
    (⟨⟨fun _ => E.dirs 1, fun a b _ => Subsingleton.elim a b⟩, flipCoord E.base (E.dirs 0),
      fun _ => by
        have hne : E.dirs 1 ≠ E.dirs 0 := fun h => by
          have := E.dirs.injective h; omega
        change flipCoord E.base (E.dirs 0) (E.dirs 1) = false
        rw [flipCoord_apply_ne _ hne]; exact E.base_false 1⟩, true)

/-- The perpendicular direction of slot `s` in `E`. -/
def slotPerpDir (E : OrientedSubcube 2 n) : Fin 4 → Fin n
  | ⟨0, _⟩ => E.dirs 1
  | ⟨1, _⟩ => E.dirs 1
  | ⟨2, _⟩ => E.dirs 0
  | ⟨3, _⟩ => E.dirs 0

lemma slotPerpDir_ne_slotDir (E : OrientedSubcube 2 n) (s : Fin 4) :
    slotPerpDir E s ≠ (slotToOriented1 E s).1.dirs 0 := by
  fin_cases s <;> dsimp [slotPerpDir, slotToOriented1] <;> intro h <;>
    exact absurd (E.dirs.injective h) (by decide)

omit [DecidableRel G.Adj] in
/-- If all 3 edges opposite slot `s` are in `G`, they form a length-3 path
`u - flipCoord u d_perp - flipCoord v d_perp - v` where `u = e.base`, `v = flipCoord u (e.dirs 0)`. -/
lemma oppositePath3_edges {E : OrientedSubcube 2 n} {s : Fin 4}
    (h : hasOppositePath3 G E s) :
    let e := (slotToOriented1 E s).1
    let u := e.base
    let v := flipCoord u (e.dirs 0)
    let dp := slotPerpDir E s
    G.Adj u (flipCoord u dp) ∧
    G.Adj (flipCoord u dp) (flipCoord v dp) ∧
    G.Adj (flipCoord v dp) v := by
  fin_cases s
  · refine ⟨h 2 (by decide), h 1 (by decide), G.adj_symm (h 3 (by decide))⟩
  · have h2 : G.Adj (flipCoord E.base (E.dirs 1)) E.base := G.adj_symm (h 2 (by decide))
    have h0 : G.Adj E.base (flipCoord E.base (E.dirs 0)) := h 0 (by decide)
    have h3 : G.Adj (flipCoord E.base (E.dirs 0))
        (flipCoord (flipCoord E.base (E.dirs 0)) (E.dirs 1)) := h 3 (by decide)
    change G.Adj (flipCoord E.base (E.dirs 1)) (flipCoord (flipCoord E.base (E.dirs 1)) (E.dirs 1)) ∧
      G.Adj (flipCoord (flipCoord E.base (E.dirs 1)) (E.dirs 1))
        (flipCoord (flipCoord (flipCoord E.base (E.dirs 1)) (E.dirs 0)) (E.dirs 1)) ∧
      G.Adj (flipCoord (flipCoord (flipCoord E.base (E.dirs 1)) (E.dirs 0)) (E.dirs 1))
        (flipCoord (flipCoord E.base (E.dirs 1)) (E.dirs 0))
    refine ⟨?_, ?_, ?_⟩
    · simpa [flipCoord_flipCoord] using h2
    · simpa [flipCoord_flipCoord, flipCoord_comm] using h0
    · simpa [flipCoord_flipCoord, flipCoord_comm] using h3
  · have h0 : G.Adj E.base (flipCoord E.base (E.dirs 0)) := h 0 (by decide)
    have h3 : G.Adj (flipCoord E.base (E.dirs 0))
        (flipCoord (flipCoord E.base (E.dirs 0)) (E.dirs 1)) := h 3 (by decide)
    have h1 : G.Adj (flipCoord (flipCoord E.base (E.dirs 0)) (E.dirs 1))
        (flipCoord E.base (E.dirs 1)) := G.adj_symm (h 1 (by decide))
    change G.Adj E.base (flipCoord E.base (E.dirs 0)) ∧
      G.Adj (flipCoord E.base (E.dirs 0)) (flipCoord (flipCoord E.base (E.dirs 1)) (E.dirs 0)) ∧
      G.Adj (flipCoord (flipCoord E.base (E.dirs 1)) (E.dirs 0)) (flipCoord E.base (E.dirs 1))
    refine ⟨h0, ?_, ?_⟩
    · simpa [flipCoord_comm] using h3
    · simpa [flipCoord_comm] using h1
  · have h0 : G.Adj (flipCoord E.base (E.dirs 0)) E.base := G.adj_symm (h 0 (by decide))
    have h2 : G.Adj E.base (flipCoord E.base (E.dirs 1)) := h 2 (by decide)
    have h1 : G.Adj (flipCoord E.base (E.dirs 1))
        (flipCoord (flipCoord E.base (E.dirs 0)) (E.dirs 1)) := h 1 (by decide)
    change G.Adj (flipCoord E.base (E.dirs 0)) (flipCoord (flipCoord E.base (E.dirs 0)) (E.dirs 0)) ∧
      G.Adj (flipCoord (flipCoord E.base (E.dirs 0)) (E.dirs 0))
        (flipCoord (flipCoord (flipCoord E.base (E.dirs 0)) (E.dirs 1)) (E.dirs 0)) ∧
      G.Adj (flipCoord (flipCoord (flipCoord E.base (E.dirs 0)) (E.dirs 1)) (E.dirs 0))
        (flipCoord (flipCoord E.base (E.dirs 0)) (E.dirs 1))
    refine ⟨?_, ?_, ?_⟩
    · simpa [flipCoord_flipCoord] using h0
    · simpa [flipCoord_flipCoord, flipCoord_comm] using h2
    · simpa [flipCoord_flipCoord, flipCoord_comm] using h1

omit [DecidableRel G.Adj] in
/-- Two distinct perpendicular directions from the same hypercube edge cannot both carry opposite
length-3 paths in a `C₆`-free graph `G`. -/
lemma no_two_oppositePath3 {u : QVert n} {ds d1 d2 : Fin n}
    (hG : IsC6Free G) (h1 : d1 ≠ ds) (h2 : d2 ≠ ds) (h12 : d1 ≠ d2)
    (hp1 : G.Adj u (flipCoord u d1) ∧
           G.Adj (flipCoord u d1) (flipCoord (flipCoord u ds) d1) ∧
           G.Adj (flipCoord (flipCoord u ds) d1) (flipCoord u ds))
    (hp2 : G.Adj u (flipCoord u d2) ∧
           G.Adj (flipCoord u d2) (flipCoord (flipCoord u ds) d2) ∧
           G.Adj (flipCoord (flipCoord u ds) d2) (flipCoord u ds)) : False := by
  let v := flipCoord u ds
  let cyc : Fin 6 → QVert n
    | ⟨0, _⟩ => u
    | ⟨1, _⟩ => flipCoord u d1
    | ⟨2, _⟩ => flipCoord v d1
    | ⟨3, _⟩ => v
    | ⟨4, _⟩ => flipCoord v d2
    | ⟨5, _⟩ => flipCoord u d2
  have hinj : Function.Injective cyc := by
    intro a b hab
    -- Compare the 3 coordinates (ds, d1, d2) of cyc a and cyc b
    have hds := congrFun hab ds
    have hd1 := congrFun hab d1
    have hd2 := congrFun hab d2
    fin_cases a <;> fin_cases b <;>
      simp only [cyc, v, flipCoord_apply_self, flipCoord_apply_ne,
        h1, h1.symm, h2, h2.symm, h12, h12.symm, ne_eq, not_false_eq_true] at hds hd1 hd2 ⊢
    all_goals
      first
      | (cases hs : u ds <;> simp [hs] at hds)
      | (cases ha : u d1 <;> simp [ha] at hd1)
      | (cases hb : u d2 <;> simp [hb] at hd2)
  apply hG.2
  refine ⟨⟨cyc, hinj⟩, fun k => ?_⟩
  fin_cases k
  · exact hp1.1
  · exact hp1.2.1
  · exact hp1.2.2
  · exact G.adj_symm hp2.2.2
  · exact G.adj_symm hp2.2.1
  · exact G.adj_symm hp2.1

omit [DecidableRel G.Adj] in
/-- `slotToOriented1` is injective on valid `(E, s)` pairs whenever `G` is `C₆`-free. -/
lemma slotToOriented1_inj_of_isC6Free (hG : IsC6Free G)
    {E1 E2 : OrientedSubcube 2 n} {s1 s2 : Fin 4}
    (h1 : hasOppositePath3 G E1 s1) (h2 : hasOppositePath3 G E2 s2)
    (heq : slotToOriented1 E1 s1 = slotToOriented1 E2 s2) :
    E1 = E2 := by
  have he1 : (slotToOriented1 E1 s1).1 = (slotToOriented1 E2 s2).1 := congrArg Prod.fst heq
  have hflag : (slotToOriented1 E1 s1).2 = (slotToOriented1 E2 s2).2 := congrArg Prod.snd heq
  have hdp : slotPerpDir E1 s1 = slotPerpDir E2 s2 := by
    by_contra hne
    have hp1 := oppositePath3_edges G h1
    have hp2 := oppositePath3_edges G h2
    rw [← he1] at hp2
    exact no_two_oppositePath3 G hG (slotPerpDir_ne_slotDir E1 s1)
      (by rw [he1]; exact slotPerpDir_ne_slotDir E2 s2) hne hp1 hp2
  have hdir0 : (slotToOriented1 E1 s1).1.dirs 0 = (slotToOriented1 E2 s2).1.dirs 0 :=
    congrArg (fun x => x.dirs 0) he1
  have hbase : (slotToOriented1 E1 s1).1.base = (slotToOriented1 E2 s2).1.base :=
    congrArg OrientedSubcube.base he1
  fin_cases s1 <;> fin_cases s2 <;>
    simp only [slotToOriented1, slotPerpDir] at hflag hdir0 hbase hdp
  all_goals try exact absurd hflag (by decide)
  · -- (0, 0)
    exact OrientedSubcube.ext (by ext i; fin_cases i; exact congrArg Fin.val hdir0; exact congrArg Fin.val hdp) hbase
  · -- (0, 1): impossible because base1 (dirs 1) = false while flipCoord base2 (dirs 1) (dirs 1) = true
    have hc := congrFun hbase (E1.dirs 1)
    rw [E1.base_false 1, hdp, flipCoord_apply_self, E2.base_false 1] at hc
    simp at hc
  · -- (1, 0)
    have hc := congrFun hbase (E1.dirs 1)
    rw [flipCoord_apply_self, E1.base_false 1, hdp, E2.base_false 1] at hc
    simp at hc
  · -- (1, 1)
    have hbase' : E1.base = E2.base := by
      rw [← hdp] at hbase
      have := congrArg (fun v => flipCoord v (E1.dirs 1)) hbase
      simpa [flipCoord_flipCoord] using this
    exact OrientedSubcube.ext (by ext i; fin_cases i; exact congrArg Fin.val hdir0; exact congrArg Fin.val hdp) hbase'
  · -- (2, 2)
    exact OrientedSubcube.ext (by ext i; fin_cases i; exact congrArg Fin.val hdp; exact congrArg Fin.val hdir0) hbase
  · -- (2, 3)
    have hc := congrFun hbase (E1.dirs 0)
    rw [E1.base_false 0, hdp, flipCoord_apply_self, E2.base_false 0] at hc
    simp at hc
  · -- (3, 2)
    have hc := congrFun hbase (E1.dirs 0)
    rw [flipCoord_apply_self, E1.base_false 0, hdp, E2.base_false 0] at hc
    simp at hc
  · -- (3, 3)
    have hbase' : E1.base = E2.base := by
      rw [← hdp] at hbase
      have := congrArg (fun v => flipCoord v (E1.dirs 0)) hbase
      simpa [flipCoord_flipCoord] using this
    exact OrientedSubcube.ext (by ext i; fin_cases i; exact congrArg Fin.val hdp; exact congrArg Fin.val hdir0) hbase'

/-- The finite set of dirty (`≥ 3` edges) oriented `Q₂`-faces of `G` in `Qₙ`. -/
noncomputable def dirtyOrientedQ2 : Finset (OrientedSubcube 2 n) :=
  Finset.univ.filter fun E => 3 ≤ q2EdgeCount G E

/-- Exact pigeonhole bound: a `C₆`-free subgraph `G ≤ Qₙ` (`n ≥ 1`) has at most `n · 2ⁿ` dirty
oriented `Q₂`-faces. -/
theorem card_dirtyOrientedQ2_le (hn : 1 ≤ n) (hG : IsC6Free G) :
    (dirtyOrientedQ2 G).card ≤ n * 2 ^ n := by
  classical
  let pickSlot : OrientedSubcube 2 n → Fin 4 := fun E =>
    if h : 3 ≤ q2EdgeCount G E then Classical.choose (exists_oppositePath3_of_ge_three G h) else 0
  have hinj : Set.InjOn (fun E => slotToOriented1 E (pickSlot E)) (dirtyOrientedQ2 G : Set _) := by
    intro E1 hE1 E2 hE2 heq
    simp only [Finset.mem_coe, dirtyOrientedQ2, Finset.mem_filter, Finset.mem_univ, true_and] at hE1 hE2
    have hp1 : hasOppositePath3 G E1 (pickSlot E1) := by
      dsimp only [pickSlot]; rw [dite_eq_left hE1]
      exact Classical.choose_spec (exists_oppositePath3_of_ge_three G hE1)
    have hp2 : hasOppositePath3 G E2 (pickSlot E2) := by
      dsimp only [pickSlot]; rw [dite_eq_left hE2]
      exact Classical.choose_spec (exists_oppositePath3_of_ge_three G hE2)
    exact slotToOriented1_inj_of_isC6Free G hG hp1 hp2 heq
  calc (dirtyOrientedQ2 G).card
      = ((dirtyOrientedQ2 G).image fun E => slotToOriented1 E (pickSlot E)).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ Finset.univ.card := Finset.card_le_univ _
    _ = Fintype.card (OrientedSubcube 1 n × Bool) := rfl
    _ = (n.descFactorial 1 * 2 ^ (n - 1)) * 2 := by
        rw [Fintype.card_prod, card_orientedSubcube, Fintype.card_bool]
    _ = n * 2 ^ n := by
        rw [Nat.descFactorial_one, mul_assoc, ← pow_succ, Nat.sub_add_cancel hn]

/-- Exact dirty oriented `Q₂`-face density bound for all `n ≥ 2`:
`#(dirty oriented Q₂) / #(oriented Q₂) ≤ 4 / (n - 1)`. -/
theorem dirtyOrientedQ2_density_le (hn : 2 ≤ n) (hG : IsC6Free G) :
    ((dirtyOrientedQ2 G).card : ℝ) / (Fintype.card (OrientedSubcube 2 n) : ℝ) ≤
      4 / ((n : ℝ) - 1) := by
  have hcard2 : Fintype.card (OrientedSubcube 2 n) = n * (n - 1) * 2 ^ (n - 2) := by
    rw [card_orientedSubcube, Nat.descFactorial_succ, Nat.descFactorial_one]; ring
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hden_pos : (0 : ℝ) < (Fintype.card (OrientedSubcube 2 n) : ℝ) := by
    rw [hcard2]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hnm1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
    push_cast
    positivity
  have hpow : (2 : ℝ) ^ n = 4 * (2 : ℝ) ^ (n - 2) := by
    have heq : n = (n - 2) + 2 := by omega
    conv_lhs => rw [heq, pow_add]
    ring
  have hbound : ((dirtyOrientedQ2 G).card : ℝ) ≤ (n : ℝ) * (2 : ℝ) ^ n := by
    exact_mod_cast card_dirtyOrientedQ2_le G (by omega) hG
  rw [div_le_div_iff₀ hden_pos hn1]
  rw [hcard2]
  have hsub1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp
  push_cast
  rw [hsub1]
  rw [hpow] at hbound
  nlinarith

end ZeroDensity

end HypercubeC6Turan
