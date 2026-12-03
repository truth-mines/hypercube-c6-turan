module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import HypercubeC6Turan.KroneckerSDP.Core

/-!
# Soundness for Pure-Kernel Kronecker Cholesky and PSD Certificates

This module proves soundness for `HypercubeC6Turan.KroneckerSDP.Core` using narrow Mathlib imports:

* `ValidSpec`: validity conditions on a `PackingSpec` (`1 ≤ dim`, `bias < cBase`,
  `dim * cBase * cBase < rBase`, and `shiftDiv = rBase ^ (dim - 1)`).
* `kronecker_dot_eq`: universal Kronecker substitution theorem recovering `∑ k, a k * b k` from
  a single big-integer product, division, and remainder.
* `unpackRow_spec`, `kdotBiased_eq`, `kdotSignedParts_eq`, `kdotSigned_eq`: exactness of the
  pure-`Nat` Horner unpacker and Kronecker inner products for both triangular and rectangular rows.
* `gram_quadForm_nonneg`, `weighted_gram_quadForm_nonneg`, `block_gram_quadForm_nonneg`,
  `copositive_of_gram_le`: PSD and copositive quadratic-form nonnegativity over any linearly
  ordered commutative ring.
* `checkRowVs_sound`, `checkUpperRange_sound`, `checkListRange_sound`: polymorphic soundness for
  sharded `decide +kernel` checkers.
-/

set_option autoImplicit false

@[expose] public section

namespace HypercubeC6Turan.KroneckerSDP

private lemma nat_add_eq (a b : ℕ) : Nat.add a b = a + b := rfl
private lemma nat_sub_eq (a b : ℕ) : Nat.sub a b = a - b := rfl
private lemma nat_mul_eq (a b : ℕ) : Nat.mul a b = a * b := rfl
private lemma nat_div_eq (a b : ℕ) : Nat.div a b = a / b := rfl
private lemma nat_mod_eq (a b : ℕ) : Nat.mod a b = a % b := rfl

private lemma nat_ble_eq_false (a b : ℕ) : Nat.ble a b = false ↔ ¬ a ≤ b := by
  rw [Bool.eq_false_iff, ne_eq, Nat.ble_eq]

/-- Soundness side-conditions on a `PackingSpec`. -/
structure ValidSpec (spec : PackingSpec) : Prop where
  dim_pos : 1 ≤ spec.dim
  bias_lt : spec.bias < spec.cBase
  radix_gt : spec.dim * spec.cBase * spec.cBase < spec.rBase
  shift_eq : spec.shiftDiv = spec.rBase ^ (spec.dim - 1)

/-! ## Universal Kronecker Substitution Theorem -/

private lemma sum_range_mul_pow_lt {radix : ℕ} (len : ℕ) (coeff : ℕ → ℕ)
    (hcoeff : ∀ exp < len, coeff exp < radix) :
    ∑ exp ∈ Finset.range len, coeff exp * radix ^ exp < radix ^ len := by
  induction len with
  | zero => simp
  | succ len ih =>
    rw [Finset.sum_range_succ, pow_succ']
    have hprev : ∑ exp ∈ Finset.range len, coeff exp * radix ^ exp < radix ^ len :=
      ih (fun exp hexp => hcoeff exp (Nat.lt_succ_of_lt hexp))
    have htop : coeff len + 1 ≤ radix := hcoeff len (Nat.lt_succ_self len)
    calc (∑ exp ∈ Finset.range len, coeff exp * radix ^ exp) + coeff len * radix ^ len
        < radix ^ len + coeff len * radix ^ len := Nat.add_lt_add_right hprev _
      _ = (coeff len + 1) * radix ^ len := by ring
      _ ≤ radix * radix ^ len := Nat.mul_le_mul_right _ htop

/-- Universal Kronecker substitution theorem: packing `lhs` ascending and `rhs` descending in
radix `radix > dim * bound * bound` recovers `∑ k, lhs k * rhs k` at slot `dim - 1` without
carry bleed from lower or upper cross terms. -/
theorem kronecker_dot_eq {dim bound radix : ℕ}
    (hdim : 1 ≤ dim) (hradix : dim * bound * bound < radix)
    (lhs rhs : Fin dim → ℕ)
    (hlhs : ∀ k, lhs k < bound) (hrhs : ∀ k, rhs k < bound) :
    ((∑ k : Fin dim, lhs k * radix ^ k.1) *
     (∑ k : Fin dim, rhs k * radix ^ (dim - 1 - k.1)) / radix ^ (dim - 1)) % radix =
      ∑ k : Fin dim, lhs k * rhs k := by
  have hradix_pos : 0 < radix := lt_of_le_of_lt (Nat.zero_le _) hradix
  have hpow_pos : 0 < radix ^ (dim - 1) := pow_pos hradix_pos _
  let term : Fin dim × Fin dim → ℕ :=
    fun pair => (lhs pair.1 * rhs pair.2) * radix ^ (pair.1.1 + (dim - 1 - pair.2.1))
  have hexpand :
      (∑ k : Fin dim, lhs k * radix ^ k.1) *
      (∑ k : Fin dim, rhs k * radix ^ (dim - 1 - k.1)) =
        ∑ pair : Fin dim × Fin dim, term pair := by
    rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    dsimp [term]
    rw [pow_add]
    ring
  let sLow : Finset (Fin dim × Fin dim) := Finset.univ.filter (fun pair => pair.1.1 < pair.2.1)
  let sDiag : Finset (Fin dim × Fin dim) := Finset.univ.filter (fun pair => pair.1.1 = pair.2.1)
  let sHigh : Finset (Fin dim × Fin dim) := Finset.univ.filter (fun pair => pair.2.1 < pair.1.1)
  have hpart : ∑ pair : Fin dim × Fin dim, term pair =
      (∑ pair ∈ sLow, term pair) + (∑ pair ∈ sDiag, term pair) + (∑ pair ∈ sHigh, term pair) := by
    have hdisjLowDiag : Disjoint sLow sDiag := by
      rw [Finset.disjoint_left]
      intro pair hlow hdiag
      simp only [sLow, sDiag, Finset.mem_filter, Finset.mem_univ, true_and] at hlow hdiag
      omega
    have hdisjLowDiagHigh : Disjoint (sLow ∪ sDiag) sHigh := by
      rw [Finset.disjoint_left]
      intro pair hleft hhigh
      simp only [sLow, sDiag, sHigh, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and] at hleft hhigh
      omega
    have hunion : sLow ∪ sDiag ∪ sHigh = Finset.univ := by
      ext pair
      simp only [sLow, sDiag, sHigh, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]
      omega
    rw [← Finset.sum_union hdisjLowDiag, ← Finset.sum_union hdisjLowDiagHigh, hunion]
  have hdiag : ∑ pair ∈ sDiag, term pair = (∑ k : Fin dim, lhs k * rhs k) * radix ^ (dim - 1) := by
    rw [Finset.sum_mul]
    refine Finset.sum_bij (fun pair _ => pair.1) ?_ ?_ ?_ ?_
    · intro pair _; exact Finset.mem_univ _
    · intro p hp q hq heq
      simp only [sDiag, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
      have hval : p.1.1 = q.1.1 := congrArg Fin.val heq
      ext
      · exact hval
      · omega
    · intro k _
      refine ⟨(k, k), ?_, rfl⟩
      simp [sDiag]
    · intro pair hpair
      simp only [sDiag, Finset.mem_filter, Finset.mem_univ, true_and] at hpair
      have hpeq : pair.1 = pair.2 := Fin.ext hpair
      have hexp : pair.1.1 + (dim - 1 - pair.2.1) = dim - 1 := by
        have := pair.2.2
        omega
      dsimp [term]
      rw [hexp, hpeq]
  have hhigh : ∃ highQuot : ℕ,
      ∑ pair ∈ sHigh, term pair = highQuot * radix * radix ^ (dim - 1) := by
    refine ⟨∑ pair ∈ sHigh, (lhs pair.1 * rhs pair.2) * radix ^ (pair.1.1 - pair.2.1 - 1), ?_⟩
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun pair hpair => ?_
    simp only [sHigh, Finset.mem_filter, Finset.mem_univ, true_and] at hpair
    have hexp : pair.1.1 + (dim - 1 - pair.2.1) = (pair.1.1 - pair.2.1 - 1) + 1 + (dim - 1) := by
      have := pair.1.2
      have := pair.2.2
      omega
    dsimp [term]
    rw [hexp, pow_add, pow_add, pow_one]
    ring
  have hlow : ∑ pair ∈ sLow, term pair < radix ^ (dim - 1) := by
    let expOf : Fin dim × Fin dim → ℕ := fun pair => pair.1.1 + (dim - 1 - pair.2.1)
    let coeff : ℕ → ℕ :=
      fun exp => ∑ pair ∈ sLow.filter (fun pair => expOf pair = exp), lhs pair.1 * rhs pair.2
    have hgroup :
        ∑ pair ∈ sLow, term pair = ∑ exp ∈ Finset.range (dim - 1), coeff exp * radix ^ exp := by
      have hmaps : ∀ pair ∈ sLow, expOf pair ∈ Finset.range (dim - 1) := by
        intro pair hpair
        simp only [sLow, Finset.mem_filter, Finset.mem_univ, true_and] at hpair
        rw [Finset.mem_range]
        dsimp [expOf]
        have := pair.2.2
        omega
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun exp _ => ?_
      dsimp [coeff]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun pair hpair => ?_
      simp only [Finset.mem_filter] at hpair
      dsimp [term, expOf] at hpair ⊢
      rw [hpair.2]
    rw [hgroup]
    refine sum_range_mul_pow_lt (dim - 1) coeff fun exp _ => ?_
    have hcard : (sLow.filter (fun pair => expOf pair = exp)).card ≤ dim := by
      have hinj :
          Set.InjOn Prod.fst (sLow.filter (fun pair => expOf pair = exp) : Set (Fin dim × Fin dim)) := by
        intro p hp q hq hfst
        simp only [Finset.mem_coe, Finset.mem_filter, sLow, Finset.mem_univ, true_and] at hp hq
        dsimp [expOf] at hp hq
        have hval : p.1.1 = q.1.1 := congrArg Fin.val hfst
        have hp_lt := p.2.2
        have hq_lt := q.2.2
        ext
        · exact hval
        · omega
      have hle := Finset.card_image_of_injOn hinj
      rw [← hle]
      exact (Finset.card_le_univ _).trans (by simp)
    have hterm : ∀ pair ∈ sLow.filter (fun pair => expOf pair = exp),
        lhs pair.1 * rhs pair.2 ≤ bound * bound := fun pair _ =>
      Nat.mul_le_mul (le_of_lt (hlhs pair.1)) (le_of_lt (hrhs pair.2))
    calc coeff exp
        ≤ ∑ _pair ∈ sLow.filter (fun pair => expOf pair = exp), bound * bound :=
          Finset.sum_le_sum hterm
      _ = (sLow.filter (fun pair => expOf pair = exp)).card * (bound * bound) := by simp
      _ ≤ dim * (bound * bound) := Nat.mul_le_mul_right _ hcard
      _ = dim * bound * bound := by ring
      _ < radix := hradix
  have hdiag_lt : ∑ k : Fin dim, lhs k * rhs k < radix := by
    have hterm : ∀ k ∈ (Finset.univ : Finset (Fin dim)), lhs k * rhs k ≤ bound * bound :=
      fun k _ => Nat.mul_le_mul (le_of_lt (hlhs k)) (le_of_lt (hrhs k))
    calc ∑ k : Fin dim, lhs k * rhs k
        ≤ ∑ _k : Fin dim, bound * bound := Finset.sum_le_sum hterm
      _ = dim * (bound * bound) := by simp
      _ = dim * bound * bound := by ring
      _ < radix := hradix
  obtain ⟨highQuot, hhigh⟩ := hhigh
  set diagSum := ∑ k : Fin dim, lhs k * rhs k
  set lowSum := ∑ pair ∈ sLow, term pair
  rw [hexpand, hpart, hdiag, hhigh]
  have hcombine :
      lowSum + diagSum * radix ^ (dim - 1) + highQuot * radix * radix ^ (dim - 1) =
        lowSum + (diagSum + highQuot * radix) * radix ^ (dim - 1) := by
    ring
  rw [hcombine, Nat.add_mul_div_right _ _ hpow_pos, Nat.div_eq_of_lt hlow, Nat.zero_add,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hdiag_lt]

/-! ## Compact Row Unpacking Soundness -/

lemma unpackBiased_lt {spec : PackingSpec} (hspec : ValidSpec spec) (compact len k : ℕ) :
    unpackBiased spec compact len k < spec.cBase := by
  unfold unpackBiased
  split_ifs
  · exact Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le _) hspec.bias_lt)
  · exact hspec.bias_lt

lemma unpackEntry_add_bias (spec : PackingSpec) (compact len : ℕ) (k : Fin spec.dim) :
    unpackEntry spec compact len k + (spec.bias : ℤ) = (unpackBiased spec compact len k.1 : ℤ) := by
  unfold unpackEntry unpackBiased
  split_ifs
  · simp only [Int.ofNat_eq_natCast]; omega
  · omega

lemma unpackEntry_add_bias_toNat (spec : PackingSpec) (compact len : ℕ) (k : Fin spec.dim) :
    (unpackEntry spec compact len k + (spec.bias : ℤ)).toNat = unpackBiased spec compact len k.1 := by
  rw [unpackEntry_add_bias, Int.toNat_natCast]

private lemma unpackExtract_spec (cBase rBase len cur : ℕ) (rev : List ℕ) (qAcc sAcc : ℕ) :
    let res := unpackExtract cBase rBase len cur rev qAcc sAcc
    res.1 = ((List.range len).map (fun j => (cur / cBase ^ j) % cBase)).reverse ++ rev ∧
    res.2.1 = qAcc * rBase ^ len +
      ∑ j ∈ Finset.range len, ((cur / cBase ^ j) % cBase) * rBase ^ (len - 1 - j) ∧
    res.2.2 = sAcc + ∑ j ∈ Finset.range len, (cur / cBase ^ j) % cBase := by
  induction len generalizing cur rev qAcc sAcc with
  | zero => simp [unpackExtract]
  | succ len ih =>
    simp only [unpackExtract, nat_add_eq, nat_mul_eq, nat_div_eq, nat_mod_eq]
    have hshift : ∀ j : ℕ, (cur / cBase) / cBase ^ j = cur / cBase ^ (j + 1) := by
      intro j
      rw [Nat.div_div_eq_div_mul, pow_succ']
    obtain ⟨hrev, hq, hs⟩ := ih (cur / cBase) (cur % cBase :: rev)
      (qAcc * rBase + cur % cBase) (sAcc + cur % cBase)
    refine ⟨?_, ?_, ?_⟩
    · rw [hrev, List.range_succ_eq_map, List.map_cons, List.map_map, List.reverse_cons,
        List.append_assoc, List.singleton_append]
      simp only [pow_zero, Nat.div_one]
      have hmap : List.map (fun j => cur / cBase / cBase ^ j % cBase) (List.range len) =
          List.map (fun j => cur / cBase ^ (j + 1) % cBase) (List.range len) :=
        List.map_congr_left fun j _ => by rw [hshift]
      simp only [Function.comp_def, hmap]
    · rw [hq, Finset.sum_range_succ']
      simp only [pow_zero, Nat.div_one, Nat.sub_zero]
      have hlen_sub : len + 1 - 1 = len := by omega
      have hsum :
          ∑ j ∈ Finset.range len, ((cur / cBase) / cBase ^ j % cBase) * rBase ^ (len - 1 - j) =
            ∑ j ∈ Finset.range len,
              (cur / cBase ^ (j + 1) % cBase) * rBase ^ (len + 1 - 1 - (j + 1)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hshift]
        have hexp : len + 1 - 1 - (j + 1) = len - 1 - j := by omega
        rw [hexp]
      rw [hsum, hlen_sub, pow_succ']
      ring
    · rw [hs, Finset.sum_range_succ']
      simp only [pow_zero, Nat.div_one]
      have hsum : ∑ j ∈ Finset.range len, (cur / cBase) / cBase ^ j % cBase =
          ∑ j ∈ Finset.range len, cur / cBase ^ (j + 1) % cBase := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hshift]
      rw [hsum]
      ring

private lemma unpackPad_spec (rBase bias count qAcc pAcc : ℕ) :
    (unpackPad rBase bias count qAcc pAcc).1 =
      qAcc * rBase ^ count + ∑ j ∈ Finset.range count, bias * rBase ^ j ∧
    (unpackPad rBase bias count qAcc pAcc).2 =
      pAcc * rBase ^ count + ∑ j ∈ Finset.range count, bias * rBase ^ j := by
  induction count generalizing qAcc pAcc with
  | zero => simp [unpackPad]
  | succ count ih =>
    simp only [unpackPad, nat_add_eq, nat_mul_eq]
    obtain ⟨hq, hp⟩ := ih (qAcc * rBase + bias) (pAcc * rBase + bias)
    constructor
    · rw [hq, Finset.sum_range_succ, pow_succ']; ring
    · rw [hp, Finset.sum_range_succ, pow_succ']; ring

private lemma unpackBuildP_append (rBase pAcc : ℕ) (xs ys : List ℕ) :
    unpackBuildP rBase pAcc (xs ++ ys) = unpackBuildP rBase (unpackBuildP rBase pAcc xs) ys := by
  induction xs generalizing pAcc with
  | nil => rfl
  | cons head tail ih => exact ih _

private lemma unpackBuildP_reverse_map (rBase pAcc : ℕ) (digits : ℕ → ℕ) (len : ℕ) :
    unpackBuildP rBase pAcc ((List.range len).map digits).reverse =
      pAcc * rBase ^ len + ∑ j ∈ Finset.range len, digits j * rBase ^ j := by
  induction len generalizing digits pAcc with
  | zero => simp [unpackBuildP]
  | succ len ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.reverse_cons,
      unpackBuildP_append]
    simp only [unpackBuildP, nat_add_eq, nat_mul_eq, Function.comp_def]
    rw [ih pAcc (fun j => digits (j + 1)), Finset.sum_range_succ']
    simp only [pow_zero, mul_one]
    have hmul : (∑ j ∈ Finset.range len, digits (j + 1) * rBase ^ j) * rBase =
        ∑ j ∈ Finset.range len, digits (j + 1) * rBase ^ (j + 1) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_succ]
      ring
    calc (pAcc * rBase ^ len + ∑ j ∈ Finset.range len, digits (j + 1) * rBase ^ j) * rBase +
            digits 0
        = pAcc * rBase ^ (len + 1) +
            (∑ j ∈ Finset.range len, digits (j + 1) * rBase ^ j) * rBase + digits 0 := by
          rw [pow_succ]; ring
      _ = pAcc * rBase ^ (len + 1) +
            (∑ j ∈ Finset.range len, digits (j + 1) * rBase ^ (j + 1)) + digits 0 := by
          rw [hmul]
      _ = pAcc * rBase ^ (len + 1) +
            ((∑ j ∈ Finset.range len, digits (j + 1) * rBase ^ (j + 1)) + digits 0) := by
          ring

private lemma sum_range_split_add {len total : ℕ} (hle : len ≤ total) (term : ℕ → ℕ) :
    ∑ k ∈ Finset.range total, term k =
      (∑ j ∈ Finset.range len, term j) + ∑ j ∈ Finset.range (total - len), term (len + j) := by
  have hsum : len + (total - len) = total := Nat.add_sub_of_le hle
  conv_lhs => rw [← hsum, Finset.sum_range_add]

/-- Soundness of `unpackRow`: for `len ≤ spec.dim`, `unpackRow spec compact len` computes
the ascending Kronecker polynomial, descending Kronecker polynomial, and entry sum of the
biased vector `k ↦ unpackBiased spec compact len k.1`, with every coordinate `< spec.cBase`. -/
theorem unpackRow_spec {spec : PackingSpec} (hspec : ValidSpec spec)
    (compact len : ℕ) (hlen : len ≤ spec.dim) :
    (unpackRow spec compact len).polyAsc =
      ∑ k : Fin spec.dim, unpackBiased spec compact len k.1 * spec.rBase ^ k.1 ∧
    (unpackRow spec compact len).polyDesc =
      ∑ k : Fin spec.dim, unpackBiased spec compact len k.1 * spec.rBase ^ (spec.dim - 1 - k.1) ∧
    (unpackRow spec compact len).sumBiased =
      ∑ k : Fin spec.dim, unpackBiased spec compact len k.1 ∧
    ∀ k : Fin spec.dim, unpackBiased spec compact len k.1 < spec.cBase := by
  simp only [unpackRow, nat_add_eq, nat_sub_eq, nat_mul_eq]
  have hext := unpackExtract_spec spec.cBase spec.rBase len compact [] 0 0
  set res := unpackExtract spec.cBase spec.rBase len compact [] 0 0
  have hrev :
      res.1 = ((List.range len).map (fun j => (compact / spec.cBase ^ j) % spec.cBase)).reverse := by
    simpa using hext.1
  have hqHead :
      res.2.1 = ∑ j ∈ Finset.range len,
        ((compact / spec.cBase ^ j) % spec.cBase) * spec.rBase ^ (len - 1 - j) := by
    simpa using hext.2.1
  have hsHead : res.2.2 = ∑ j ∈ Finset.range len, (compact / spec.cBase ^ j) % spec.cBase := by
    simpa using hext.2.2
  have hpad := unpackPad_spec spec.rBase spec.bias (spec.dim - len) res.2.1 0
  set pad := unpackPad spec.rBase spec.bias (spec.dim - len) res.2.1 0
  have hfullQ : pad.1 = res.2.1 * spec.rBase ^ (spec.dim - len) +
      ∑ j ∈ Finset.range (spec.dim - len), spec.bias * spec.rBase ^ j := hpad.1
  have hpPad : pad.2 = ∑ j ∈ Finset.range (spec.dim - len), spec.bias * spec.rBase ^ j := by
    simpa using hpad.2
  refine ⟨?_, ?_, ?_, fun k => unpackBiased_lt hspec compact len k.1⟩
  · rw [hrev, unpackBuildP_reverse_map, hpPad, Fin.sum_univ_eq_sum_range
      (fun j => unpackBiased spec compact len j * spec.rBase ^ j), sum_range_split_add hlen]
    have hlow : ∑ j ∈ Finset.range len, unpackBiased spec compact len j * spec.rBase ^ j =
        ∑ j ∈ Finset.range len, (compact / spec.cBase ^ j % spec.cBase) * spec.rBase ^ j := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      simp only [unpackBiased, hj, ite_true]
    have hhi :
        ∑ j ∈ Finset.range (spec.dim - len),
          unpackBiased spec compact len (len + j) * spec.rBase ^ (len + j) =
        (∑ j ∈ Finset.range (spec.dim - len), spec.bias * spec.rBase ^ j) * spec.rBase ^ len := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hnot : ¬ (len + j < len) := by omega
      simp only [unpackBiased, hnot, ite_false]
      rw [pow_add]
      ring
    rw [hlow, hhi, add_comm]
  · rw [hfullQ, hqHead, Fin.sum_univ_eq_sum_range
      (fun j => unpackBiased spec compact len j * spec.rBase ^ (spec.dim - 1 - j)),
      sum_range_split_add hlen]
    have hlow :
        ∑ j ∈ Finset.range len, unpackBiased spec compact len j * spec.rBase ^ (spec.dim - 1 - j) =
        (∑ j ∈ Finset.range len,
          (compact / spec.cBase ^ j % spec.cBase) * spec.rBase ^ (len - 1 - j)) *
          spec.rBase ^ (spec.dim - len) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      simp only [unpackBiased, hj, ite_true]
      have hexp : spec.dim - 1 - j = (len - 1 - j) + (spec.dim - len) := by omega
      rw [hexp, pow_add]
      ring
    have hhi :
        ∑ j ∈ Finset.range (spec.dim - len),
          unpackBiased spec compact len (len + j) * spec.rBase ^ (spec.dim - 1 - (len + j)) =
        ∑ j ∈ Finset.range (spec.dim - len), spec.bias * spec.rBase ^ j := by
      refine Finset.sum_bij (fun j _ => spec.dim - 1 - (len + j)) ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_range] at hj ⊢
        omega
      · intro p hp q hq heq
        rw [Finset.mem_range] at hp hq
        omega
      · intro m hm
        rw [Finset.mem_range] at hm
        refine ⟨spec.dim - len - 1 - m, ?_, ?_⟩
        · rw [Finset.mem_range]; omega
        · omega
      · intro j _
        have hnot : ¬ (len + j < len) := by omega
        simp only [unpackBiased, hnot, ite_false]
    rw [hlow, hhi]
  · rw [hsHead, Fin.sum_univ_eq_sum_range (fun j => unpackBiased spec compact len j),
      sum_range_split_add hlen]
    have hlow : ∑ j ∈ Finset.range len, unpackBiased spec compact len j =
        ∑ j ∈ Finset.range len, compact / spec.cBase ^ j % spec.cBase := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      simp only [unpackBiased, hj, ite_true]
    have hhi : ∑ j ∈ Finset.range (spec.dim - len), unpackBiased spec compact len (len + j) =
        (spec.dim - len) * spec.bias := by
      have hconst : ∀ j ∈ Finset.range (spec.dim - len),
          unpackBiased spec compact len (len + j) = spec.bias := by
        intro j _
        have hnot : ¬ (len + j < len) := by omega
        simp only [unpackBiased, hnot, ite_false]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, smul_eq_mul]
    rw [hlow, hhi]

/-! ## Biased and Signed Kronecker Dot-Product Soundness -/

/-- Exact integer identity relating the signed inner product `∑ k, x k * y k` to the biased
dot product `∑ k, a k * b k` and the biased coordinate sums. -/
theorem signed_dot_from_biased {dim : ℕ} (bias : ℤ)
    (x y : Fin dim → ℤ) (a b : Fin dim → ℕ)
    (hx : ∀ k, x k + bias = (a k : ℤ)) (hy : ∀ k, y k + bias = (b k : ℤ)) :
    ∑ k : Fin dim, x k * y k =
      ((∑ k : Fin dim, a k * b k : ℕ) : ℤ) -
      bias * (((∑ k : Fin dim, a k : ℕ) + (∑ k : Fin dim, b k : ℕ) : ℕ) : ℤ) +
      (dim : ℤ) * bias * bias := by
  have hterm : ∀ k : Fin dim,
      x k * y k = ((a k : ℤ) * (b k : ℤ) - bias * (a k : ℤ) - bias * (b k : ℤ) + bias * bias) := by
    intro k
    have hxk : x k = (a k : ℤ) - bias := by linarith [hx k]
    have hyk : y k = (b k : ℤ) - bias := by linarith [hy k]
    rw [hxk, hyk]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- `kdotBiased` on two unpacked rows equals the exact biased inner product. -/
theorem kdotBiased_eq {spec : PackingSpec} (hspec : ValidSpec spec)
    (compactLeft lenLeft compactRight lenRight : ℕ)
    (hlenLeft : lenLeft ≤ spec.dim) (hlenRight : lenRight ≤ spec.dim) :
    kdotBiased spec (unpackRow spec compactLeft lenLeft) (unpackRow spec compactRight lenRight) =
      ∑ k : Fin spec.dim,
        unpackBiased spec compactLeft lenLeft k.1 * unpackBiased spec compactRight lenRight k.1 := by
  obtain ⟨hleftAsc, _, _, hleftLt⟩ := unpackRow_spec hspec compactLeft lenLeft hlenLeft
  obtain ⟨_, hrightDesc, _, hrightLt⟩ := unpackRow_spec hspec compactRight lenRight hlenRight
  simp only [kdotBiased, nat_mul_eq, nat_div_eq, nat_mod_eq, hspec.shift_eq, hleftAsc, hrightDesc]
  exact kronecker_dot_eq hspec.dim_pos hspec.radix_gt _ _ hleftLt hrightLt

/-- `kdotSignedParts` splits the exact signed inner product into `(pos, neg) : ℕ × ℕ` with
`(pos : ℤ) - (neg : ℤ) = ∑ k, unpackEntry ... k * unpackEntry ... k`. -/
theorem kdotSignedParts_eq {spec : PackingSpec} (hspec : ValidSpec spec)
    (compactLeft lenLeft compactRight lenRight : ℕ)
    (hlenLeft : lenLeft ≤ spec.dim) (hlenRight : lenRight ≤ spec.dim) :
    let parts := kdotSignedParts spec
      (unpackRow spec compactLeft lenLeft) (unpackRow spec compactRight lenRight)
    (parts.1 : ℤ) - (parts.2 : ℤ) =
      ∑ k : Fin spec.dim,
        unpackEntry spec compactLeft lenLeft k * unpackEntry spec compactRight lenRight k := by
  obtain ⟨_, _, hleftSum, _⟩ := unpackRow_spec hspec compactLeft lenLeft hlenLeft
  obtain ⟨_, _, hrightSum, _⟩ := unpackRow_spec hspec compactRight lenRight hlenRight
  have hbiased := kdotBiased_eq hspec compactLeft lenLeft compactRight lenRight hlenLeft hlenRight
  have hsigned := signed_dot_from_biased (spec.bias : ℤ)
    (unpackEntry spec compactLeft lenLeft) (unpackEntry spec compactRight lenRight)
    (fun k => unpackBiased spec compactLeft lenLeft k.1)
    (fun k => unpackBiased spec compactRight lenRight k.1)
    (unpackEntry_add_bias spec compactLeft lenLeft)
    (unpackEntry_add_bias spec compactRight lenRight)
  dsimp only [kdotSignedParts]
  simp only [nat_add_eq, nat_mul_eq, hbiased, hleftSum, hrightSum]
  rw [hsigned]
  push_cast
  ring

/-- `kdotSigned` on two unpacked rows equals their exact signed integer inner product. -/
theorem kdotSigned_eq {spec : PackingSpec} (hspec : ValidSpec spec)
    (compactLeft lenLeft compactRight lenRight : ℕ)
    (hlenLeft : lenLeft ≤ spec.dim) (hlenRight : lenRight ≤ spec.dim) :
    kdotSigned spec (unpackRow spec compactLeft lenLeft) (unpackRow spec compactRight lenRight) =
      ∑ k : Fin spec.dim,
        unpackEntry spec compactLeft lenLeft k * unpackEntry spec compactRight lenRight k := by
  simpa only [kdotSigned, Int.ofNat_eq_natCast] using
    kdotSignedParts_eq hspec compactLeft lenLeft compactRight lenRight hlenLeft hlenRight

/-! ## Gram, Weighted Gram, Block Gram, and Copositive Quadratic Forms -/

/-- Sum-of-squares identity for a weighted Gram quadratic form `xᵀ (L diag(w) Lᵀ) x`. -/
theorem weighted_gram_quadForm_eq {R : Type*} [CommRing R] {m r : ℕ}
    (L : Fin m → Fin r → R) (w : Fin r → R) (x : Fin m → R) :
    ∑ i : Fin m, ∑ j : Fin m, x i * x j * (∑ k : Fin r, w k * (L i k * L j k)) =
      ∑ k : Fin r, w k * (∑ i : Fin m, L i k * x i) ^ 2 := by
  have hterm : ∀ i j : Fin m,
      x i * x j * (∑ k : Fin r, w k * (L i k * L j k)) =
        ∑ k : Fin r, w k * ((L i k * x i) * (L j k * x j)) := fun i j => by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  simp_rw [hterm]
  conv_lhs =>
    arg 2
    ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]

/-- Sum-of-squares identity for a rectangular Gram quadratic form `xᵀ (L Lᵀ) x`. -/
theorem gram_quadForm_eq {R : Type*} [CommRing R] {m r : ℕ}
    (L : Fin m → Fin r → R) (x : Fin m → R) :
    ∑ i : Fin m, ∑ j : Fin m, x i * x j * (∑ k : Fin r, L i k * L j k) =
      ∑ k : Fin r, (∑ i : Fin m, L i k * x i) ^ 2 := by
  simpa using weighted_gram_quadForm_eq L (fun _ => (1 : R)) x

/-- Nonnegativity of a weighted integer Gram quadratic form `xᵀ (L diag(w) Lᵀ) x` over any
linearly ordered commutative ring. -/
theorem weighted_gram_quadForm_nonneg {R : Type*} [CommRing R] [LinearOrder R] [IsOrderedRing R]
    {m r : ℕ} (L : Fin m → Fin r → ℤ) (w : Fin r → ℕ) (x : Fin m → R) :
    0 ≤ ∑ i : Fin m, ∑ j : Fin m,
      x i * x j * ((∑ k : Fin r, (w k : ℤ) * (L i k * L j k) : ℤ) : R) := by
  have hcast :
      (∑ i : Fin m, ∑ j : Fin m,
        x i * x j * ((∑ k : Fin r, (w k : ℤ) * (L i k * L j k) : ℤ) : R)) =
      ∑ i : Fin m, ∑ j : Fin m,
        x i * x j * (∑ k : Fin r, (w k : R) * ((L i k : R) * (L j k : R))) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    push_cast
    rfl
  rw [hcast, weighted_gram_quadForm_eq]
  exact Finset.sum_nonneg fun k _ => mul_nonneg (Nat.cast_nonneg (w k)) (sq_nonneg _)

/-- Nonnegativity of a rectangular integer Gram quadratic form `xᵀ (L Lᵀ) x` over any linearly
ordered commutative ring. -/
theorem gram_quadForm_nonneg {R : Type*} [CommRing R] [LinearOrder R] [IsOrderedRing R]
    {m r : ℕ} (L : Fin m → Fin r → ℤ) (x : Fin m → R) :
    0 ≤ ∑ i : Fin m, ∑ j : Fin m,
      x i * x j * ((∑ k : Fin r, L i k * L j k : ℤ) : R) := by
  have hcast :
      (∑ i : Fin m, ∑ j : Fin m,
        x i * x j * ((∑ k : Fin r, L i k * L j k : ℤ) : R)) =
      ∑ i : Fin m, ∑ j : Fin m,
        x i * x j * (∑ k : Fin r, (L i k : R) * (L j k : R)) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    push_cast
    rfl
  rw [hcast, gram_quadForm_eq]
  exact Finset.sum_nonneg fun k _ => sq_nonneg _

/-- Nonnegativity of a sum of `blocks` heterogeneous integer Gram quadratic forms. -/
theorem block_gram_quadForm_nonneg {R : Type*} [CommRing R] [LinearOrder R] [IsOrderedRing R]
    {blocks : ℕ} {m r : Fin blocks → ℕ}
    (L : ∀ b : Fin blocks, Fin (m b) → Fin (r b) → ℤ)
    (x : ∀ b : Fin blocks, Fin (m b) → R) :
    0 ≤ ∑ b : Fin blocks, ∑ i : Fin (m b), ∑ j : Fin (m b),
      x b i * x b j * ((∑ k : Fin (r b), L b i k * L b j k : ℤ) : R) :=
  Finset.sum_nonneg fun b _ => gram_quadForm_nonneg (L b) (x b)

/-- Copositivity certificate: if `L Lᵀ ≤ M` entrywise, then `xᵀ M x ≥ 0` for every nonnegative
vector `x`. -/
theorem copositive_of_gram_le {R : Type*} [CommRing R] [LinearOrder R] [IsOrderedRing R]
    {m r : ℕ} (L : Fin m → Fin r → ℤ) (M : Fin m → Fin m → R)
    (hle : ∀ i j : Fin m, ((∑ k : Fin r, L i k * L j k : ℤ) : R) ≤ M i j)
    (x : Fin m → R) (hx : ∀ i, 0 ≤ x i) :
    0 ≤ ∑ i : Fin m, ∑ j : Fin m, x i * x j * M i j := by
  refine le_trans (gram_quadForm_nonneg L x) ?_
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  exact mul_le_mul_of_nonneg_left (hle i j) (mul_nonneg (hx i) (hx j))

/-! ## Polymorphic Sharded Range-Checker Soundness -/

/-- Soundness of `checkRowVs`: every element of `rows` satisfies `pred row`. -/
theorem checkRowVs_sound {α : Type} (pred : α → α → Bool) (row : α) (rows : List α)
    (hchk : checkRowVs pred row rows = true) :
    ∀ k (hk : k < rows.length), pred row rows[k] = true := by
  induction rows with
  | nil => intro k hk; cases hk
  | cons other rest ih =>
    simp only [checkRowVs] at hchk
    split at hchk
    · rename_i hpair
      intro k hk
      cases k with
      | zero => exact hpair
      | succ rem => exact ih hchk rem (Nat.lt_of_succ_lt_succ hk)
    · cases hchk

/-- Soundness of `checkUpperRange` for a list whose `m`-th element has `idxOf rows[m] = offset + m`. -/
theorem checkUpperRange_sound_offset {α : Type} (idxOf : α → ℕ) (pred : α → α → Bool)
    (lo hi offset : ℕ) (rows : List α)
    (hidx : ∀ m (hm : m < rows.length), idxOf rows[m] = offset + m)
    (hchk : checkUpperRange idxOf pred lo hi rows = true)
    {a b : ℕ} (ha_lo : lo ≤ offset + a) (ha_hi : offset + a < hi)
    (hab : a ≤ b) (hb : b < rows.length) :
    pred (rows[a]'(Nat.lt_of_le_of_lt hab hb)) (rows[b]'hb) = true := by
  induction rows generalizing offset a b with
  | nil => cases hb
  | cons row rest ih =>
    have hrow_idx : idxOf row = offset := by simpa using hidx 0 (Nat.zero_lt_succ _)
    have hrest_idx : ∀ m (hm : m < rest.length), idxOf rest[m] = (offset + 1) + m := by
      intro m hm
      have hnext := hidx (m + 1) (Nat.succ_lt_succ hm)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hnext
    simp only [checkUpperRange, hrow_idx] at hchk
    have hnot_hi : Nat.ble hi offset = false :=
      (nat_ble_eq_false hi offset).mpr (by omega)
    rw [hnot_hi] at hchk
    simp only [Bool.false_eq_true, ↓reduceIte] at hchk
    cases a with
    | zero =>
      have hlo : Nat.ble lo offset = true := Nat.ble_eq.mpr (by omega)
      rw [hlo] at hchk
      simp only [↓reduceIte] at hchk
      split at hchk
      · rename_i hrow
        exact checkRowVs_sound pred row (row :: rest) hrow b hb
      · cases hchk
    | succ a' =>
      cases b with
      | zero => omega
      | succ b' =>
        have hchk_rest : checkUpperRange idxOf pred lo hi rest = true := by
          split at hchk
          · split at hchk
            · exact hchk
            · cases hchk
          · exact hchk
        exact ih (offset + 1) hrest_idx hchk_rest
          (by omega) (by omega) (Nat.le_of_succ_le_succ hab) (Nat.lt_of_succ_lt_succ hb)

/-- Soundness of `checkUpperRange` for a 0-indexed list (`idxOf rows[m] = m`). -/
theorem checkUpperRange_sound {α : Type} (idxOf : α → ℕ) (pred : α → α → Bool)
    (lo hi : ℕ) (rows : List α)
    (hidx : ∀ m (hm : m < rows.length), idxOf rows[m] = m)
    (hchk : checkUpperRange idxOf pred lo hi rows = true)
    {a b : ℕ} (ha_lo : lo ≤ a) (ha_hi : a < hi)
    (hab : a ≤ b) (hb : b < rows.length) :
    pred (rows[a]'(Nat.lt_of_le_of_lt hab hb)) (rows[b]'hb) = true :=
  checkUpperRange_sound_offset idxOf pred lo hi 0 rows
    (fun m hm => by simpa using hidx m hm) hchk
    (by omega) (by omega) hab hb

private lemma checkListRangeGo_sound {α : Type} (pred : α → Bool)
    (lo hi cur : ℕ) (items : List α)
    (hchk : checkListRangeGo pred lo hi cur items = true)
    {idx : ℕ} (hlo : lo ≤ cur + idx) (hhi : cur + idx < hi) (hlt : idx < items.length) :
    pred (items[idx]'hlt) = true := by
  induction items generalizing cur idx with
  | nil => cases hlt
  | cons item rest ih =>
    simp only [checkListRangeGo, nat_add_eq] at hchk
    have hnot_hi : Nat.ble hi cur = false :=
      (nat_ble_eq_false hi cur).mpr (by omega)
    rw [hnot_hi] at hchk
    simp only [Bool.false_eq_true, ↓reduceIte] at hchk
    cases idx with
    | zero =>
      have hlo_cur : Nat.ble lo cur = true := Nat.ble_eq.mpr (by omega)
      rw [hlo_cur] at hchk
      simp only [↓reduceIte] at hchk
      split at hchk
      · rename_i hitem
        exact hitem
      · cases hchk
    | succ rem =>
      have hchk_rest : checkListRangeGo pred lo hi (cur + 1) rest = true := by
        split at hchk
        · split at hchk
          · exact hchk
          · cases hchk
        · exact hchk
      exact ih (cur + 1) hchk_rest (by omega) (by omega) (Nat.lt_of_succ_lt_succ hlt)

/-- Soundness of `checkListRange`: every element at index `idx ∈ [lo, hi)` satisfies `pred`. -/
theorem checkListRange_sound {α : Type} (pred : α → Bool)
    (lo hi : ℕ) (items : List α)
    (hchk : checkListRange pred lo hi items = true)
    {idx : ℕ} (hlo : lo ≤ idx) (hhi : idx < hi) (hlt : idx < items.length) :
    pred (items[idx]'hlt) = true :=
  checkListRangeGo_sound pred lo hi 0 items hchk (by omega) (by omega) hlt

end HypercubeC6Turan.KroneckerSDP
