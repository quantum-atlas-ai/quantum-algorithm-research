import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators Polynomial
open Finset Polynomial

namespace L19

private def packedDigits (B L : ℕ) (d : ℕ → ℕ) :=
  ∑ i ∈ range L, d i * B ^ i

private theorem packedDigits_succ (B L : ℕ) (d : ℕ → ℕ) :
    packedDigits B (L + 1) d = d 0 + B * packedDigits B L (fun i => d (i + 1)) := by
  unfold packedDigits
  rw [sum_range_succ', pow_zero, mul_one, mul_sum]
  rw [add_comm]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [pow_succ]
  ring

private theorem digits_injective (B L : ℕ) (hB : 0 < B) (a b : ℕ → ℕ)
    (ha : ∀ i < L, a i < B) (hb : ∀ i < L, b i < B)
    (he : packedDigits B L a = packedDigits B L b) :
    ∀ i < L, a i = b i := by
  induction L generalizing a b with
  | zero => intro i h; omega
  | succ L ih =>
    rw [packedDigits_succ, packedDigits_succ] at he
    have h₀ := congrArg (fun x => x % B) he
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (ha 0 (by omega)), Nat.mod_eq_of_lt (hb 0 (by omega))] at h₀
    rw [h₀, Nat.add_left_cancel_iff] at he
    have htail := Nat.eq_of_mul_eq_mul_left hB he
    intro i hi
    cases i with
    | zero => exact h₀
    | succ i =>
      exact ih (fun j => a (j + 1)) (fun j => b (j + 1))
        (fun j hj => ha _ (by omega)) (fun j hj => hb _ (by omega)) htail i (by omega)

private def label (m : ℕ) (j : Fin m) : ℕ := j.val + 1

/-- Frequencies encode the bounded multiset power sums as base-(B)
digits. The lowest digit explicitly includes the cardinality. -/
def momentFrequency (h m : ℕ) (j : Fin m) : ℕ :=
  packedDigits (h * m ^ (2 * h) + 1) (2 * h) (fun i => label m j ^ i)

private theorem weighted_sums_eq (h m : ℕ) (a b : Fin m → ℕ)
    (ha : (∑ j, a j) ≤ h) (hb : (∑ j, b j) ≤ h)
    (he : ∑ j, a j * momentFrequency h m j = ∑ j, b j * momentFrequency h m j) :
    ∀ i < 2 * h, (∑ j, a j * label m j ^ i) = ∑ j, b j * label m j ^ i := by
  by_cases hm : m = 0
  · subst m
    simp
  let B := h * m ^ (2 * h) + 1
  let s (c : Fin m → ℕ) (i : ℕ) := ∑ j, c j * label m j ^ i
  have hB : 0 < B := by positivity
  have hs (c : Fin m → ℕ) (hc : (∑ j, c j) ≤ h) (i : ℕ) (hi : i < 2 * h) : s c i < B := by
    have hlabel (j : Fin m) : label m j ≤ m := j.isLt
    have hpow (j : Fin m) : label m j ^ i ≤ m ^ (2 * h) :=
      (Nat.pow_le_pow_left (hlabel j) i).trans
        (Nat.pow_le_pow_right (by omega) hi.le)
    have hle : s c i ≤ h * m ^ (2 * h) := by
      calc
        _ ≤ ∑ j, c j * m ^ (2 * h) := sum_le_sum fun j _ => Nat.mul_le_mul_left _ (hpow j)
        _ = (∑ j, c j) * m ^ (2 * h) := by rw [sum_mul]
        _ ≤ _ := Nat.mul_le_mul_right _ hc
    exact hle.trans_lt (Nat.lt_succ_self _)
  have hsum (c : Fin m → ℕ) : (∑ j, c j * momentFrequency h m j) =
      packedDigits B (2 * h) (s c) := by
    simp only [momentFrequency, packedDigits, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i hi
    simp_rw [s, sum_mul, mul_assoc, B]
  rw [hsum, hsum] at he
  exact digits_injective B (2 * h) hB (s a) (s b) (hs a ha) (hs b hb) he

private theorem moment_interp (h m : ℕ) (a b : Fin m → ℕ)
    (ha : (∑ j, a j) ≤ h) (hb : (∑ j, b j) ≤ h)
    (hm : ∀ i < 2 * h, (∑ j, a j * label m j ^ i) = ∑ j, b j * label m j ^ i) :
    a = b := by
  classical
  funext j
  by_contra hn
  let S : Finset (Fin m) := univ.filter fun i => a i ≠ b i
  have hmem : j ∈ S := by simp [S, hn]
  have hcard : S.card ≤ 2 * h := by
    calc
      S.card = ∑ i ∈ S, (1 : ℕ) := by simp
      _ ≤ ∑ i ∈ S, (a i + b i) := by
        apply sum_le_sum
        intro i hi
        have hh : a i ≠ b i := (mem_filter.mp hi).2
        omega
      _ ≤ ∑ i, (a i + b i) := sum_le_sum_of_subset (subset_univ _)
      _ ≤ 2 * h := by rw [sum_add_distrib]; omega
  let P : ℤ[X] := ∏ i ∈ S.erase j, (X - C (label m i : ℤ))
  have hdeg : P.natDegree < 2 * h := by
    have hp := natDegree_prod_le (S.erase j) (fun i => (X - C (label m i : ℤ)))
    simp only [natDegree_X_sub_C, sum_const, smul_eq_mul, mul_one] at hp
    change P.natDegree ≤ _ at hp
    rw [card_erase_of_mem hmem] at hp
    have hpos : 0 < S.card := card_pos.mpr ⟨j, hmem⟩
    omega
  let d (i : Fin m) : ℤ := (a i : ℤ) - b i
  have hm' (k : ℕ) (hk : k < 2 * h) : ∑ i, d i * (label m i : ℤ) ^ k = 0 := by
    have he : (∑ i, (a i : ℤ) * (label m i : ℤ) ^ k) =
        ∑ i, (b i : ℤ) * (label m i : ℤ) ^ k := by
      exact_mod_cast hm k hk
    simp_rw [d, sub_mul]
    rw [sum_sub_distrib, he, sub_self]
  have hsum : ∑ i, d i * P.eval (label m i : ℤ) = 0 := by
    simp_rw [eval_eq_sum_range' hdeg, mul_sum]
    rw [sum_comm]
    apply sum_eq_zero
    intro k hk
    calc
      _ = (P.coeff k) * (∑ i, d i * (label m i : ℤ) ^ k) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro i hi
        ring
      _ = 0 := by rw [hm' k (mem_range.mp hk), mul_zero]
  have hother (i : Fin m) (_hi : i ∈ (univ : Finset (Fin m))) (hij : i ≠ j) :
      d i * P.eval (label m i : ℤ) = 0 := by
    by_cases hs : i ∈ S
    · apply mul_eq_zero.mpr
      right
      dsimp [P]
      rw [eval_prod]
      exact prod_eq_zero (mem_erase.mpr ⟨hij, hs⟩) (by simp)
    · have ht : a i = b i := by simpa [S] using hs
      simp [d, ht]
  rw [sum_eq_single j hother (by simp)] at hsum
  have hP : P.eval (label m j : ℤ) ≠ 0 := by
    dsimp [P]
    rw [eval_prod]
    apply prod_ne_zero_iff.mpr
    intro i hi
    have hij : i ≠ j := (mem_erase.mp hi).1
    have hlabels : (label m i : ℤ) ≠ label m j := by
      intro he
      apply hij
      apply Fin.ext
      have h' : label m i = label m j := by exact_mod_cast he
      dsimp [label] at h'
      omega
    rw [eval_sub, eval_X, eval_C]
    exact sub_ne_zero.mpr (Ne.symm hlabels)
  have hj : d j = 0 := (mul_eq_zero.mp hsum).resolve_right hP
  exact hn (by exact_mod_cast sub_eq_zero.mp hj)

/-- The encoded frequencies distinguish all multisets of at most (h)
labels, represented by their multiplicity functions. -/
theorem momentFrequency_distinguishes (h m : ℕ) (a b : Fin m → ℕ)
    (ha : (∑ j, a j) ≤ h) (hb : (∑ j, b j) ≤ h)
    (he : ∑ j, a j * momentFrequency h m j = ∑ j, b j * momentFrequency h m j) :
    a = b :=
  moment_interp h m a b ha hb (weighted_sums_eq h m a b ha hb he)

/-- For signed frequency sums, equality forces equality of the net
multiplicities as long as both cross-multisets fit the digit budget. -/
theorem momentFrequency_signed_distinguishes (h m : ℕ) (a b c d : Fin m → ℕ)
    (ha : (∑ j, a j) + (∑ j, d j) ≤ h)
    (hb : (∑ j, b j) + (∑ j, c j) ≤ h)
    (he : (∑ j, ((a j : ℤ) - b j) * (momentFrequency h m j : ℤ)) =
      ∑ j, ((c j : ℤ) - d j) * (momentFrequency h m j : ℤ)) :
    ∀ j, (a j : ℤ) - b j = c j - d j := by
  have hh : (∑ j, (a j + d j) * momentFrequency h m j) =
      ∑ j, (b j + c j) * momentFrequency h m j := by
    have hnat : (∑ j, ((a j : ℤ) + d j) * (momentFrequency h m j : ℤ)) =
        ∑ j, ((b j : ℤ) + c j) * (momentFrequency h m j : ℤ) := by
      simp_rw [sub_mul, sum_sub_distrib] at he
      simp_rw [add_mul, sum_add_distrib]
      omega
    exact_mod_cast hnat
  have hcounts := momentFrequency_distinguishes h m (fun j => a j + d j) (fun j => b j + c j)
    (by simpa only [sum_add_distrib] using ha) (by simpa only [sum_add_distrib] using hb) hh
  intro j
  have hj : a j + d j = b j + c j := congrFun hcounts j
  omega

private theorem packedDigits_lt (B L : ℕ) (d : ℕ → ℕ)
    (hd : ∀ i < L, d i < B) : packedDigits B L d < B ^ L := by
  induction L generalizing d with
  | zero => simp [packedDigits]
  | succ L ih =>
    have htail := ih (fun i => d (i + 1)) (fun i hi => hd _ (by omega))
    rw [packedDigits_succ, pow_succ']
    calc
      _ < B + B * packedDigits B L (fun i => d (i + 1)) :=
        Nat.add_lt_add_right (hd 0 (by omega)) _
      _ = B * (packedDigits B L (fun i => d (i + 1)) + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt htail)

/-- The largest encoded frequency is below a fixed-degree polynomial in
the number of labels when the moment order is fixed. -/
theorem momentFrequency_upper (h m : ℕ) (hh : 0 < h) (j : Fin m) :
    momentFrequency h m j < (h * m ^ (2 * h) + 1) ^ (2 * h) := by
  apply packedDigits_lt
  intro i hi
  have hm : 0 < m := (Nat.zero_le _).trans_lt j.isLt
  have hpow : label m j ^ i ≤ m ^ (2 * h) :=
    (Nat.pow_le_pow_left (show label m j ≤ m from j.isLt) i).trans
      (Nat.pow_le_pow_right hm hi.le)
  exact (hpow.trans (Nat.le_mul_of_pos_left _ hh)).trans_lt (Nat.lt_succ_self _)

end L19
