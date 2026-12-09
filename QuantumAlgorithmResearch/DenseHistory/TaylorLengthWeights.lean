import Lean.Elab.Tactic.NormCast
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-!
Actual finite Taylor-length distribution.
The producer emits K+3 natural weights and one common natural denominator.
It uses ascending factorials, not unproved natural-number factorial division.
Its assumptions constrain the original rational input, not its output's
normalization. No tree circuit, quantum SELECT/OAA consumer, intermediate-width
theorem, or machine-time/space theorem is claimed by this module.
-/

set_option autoImplicit false
open scoped BigOperators

namespace QuantumAlgorithmResearch.DenseHistory.TaylorLengthWeights

def base (q K : ℕ) : ℕ := q ^ K * K.factorial

def coefficient (p q K l : ℕ) : ℕ :=
  p ^ l * q ^ (K - l) * (l + 1).ascFactorial (K - l)

def coefficientList (p q K : ℕ) : List ℕ :=
  List.ofFn (fun l : Fin (K + 1) => coefficient p q K l.val)

def coefficientSum (p q K : ℕ) : ℕ := (coefficientList p q K).sum

def padding (p q K : ℕ) : ℕ := 2 * base q K - coefficientSum p q K

structure LengthPacket where
  weights : List ℕ
  denominator : ℕ
  deriving DecidableEq, Repr

/-- Generate the active integer table once and use its actual sum for both pads. -/
def produce (p q K : ℕ) : LengthPacket :=
  let ns := coefficientList p q K
  let W := base q K
  let pad := 2 * W - ns.sum
  ⟨ns.map (fun n => 2 * n) ++ [pad, pad], 4 * W⟩

def taylorSum (z : ℚ) (K : ℕ) : ℚ :=
  ∑ l : Fin (K + 1), z ^ l.val / (l.val.factorial : ℚ)

theorem base_pos (q K : ℕ) (hq : 0 < q) : 0 < base q K :=
  Nat.mul_pos (pow_pos hq _) (Nat.factorial_pos K)

theorem denominator_pos (p q K : ℕ) (hq : 0 < q) : 0 < (produce p q K).denominator :=
  Nat.mul_pos (by norm_num) (base_pos q K hq)

/-- The admissible rational interval can be checked with a natural comparison. -/
theorem ratio_range (p q : ℕ) (hq : 0 < q) (hp : 2 * p ≤ q) :
    0 ≤ (p : ℚ) / q ∧ (p : ℚ) / q ≤ 1 / 2 := by
  have hq' : (0 : ℚ) < q := by exact_mod_cast hq
  constructor
  · positivity
  · apply (div_le_iff₀ hq').mpr
    have h : (2 : ℚ) * p ≤ q := by exact_mod_cast hp
    linarith

theorem cofactor_factorial (K l : ℕ) (hl : l ≤ K) :
    l.factorial * (l + 1).ascFactorial (K - l) = K.factorial := by
  simpa only [Nat.add_sub_of_le hl] using Nat.factorial_mul_ascFactorial l (K - l)

/-- Each actual integer coefficient has the exact rational Taylor semantics. -/
theorem coefficient_ratio (p q K l : ℕ) (hq : 0 < q) (hl : l ≤ K) :
    (coefficient p q K l : ℚ) / (base q K : ℚ) =
      ((p : ℚ) / q) ^ l / (l.factorial : ℚ) := by
  have hW : (base q K : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (base_pos q K hq)
  have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hq
  have hfac : (l.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero l
  have hf : (l.factorial : ℚ) * ((l + 1).ascFactorial (K - l) : ℚ) = (K.factorial : ℚ) := by
    exact_mod_cast cofactor_factorial K l hl
  have hpowers : (q : ℚ) ^ l * (q : ℚ) ^ (K - l) = (q : ℚ) ^ K := by
    rw [← pow_add, Nat.add_sub_of_le hl]
  apply (div_eq_div_iff hW hfac).mpr
  dsimp [coefficient, base]
  push_cast
  rw [div_pow]
  field_simp [hq']
  rw [← hf, ← hpowers]
  ring

theorem coefficientSum_ratio (p q K : ℕ) (hq : 0 < q) :
    (coefficientSum p q K : ℚ) / (base q K : ℚ) = taylorSum ((p : ℚ) / q) K := by
  unfold coefficientSum coefficientList taylorSum
  rw [List.sum_ofFn]
  push_cast
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro l _
  exact coefficient_ratio p q K l.val hq (by have := l.isLt; omega)

/-- Exact finite geometric comparison; no exponential evaluation is performed. -/
theorem half_sum_identity (K : ℕ) :
    (∑ l ∈ Finset.range (K + 1), (1 / 2 : ℚ) ^ l) = 2 - (1 / 2 : ℚ) ^ K := by
  induction K with
  | zero => norm_num
  | succ K ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [pow_succ]
    ring

theorem taylorSum_le_two (z : ℚ) (K : ℕ) (hz : 0 ≤ z) (hhalf : z ≤ 1 / 2) :
    taylorSum z K ≤ 2 := by
  unfold taylorSum
  calc
    (∑ l : Fin (K + 1), z ^ l.val / (l.val.factorial : ℚ)) ≤
        ∑ l : Fin (K + 1), (1 / 2 : ℚ) ^ l.val := by
      apply Finset.sum_le_sum
      intro l _
      have hf : (1 : ℚ) ≤ l.val.factorial := by
        exact_mod_cast (show (1 : ℕ) ≤ l.val.factorial from Nat.factorial_pos _)
      exact (div_le_self (pow_nonneg hz _) hf).trans (pow_le_pow_left₀ hz hhalf _)
    _ ≤ 2 := by
      rw [Fin.sum_univ_eq_sum_range (fun l : ℕ => (1 / 2 : ℚ) ^ l) (K + 1), half_sum_identity]
      have hpow : (0 : ℚ) ≤ (1 / 2 : ℚ) ^ K := pow_nonneg (by norm_num) _
      linarith

/-- Padding subtraction does not clip: the actual active sum is at most 2W. -/
theorem coefficientSum_le_two_base (p q K : ℕ) (hq : 0 < q)
    (hhalf : (p : ℚ) / q ≤ 1 / 2) : coefficientSum p q K ≤ 2 * base q K := by
  have hW : (0 : ℚ) < base q K := by exact_mod_cast base_pos q K hq
  have hratio : (coefficientSum p q K : ℚ) / (base q K : ℚ) ≤ 2 := by
    rw [coefficientSum_ratio p q K hq]
    exact taylorSum_le_two _ K (by positivity) hhalf
  have h := (div_le_iff₀ hW).mp hratio
  exact_mod_cast h

theorem padding_balance (p q K : ℕ) (hq : 0 < q)
    (hhalf : (p : ℚ) / q ≤ 1 / 2) :
    padding p q K + coefficientSum p q K = 2 * base q K :=
  Nat.sub_add_cancel (coefficientSum_le_two_base p q K hq hhalf)

theorem produce_length (p q K : ℕ) : (produce p q K).weights.length = K + 3 := by
  simp [produce, coefficientList, Nat.add_assoc]

/-- Exact normalization of the emitted list, including both actual padding entries. -/
theorem produce_sum (p q K : ℕ) (hq : 0 < q) (hhalf : (p : ℚ) / q ≤ 1 / 2) :
    (produce p q K).weights.sum = 4 * base q K := by
  have hm : ((coefficientList p q K).map (fun n => 2 * n)).sum = 2 * coefficientSum p q K := by
    simpa [Function.id_def, coefficientSum] using
      List.sum_map_mul_left (coefficientList p q K) id 2
  have hp := padding_balance p q K hq hhalf
  change ((coefficientList p q K).map (fun n => 2 * n) ++ [padding p q K, padding p q K]).sum = _
  rw [List.sum_append, List.sum_cons, List.sum_cons, List.sum_nil, hm]
  omega

theorem produce_sum_eq_denominator (p q K : ℕ) (hq : 0 < q)
    (hhalf : (p : ℚ) / q ≤ 1 / 2) :
    (produce p q K).weights.sum = (produce p q K).denominator :=
  produce_sum p q K hq hhalf

theorem produce_active (p q K : ℕ) (l : Fin (K + 1)) :
    (produce p q K).weights.getD l.val 0 = 2 * coefficient p q K l.val := by
  change ((coefficientList p q K).map (fun n => 2 * n) ++ [padding p q K, padding p q K]).getD l.val 0 = _
  rw [List.getD_append _ _ _ _ (by simp [coefficientList])]
  rw [List.getD_eq_getElem _ _ (by simp [coefficientList])]
  simp only [coefficientList, List.getElem_map, List.getElem_ofFn]

theorem produce_padding_first (p q K : ℕ) :
    (produce p q K).weights.getD (K + 1) 0 = padding p q K := by
  change ((coefficientList p q K).map (fun n => 2 * n) ++ [padding p q K, padding p q K]).getD (K + 1) 0 = _
  rw [List.getD_append_right _ _ _ _ (by simp [coefficientList])]
  simp [coefficientList]

theorem produce_padding_second (p q K : ℕ) :
    (produce p q K).weights.getD (K + 2) 0 = padding p q K := by
  change ((coefficientList p q K).map (fun n => 2 * n) ++ [padding p q K, padding p q K]).getD (K + 2) 0 = _
  rw [List.getD_append_right _ _ _ _ (by simp [coefficientList])]
  simp only [List.length_map, coefficientList, List.length_ofFn]
  rw [show K + 2 - (K + 1) = 1 by omega]
  rfl

/-- Active probabilities refer to entries of the returned list itself. -/
theorem produce_active_probability (p q K : ℕ) (l : Fin (K + 1)) (hq : 0 < q) :
    ((produce p q K).weights.getD l.val 0 : ℚ) / (produce p q K).denominator =
      ((p : ℚ) / q) ^ l.val / (2 * (l.val.factorial : ℚ)) := by
  rw [produce_active]
  change ((2 * coefficient p q K l.val : ℕ) : ℚ) / (4 * base q K : ℕ) = _
  push_cast
  have hscale : (2 * (coefficient p q K l.val : ℚ)) / (4 * (base q K : ℚ)) =
      ((coefficient p q K l.val : ℚ) / (base q K : ℚ)) / 2 := by
    rw [div_div, show (4 : ℚ) * (base q K : ℚ) = 2 * ((base q K : ℚ) * 2) by ring,
      mul_div_mul_left _ _ (by norm_num : (2 : ℚ) ≠ 0)]
  rw [hscale, coefficient_ratio p q K l.val hq (by have := l.isLt; omega), div_div]
  congr 1
  ring

theorem padding_probability (p q K : ℕ) (hq : 0 < q)
    (hhalf : (p : ℚ) / q ≤ 1 / 2) :
    (padding p q K : ℚ) / (4 * base q K : ℕ) =
      (2 - taylorSum ((p : ℚ) / q) K) / 4 := by
  have hW : (base q K : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (base_pos q K hq)
  have hp : (padding p q K : ℚ) + (coefficientSum p q K : ℚ) = 2 * (base q K : ℚ) := by
    exact_mod_cast padding_balance p q K hq hhalf
  rw [← coefficientSum_ratio p q K hq]
  push_cast
  field_simp [hW]
  linarith

theorem produce_padding_probabilities (p q K : ℕ) (hq : 0 < q)
    (hhalf : (p : ℚ) / q ≤ 1 / 2) :
    ((produce p q K).weights.getD (K + 1) 0 : ℚ) / (produce p q K).denominator =
        (2 - taylorSum ((p : ℚ) / q) K) / 4 ∧
    ((produce p q K).weights.getD (K + 2) 0 : ℚ) / (produce p q K).denominator =
        (2 - taylorSum ((p : ℚ) / q) K) / 4 := by
  rw [produce_padding_first, produce_padding_second]
  exact ⟨padding_probability p q K hq hhalf, padding_probability p q K hq hhalf⟩

end QuantumAlgorithmResearch.DenseHistory.TaylorLengthWeights
