module

public import QuantumAlgorithmResearch.SumQLSMinimumEnergyLift.SumQLSSATReduction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

# Binary resources of the 3-CNF family
-/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section

namespace SumQLSSat

/-- The common denominator of the local term entries is two to this power. -/
def shiftExponent (n m : ℕ) : ℕ := 2 * (n + m + 8)

/-- The exponent encoding the requested relative and trace-distance accuracy. -/
def precisionExponent (n m : ℕ) : ℕ := n + m + 14

/-- The positive dyadic shift has the denominator used by the resource ledger. -/
theorem shift_eq_binary (n m : ℕ) : shift n m = 1 / (2 : ℝ) ^ shiftExponent n m := by
  rw [shift, scale, ← pow_mul]
  simp [shiftExponent, mul_comm, one_div, inv_pow]

/-- The tolerance is specified by a dyadic denominator with linearly many bits. -/
theorem tolerance_eq_binary (n m : ℕ) :
    tolerance n m = 1 / (2 : ℝ) ^ precisionExponent n m := by
  unfold tolerance scale precisionExponent
  rw [show n + m + 14 = n + m + 8 + 6 by omega, pow_add, inv_pow]
  norm_num
  ring

/-- The spectral promise has integral numerator and dyadic denominator; its ratio is an integer. -/
theorem binary_spectral_ratio (n m : ℕ) (hm : 0 < m) :
    ((m : ℝ) * shift n m + m) / (m * shift n m) =
      ((2 ^ shiftExponent n m + 1 : ℕ) : ℝ) := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [shift_eq_binary]
  push_cast
  field_simp
  ring

/-- An unsigned binary field can store its integer when the integer is strictly below two
to the power of its width. -/
def fitsBits (bits k : ℕ) : Prop := k < 2 ^ bits

/-- The mantissa of a signed local matrix entry over the common denominator. -/
def localMantissa {n : ℕ} (m : ℕ) (c : Clause n)
    (a b : c.support → Bool) : ℤ :=
  (if a = b then 1 else 0) +
    (∏ i : c.support, if (a i ^^ b i) && c.badBit i then (-1 : ℤ) else 1) *
      (2 : ℤ) ^ (shiftExponent n m - c.support.card)

/-- Magnitudes of local entry numerators and their denominator fit in a linear-width field. -/
theorem localMantissa_fits {n : ℕ} (m : ℕ) (c : Clause n) (a b : c.support → Bool) :
    fitsBits (shiftExponent n m + 2) (localMantissa m c a b).natAbs ∧
      fitsBits (shiftExponent n m + 2) (2 ^ shiftExponent n m) := by
  have hp : (∏ i : c.support, if (a i ^^ b i) && c.badBit i then (-1 : ℤ) else 1).natAbs = 1 := by
    let f (i : c.support) : ℤ := if (a i ^^ b i) && c.badBit i then -1 else 1
    change (∏ i, f i).natAbs = 1
    have hs (S : Finset c.support) : (∏ i ∈ S, f i).natAbs = 1 := by
      induction S using Finset.induction_on with
      | empty => simp
      | @insert i S hi ih =>
        rw [Finset.prod_insert hi, Int.natAbs_mul, ih, mul_one]
        unfold f
        split <;> decide
    exact hs Finset.univ
  have hq : (if a = b then (1 : ℤ) else 0).natAbs ≤ 1 := by split <;> decide
  have hb : (localMantissa m c a b).natAbs ≤ 1 + 2 ^ shiftExponent n m := by
    unfold localMantissa
    refine (Int.natAbs_add_le _ _).trans ?_
    rw [Int.natAbs_mul, Int.natAbs_pow, hp, one_mul]
    exact Nat.add_le_add hq (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
  have ht : 1 + 2 ^ shiftExponent n m < 2 ^ (shiftExponent n m + 2) := by
    rw [pow_add]
    norm_num
    have := Nat.two_pow_pos (shiftExponent n m)
    omega
  exact ⟨hb.trans_lt ht, by unfold fitsBits; omega⟩

/-- Numerators of both spectral endpoints and their shared denominator fit in linear width. -/
theorem spectral_fields_fit (n m : ℕ) :
    fitsBits (shiftExponent n m + m + 2) m ∧
      fitsBits (shiftExponent n m + m + 2) (m * (2 ^ shiftExponent n m + 1)) ∧
      fitsBits (shiftExponent n m + m + 2) (2 ^ shiftExponent n m) := by
  have h₁ : m < 2 ^ m := Nat.lt_two_pow_self
  have h₂ : 2 ^ shiftExponent n m + 1 < 2 ^ (shiftExponent n m + 2) := by
    rw [pow_add]
    norm_num
    have := Nat.two_pow_pos (shiftExponent n m)
    omega
  have h₃ : m * (2 ^ shiftExponent n m + 1) < 2 ^ (shiftExponent n m + m + 2) := by
    rw [show shiftExponent n m + m + 2 = m + (shiftExponent n m + 2) by omega, pow_add]
    exact (Nat.mul_le_mul_right _ h₁.le).trans_lt (Nat.mul_lt_mul_of_pos_left h₂ (Nat.two_pow_pos m))
  unfold fitsBits
  refine ⟨h₁.trans_le (Nat.pow_le_pow_right (by decide) (by omega)), h₃, ?_⟩
  exact lt_of_lt_of_le (by omega : 2 ^ shiftExponent n m < 2 ^ (shiftExponent n m + 2))
    (Nat.pow_le_pow_right (by decide) (by omega))

/-- The binary logarithm of the condition promise, rounded upward, is at most the shift
exponent plus one. -/
theorem conditionLog_bound (n m : ℕ) :
    (2 ^ shiftExponent n m + 1 : ℕ) ≤ 2 ^ (shiftExponent n m + 1) := by
  rw [pow_succ]
  have := Nat.two_pow_pos (shiftExponent n m)
  omega

/-- The total width of one signed local term, allowing 64 entries and three wire addresses.
A common dyadic denominator is counted separately. -/
def localTermBits (n m : ℕ) : ℕ :=
  65 * (shiftExponent n m + 3) + 3 * (n + 1) + 2

/-- The width for the spectral promise, requested precision, and the single sparse ket label. -/
def promiseBits (n m : ℕ) : ℕ :=
  3 * (shiftExponent n m + m + 2) + precisionExponent n m + 1 + n + 1

/-- A dyadic per-clause decoder budget at most 1/(64m), encoded without real logarithms. -/
def decoderPrecision (m : ℕ) : ℕ := m + 6

/-- Summing the per-clause gate approximation budgets fits the total operator error budget. -/
theorem decoderPrecision_budget (m : ℕ) :
    (m : ℝ) * (2 : ℝ)⁻¹ ^ decoderPrecision m ≤ 1 / 64 := by
  have h : (m : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast (Nat.lt_two_pow_self (n := m)).le
  have h' : (m : ℝ) * (2 : ℝ)⁻¹ ^ m ≤ 1 := by
    rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity), one_mul]
    exact h
  rw [decoderPrecision, pow_add, ← mul_assoc]
  norm_num
  linarith

/-- The precision and description fields used on the SAT reduction are linear in its dimensions. -/
theorem sat_resource_fields (n m : ℕ) :
    localTermBits n m + promiseBits n m + (shiftExponent n m + 1) +
      precisionExponent n m + decoderPrecision m ≤ 200 * (n + m + 16) := by
  unfold localTermBits promiseBits shiftExponent precisionExponent decoderPrecision
  omega

/-- A product of two Hadamard coefficients has the signed dyadic value recorded in the table. -/
private theorem hadBit_pair (a b bad : Bool) :
    hadBit a bad * hadBit b bad =
      (if (a ^^ b) && bad then (-1 : ℝ) else 1) / 2 := by
  have h : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  cases a <;> cases b <;> cases bad <;> norm_num [hadBit, h]

/-- Reading the signed binary table and tensoring with the untouched wires gives the term used
in the spectral and lift arguments. -/
theorem localTerm_mantissa {n : ℕ} (m : ℕ) (c : Clause n) (a b : Assignment n) :
    localTerm (shift n m) c a b =
      if ∀ i, i ∉ c.support → a i = b i then
        (localMantissa m c (fun i => a i.1) (fun i => b i.1) : ℂ) /
          (2 : ℂ) ^ shiftExponent n m else 0 := by
  classical
  by_cases hout : ∀ i, i ∉ c.support → a i = b i
  · have he : a = b ↔ (fun i : c.support => a i.1) = (fun i : c.support => b i.1) := by
      refine ⟨fun h => by simp [h], fun h => funext fun i => ?_⟩
      by_cases hs : i ∈ c.support
      · exact congrFun h ⟨i, hs⟩
      · exact hout i hs
    have hpow : c.support.card ≤ shiftExponent n m := by have := c.arity; unfold shiftExponent; omega
    have hp : (2 : ℂ) ^ shiftExponent n m =
        (2 : ℂ) ^ (shiftExponent n m - c.support.card) * 2 ^ c.support.card := by
      rw [← pow_add, Nat.sub_add_cancel hpow]
    rw [ite_eq_left hout, localTerm_eq, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, badProjector_tensor]
    simp only [hadBit_pair]
    have hg : (∏ i : Fin n, if hi : i ∈ c.support then
          (if (a i ^^ b i) && c.badBit ⟨i, hi⟩ then (-1 : ℝ) else 1) / 2
        else if a i = b i then 1 else 0) =
        ∏ i : c.support, (if (a i.1 ^^ b i.1) && c.badBit i then (-1 : ℝ) else 1) / 2 := by
      let f (i : Fin n) := if hi : i ∈ c.support then
        (if (a i ^^ b i) && c.badBit ⟨i, hi⟩ then (-1 : ℝ) else 1) / 2
        else if a i = b i then 1 else 0
      change (∏ i, f i) = _
      rw [← Finset.prod_subset c.support.subset_univ (fun i _ hi => by simp [f, hi, hout i hi]),
        Finset.prod_subtype c.support (fun _ => Iff.rfl) f]
      exact Finset.prod_congr rfl fun i _ => by simp [f, i.2]
    rw [hg, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_coe, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat,
      Complex.ofReal_prod, shift_eq_binary]
    simp only [localMantissa, he, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
      Int.cast_prod, Int.cast_ite, Int.cast_zero, Int.cast_one, Complex.ofReal_div,
      Complex.ofReal_pow, Complex.ofReal_ofNat]
    rw [hp]
    split <;> simp_all <;> field_simp
    exact Finset.prod_congr rfl (fun i _ => by split <;> norm_num)
  · push Not at hout
    obtain ⟨i, hi, hneq⟩ := hout
    have hab : a ≠ b := fun h => hneq (congrFun h i)
    rw [ite_eq_right (fun h => hneq (h i hi)), localTerm_eq, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply_ne hab, smul_zero, zero_add, badProjector_tensor]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi, hneq]), Complex.ofReal_zero]

end SumQLSSat
