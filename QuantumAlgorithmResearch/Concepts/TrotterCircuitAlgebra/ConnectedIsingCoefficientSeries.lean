module

public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Tactic

@[expose] public section
/-! Normalized coefficients of the actual two-generator exponential word.
These finite power-series identities use no analytic logarithm. -/
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
noncomputable section
namespace TrotterConnectedIsingResearch
open scoped BigOperators

variable {R : Type} [Ring R] [Algebra ℝ R]

def coefficientExp (A : R) (c : ℝ) : PowerSeries R :=
  PowerSeries.mk fun j => (c^j / (j.factorial : ℝ)) • A^j

@[simp] theorem coefficientExp_coeff (A : R) (c : ℝ) (j : ℕ) :
    PowerSeries.coeff j (coefficientExp A c) = (c^j / (j.factorial : ℝ)) • A^j := by
  simp [coefficientExp]

def coefficientWord (xs : List R) : PowerSeries R :=
  (xs.map fun A => coefficientExp A 1).prod

theorem coefficientWord_append (xs ys : List R) :
    coefficientWord (xs++ys) = coefficientWord xs * coefficientWord ys := by
  simp only [coefficientWord, List.map_append, List.prod_append]

private theorem coefficient_scalar_convolution (a b : ℝ) (j : ℕ) :
    (∑ kl ∈ Finset.antidiagonal j,
      (a^kl.1 / (kl.1.factorial : ℝ)) *
      (b^kl.2 / (kl.2.factorial : ℝ))) = (a+b)^j / (j.factorial : ℝ) := by
  rw [(Commute.all a b).add_pow' j, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro kl hk
  rw [← Finset.mem_antidiagonal.mp hk, ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_add_choose]
  rw [smul_eq_mul]
  field_simp [Nat.factorial_ne_zero]

theorem coefficientExp_add (A : R) (a b : ℝ) :
    coefficientExp A a * coefficientExp A b = coefficientExp A (a+b) := by
  apply PowerSeries.ext
  intro j
  simp only [PowerSeries.coeff_mul, coefficientExp_coeff]
  calc
    _ = ∑ kl ∈ Finset.antidiagonal j,
        ((a^kl.1 / (kl.1.factorial : ℝ)) *
         (b^kl.2 / (kl.2.factorial : ℝ))) • A^j := by
      apply Finset.sum_congr rfl
      intro kl hk
      rw [smul_mul_smul_comm, ← pow_add, Finset.mem_antidiagonal.mp hk]
    _ = _ := by rw [← Finset.sum_smul, coefficient_scalar_convolution]

theorem coefficientExp_smul (A : R) (a b : ℝ) :
    coefficientExp (a • A) b = coefficientExp A (b*a) := by
  apply PowerSeries.ext
  intro j
  simp only [coefficientExp_coeff, smul_pow, smul_smul]
  congr 1
  ring

def strangCoefficientSeries (A B : R) (c : ℝ) : PowerSeries R :=
  coefficientExp A (c/2) * coefficientExp B c * coefficientExp A (c/2)

theorem coefficientWord_strang (A B : R) (c : ℝ) :
    coefficientWord [(c/2) • A,(c/2) • B,(c/2) • B,(c/2) • A] =
      strangCoefficientSeries A B c := by
  simp only [coefficientWord, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, coefficientExp_smul, one_mul, strangCoefficientSeries]
  rw [← mul_assoc (coefficientExp B (c/2)), coefficientExp_add]
  rw [show c/2+c/2 = c by ring]
  simp only [mul_assoc]

def strangDefectThree (A B : R) : R :=
  PowerSeries.coeff 3 (strangCoefficientSeries A B 1) - (1/6 : ℝ) • (A+B)^3

def strangDefectFive (A B : R) : R :=
  PowerSeries.coeff 5 (strangCoefficientSeries A B 1) - (1/120 : ℝ) • (A+B)^5 -
    (1/6 : ℝ) • ((A+B)^2 * strangDefectThree A B +
      (A+B) * strangDefectThree A B * (A+B) + strangDefectThree A B * (A+B)^2)

theorem strang_coeff_scale (A B : R) (c : ℝ) (j : ℕ) :
    PowerSeries.coeff j (strangCoefficientSeries A B c) =
      c^j • PowerSeries.coeff j (strangCoefficientSeries A B 1) := by
  simp only [strangCoefficientSeries, PowerSeries.coeff_mul, coefficientExp_coeff,
    Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro kl hk
  simp only [Finset.sum_mul, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro pq hpq
  simp only [smul_mul_smul_comm, smul_smul]
  congr 1
  have hkl := Finset.mem_antidiagonal.mp hk
  have hpq' := Finset.mem_antidiagonal.mp hpq
  rw [show j = pq.1 + pq.2 + kl.2 by omega, pow_add, pow_add]
  simp only [div_pow, one_pow]
  ring

theorem strang_coeff_four (A B : R) :
    PowerSeries.coeff 4 (strangCoefficientSeries A B 1) =
      (1/24 : ℝ) • (A+B)^4 +
      (1/2 : ℝ) • ((A+B)*strangDefectThree A B + strangDefectThree A B*(A+B)) := by
  norm_num [strangDefectThree, strangCoefficientSeries, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    coefficientExp_coeff, Nat.factorial]
  simp only [add_mul, mul_add, sub_eq_add_neg, pow_succ, pow_zero,
    one_mul, smul_add, smul_neg, smul_smul,
    smul_mul_assoc, mul_smul_comm, mul_assoc, neg_mul, mul_neg]
  module

#print axioms coefficientExp_coeff
#print axioms coefficientWord_append
#print axioms coefficientExp_add
#print axioms coefficientExp_smul
#print axioms strang_coeff_scale
#print axioms strang_coeff_four
#print axioms coefficientWord_strang
end TrotterConnectedIsingResearch
