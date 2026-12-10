module

public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!

# One-factor scalar Baxter coefficient

Primary source: arXiv:2603.02021v1, Section 3.3. Under the outer hypothesis the
scalar Baxter extraction uses `[z^0](A^{-1}) = A^{-1}(∞)`. This module audits
that identification on one explicit two-point symbol whose reflected factor has
a single zero at `1/2`. It does not assume, and does not prove, the finite
Blaschke extension of the paper's Theorem 1.

The symbol is the normalized exterior factor of the potential `(F_0, F_1) = (2, 1)`:
`A(z) = 1 - 2 z^{-1}`, so `A^{-1}(z) = z/(z - 2)`. The value at infinity is the
ratio of leading coefficients of `X` and `X - 2`, equal to `1`. The Taylor
expansion at `0` has constant coefficient `0` and linear coefficient `-1/2`.
-/

public section

set_option autoImplicit false
set_option warningAsError true

open Polynomial

namespace QuantumAlgorithmResearch.BlaschkeBaxterExtension.OneFactorCoefficient

/-- Scaled partial sum `∑_{m=1}^N 2^{N-m} X^m` of the series for `z/(z-2)`. -/
noncomputable def scaledPartial : ℕ → Polynomial ℚ
  | 0 => 0
  | N + 1 => C 2 * scaledPartial N + X ^ (N + 1)

/-- Cleared identity `2^N X + (X - 2) S_N = X^{N+1}` for the partial sums. -/
theorem expansion (N : ℕ) :
    C ((2 : ℚ) ^ N) * X + (X - C 2) * scaledPartial N = X ^ (N + 1) := by
  induction N with
  | zero =>
      simp [scaledPartial, pow_zero]
  | succ N ih =>
      have hS : scaledPartial (N + 1) = C (2 : ℚ) * scaledPartial N + X ^ (N + 1) := rfl
      have hpow : (2 : ℚ) ^ (N + 1) = (2 : ℚ) ^ N * 2 := by
        rw [pow_succ]
      rw [hS, hpow, C_mul]
      calc
        C ((2 : ℚ) ^ N) * C 2 * X + (X - C 2) * (C 2 * scaledPartial N + X ^ (N + 1))
            = C 2 * (C ((2 : ℚ) ^ N) * X + (X - C 2) * scaledPartial N) +
                (X - C 2) * X ^ (N + 1) := by ring
        _ = C 2 * X ^ (N + 1) + (X - C 2) * X ^ (N + 1) := by rw [ih]
        _ = X ^ (N + 1 + 1) := by ring

/-- Every scaled partial sum has zero constant term. -/
theorem scaledPartial_coeff_zero (N : ℕ) : (scaledPartial N).coeff 0 = 0 := by
  induction N with
  | zero =>
      simp [scaledPartial]
  | succ N ih =>
      have hS : scaledPartial (N + 1) = C (2 : ℚ) * scaledPartial N + X ^ (N + 1) := rfl
      rw [hS, coeff_add, coeff_C_mul, ih, coeff_X_pow]
      simp

/-- The degree-one coefficient of `scaledPartial (N + 1)` is `2^N`. -/
theorem scaledPartial_coeff_one_succ :
    ∀ N : ℕ, (scaledPartial (N + 1)).coeff 1 = (2 : ℚ) ^ N := by
  intro N
  induction N with
  | zero =>
      simp [scaledPartial, pow_zero]
  | succ N ih =>
      have hS : scaledPartial (N + 1 + 1) =
          C (2 : ℚ) * scaledPartial (N + 1) + X ^ (N + 1 + 1) := rfl
      rw [hS, coeff_add, coeff_C_mul, coeff_X_pow, ih]
      have hne : (1 : ℕ) ≠ N + 1 + 1 := by
        have hlt : (1 : ℕ) < 1 + (N + 1) := Nat.lt_add_of_pos_right (Nat.succ_pos N)
        rw [Nat.add_comm] at hlt
        exact ne_of_lt hlt
      rw [ite_eq_right hne, add_zero, pow_succ]
      ring

/-- For `N ≥ 1`, the degree-one coefficient of `scaledPartial N` is `2^{N-1}`. -/
theorem scaledPartial_coeff_one (N : ℕ) (hN : 1 ≤ N) :
    (scaledPartial N).coeff 1 = (2 : ℚ) ^ (N - 1) := by
  have haux := scaledPartial_coeff_one_succ (N - 1)
  have hsum : (N - 1) + 1 = N := Nat.sub_add_cancel hN
  simpa [hsum] using haux

/-- The degree-one Taylor coefficient of `z/(z-2)` is exactly `-1/2`. -/
theorem oneFactor_mode_one (N : ℕ) (hN : 1 ≤ N) :
    -((scaledPartial N).coeff 1) / ((2 : ℚ) ^ N) = -(1 / 2 : ℚ) := by
  rw [scaledPartial_coeff_one N hN]
  have hsum : (N - 1) + 1 = N := Nat.sub_add_cancel hN
  have hpow : (2 : ℚ) ^ N = (2 : ℚ) ^ (N - 1) * 2 := by
    rw [show (2 : ℚ) ^ N = (2 : ℚ) ^ ((N - 1) + 1) from congrArg (fun k => (2 : ℚ) ^ k) hsum.symm,
      pow_succ]
  rw [hpow]
  field_simp

/-- The same degree-one coefficient is not zero. -/
theorem oneFactor_mode_one_ne_zero (N : ℕ) (hN : 1 ≤ N) :
    -((scaledPartial N).coeff 1) / ((2 : ℚ) ^ N) ≠ 0 := by
  rw [oneFactor_mode_one N hN]
  norm_num

/-- Clearing `z` in the `(1,1)` entry for `(F_0, F_1) = (2, 1)` gives `X - 2`. -/
theorem twoPoint_cleared_symbol :
    X * C (1 : ℚ) + C (2 : ℚ) * C (-1) = X - C 2 := by
  have hcoef : (2 : ℚ) * -1 = -2 := by norm_num
  rw [C_1, mul_one, ← C_mul, hcoef, map_neg C, sub_eq_add_neg]

/-- `A*(z) = 1 - 2z` vanishes at the single Blaschke zero `ζ = 1/2`. -/
theorem oneFactor_reflected_zero :
    (C (1 : ℚ) - C 2 * X).eval ((1 : ℚ) / 2) = 0 := by
  simp [eval_sub, eval_mul, eval_C, eval_X]

/-- The zero `1/2` lies in the open unit disk. -/
theorem oneFactor_zero_inside_disk : (0 : ℚ) < 1 / 2 ∧ (1 : ℚ) / 2 < 1 := by
  constructor <;> norm_num

/-- Infinity value `1` and constant Taylor coefficient `0` are different. -/
theorem oneFactor_infinity_ne_constant_term (N : ℕ) :
    (X : ℚ[X]).leadingCoeff / (X - C (2 : ℚ)).leadingCoeff ≠ (scaledPartial N).coeff 0 := by
  rw [scaledPartial_coeff_zero, leadingCoeff_X, leadingCoeff_X_sub_C, div_self one_ne_zero]
  exact one_ne_zero

/-- Exact one-factor certificate: infinity coefficient `1`, Taylor constant `0`,
and Taylor linear coefficient `-1/2 ≠ 0`, tied to the partial-sum identity and
to the zero of `1 - 2X` at `1/2`. -/
theorem oneFactor_scalar_baxter_certificate (N : ℕ) (hN : 1 ≤ N) :
    (X : ℚ[X]).leadingCoeff = 1 ∧
      (X - C (2 : ℚ)).leadingCoeff = 1 ∧
        (scaledPartial N).coeff 0 = 0 ∧
          -((scaledPartial N).coeff 1) / ((2 : ℚ) ^ N) = -(1 / 2 : ℚ) ∧
            -((scaledPartial N).coeff 1) / ((2 : ℚ) ^ N) ≠ 0 ∧
              C ((2 : ℚ) ^ N) * X + (X - C 2) * scaledPartial N = X ^ (N + 1) ∧
                (C (1 : ℚ) - C 2 * X).eval ((1 : ℚ) / 2) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [leadingCoeff_X]
  · simp only [leadingCoeff_X_sub_C]
  · exact scaledPartial_coeff_zero N
  · exact oneFactor_mode_one N hN
  · exact oneFactor_mode_one_ne_zero N hN
  · exact expansion N
  · exact oneFactor_reflected_zero

end QuantumAlgorithmResearch.BlaschkeBaxterExtension.OneFactorCoefficient
