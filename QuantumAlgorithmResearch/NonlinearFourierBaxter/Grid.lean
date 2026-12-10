import QuantumAlgorithmResearch.NonlinearFourierBaxter.Signs
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Algebra.Order.Floor.Semiring

open Finset Complex
open scoped BigOperators

namespace L19

noncomputable section

private theorem exp_angle_bound (t s : ℝ) :
    ‖Complex.exp (t * I) - Complex.exp (s * I)‖ ≤ |t - s| := by
  have he : Complex.exp (t * I) - Complex.exp (s * I) =
      Complex.exp (s * I) * (Complex.exp (I * ((t - s : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]
    congr 2
    push_cast
    ring
  rw [he, norm_mul, Complex.norm_exp, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, mul_zero, zero_mul, sub_zero, Real.exp_zero, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

private theorem exp_angle_power_bound (t s : ℝ) (d : ℕ) :
    ‖Complex.exp (t * I) ^ d - Complex.exp (s * I) ^ d‖ ≤ d * |t - s| := by
  have h (u : ℝ) : Complex.exp (u * I) ^ d = Complex.exp (((d : ℝ) * u : ℝ) * I) := by
    rw [← Complex.exp_nat_mul]
    push_cast
    ring_nf
  rw [h, h]
  have hb := exp_angle_bound ((d : ℝ) * t) ((d : ℝ) * s)
  rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (d : ℝ))] at hb
  exact hb

private theorem grid_approximates (J : ℕ) (hJ : 0 < J) (t : ℝ) (ht : -4 ≤ t ∧ t ≤ 4) :
    ∃ k : Fin (8 * J + 1), |t - ((k.val : ℝ) / J - 4)| ≤ 1 / J := by
  let x : ℝ := (t + 4) * J
  let k := ⌊x⌋₊
  have hJR : 0 < (J : ℝ) := by exact_mod_cast hJ
  have hx0 : 0 ≤ x := mul_nonneg (by linarith [ht.1]) hJR.le
  have hx8 : x ≤ (8 * J : ℕ) := by
    push_cast
    dsimp [x]
    exact mul_le_mul_of_nonneg_right (by linarith [ht.2]) hJR.le
  have hlow : (k : ℝ) ≤ x := Nat.floor_le hx0
  have hhigh : x < k + 1 := Nat.lt_floor_add_one _
  have hk : k < 8 * J + 1 := Nat.lt_succ_iff.mpr (by exact_mod_cast hlow.trans hx8)
  refine ⟨⟨k, hk⟩, ?_⟩
  change |t - ((k : ℝ) / J - 4)| ≤ 1 / J
  have h₁ : (k : ℝ) / J ≤ t + 4 := (div_le_iff₀ hJR).mpr hlow
  have h₂ : t + 4 < ((k : ℝ) + 1) / J := (lt_div_iff₀ hJR).mpr hhigh
  rw [add_div] at h₂
  rw [abs_of_nonneg (by linarith)]
  linarith

/-- A finite grid with roughly (8m(D+1)) points lifts a sign choice to a
uniform bound on the whole circle for integer frequencies at most (D). -/
theorem exists_signs_on_circle (m q D : ℕ) (hm : 0 < m) (hq : 0 < q)
    (d : Fin m → ℕ) (hd : ∀ j, d j ≤ D)
    (hG : 8 * (m * (D + 1)) + 1 < 4 ^ q) :
    ∃ e : Fin m → Bool, ∀ z : ℂ, ‖z‖ = 1 →
      ‖∑ j, polynomialSign e j * z ^ d j‖ ≤ 2 * Real.sqrt (m : ℝ) * q + 1 := by
  let J := m * (D + 1)
  have hJ : 0 < J := by dsimp [J]; positivity
  let θ (k : Fin (8 * J + 1)) : ℝ := (k.val : ℝ) / J - 4
  let grid (k : Fin (8 * J + 1)) (j : Fin m) : ℂ := Complex.exp (θ k * I) ^ d j
  have hnorm (k : Fin (8 * J + 1)) (j : Fin m) : ‖grid k j‖ = 1 := by
    simp [grid, norm_pow, Complex.norm_exp, Complex.mul_re]
  obtain ⟨e, he⟩ := exists_signs_on_grid m q hm hq grid hnorm (by simpa [J] using hG)
  refine ⟨e, fun z hz => ?_⟩
  have hzexp : Complex.exp (z.arg * I) = z := by
    simpa [hz] using Complex.norm_mul_exp_arg_mul_I z
  obtain ⟨k, hk⟩ := grid_approximates J hJ z.arg
    ⟨(neg_lt_neg Real.pi_lt_four).le.trans (Complex.neg_pi_lt_arg z).le,
      (Complex.arg_le_pi z).trans Real.pi_lt_four.le⟩
  have hJR : 0 < (J : ℝ) := by exact_mod_cast hJ
  have hterm (j : Fin m) : ‖polynomialSign e j * z ^ d j -
      polynomialSign e j * grid k j‖ ≤ (D : ℝ) / J := by
    rw [← mul_sub, norm_mul]
    have hs : ‖polynomialSign e j‖ = 1 := by
      cases h : e j <;> simp [polynomialSign, h]
    rw [hs, one_mul, ← hzexp]
    have he := exp_angle_power_bound z.arg (θ k) (d j)
    change ‖Complex.exp (z.arg * I) ^ d j - Complex.exp (θ k * I) ^ d j‖ ≤ _
    refine he.trans ?_
    rw [div_eq_mul_one_div]
    apply mul_le_mul (by exact_mod_cast hd j) hk (abs_nonneg _) (by positivity)
  have hsum : ‖(∑ j, polynomialSign e j * z ^ d j) -
        ∑ j, polynomialSign e j * grid k j‖ ≤ 1 := by
    rw [← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((sum_le_sum (fun j _ => hterm j)).trans ?_)
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_div_assoc, div_le_one hJR]
    dsimp [J]
    push_cast
    nlinarith
  let a : ℂ := ∑ j, polynomialSign e j * z ^ d j
  let b : ℂ := ∑ j, polynomialSign e j * grid k j
  have h := norm_add_le (a - b) b
  rw [sub_add_cancel] at h
  exact h.trans (by linarith [show ‖a - b‖ ≤ 1 from hsum, show ‖b‖ < _ from he k])

end

end L19
