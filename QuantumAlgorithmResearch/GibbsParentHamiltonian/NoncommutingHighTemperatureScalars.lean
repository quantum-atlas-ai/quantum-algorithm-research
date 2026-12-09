import QuantumAlgorithmResearch.GibbsParentHamiltonian.NoncommutingSharpModular
open scoped BigOperators
namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

/-- The already proved local bare-gradient rate, packaged without changing it. -/
noncomputable def noncommutingPauliSharpRate (β K : ℝ) (k : ℕ) : ℝ :=
  Real.sqrt (8 * (k : ℝ) ^ 2 * K ^ 2 * noncommutingPauliLocalModularConstant β K k ^ 2)

/-- A first-order relative Gaussian error from a complete family second
moment. This is not the sharper centered O((beta*k*K)^2) norm error. -/
noncomputable def noncommutingPauliGaussianRelativeError (β K : ℝ) (k : ℕ) : ℝ :=
  Real.sqrt (2 * (Real.exp (β ^ 2 * noncommutingPauliSharpRate β K k ^ 2 / 2) - 1))

theorem noncommutingPauliSharpRate_nonneg (β K : ℝ) (k : ℕ) :
    0 ≤ noncommutingPauliSharpRate β K k := Real.sqrt_nonneg _

theorem noncommutingPauliGaussianRelativeError_nonneg (β K : ℝ) (k : ℕ) :
    0 ≤ noncommutingPauliGaussianRelativeError β K k := Real.sqrt_nonneg _

theorem noncommutingPauliGaussianRelativeError_sq (β K : ℝ) (k : ℕ) :
    noncommutingPauliGaussianRelativeError β K k ^ 2 =
      2 * (Real.exp (β ^ 2 * noncommutingPauliSharpRate β K k ^ 2 / 2) - 1) := by
  apply Real.sq_sqrt
  have hx : 0 ≤ β ^ 2 * noncommutingPauliSharpRate β K k ^ 2 / 2 := by positivity
  have he := Real.one_le_exp hx
  positivity

/-- Conservative explicit window used by the first fully assembled formal
noncommuting source comparison. The stronger centered analytic window is
separate and is not asserted by this scalar lemma. -/
theorem noncommutingPauliSharpRate_scaled_le_one_thirtysecond
    (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ)
    (hsmall : |β| * (k : ℝ) * K ≤ (1 / 100 : ℝ)) :
    |β| * noncommutingPauliSharpRate β K k ≤ (1 / 32 : ℝ) := by
  have hrad : |β| * (k : ℝ) * K < 2 := by linarith
  have hx : 0 ≤ |β| * (k : ℝ) * K := by positivity
  have hden : 0 < 1 - |β| * (k : ℝ) * K / 2 := by linarith
  have hs : 2 * Real.sqrt 2 ≤ (3 : ℝ) := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg (2 : ℝ)]
  unfold noncommutingPauliSharpRate
  rw [noncommutingSharpGradientRate_eq β K hK0 k hrad]
  unfold noncommutingPauliLocalModularConstant
  calc
    _ = (2 * Real.sqrt 2 * (|β| * (k : ℝ) * K)) / (1 - |β| * (k : ℝ) * K / 2) := by
      rw [div_eq_mul_inv]
      ring
    _ ≤ (3 * (|β| * (k : ℝ) * K)) / (1 - |β| * (k : ℝ) * K / 2) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hs hx) hden.le
    _ ≤ _ := by
      apply (div_le_iff₀ hden).mpr
      nlinarith

/-- The actual relative error is at most 1/30 on the explicit formal window. -/
theorem noncommutingPauliGaussianRelativeError_le_one_thirtieth
    (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ)
    (hsmall : |β| * (k : ℝ) * K ≤ (1 / 100 : ℝ)) :
    noncommutingPauliGaussianRelativeError β K k ≤ (1 / 30 : ℝ) := by
  have ha := noncommutingPauliSharpRate_scaled_le_one_thirtysecond β K hK0 k hsmall
  have ha0 : 0 ≤ |β| * noncommutingPauliSharpRate β K k := by
    exact mul_nonneg (abs_nonneg _) (noncommutingPauliSharpRate_nonneg β K k)
  have hsq : β ^ 2 * noncommutingPauliSharpRate β K k ^ 2 ≤ (1 / 32 : ℝ) ^ 2 := by
    have h := pow_le_pow_left₀ ha0 ha 2
    simpa only [mul_pow, sq_abs] using h
  have hq : β ^ 2 * noncommutingPauliSharpRate β K k ^ 2 / 2 ≤ (1 / 2048 : ℝ) := by nlinarith
  have he : Real.exp (β ^ 2 * noncommutingPauliSharpRate β K k ^ 2 / 2) ≤ (2048 / 2047 : ℝ) := by
    apply (Real.exp_le_exp.mpr hq).trans
    have hb := Real.exp_bound_div_one_sub_of_interval
      (by norm_num : (0 : ℝ) ≤ 1 / 2048) (by norm_num : (1 / 2048 : ℝ) < 1)
    norm_num at hb ⊢
    exact hb
  unfold noncommutingPauliGaussianRelativeError
  calc
    _ ≤ Real.sqrt ((1 / 30 : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    _ = _ := by rw [Real.sqrt_sq_eq_abs]; norm_num

/-- Exact rational assembly used after the normalized sech moment bound. -/
theorem noncommutingFormalComparison_scalar_bound :
    ((31 / 29 : ℝ) ^ 2) * (128 / 99 : ℝ) ≤ (3 / 2 : ℝ) := by norm_num

end QuantumAlgorithmResearch.GibbsParentHamiltonian
