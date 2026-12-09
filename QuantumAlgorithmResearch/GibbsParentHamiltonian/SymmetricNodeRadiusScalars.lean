import QuantumAlgorithmResearch.GibbsParentHamiltonian.NoncommutingEvenIntegration

/-!
# A constructive quadratic radius for symmetric positive time nodes

This is scalar arithmetic for the actual even-time error, not a physical
comparison by itself. On the original one-fifth locality window, every
nonnegative epsilon at most one admits the division-free sufficient radius
`7 * kappa * |t| <= sqrt epsilon`. The resulting bound remains meaningful at
zero rate. No estimate of a smallest gap or of the extensive norm of H occurs.
-/
open scoped BigOperators

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

/-- Both exponential increments are quadratic after the even cancellation. -/
theorem exp_remainders_le_half_interval (v : ℝ) (hv0 : 0 ≤ v)
    (hv : v ≤ (1 / 2 : ℝ)) :
    Real.exp v - 1 ≤ 2 * v ∧ Real.exp v - 1 - v ≤ 2 * v ^ 2 := by
  have hd : 0 < 1 - v := by linarith
  have he := Real.exp_bound_div_one_sub_of_interval hv0 (by linarith : v < 1)
  have he' : Real.exp v * (1 - v) ≤ 1 := (le_div_iff₀ hd).mp he
  have hi : 0 ≤ Real.exp v - 1 := sub_nonneg.mpr (Real.one_le_exp hv0)
  have hr : 0 ≤ Real.exp v - 1 - v := by linarith [Real.add_one_le_exp v]
  constructor
  · nlinarith [mul_nonneg hi (show 0 ≤ 1 / 2 - v by linarith)]
  · nlinarith [mul_nonneg hr (show 0 ≤ 1 / 2 - v by linarith)]

/-- A dimensionless polynomial majorant for the true even-time expression. -/
theorem symmetricTimeError_le_forty_mul_sq (B v : ℝ)
    (hB0 : 0 ≤ B) (hB : B ≤ (5 / 2 : ℝ)) (hv0 : 0 ≤ v)
    (hv : v ≤ (1 / 2 : ℝ)) :
    B ^ 2 * (Real.exp v - 1) ^ 2 +
      2 * Real.sqrt 2 * B * (Real.exp v - 1 - v) ≤ 40 * v ^ 2 := by
  obtain ⟨hi, hr⟩ := exp_remainders_le_half_interval v hv0 hv
  have hi0 : 0 ≤ Real.exp v - 1 := sub_nonneg.mpr (Real.one_le_exp hv0)
  have hisq := pow_le_pow_left₀ hi0 hi 2
  have hBsq := pow_le_pow_left₀ hB0 hB 2
  have hs : Real.sqrt 2 ≤ (3 / 2 : ℝ) := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg (2 : ℝ)]
  have hc : 2 * Real.sqrt 2 * B ≤ (15 / 2 : ℝ) := by
    have h := mul_le_mul hs hB hB0 (by norm_num : (0 : ℝ) ≤ 3 / 2)
    nlinarith
  have hc0 : 0 ≤ 2 * Real.sqrt 2 * B := by positivity
  calc
    _ ≤ B ^ 2 * (2 * v) ^ 2 + (2 * Real.sqrt 2 * B) * (2 * v ^ 2) :=
      add_le_add (mul_le_mul_of_nonneg_left hisq (sq_nonneg _))
        (mul_le_mul_of_nonneg_left hr hc0)
    _ ≤ (5 / 2 : ℝ) ^ 2 * (2 * v) ^ 2 + (15 / 2 : ℝ) * (2 * v ^ 2) :=
      add_le_add (mul_le_mul_of_nonneg_right hBsq (sq_nonneg _))
        (mul_le_mul_of_nonneg_right hc (by positivity))
    _ = _ := by ring

/-- The actual original-model Gaussian ratio is bounded on the one-fifth window. -/
theorem noncommutingEvenTimeError_le_forty_mul_sq_oneFifth
    (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ)
    (hsmall : |β| * (k : ℝ) * K ≤ (1 / 5 : ℝ)) (t : ℝ)
    (ht : noncommutingPauliSharpRate β K k * |t| ≤ (1 / 2 : ℝ)) :
    noncommutingEvenTimeError β (noncommutingPauliSharpRate β K k) t ≤
      40 * (noncommutingPauliSharpRate β K k * |t|) ^ 2 := by
  have hκ := noncommutingPauliSharpRate_nonneg β K k
  have ha := noncommutingPauliSharpRate_scaled_le_twenty_two_thirty_fifths β K hK0 k hsmall
  have hη := etaCentered_le_oneFifth_budget β _ hκ ha
  have hb0 := (noncommutingEvenGaussianRatio_pos β _ (by linarith :
    etaCentered β (noncommutingPauliSharpRate β K k) < 1)).le
  have hb := noncommutingEvenGaussianRatio_le_oneFifth_budget β _ hκ ha
  exact symmetricTimeError_le_forty_mul_sq _ _ hb0 (by linarith)
    (mul_nonneg hκ (abs_nonneg _)) ht

/-- An explicit error-to-radius conversion with no division by the growth rate. -/
theorem noncommutingEvenTimeError_le_epsilon_oneFifth
    (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ)
    (hsmall : |β| * (k : ℝ) * K ≤ (1 / 5 : ℝ))
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (t : ℝ)
    (ht : 7 * noncommutingPauliSharpRate β K k * |t| ≤ Real.sqrt ε) :
    noncommutingEvenTimeError β (noncommutingPauliSharpRate β K k) t ≤ ε := by
  have hκ := noncommutingPauliSharpRate_nonneg β K k
  have hv0 : 0 ≤ noncommutingPauliSharpRate β K k * |t| :=
    mul_nonneg hκ (abs_nonneg _)
  have hs : Real.sqrt ε ≤ 1 := by simpa using Real.sqrt_le_sqrt hε1
  have hv : noncommutingPauliSharpRate β K k * |t| ≤ (1 / 2 : ℝ) := by nlinarith
  have hsq := Real.sq_sqrt hε0
  have ht' : (7 * (noncommutingPauliSharpRate β K k * |t|)) ^ 2 ≤ ε := by
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ 7 * (noncommutingPauliSharpRate β K k * |t|))
      (by nlinarith : 7 * (noncommutingPauliSharpRate β K k * |t|) ≤ Real.sqrt ε) 2
    simpa only [hsq] using h
  exact (noncommutingEvenTimeError_le_forty_mul_sq_oneFifth β K hK0 k hsmall t hv).trans
    (by nlinarith [sq_nonneg (noncommutingPauliSharpRate β K k * |t|)])

/-- Nonuniform probability masses preserve the explicit radius budget. Only
positive masses constrain offsets; a zero-mass label may be arbitrarily far. -/
theorem sum_noncommutingEvenTimeError_le_epsilon_oneFifth
    {ξ : Type*} [Fintype ξ] (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ)
    (hsmall : |β| * (k : ℝ) * K ≤ (1 / 5 : ℝ))
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (weights offsets : ξ → ℝ) (hw : ∀ i, 0 ≤ weights i)
    (hmass : ∑ i, weights i = 1)
    (hradius : ∀ i, 0 < weights i →
      7 * noncommutingPauliSharpRate β K k * |offsets i| ≤ Real.sqrt ε) :
    (∑ i, weights i * noncommutingEvenTimeError β
      (noncommutingPauliSharpRate β K k) (offsets i)) ≤ ε := by
  classical
  calc
    _ ≤ ∑ i, weights i * ε := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : 0 < weights i
      · exact mul_le_mul_of_nonneg_left
          (noncommutingEvenTimeError_le_epsilon_oneFifth β K hK0 k hsmall
            ε hε0 hε1 (offsets i) (hradius i hi)) (hw i)
      · have hz : weights i = 0 := le_antisymm (le_of_not_gt hi) (hw i)
        simp only [hz, zero_mul, le_refl]
    _ = ε := by rw [← Finset.sum_mul, hmass, one_mul]

end QuantumAlgorithmResearch.GibbsParentHamiltonian
