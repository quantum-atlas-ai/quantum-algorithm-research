import QuantumAlgorithmResearch.GibbsParentHamiltonian.SechCenteredIncrementMoment
import QuantumAlgorithmResearch.GibbsParentHamiltonian.NoncommutingEvenWindowScalars

/-! Strict literal consumers for the centered exponential-moment scalars and
the rational even-window budget (source files
`SechCenteredIncrementMoment.lean`, `NoncommutingEvenWindowScalars.lean`).

Every consumer restates a consumed endpoint with its full literal type and is
proved only by applying the already-strictly-compiled parent theorem, so any
change of a parent's exact type breaks this file.

* Section 1 restates the true integral bounds: the actual integrals of the
  centered exponential remainder and of the squared exponential increment under
  the physical sech time law `2 * sechTimeDensity beta`, with their actual
  rate-dependent constants `2 * beta^2 * c^2 / (pi^2 * (2 * pi - beta * c))`
  and `4 * (beta * kappa)^2 / (pi^2 * (pi - beta * kappa))`, together with the
  integrability statements proved before subtracting any integral and the
  pointwise squared-increment domination. No arbitrary constant is used: each
  right-hand side is the proved rate-dependent expression, and it degenerates
  to zero at zero growth rate.
* Section 2 restates the exact rational epsilon budget: `etaCentered` at most
  `11979 / 81515`, the even Gaussian ratio at most `42875 / 17384`, the scaled
  sharp rate at most `22 / 35`, and the strict cap
  `noncommutingEvenSourceError < 1 / 2` under the original locality window
  `|beta| * k * K <= 1 / 5`.
* Section 3 records the zero-rate and zero-beta scalar degeneracies
  (`noncommutingEvenSourceError beta 0 = 0`, `noncommutingEvenSourceError 0 kappa = 0`,
  `etaCentered 0 kappa = 0`, `etaCentered beta 0 = 0`) and states that the
  physical wrappers keep their strict `0 < beta` premise: the wrappers
  `sechTime_centeredExp_integrable`, `integral_sechTime_centeredExp_le`,
  `sechTime_expIncrementSq_integrable`, `integral_sechTime_expIncrementSq_le`
  are consumed below with `hbeta : 0 < beta`, and no physical time-law wrapper
  is claimed at `beta = 0`.

The scalar cap alone does not imply any full source comparison, node energy or
gap theorem; those live in `NoncommutingCkgNodeBounds.lean` and are consumed
separately. Nothing here is a parent comparison, a model statement, or a gap
claim. -/

open MeasureTheory
open QuantumAlgorithmResearch.GibbsParentHamiltonian

namespace QuantumAlgorithmResearchTests.GibbsEvenScalarMomentRegression

/-! ## 1. True integral bounds under the physical sech time law -/

/-- Consumer 1a: the centered exponential remainder is integrable under the
original normalized physical time law `2 * sechTimeDensity beta` throughout its
correct exponential strip, with the strict physical `0 < beta` premise. -/
theorem consumer_sechTime_centeredExp_integrable
    {β c : ℝ} (hβ : 0 < β) (hc : 0 ≤ c) (hbc : β * c < 2 * Real.pi) :
    Integrable (fun t : ℝ => 2 * sechTimeDensity β t *
      (Real.exp (c * |t|) - 1 - c * |t|)) :=
  sechTime_centeredExp_integrable hβ hc hbc

/-- Consumer 1b: the true integral bound for the centered exponential
remainder: the actual integral of `2 * sechTimeDensity beta t *
(exp (c |t|) - 1 - c |t|)` is at most the proved rate-dependent constant
`2 * beta^2 * c^2 / (pi^2 * (2 * pi - beta * c))`, not an arbitrary number. -/
theorem consumer_integral_sechTime_centeredExp_le
    {β c : ℝ} (hβ : 0 < β) (hc : 0 ≤ c) (hbc : β * c < 2 * Real.pi) :
    (∫ t : ℝ, 2 * sechTimeDensity β t *
        (Real.exp (c * |t|) - 1 - c * |t|)) ≤
      2 * β ^ 2 * c ^ 2 / (Real.pi ^ 2 * (2 * Real.pi - β * c)) :=
  integral_sechTime_centeredExp_le hβ hc hbc

/-- The proved constant is genuinely rate-dependent: it vanishes at zero
growth rate, so the bound is quadratic in the rate and not an arbitrary
constant. -/
theorem consumer_centeredExp_constant_vanishes_at_zero_rate (β : ℝ) :
    2 * β ^ 2 * (0 : ℝ) ^ 2 / (Real.pi ^ 2 * (2 * Real.pi - β * (0 : ℝ))) = 0 := by
  simp

/-- Consumer 1c: the pointwise squared-increment domination, before
integrating. -/
theorem consumer_exp_increment_sq_le_centered_double (u : ℝ) :
    (Real.exp u - 1) ^ 2 ≤ Real.exp (2 * u) - 1 - 2 * u :=
  exp_increment_sq_le_centered_double u

/-- Consumer 1d: the squared exponential increment is integrable in the
squared-gradient strip, with the strict physical `0 < beta` premise. -/
theorem consumer_sechTime_expIncrementSq_integrable
    {β κ : ℝ} (hβ : 0 < β) (hκ : 0 ≤ κ) (hbk : β * κ < Real.pi) :
    Integrable (fun t : ℝ => 2 * sechTimeDensity β t *
      (Real.exp (κ * |t|) - 1) ^ 2) :=
  sechTime_expIncrementSq_integrable hβ hκ hbk

/-- Consumer 1e: the true integral bound for the squared increment: the actual
integral of `2 * sechTimeDensity beta t * (exp (kappa |t|) - 1)^2` is at most
the proved rate-dependent constant
`4 * (beta * kappa)^2 / (pi^2 * (pi - beta * kappa))`. -/
theorem consumer_integral_sechTime_expIncrementSq_le
    {β κ : ℝ} (hβ : 0 < β) (hκ : 0 ≤ κ) (hbk : β * κ < Real.pi) :
    (∫ t : ℝ, 2 * sechTimeDensity β t * (Real.exp (κ * |t|) - 1) ^ 2) ≤
      4 * (β * κ) ^ 2 / (Real.pi ^ 2 * (Real.pi - β * κ)) :=
  integral_sechTime_expIncrementSq_le hβ hκ hbk

/-- The two proved constants are the same genuine expression: at twice the
rate the centered constant equals the squared-increment constant. -/
theorem consumer_centeredExp_and_increment_constants_agree {β κ : ℝ}
    (h : Real.pi - β * κ ≠ 0) :
    2 * β ^ 2 * (2 * κ) ^ 2 / (Real.pi ^ 2 * (2 * Real.pi - β * (2 * κ))) =
      4 * (β * κ) ^ 2 / (Real.pi ^ 2 * (Real.pi - β * κ)) := by
  have h2 : 2 * Real.pi - β * (2 * κ) = 2 * (Real.pi - β * κ) := by ring
  have hp : Real.pi ^ 2 * (2 * Real.pi - β * (2 * κ)) =
      2 * (Real.pi ^ 2 * (Real.pi - β * κ)) := by rw [h2]; ring
  have hne : Real.pi ^ 2 * (Real.pi - β * κ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 Real.pi_ne_zero) h
  rw [hp]
  field_simp
  ring

/-! ## 2. The exact rational epsilon budget on `|beta| * k * K <= 1/5` -/

/-- Consumer 2a: the scaled sharp local rate is at most `22 / 35` on the
original locality window `|beta| * k * K <= 1 / 5`. -/
theorem consumer_sharpRate_scaled_le_twenty_two_thirty_fifths
    (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ)
    (hsmall : |β| * (k : ℝ) * K ≤ (1 / 5 : ℝ)) :
    |β| * noncommutingPauliSharpRate β K k ≤ (22 / 35 : ℝ) :=
  noncommutingPauliSharpRate_scaled_le_twenty_two_thirty_fifths β K hK0 k hsmall

/-- Consumer 2b: the centered Gaussian coercivity error is at most
`11979 / 81515` there. -/
theorem consumer_etaCentered_le_oneFifth_budget
    (β κ : ℝ) (hκ : 0 ≤ κ) (ha : |β| * κ ≤ (22 / 35 : ℝ)) :
    etaCentered β κ ≤ (11979 / 81515 : ℝ) :=
  etaCentered_le_oneFifth_budget β κ hκ ha

/-- Consumer 2c: the even Gaussian ratio is at most `42875 / 17384` there. -/
theorem consumer_evenGaussianRatio_le_oneFifth_budget
    (β κ : ℝ) (hκ : 0 ≤ κ) (ha : |β| * κ ≤ (22 / 35 : ℝ)) :
    noncommutingEvenGaussianRatio β κ ≤ (42875 / 17384 : ℝ) :=
  noncommutingEvenGaussianRatio_le_oneFifth_budget β κ hκ ha

/-- Consumer 2d: the exact rational source-error budget is strictly below one
half at any rate within the scaled budget. -/
theorem consumer_evenSourceError_lt_half_of_rate
    (β κ : ℝ) (hκ : 0 ≤ κ) (ha : |β| * κ ≤ (22 / 35 : ℝ)) :
    noncommutingEvenSourceError β κ < (1 / 2 : ℝ) :=
  noncommutingEvenSourceError_lt_half_of_rate β κ hκ ha

/-- Consumer 2e: the exact `epsilon < 1 / 2` cap on the original locality
window `|beta| * k * K <= 1 / 5`, with the actual sharp rate of the model. -/
theorem consumer_evenSourceError_lt_half_oneFifth
    (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ)
    (hsmall : |β| * (k : ℝ) * K ≤ (1 / 5 : ℝ)) :
    noncommutingEvenSourceError β (noncommutingPauliSharpRate β K k) < (1 / 2 : ℝ) :=
  noncommutingEvenSourceError_lt_half_oneFifth β K hK0 k hsmall

/-- Consumer 2f: the budget scalar is nonnegative and the Gaussian ratio is
positive under the centered error bound `etaCentered < 1`. -/
theorem consumer_evenSourceError_nonneg_and_ratio_pos
    (β κ : ℝ) (heta : etaCentered β κ < 1) (hstrip : |β| * κ < Real.pi) :
    0 ≤ noncommutingEvenSourceError β κ ∧ 0 < noncommutingEvenGaussianRatio β κ :=
  ⟨noncommutingEvenSourceError_nonneg β κ heta hstrip,
    noncommutingEvenGaussianRatio_pos β κ heta⟩

/-! ## 3. Zero-rate / zero-beta scalar degeneracies; physical wrappers keep
`0 < beta` -/

/-- Zero-rate scalar degeneracy: the source error vanishes exactly at zero
growth rate. -/
theorem consumer_evenSourceError_zero_rate (β : ℝ) :
    noncommutingEvenSourceError β 0 = 0 :=
  noncommutingEvenSourceError_zero_rate β

/-- Zero-beta scalar degeneracy: the source error vanishes exactly at zero
`beta`. This is a statement about the scalar only; the physical time-law
wrappers above keep their strict `0 < beta` premise and are not claimed at
`beta = 0`. -/
theorem consumer_evenSourceError_zero_beta (κ : ℝ) :
    noncommutingEvenSourceError 0 κ = 0 :=
  noncommutingEvenSourceError_zero_beta κ

/-- The centered error scalar degenerates to zero at zero `beta`, matching the
zero-beta scalar degeneracy. -/
theorem consumer_etaCentered_zero_beta (κ : ℝ) : etaCentered 0 κ = 0 := by
  unfold etaCentered
  simp

/-- The centered error scalar degenerates to zero at zero rate, matching the
zero-rate scalar degeneracy. -/
theorem consumer_etaCentered_zero_rate (β : ℝ) : etaCentered β 0 = 0 := by
  unfold etaCentered
  simp

-- Whitelist: every declaration below depends only on
-- {propext, Classical.choice, Quot.sound}.
#print axioms consumer_sechTime_centeredExp_integrable
#print axioms consumer_integral_sechTime_centeredExp_le
#print axioms consumer_centeredExp_constant_vanishes_at_zero_rate
#print axioms consumer_exp_increment_sq_le_centered_double
#print axioms consumer_sechTime_expIncrementSq_integrable
#print axioms consumer_integral_sechTime_expIncrementSq_le
#print axioms consumer_centeredExp_and_increment_constants_agree
#print axioms consumer_sharpRate_scaled_le_twenty_two_thirty_fifths
#print axioms consumer_etaCentered_le_oneFifth_budget
#print axioms consumer_evenGaussianRatio_le_oneFifth_budget
#print axioms consumer_evenSourceError_lt_half_of_rate
#print axioms consumer_evenSourceError_lt_half_oneFifth
#print axioms consumer_evenSourceError_nonneg_and_ratio_pos
#print axioms consumer_evenSourceError_zero_rate
#print axioms consumer_evenSourceError_zero_beta
#print axioms consumer_etaCentered_zero_beta
#print axioms consumer_etaCentered_zero_rate

end QuantumAlgorithmResearchTests.GibbsEvenScalarMomentRegression
