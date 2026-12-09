module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.StrictGramFFTAnnulus
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GramCauchyFFT

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial Matrix
open scoped BigOperators ComplexOrder Matrix.Norms.L2Operator
local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- R82/G477: same original zero-floor canonical outer and new-radius coefficient decay. -/
theorem strict_gram_outer_certificate :
    ∀ (d : ℕ) (p : Fin (d + 1) → ℂ) (δ : ℝ),
  0 < d → 0 < δ → δ ≤ 1 →
  (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput p).eval z‖ ≤ 1 - δ) →
  ∃ R : Polynomial ℂ, R.natDegree ≤ d ∧
    0 < (R.eval 0).re ∧ (R.eval 0).im = 0 ∧
    (∀ z : ℂ, ‖z‖ ≤ 1 → R.eval z ≠ 0) ∧
    (∀ z : ℂ, ‖z‖ = 1 → gramCauchyAnnulusProfile p 0 z = ((‖R.eval z‖ ^ 2 : ℝ) : ℂ)) ∧
    (∀ z : ℂ, ‖z‖ ≤ 1 → Complex.exp (hermitianLogSeries (generalFloorProfile p 0) z) = R.eval z) ∧
    (∀ n : ℕ, ‖hermitianLogCoefficient (generalFloorProfile p 0) n‖ ≤
      strictGramFFTLogBound p δ / gramCauchyAnnulusRadius d δ ^ n) := by
  intro d p δ hd hδ hδ1 hP
  let α := δ / generalFloorScale p
  let r₀ := Real.exp (Real.sqrt α / (2 * (d : ℝ)))
  have hb := strict_gram_circle_bounds d p δ hδ hδ1 hP
  have hr₀ := profile_sqrt_radius_choice d α hd hb.1 hb.2.1
  have hbudget : Real.cosh ((d : ℝ) * Real.log r₀) - 1 ≤ α / 2 := by linarith [hr₀.2.2.1]
  obtain ⟨R, hdeg, hRre, hRim, hRclosed, hRcircle, hRexp⟩ :=
    hermitian_profile_log_series_exp d (generalFloorProfile p 0) α r₀
      (general_floor_profile_dc_real p 0) hb.1 hb.2.1 hr₀.1
      (general_floor_profile_mass p 0 (by norm_num) (by norm_num))
      (fun z hz => (hb.2.2 z hz).1) hbudget
  refine ⟨R, hdeg, hRre, hRim, hRclosed, hRcircle, hRexp, ?_⟩
  intro n
  rw [hermitianLogCoefficient_eq_fourierCoeff]
  have hnew := (strict_gram_log_fourier_certificate d p δ hd hδ hδ1 hP).2.2.1 (n : ℤ)
  simpa only [strictGramFFTFourier, gramCauchyAnnulusFourier, gramCauchyAnnulusProfile, Int.natAbs_natCast] using hnew

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
