import QuantumAlgorithmResearch.LCHSCommutatorScaling.ParameterModel
import Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.MonteCarloMean.PayoffRotation

/-! The rounded Taylor-and-squaring backend at a precision that pays for all
squarings. The conclusion is about the actually generated rational data. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open QuantumAlgorithmResearch.DenseHistory

theorem rational_phase_scheduled_error (θ : ℚ) (k h : ℕ)
    (hscale : |θ| ≤ (2 : ℚ) ^ k / 2) :
    ‖gaussianRatComplex (rationalPhaseApprox θ k (2 * k + 2 + h)) -
      Complex.exp (Complex.I * (θ : ℂ))‖ ≤ 1 / (2 : ℝ) ^ h := by
  have hratio : (4 : ℚ) ^ (k + 1) / (2 : ℚ) ^ (2 * k + 2 + h) =
      1 / (2 : ℚ) ^ h := by
    rw [show (4 : ℚ) = 2 ^ 2 by norm_num, ← pow_mul,
      show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]
    field_simp
    simp only [pow_add]
  have hpow : (1 : ℚ) ≤ 2 ^ h := one_le_pow₀ (by norm_num)
  have hbudget : (4 : ℚ) ^ (k + 1) / (2 : ℚ) ^ (2 * k + 2 + h) ≤ 1 := by
    rw [hratio]
    exact (div_le_one (by positivity)).2 hpow
  have he := rational_phase_approx_error θ k (2 * k + 2 + h)
    (by omega) hscale hbudget
  have hreal : (4 : ℝ) ^ (k + 1) / (2 : ℝ) ^ (2 * k + 2 + h) =
      1 / (2 : ℝ) ^ h := by
    simpa only [Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_one] using
      congrArg (fun x : ℚ => (x : ℝ)) hratio
  rwa [hreal] at he

end QuantumAlgorithmResearch.LCHSCommutatorScaling
