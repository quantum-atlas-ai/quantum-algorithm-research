module

public import QuantumAlgorithmResearch.NsdeWiener.BridgeResponseVariance

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith

/-!
# Strict consumer for a physical Itô bridge variance
-/

public section

namespace QuantumAlgorithmResearchTests.NsdeWienerBridgeResponseVarianceRegression

open QuantumAlgorithmResearch.NsdeWiener

/-- For the second noisy coordinate of the feedback with quadratic
part `(-x₁*x₃, 0, x₁²)` and linear drift `-a I`, its sign-corrected Itô
linear bridge response has coefficient `a * sigma * exp (-a * lag)`.
The bound applies to the integral of the actual covariance kernel. -/
theorem rank_two_ito_second_axis_bridge_floor
    (a sigma h : ℝ) (ha : 0 < a) (hsigma : 0 < sigma) (hh : 0 < h) :
    ((a * sigma) * Real.exp (-(a * h))) ^ 2 * h ^ 3 / 12 ≤
      2 * (∫ s in 0..h, ∫ u in 0..s,
        ((a * sigma) * Real.exp (-(a * (h - s)))) *
        ((a * sigma) * Real.exp (-(a * (h - u)))) *
        nodalBridgeCovariance h s u) := by
  rw [bridge_response_variance_eq_causal_kernel h
    (fun s => (a * sigma) * Real.exp (-(a * (h - s)))) hh]
  apply bridge_response_variance_floor
  · exact hh
  · exact mul_nonneg (mul_nonneg ha.le hsigma.le) (Real.exp_nonneg _)
  · exact continuous_const.mul
      (Real.continuous_exp.comp ((continuous_const.mul (continuous_const.sub continuous_id)).neg))
  · intro s hs
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg ha.le hsigma.le)
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_nonneg ha.le hs.1]

end QuantumAlgorithmResearchTests.NsdeWienerBridgeResponseVarianceRegression
