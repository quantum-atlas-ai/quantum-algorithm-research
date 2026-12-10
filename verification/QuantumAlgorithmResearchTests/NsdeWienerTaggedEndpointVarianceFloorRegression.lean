module

public import QuantumAlgorithmResearch.NsdeWiener.TaggedEndpointVarianceFloor

import Mathlib.Tactic.NormNum

/-! # Strict consumers for the tagged terminal-variance floor -/

public section

namespace QuantumAlgorithmResearchTests.NsdeWienerTaggedEndpointVarianceFloorRegression

open QuantumAlgorithmResearch.NsdeWiener

/-- The actual raw terminal determinant bounds both the mean-dependent
scale and the innovation scale when the covariance has a regression floor. -/
theorem terminal_raw_det_controls_mean_and_innovation
    (x y tau eta sigma covariance delta cap : ℝ)
    (hTau : 0 < tau) (hEta : tau ≤ eta)
    (hDelta : 0 ≤ delta) (hDeltaCap : delta ≤ 1) (hCap : 0 ≤ cap)
    (hSigma : sigma ≤ eta * cap)
    (hCov : |covariance| ≤ tau * sigma)
    (hResidual : (eta * delta) ^ 2 ≤ sigma ^ 2 - (covariance / tau) ^ 2) :
    let det := (x ^ 2 + tau ^ 2) * (y ^ 2 + sigma ^ 2) - (x * y + covariance) ^ 2
    (tau * delta) ^ 2 * (x ^ 2 + y ^ 2) ≤ (1 + (1 + cap) ^ 2) * det ∧
      (tau * (eta * delta)) ^ 2 ≤ det := by
  intro det
  obtain ⟨hReg, hTrans⟩ :=
    tagged_raw_det_regression_and_transverse x y tau sigma covariance (eta * delta)
      hTau hCov hResidual
  exact tagged_transverse_regression_radial_floor x y tau eta sigma delta cap det
    hTau.le hEta hDelta hDeltaCap hCap hSigma hReg hTrans

/-- A correlated two-innovation terminal covariance with zero mean retains
a strictly positive raw determinant through the endpoint-innovation bound. -/
theorem centered_correlated_terminal_det_floor :
    (1 / 4096 : ℝ) ≤
      (0 ^ 2 + (1 / 8) ^ 2) * (0 ^ 2 + (5 / 8) ^ 2) - (0 * 0 + 3 / 64) ^ 2 := by
  have hFloor := (terminal_raw_det_controls_mean_and_innovation
    0 0 (1 / 8) (1 / 4) (5 / 8) (3 / 64) (1 / 2) 3
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)).2
  calc
    _ = ((1 / 8 : ℝ) * ((1 / 4) * (1 / 2))) ^ 2 := by norm_num
    _ ≤ _ := hFloor

end QuantumAlgorithmResearchTests.NsdeWienerTaggedEndpointVarianceFloorRegression
