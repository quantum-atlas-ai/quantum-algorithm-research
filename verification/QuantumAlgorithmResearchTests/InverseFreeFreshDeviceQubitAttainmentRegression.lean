import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceQubitAttainment
set_option backward.isDefEq.respectTransparency false
/-!
# Independent literal consumers of corrected-qubit coherent attainment

The actual corrected fresh device retains every flag until the known terminal
unitary. That unitary may mix flag coordinates: these tests claim coherent
attainment, without a late-classical history-preserving readout compiler.
The complete rectangular readout and both binary outcomes are tested.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Tests.FreshDeviceQubitAttainmentRegression

open Matrix
open QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open FreshDeviceQubitAttainment
open FreshDeviceHelstrom (successProbability failureProbability)

private theorem thirdCos_nonneg : 0 ≤ Real.cos (Real.pi / 3 - 0) := by
  rw [sub_zero, Real.cos_pi_div_three]
  norm_num

private theorem two_overlap :
    Real.cos (Real.pi / 3 - 0) ^ 2 = (1 / 4 : ℝ) := by
  norm_num [Real.cos_pi_div_three]

private theorem sqrt15div16 : Real.sqrt (15 / 16 : ℝ) = Real.sqrt 15 / 4 := by
  rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 15)]
  have hs16 : Real.sqrt (16 : ℝ) = 4 := by
    apply (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr
    norm_num
  rw [hs16]

private theorem success_quarter :
    successProbability (1 / 4) = (4 + Real.sqrt 15) / 8 := by
  unfold successProbability
  have hrad : 1 - (1 / 4 : ℝ) ^ 2 = 15 / 16 := by norm_num
  rw [hrad, sqrt15div16]
  ring

private theorem failure_quarter :
    failureProbability (1 / 4) = (4 - Real.sqrt 15) / 8 := by
  unfold failureProbability
  have hrad : 1 - (1 / 4 : ℝ) ^ 2 = 15 / 16 := by norm_num
  rw [hrad, sqrt15div16]
  ring

/-- The two target coordinates remain distinct even when there are no flags. -/
example (T : ℕ) : targetIndex T 0 ≠ targetIndex T 1 := targetIndex_ne T

/-- The actual query pair supplies its Gram; no desired output is a premise. -/
example (theta phi : ℝ) (T : ℕ) :
    star (run theta T).ofLp ⬝ᵥ (run theta T).ofLp = 1 ∧
      star (run phi T).ofLp ⬝ᵥ (run phi T).ofLp = 1 ∧
      star (run theta T).ofLp ⬝ᵥ (run phi T).ofLp =
        (Real.cos (phi - theta) ^ T : ℂ) :=
  actual_run_pair_gram theta phi T

/-- The positive projection is paired with its whole complement. -/
example (T : ℕ) :
    (plusProjector T)ᴴ * plusProjector T +
      (minusProjector T)ᴴ * minusProjector T = 1 := projector_pair T

/-- Gram one belongs to the complete rectangular binary readout. -/
example (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta)) (T : ℕ) :
    (binaryReadoutMatrix theta phi hc0 T)ᴴ *
      binaryReadoutMatrix theta phi hc0 T = 1 :=
  binaryReadoutMatrix_gram theta phi hc0 T

/-- All four actual two-query probabilities have literal, nonzero-error values. -/
example :
    binaryBornMass 0 (Real.pi / 3) thirdCos_nonneg true 0 2 =
        (4 + Real.sqrt 15) / 8 ∧
      binaryBornMass 0 (Real.pi / 3) thirdCos_nonneg true (Real.pi / 3) 2 =
        (4 - Real.sqrt 15) / 8 ∧
      binaryBornMass 0 (Real.pi / 3) thirdCos_nonneg false 0 2 =
        (4 - Real.sqrt 15) / 8 ∧
      binaryBornMass 0 (Real.pi / 3) thirdCos_nonneg false (Real.pi / 3) 2 =
        (4 + Real.sqrt 15) / 8 := by
  have h := actual_qubit_fullcurve 0 (Real.pi / 3) thirdCos_nonneg 2
  simpa only [two_overlap, success_quarter, failure_quarter] using h

/-- Rank-one Gram transport is legal at the zero-query endpoint. -/
example (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta)) :
    binaryBornMass theta phi hc0 true theta 0 = 1 / 2 ∧
      binaryBornMass theta phi hc0 true phi 0 = 1 / 2 ∧
      binaryBornMass theta phi hc0 false theta 0 = 1 / 2 ∧
      binaryBornMass theta phi hc0 false phi 0 = 1 / 2 := by
  have h := actual_qubit_fullcurve theta phi hc0 0
  norm_num [successProbability, failureProbability] at h
  exact h

/-- Cosine one gives identical half/half reports at every budget. -/
example (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta))
    (hc1 : Real.cos (phi - theta) = 1) (T : ℕ) :
    binaryBornMass theta phi hc0 true theta T = 1 / 2 ∧
      binaryBornMass theta phi hc0 true phi T = 1 / 2 ∧
      binaryBornMass theta phi hc0 false theta T = 1 / 2 ∧
      binaryBornMass theta phi hc0 false phi T = 1 / 2 := by
  have h := actual_qubit_fullcurve theta phi hc0 T
  norm_num [hc1, successProbability, failureProbability] at h
  exact h

/-- Cosine zero yields both complete perfect outcomes after any positive budget. -/
example (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta))
    (hc : Real.cos (phi - theta) = 0) (T : ℕ) :
    binaryBornMass theta phi hc0 true theta (T + 1) = 1 ∧
      binaryBornMass theta phi hc0 true phi (T + 1) = 0 ∧
      binaryBornMass theta phi hc0 false theta (T + 1) = 0 ∧
      binaryBornMass theta phi hc0 false phi (T + 1) = 1 := by
  have h := actual_qubit_fullcurve theta phi hc0 (T + 1)
  norm_num [hc, successProbability, failureProbability] at h
  exact h

end Qatlib.Tests.FreshDeviceQubitAttainmentRegression
