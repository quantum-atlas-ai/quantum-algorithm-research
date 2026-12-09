import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceDimensionAttainment
set_option backward.isDefEq.respectTransparency false
/-!
# Independent literal consumers of full-space embedded feedback attainment

The known unitary may mix every coordinate of the whole data space. These
tests consume actual correction and complete weighted-history probabilities
from the specified normalized frame input. They do not claim a general
Instrument producer, arbitrary-input Kraus completeness, or a circuit ledger.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Tests.FreshDeviceDimensionAttainmentRegression

open Matrix
open QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open FreshDevice FreshDeviceDimensionAttainment
open FreshDeviceHelstrom (successProbability failureProbability)

private theorem thirdCos_nonneg : 0 ≤ Real.cos (Real.pi / 3 - 0) := by
  rw [sub_zero, Real.cos_pi_div_three]
  norm_num

private theorem two_overlap :
    overlapFloor (Real.cos (Real.pi / 3 - 0)) 2 = (1 / 8 : ℝ) := by
  norm_num [overlapFloor, Real.cos_pi_div_three]

private theorem three_overlap :
    overlapFloor (Real.cos (Real.pi / 3 - 0)) 3 = 0 := by
  norm_num [overlapFloor, Real.cos_pi_div_three]

private theorem sqrt63div64 : Real.sqrt (63 / 64 : ℝ) = Real.sqrt 63 / 8 := by
  rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 63)]
  have hs64 : Real.sqrt (64 : ℝ) = 8 := by
    apply (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr
    norm_num
  rw [hs64]

private theorem success_eighth :
    successProbability (1 / 8) = (8 + Real.sqrt 63) / 16 := by
  unfold successProbability
  have hrad : 1 - (1 / 8 : ℝ) ^ 2 = 63 / 64 := by norm_num
  rw [hrad, sqrt63div64]
  ring

private theorem failure_eighth :
    failureProbability (1 / 8) = (8 - Real.sqrt 63) / 16 := by
  unfold failureProbability
  have hrad : 1 - (1 / 8 : ℝ) ^ 2 = 63 / 64 := by norm_num
  rw [hrad, sqrt63div64]
  ring

/-- Cancellation holds for every actual parameter, label and unrestricted full K. -/
example (n : ℕ) (K : Matrix (Fin (3 + n)) (Fin (3 + n)) ℂ)
    (hK : K ∈ Matrix.unitaryGroup (Fin (3 + n)) ℂ) (eta : ℝ) (s : Bool) :
    correction n K s * FreshDeviceArbitraryDimension.rawBranch n K eta s =
      FreshDeviceArbitraryDimension.signRotation n eta s :=
  corrected_rawBranch n K hK eta s

/-- Full-space readout completeness does not require the input to lie in the frame. -/
example (n : ℕ) :
    (plusProjector n)ᴴ = plusProjector n ∧
      plusProjector n * plusProjector n = plusProjector n ∧
      (minusProjector n)ᴴ = minusProjector n ∧
      minusProjector n * minusProjector n = minusProjector n ∧
      (plusProjector n)ᴴ * plusProjector n +
        (minusProjector n)ᴴ * minusProjector n = 1 := projector_pair n

/-- The actual full-space initialization has the physical Hermitian norm one. -/
example (n : ℕ) :
    star (frame n *ᵥ FreshDeviceFeedback.anchor) ⬝ᵥ
      (frame n *ᵥ FreshDeviceFeedback.anchor) = 1 := initial_normalized n

/-- All four two-query Born masses for an unrestricted four-dimensional K. -/
example (K : Matrix (Fin 4) (Fin 4) ℂ)
    (hK : K ∈ Matrix.unitaryGroup (Fin 4) ℂ) :
    actualReadoutMass 1 K 0 (Real.pi / 3) thirdCos_nonneg (plusProjector 1) 0 2 =
        (8 + Real.sqrt 63) / 16 ∧
      actualReadoutMass 1 K 0 (Real.pi / 3) thirdCos_nonneg (plusProjector 1) (Real.pi / 3) 2 =
        (8 - Real.sqrt 63) / 16 ∧
      actualReadoutMass 1 K 0 (Real.pi / 3) thirdCos_nonneg (minusProjector 1) 0 2 =
        (8 - Real.sqrt 63) / 16 ∧
      actualReadoutMass 1 K 0 (Real.pi / 3) thirdCos_nonneg (minusProjector 1) (Real.pi / 3) 2 =
        (8 + Real.sqrt 63) / 16 := by
  have h := (actual_fullcurve_readout 1 K 0 (Real.pi / 3) thirdCos_nonneg hK 2).2
  simpa only [two_overlap, success_eighth, failure_eighth] using h

/-- Every complete history contributes at the first perfect four-dimensional budget. -/
example (K : Matrix (Fin 4) (Fin 4) ℂ)
    (hK : K ∈ Matrix.unitaryGroup (Fin 4) ℂ) :
    actualReadoutMass 1 K 0 (Real.pi / 3) thirdCos_nonneg (plusProjector 1) 0 3 = 1 ∧
      actualReadoutMass 1 K 0 (Real.pi / 3) thirdCos_nonneg (plusProjector 1) (Real.pi / 3) 3 = 0 ∧
      actualReadoutMass 1 K 0 (Real.pi / 3) thirdCos_nonneg (minusProjector 1) 0 3 = 0 ∧
      actualReadoutMass 1 K 0 (Real.pi / 3) thirdCos_nonneg (minusProjector 1) (Real.pi / 3) 3 = 1 := by
  have h := (actual_fullcurve_readout 1 K 0 (Real.pi / 3) thirdCos_nonneg hK 3).2
  rw [three_overlap] at h
  norm_num [successProbability, failureProbability] at h
  exact h

/-- The zero-extra-dimension specialization keeps the same perfect endpoint. -/
example (K : Matrix (Fin 3) (Fin 3) ℂ)
    (hK : K ∈ Matrix.unitaryGroup (Fin 3) ℂ) :
    actualReadoutMass 0 K 0 (Real.pi / 3) thirdCos_nonneg (plusProjector 0) 0 3 = 1 ∧
      actualReadoutMass 0 K 0 (Real.pi / 3) thirdCos_nonneg (plusProjector 0) (Real.pi / 3) 3 = 0 ∧
      actualReadoutMass 0 K 0 (Real.pi / 3) thirdCos_nonneg (minusProjector 0) 0 3 = 0 ∧
      actualReadoutMass 0 K 0 (Real.pi / 3) thirdCos_nonneg (minusProjector 0) (Real.pi / 3) 3 = 1 := by
  have h := (actual_fullcurve_readout 0 K 0 (Real.pi / 3) thirdCos_nonneg hK 3).2
  rw [three_overlap] at h
  norm_num [successProbability, failureProbability] at h
  exact h

/-- Before any call, the full all-history report has half mass in each outcome. -/
example (n : ℕ) (K : Matrix (Fin (3 + n)) (Fin (3 + n)) ℂ)
    (hK : K ∈ Matrix.unitaryGroup (Fin (3 + n)) ℂ)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta)) :
    actualReadoutMass n K theta phi hc0 (plusProjector n) theta 0 = 1 / 2 ∧
      actualReadoutMass n K theta phi hc0 (plusProjector n) phi 0 = 1 / 2 ∧
      actualReadoutMass n K theta phi hc0 (minusProjector n) theta 0 = 1 / 2 ∧
      actualReadoutMass n K theta phi hc0 (minusProjector n) phi 0 = 1 / 2 := by
  have h := (actual_fullcurve_readout n K theta phi hc0 hK 0).2
  norm_num [overlapFloor, successProbability, failureProbability] at h
  exact h

end Qatlib.Tests.FreshDeviceDimensionAttainmentRegression
