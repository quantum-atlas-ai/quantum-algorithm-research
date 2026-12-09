import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceHelstrom
set_option backward.isDefEq.respectTransparency false
/-!
# Independent literal consumers of the complete actual Born curve

All known unitary K are allowed. The actual event sums every physical
history; separate consumers also fix the individual subnormalized two-call
history masses. Zero calls, nonzero error, and the first perfect budget are
checked against literal probabilities, not against a restatement of q_T.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Tests.FreshDeviceFullCurveRegression

open Matrix
open QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open FreshDeviceKernel FreshDevice FreshDeviceAttainment FreshDeviceFeedback
open FreshDeviceKraus FreshDeviceReadout FreshDeviceHelstrom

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

/-- No query gives the same complete half/half measurement under both hypotheses. -/
example (K : M3) (hK : K ∈ Matrix.unitaryGroup (Fin 3) ℂ) :
    actualReadoutMass K hK 0 (Real.pi / 3) thirdCos_nonneg plusProjector 0 0 = 1 / 2 ∧
      actualReadoutMass K hK 0 (Real.pi / 3) thirdCos_nonneg plusProjector (Real.pi / 3) 0 = 1 / 2 ∧
      actualReadoutMass K hK 0 (Real.pi / 3) thirdCos_nonneg minusProjector 0 0 = 1 / 2 ∧
      actualReadoutMass K hK 0 (Real.pi / 3) thirdCos_nonneg minusProjector (Real.pi / 3) 0 = 1 / 2 := by
  have h := (actual_fullcurve_readout K hK 0 (Real.pi / 3) thirdCos_nonneg 0).2.2
  norm_num [overlapFloor, successProbability, failureProbability] at h
  exact h

/-- The two-call measurement has a genuine nonzero error, on both endpoints. -/
example (K : M3) (hK : K ∈ Matrix.unitaryGroup (Fin 3) ℂ) :
    actualReadoutMass K hK 0 (Real.pi / 3) thirdCos_nonneg plusProjector 0 2 =
        (8 + Real.sqrt 63) / 16 ∧
      actualReadoutMass K hK 0 (Real.pi / 3) thirdCos_nonneg plusProjector (Real.pi / 3) 2 =
        (8 - Real.sqrt 63) / 16 ∧
      actualReadoutMass K hK 0 (Real.pi / 3) thirdCos_nonneg minusProjector 0 2 =
        (8 - Real.sqrt 63) / 16 ∧
      actualReadoutMass K hK 0 (Real.pi / 3) thirdCos_nonneg minusProjector (Real.pi / 3) 2 =
        (8 + Real.sqrt 63) / 16 := by
  have h := (actual_fullcurve_readout K hK 0 (Real.pi / 3) thirdCos_nonneg 2).2.2
  simpa only [two_overlap, success_eighth, failure_eighth] using h

/-- The next query reaches perfect readout, retaining the full complementary outcome. -/
example (K : M3) (hK : K ∈ Matrix.unitaryGroup (Fin 3) ℂ) :
    actualReadoutMass K hK 0 (Real.pi / 3) thirdCos_nonneg plusProjector 0 3 = 1 ∧
      actualReadoutMass K hK 0 (Real.pi / 3) thirdCos_nonneg plusProjector (Real.pi / 3) 3 = 0 ∧
      actualReadoutMass K hK 0 (Real.pi / 3) thirdCos_nonneg minusProjector 0 3 = 0 ∧
      actualReadoutMass K hK 0 (Real.pi / 3) thirdCos_nonneg minusProjector (Real.pi / 3) 3 = 1 := by
  have h := (actual_fullcurve_readout K hK 0 (Real.pi / 3) thirdCos_nonneg 3).2.2
  rw [three_overlap] at h
  norm_num [successProbability, failureProbability] at h
  exact h

/-- Every two-label history has its physical one-quarter weight, rather than
being normalized or selected before readout. -/
example (K : M3) (hK : K ∈ Matrix.unitaryGroup (Fin 3) ℂ) (history : History 2) :
    bornEvent plusProjector
      (readoutUnitary 0 (Real.pi / 3) thirdCos_nonneg 2 *ᵥ
        (historyMatrix K hK 0 (Real.pi / 3) thirdCos_nonneg 0 0 2 history *ᵥ anchor)) =
        (8 + Real.sqrt 63) / 64 ∧
      bornEvent plusProjector
      (readoutUnitary 0 (Real.pi / 3) thirdCos_nonneg 2 *ᵥ
        (historyMatrix K hK 0 (Real.pi / 3) thirdCos_nonneg (Real.pi / 3) 0 2 history *ᵥ anchor)) =
        (8 - Real.sqrt 63) / 64 := by
  have hout := actual_subnormalized_outputs K hK 0 (Real.pi / 3) thirdCos_nonneg 2 history
  have hU := readoutUnitary_spec 0 (Real.pi / 3) thirdCos_nonneg 2
  have hd := direct_pair_born (1 / 8) (by norm_num) (by norm_num)
  constructor
  · rw [hout.1, Matrix.mulVec_smul, hU.2.1, born_weighted, two_overlap, hd.1, success_eighth]
    ring
  · rw [hout.2, Matrix.mulVec_smul, hU.2.2, born_weighted, two_overlap, hd.2.1, failure_eighth]
    ring

/-- All eight three-call histories individually give their correct unnormalized
success mass; none is discarded even at the perfect endpoint. -/
example (K : M3) (hK : K ∈ Matrix.unitaryGroup (Fin 3) ℂ) (history : History 3) :
    bornEvent plusProjector
      (readoutUnitary 0 (Real.pi / 3) thirdCos_nonneg 3 *ᵥ
        (historyMatrix K hK 0 (Real.pi / 3) thirdCos_nonneg 0 0 3 history *ᵥ anchor)) = 1 / 8 ∧
      bornEvent minusProjector
      (readoutUnitary 0 (Real.pi / 3) thirdCos_nonneg 3 *ᵥ
        (historyMatrix K hK 0 (Real.pi / 3) thirdCos_nonneg (Real.pi / 3) 0 3 history *ᵥ anchor)) = 1 / 8 := by
  have hout := actual_subnormalized_outputs K hK 0 (Real.pi / 3) thirdCos_nonneg 3 history
  have hU := readoutUnitary_spec 0 (Real.pi / 3) thirdCos_nonneg 3
  have hd := direct_pair_born 0 (by norm_num) (by norm_num)
  constructor
  · rw [hout.1, Matrix.mulVec_smul, hU.2.1, born_weighted, three_overlap, hd.1]
    norm_num [successProbability]
  · rw [hout.2, Matrix.mulVec_smul, hU.2.2, born_weighted, three_overlap, hd.2.2.2]
    norm_num [successProbability]

end Qatlib.Tests.FreshDeviceFullCurveRegression
