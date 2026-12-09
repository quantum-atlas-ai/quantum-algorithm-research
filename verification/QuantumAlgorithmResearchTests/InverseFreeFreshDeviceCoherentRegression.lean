import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceCoherentAttainment
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
set_option backward.isDefEq.respectTransparency false
/-!
# Strict actual-run consumers of causal coherent attainment

The complete rectangular readout retains both outcomes. Numerical consumers
exercise its actual Born masses after the generic raw3 queryRun, at zero,
two, and three calls. The coherent-history identity is independently typed
for every true parameter and input, without a target Gram assumption.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Tests.FreshDeviceCoherentRegression

open Matrix
open QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open FreshDeviceKernel FreshDevice FreshDeviceReference FreshDeviceFeedback FreshDeviceKraus
open FreshDeviceCoherentAttainment FreshDeviceHelstrom
open scoped BigOperators InnerProductSpace

private theorem thirdCos_nonneg : 0 ≤ Real.cos (Real.pi / 3 - 0) := by
  norm_num [Real.cos_pi_div_three]

private theorem two_overlap :
    overlapFloor (Real.cos (Real.pi / 3 - 0)) 2 = (1 / 8 : ℝ) := by
  norm_num [overlapFloor, Real.cos_pi_div_three]

private theorem three_overlap :
    overlapFloor (Real.cos (Real.pi / 3 - 0)) 3 = 0 := by
  norm_num [overlapFloor, Real.cos_pi_div_three]

private theorem sqrt63div64 : Real.sqrt (63 / 64 : ℝ) = Real.sqrt 63 / 8 := by
  rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 63)]
  rw [show (64 : ℝ) = (8 : ℝ) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8)]

private theorem success_eighth : successProbability (1 / 8) = (8 + Real.sqrt 63) / 16 := by
  unfold successProbability
  rw [show 1 - (1 / 8 : ℝ) ^ 2 = 63 / 64 by norm_num, sqrt63div64]
  ring

private theorem failure_eighth : failureProbability (1 / 8) = (8 - Real.sqrt 63) / 16 := by
  unfold failureProbability
  rw [show 1 - (1 / 8 : ℝ) ^ 2 = 63 / 64 by norm_num, sqrt63div64]
  ring

/-- The actual readout includes both projected outcomes, hence its Gram is one. -/
example (K : M3) (hK : K ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta)) (T : ℕ) :
    (binaryReadoutMatrix K hK theta phi hc0 T)ᴴ *
      binaryReadoutMatrix K hK theta phi hc0 T = 1 :=
  binaryReadoutMatrix_gram K hK theta phi hc0 T

/-- Physical initial normalization is Euclidean, without a Pi supremum norm. -/
example : ‖initialVector anchor‖ = 1 := initial_anchor_norm

/-- All true parameters and inputs use the same causal control family, and
the output retains the entire chronological public Kraus-history family. -/
example (K : M3) (hK : K ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (theta phi : ℝ) (hc0 : 0 ≤ Real.cos (phi - theta)) (eta : ℝ)
    (x : Fin 3 → ℂ) (T : ℕ) :
    (coherentControl K hK theta phi hc0 T
      (queryRun (queryIso3 PUnit.{1} K hK eta) (coherentControl K hK theta phi hc0)
        (initialVector x) T)).ofLp =
      stackState T (fun history => historyMatrix K hK theta phi hc0 eta 0 T history *ᵥ x) :=
  actual_queryRun_stack K hK theta phi hc0 eta x T

private theorem two_query_masses (K : M3) (hK : K ∈ Matrix.unitaryGroup (Fin 3) ℂ) :
    binaryBornMass K hK 0 (Real.pi / 3) thirdCos_nonneg true 0 2 = (8 + Real.sqrt 63) / 16 ∧
      binaryBornMass K hK 0 (Real.pi / 3) thirdCos_nonneg true (Real.pi / 3) 2 =
        (8 - Real.sqrt 63) / 16 ∧
      binaryBornMass K hK 0 (Real.pi / 3) thirdCos_nonneg false 0 2 =
        (8 - Real.sqrt 63) / 16 ∧
      binaryBornMass K hK 0 (Real.pi / 3) thirdCos_nonneg false (Real.pi / 3) 2 =
        (8 + Real.sqrt 63) / 16 := by
  have h := actual_binary_fullcurve K hK 0 (Real.pi / 3) thirdCos_nonneg 2
  simpa only [two_overlap, success_eighth, failure_eighth] using h

/-- The literal plus event is a Born group of the actual rectangular matrix
after the actual generic queryRun, rather than an abstract effect pairing. -/
example (K : M3) (hK : K ∈ Matrix.unitaryGroup (Fin 3) ℂ) :
    (∑ i : Index 2,
      ‖(binaryReadoutMatrix K hK 0 (Real.pi / 3) thirdCos_nonneg 2 *ᵥ
        (queryRun (queryIso3 PUnit.{1} K hK 0)
          (coherentControl K hK 0 (Real.pi / 3) thirdCos_nonneg)
          (initialVector anchor) 2).ofLp) (Sum.inl i)‖ ^ 2) =
      (8 + Real.sqrt 63) / 16 :=
  (two_query_masses K hK).1

/-- Zero calls preserve both genuine outcomes with probability one half. -/
example (K : M3) (hK : K ∈ Matrix.unitaryGroup (Fin 3) ℂ) :
    binaryBornMass K hK 0 (Real.pi / 3) thirdCos_nonneg true 0 0 = 1 / 2 ∧
      binaryBornMass K hK 0 (Real.pi / 3) thirdCos_nonneg true (Real.pi / 3) 0 = 1 / 2 ∧
      binaryBornMass K hK 0 (Real.pi / 3) thirdCos_nonneg false 0 0 = 1 / 2 ∧
      binaryBornMass K hK 0 (Real.pi / 3) thirdCos_nonneg false (Real.pi / 3) 0 = 1 / 2 := by
  have h := actual_binary_fullcurve K hK 0 (Real.pi / 3) thirdCos_nonneg 0
  norm_num [overlapFloor, successProbability, failureProbability] at h
  exact h

/-- The actual three-query readout is perfect, retaining the full complement. -/
example (K : M3) (hK : K ∈ Matrix.unitaryGroup (Fin 3) ℂ) :
    binaryBornMass K hK 0 (Real.pi / 3) thirdCos_nonneg true 0 3 = 1 ∧
      binaryBornMass K hK 0 (Real.pi / 3) thirdCos_nonneg true (Real.pi / 3) 3 = 0 ∧
      binaryBornMass K hK 0 (Real.pi / 3) thirdCos_nonneg false 0 3 = 0 ∧
      binaryBornMass K hK 0 (Real.pi / 3) thirdCos_nonneg false (Real.pi / 3) 3 = 1 := by
  have h := actual_binary_fullcurve K hK 0 (Real.pi / 3) thirdCos_nonneg 3
  rw [three_overlap] at h
  norm_num [successProbability, failureProbability] at h
  exact h

end Qatlib.Tests.FreshDeviceCoherentRegression
