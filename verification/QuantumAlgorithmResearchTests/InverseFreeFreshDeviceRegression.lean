import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceKernel
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceOverlap
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceReference
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceAttainment
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceFeedback
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceKraus
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceReadout
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit

/-!
# Independent consumers of the actual fresh-device statements

These strict consumers fix literal expected matrices, concrete angles and
budgets, arbitrary common controls and finite references, and a known left
unitary which fails to commute with the sign reflection. They do not certify
general CP-language purification, trace distance, or
the complete parent amplitude-estimation problem.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Tests.FreshDeviceRegression

open Matrix
open scoped BigOperators InnerProductSpace
open QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open FreshDeviceKernel FreshDevice FreshDeviceReference FreshDeviceAttainment
open FreshDeviceFeedback

/-- This actual per-label output must cross zero, rather than use a signed recurrence. -/
example (K : M3) (hK : K ∈ Matrix.unitaryGroup (Fin 3) ℂ) (s : Bool) :
    star (rawBranch3 K 0 s *ᵥ canonicalLeft (1 / 2) (1 / 5)) ⬝ᵥ
      (rawBranch3 K (Real.pi / 3) s *ᵥ canonicalRight (1 / 2) (1 / 5)) = 0 := by
  have h := canonical_raw_inner K hK 0 (Real.pi / 3) (1 / 5)
    (by norm_num) (by norm_num) (by norm_num [Real.cos_pi_div_three]) s
  norm_num [Real.cos_pi_div_three, clippedStep, bandA, bandB] at h
  exact h

/-- Equal hypotheses exercise the zero-bandB branch without a division by zero. -/
example (K : M3) (hK : K ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (theta r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (s : Bool) :
    star (rawBranch3 K theta s *ᵥ canonicalLeft 1 r) ⬝ᵥ
      (rawBranch3 K theta s *ᵥ canonicalRight 1 r) = (r : ℂ) := by
  have h := canonical_raw_inner K hK theta theta r hr0 hr1 (by simp) s
  simpa [clippedStep, bandA, bandB, max_eq_right hr0] using h

/-- The expected matrix is literal; a desired Gram is not a hypothesis. -/
example (K : M3) (hK : K ∈ Matrix.unitaryGroup (Fin 3) ℂ) (theta phi : ℝ) :
    (rawCoherent3 K theta)ᴴ * rawCoherent3 K phi =
      !![(Real.cos (phi - theta) : ℂ), 0, 0;
         0, (Real.cos (phi - theta) : ℂ), 0;
         0, 0, 1] := by
  rw [rawCoherent3_cross K hK]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [activeDormantGram]

/-- A genuine three-cycle mixes the active and dormant coordinates. -/
private def cycleK : M3 := !![0, 0, 1; 1, 0, 0; 0, 1, 0]

private theorem cycleK_unitary : cycleK ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [cycleK, Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.conjTranspose_apply, Matrix.cons_val_two]

/-- The fixture rules out an accidental proof requiring `K` and `G` to commute. -/
private theorem cycleK_noncommuting :
    cycleK * reflection3 ≠ reflection3 * cycleK := by
  intro h
  have hentry := congrArg (fun A : M3 => A 1 0) h
  norm_num [cycleK, reflection3, Matrix.mul_apply, Fin.sum_univ_three,
    Matrix.cons_val_two] at hentry

example : cycleK * reflection3 ≠ reflection3 * cycleK := cycleK_noncommuting

/-- The actual uncorrected query still cancels this noncommuting `K`. -/
example : (rawCoherent3 cycleK 0)ᴴ * rawCoherent3 cycleK (Real.pi / 3) =
    !![(1 / 2 : ℂ), 0, 0; 0, (1 / 2 : ℂ), 0; 0, 0, 1] := by
  rw [rawCoherent3_cross cycleK cycleK_unitary, sub_zero, Real.cos_pi_div_three]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [activeDormantGram]

/-- Every finite reference and every common control sequence is permitted.
The two actual qubit runs, after two calls, have this exact complex inner product. -/
example (R : Type*) [Fintype R] [DecidableEq R]
    (control : ∀ n, Space R 2 n →ₗᵢ[ℂ] Space R 2 n)
    (initial : Space R 2 0) (hnorm : ‖initial‖ = 1) :
    inner ℂ (queryRun (queryIso2 R 0) control initial 2)
      (queryRun (queryIso2 R (Real.pi / 3)) control initial 2) = (1 / 4 : ℂ) := by
  rw [actual_reference_run2_inner R 0 (Real.pi / 3) control initial hnorm 2,
    sub_zero, Real.cos_pi_div_three]
  norm_num

/-- This bound concerns the actual uncorrected three-dimensional device,
including arbitrary known `K`, reference, old flags, and common controls. -/
example (R : Type*) [Fintype R] [DecidableEq R]
    (K : M3) (hK : K ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (control : ∀ n, Space R 3 n →ₗᵢ[ℂ] Space R 3 n)
    (initial : Space R 3 0) (hnorm : ‖initial‖ = 1) :
    (1 / 8 : ℝ) ≤
      ‖inner ℂ (queryRun (queryIso3 R K hK 0) control initial 2)
        (queryRun (queryIso3 R K hK (Real.pi / 3)) control initial 2)‖ := by
  have hcos : Real.cos (Real.pi / 3 - 0) = (1 / 2 : ℝ) := by
    rw [sub_zero, Real.cos_pi_div_three]
  have hc : 0 ≤ Real.cos (Real.pi / 3 - 0) := by rw [hcos]; norm_num
  have h := actual_reference_run3_overlap R K hK 0 (Real.pi / 3) hc
    control initial hnorm 2
  rw [hcos] at h
  norm_num [overlapFloor] at h
  exact h

-- Clipping is tested on both sides of the first vanishing iterate.
example : overlapFloor (1 / 2) 2 = (1 / 8 : ℝ) := by
  norm_num [overlapFloor]

example : overlapFloor (1 / 2) 3 = 0 := by
  norm_num [overlapFloor]

-- A zero cross coefficient still gives identical inputs before any query.
example : overlapFloor 0 0 = 1 := overlapFloor_zero 0

example : overlapFloor 0 1 = 0 := by
  norm_num [overlapFloor]

-- Coincident hypotheses retain overlap one at every finite budget.
example (T : ℕ) : overlapFloor 1 T = 1 := by
  norm_num [overlapFloor]

private theorem thirdCos_nonneg : 0 ≤ Real.cos (Real.pi / 3 - 0) := by
  rw [sub_zero, Real.cos_pi_div_three]
  norm_num

/-- Every returned three-label history uses exactly three ordinary queries
and yields orthogonal actual outputs, including noncommuting known K. -/
example (K : M3) (hK : K ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (history : List Bool) (hlen : history.length = 3) :
    QueryCount (feedbackWord K hK 0 (Real.pi / 3) thirdCos_nonneg 0 history) = 3 ∧
      star (Run (ordinaryOracle3 K 0)
        (feedbackWord K hK 0 (Real.pi / 3) thirdCos_nonneg 0 history) anchor) ⬝ᵥ
        Run (ordinaryOracle3 K (Real.pi / 3))
          (feedbackWord K hK 0 (Real.pi / 3) thirdCos_nonneg 0 history) anchor = 0 := by
  constructor
  · rw [feedbackWord_queryCount, hlen]
  · rw [feedbackWord_run, feedbackWord_run]
    apply actual_feedback_orthogonal_at_threshold K hK 0 (Real.pi / 3)
      thirdCos_nonneg history
    rw [hlen, sub_zero, Real.cos_pi_div_three]
    norm_num

/-- All eight actual three-query histories remain in the Kraus completeness sum. -/
example (K : M3) (hK : K ∈ Matrix.unitaryGroup (Fin 3) ℂ) (eta : ℝ) (n : ℕ) :
    (∑ history : FreshDeviceKraus.History 3,
      (FreshDeviceKraus.historyMatrix K hK 0 (Real.pi / 3) thirdCos_nonneg eta n 3 history)ᴴ *
        FreshDeviceKraus.historyMatrix K hK 0 (Real.pi / 3) thirdCos_nonneg eta n 3 history) = 1 :=
  FreshDeviceKraus.historyMatrix_complete K hK 0 (Real.pi / 3) thirdCos_nonneg eta n 3

/-- The real physical mass is one eighth for each record and one over all records.
The input is fixed before quantifying over the returned histories. -/
example (K : M3) (hK : K ∈ Matrix.unitaryGroup (Fin 3) ℂ) (eta : ℝ) (n : ℕ)
    (x : Fin 3 → ℂ) (hx : star x ⬝ᵥ x = 1) :
    (∀ history : FreshDeviceKraus.History 3,
      (star (FreshDeviceKraus.historyMatrix K hK 0 (Real.pi / 3) thirdCos_nonneg eta n 3 history *ᵥ x) ⬝ᵥ
        (FreshDeviceKraus.historyMatrix K hK 0 (Real.pi / 3) thirdCos_nonneg eta n 3 history *ᵥ x)).re =
          (1 / 8 : ℝ)) ∧
    (∑ history : FreshDeviceKraus.History 3,
      (star (FreshDeviceKraus.historyMatrix K hK 0 (Real.pi / 3) thirdCos_nonneg eta n 3 history *ᵥ x) ⬝ᵥ
        (FreshDeviceKraus.historyMatrix K hK 0 (Real.pi / 3) thirdCos_nonneg eta n 3 history *ᵥ x)).re) = 1 := by
  constructor
  · intro history
    have h := FreshDeviceKraus.historyMatrix_mass K hK 0 (Real.pi / 3) thirdCos_nonneg eta n 3 history x hx
    norm_num at h
    exact h
  · exact FreshDeviceKraus.historyMatrix_total_mass K hK 0 (Real.pi / 3) thirdCos_nonneg eta n 3 x hx

/-- Both original hypotheses reach their actual subnormalized canonical output
on every full record; the common flag amplitude is retained. -/
example (K : M3) (hK : K ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (history : FreshDeviceKraus.History 3) :
    FreshDeviceKraus.historyMatrix K hK 0 (Real.pi / 3) thirdCos_nonneg 0 0 3 history *ᵥ anchor =
        flagWeight ^ 3 • leftAt 0 (Real.pi / 3) 3 ∧
      FreshDeviceKraus.historyMatrix K hK 0 (Real.pi / 3) thirdCos_nonneg (Real.pi / 3) 0 3 history *ᵥ anchor =
        flagWeight ^ 3 • rightAt 0 (Real.pi / 3) 3 :=
  FreshDeviceKraus.actual_subnormalized_outputs K hK 0 (Real.pi / 3) thirdCos_nonneg 3 history

/-- The actual final measurement retains both legal projector outcomes. -/
example :
    let P := FreshDeviceReadout.terminalProjector 0 (Real.pi / 3) 3
    let Q := FreshDeviceReadout.complement (leftAt 0 (Real.pi / 3) 3)
    Pᴴ = P ∧ P * P = P ∧ Qᴴ = Q ∧ Q * Q = Q ∧ Pᴴ * P + Qᴴ * Q = 1 :=
  FreshDeviceReadout.terminal_projector_pair 0 (Real.pi / 3) thirdCos_nonneg 3

/-- The same known event has physical mass one versus zero after all histories. -/
example (K : M3) (hK : K ∈ Matrix.unitaryGroup (Fin 3) ℂ) :
    FreshDeviceReadout.historyReadoutEvent K hK 0 (Real.pi / 3) thirdCos_nonneg 0 3 = 1 ∧
      FreshDeviceReadout.historyReadoutEvent K hK 0 (Real.pi / 3) thirdCos_nonneg
        (Real.pi / 3) 3 = 0 := by
  apply FreshDeviceReadout.actual_threshold_readout K hK 0 (Real.pi / 3) thirdCos_nonneg 3
  rw [sub_zero, Real.cos_pi_div_three]
  norm_num

/-- A concrete noncommuting known left factor satisfies that same actual readout. -/
example :
    FreshDeviceReadout.historyReadoutEvent cycleK cycleK_unitary 0 (Real.pi / 3)
      thirdCos_nonneg 0 3 = 1 ∧
    FreshDeviceReadout.historyReadoutEvent cycleK cycleK_unitary 0 (Real.pi / 3)
      thirdCos_nonneg (Real.pi / 3) 3 = 0 := by
  apply FreshDeviceReadout.actual_threshold_readout cycleK cycleK_unitary
    0 (Real.pi / 3) thirdCos_nonneg 3
  rw [sub_zero, Real.cos_pi_div_three]
  norm_num

end Qatlib.Tests.FreshDeviceRegression
