import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceBornBound
import Mathlib.Tactic.NormNum
import Qatlib.Foundations.PureStateMath.Qubit
open Qatlib.Foundations.PureStateMath

/-!
# Strict consumers of the actual fresh-device Born-TV upper bound

These expected statements use the actual raw3 query run, a common initial
Euclidean unit vector, arbitrary finite references and common controls. The
first consumer permits every finite rectangular readout whose actual Gram is
one; no target overlap or success probability is supplied as a premise.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Tests.FreshDeviceBornBoundRegression

open Matrix
open QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open FreshDeviceKernel FreshDevice FreshDeviceReference FreshDeviceBornBound
open scoped BigOperators InnerProductSpace

private theorem thirdCos_nonneg : 0 ≤ Real.cos (Real.pi / 3 - 0) := by
  norm_num [Real.cos_pi_div_three]

private theorem two_query_curve :
    Real.sqrt (1 - (overlapFloor (Real.cos (Real.pi / 3 - 0)) 2) ^ 2) =
      Real.sqrt 63 / 8 := by
  calc
    _ = Real.sqrt ((63 : ℝ) / 64) := by norm_num [overlapFloor, Real.cos_pi_div_three]
    _ = _ := by
      rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 63)]
      rw [show (64 : ℝ) = (8 : ℝ) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8)]

/-- The same actual two-query run obeys a numerical TV bound for every finite
reference and rectangular final isometry, including entangled inputs. -/
example (R J : Type) [Fintype R] [DecidableEq R] [Fintype J] [DecidableEq J]
    (K : M3) (hK : K ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (control : ∀ n, Space R 3 n →ₗᵢ[ℂ] Space R 3 n)
    (initial : Space R 3 0) (hnorm : ‖initial‖ = 1)
    (A : Matrix J (FlagIndex (Fin 3 × R) 2) ℂ) (hA : Aᴴ * A = 1) :
    (1 / 2 : ℝ) * ∑ z : J,
      |BornProb (A *ᵥ (queryRun (queryIso3 R K hK 0) control initial 2).ofLp) z -
        BornProb (A *ᵥ (queryRun (queryIso3 R K hK (Real.pi / 3)) control initial 2).ofLp) z| ≤
      Real.sqrt 63 / 8 := by
  have h := actual_reference_run3_isometric_born_tv R J K hK 0 (Real.pi / 3)
    thirdCos_nonneg control initial hnorm 2 A hA
  rw [two_query_curve] at h
  exact h

/-- Complete measurement includes every data/reference/flag coordinate after
one actual call; the numerical bound uses the dedicated basis consumer. -/
example (R : Type) [Fintype R] [DecidableEq R]
    (K : M3) (hK : K ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (control : ∀ n, Space R 3 n →ₗᵢ[ℂ] Space R 3 n)
    (initial : Space R 3 0) (hnorm : ‖initial‖ = 1) :
    (1 / 2 : ℝ) * ∑ z : FlagIndex (Fin 3 × R) 1,
      |BornProb (queryRun (queryIso3 R K hK 0) control initial 1).ofLp z -
        BornProb (queryRun (queryIso3 R K hK (Real.pi / 3)) control initial 1).ofLp z| ≤
      Real.sqrt 3 / 2 := by
  have h := actual_reference_run3_basis_born_tv R K hK 0 (Real.pi / 3)
    thirdCos_nonneg control initial hnorm 1
  have hcurve :
      Real.sqrt (1 - (overlapFloor (Real.cos (Real.pi / 3 - 0)) 1) ^ 2) =
        Real.sqrt 3 / 2 := by
    calc
      _ = Real.sqrt ((3 : ℝ) / 4) := by norm_num [overlapFloor, Real.cos_pi_div_three]
      _ = _ := by
        rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 3)]
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hcurve] at h
  exact h

/-- Zero paid calls give zero TV after any common finite isometric readout. -/
example (R J : Type) [Fintype R] [DecidableEq R] [Fintype J] [DecidableEq J]
    (K : M3) (hK : K ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (theta phi : ℝ) (hc : 0 ≤ Real.cos (phi - theta))
    (control : ∀ n, Space R 3 n →ₗᵢ[ℂ] Space R 3 n)
    (initial : Space R 3 0) (hnorm : ‖initial‖ = 1)
    (A : Matrix J (FlagIndex (Fin 3 × R) 0) ℂ) (hA : Aᴴ * A = 1) :
    (1 / 2 : ℝ) * ∑ z : J,
      |BornProb (A *ᵥ (queryRun (queryIso3 R K hK theta) control initial 0).ofLp) z -
        BornProb (A *ᵥ (queryRun (queryIso3 R K hK phi) control initial 0).ofLp) z| = 0 := by
  have h := actual_reference_run3_isometric_born_tv R J K hK theta phi hc
    control initial hnorm 0 A hA
  have hupper :
      (1 / 2 : ℝ) * ∑ z : J,
        |BornProb (A *ᵥ (queryRun (queryIso3 R K hK theta) control initial 0).ofLp) z -
          BornProb (A *ᵥ (queryRun (queryIso3 R K hK phi) control initial 0).ofLp) z| ≤ 0 := by
    simpa only [overlapFloor_zero, one_pow, sub_self, Real.sqrt_zero] using h
  exact le_antisymm hupper (mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun _ _ => abs_nonneg _))

end Qatlib.Tests.FreshDeviceBornBoundRegression
