import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceQubitReadout
import Qatlib.Foundations.PureStateMath.Qubit
open Qatlib.Foundations.PureStateMath

/-!
# Strict actual corrected-qubit readout consumers

Complete expected types retain the finite reference, arbitrary common pure
controls, initial Euclidean normalization, and actual rectangular readout.
The numerical two-call bound and both finite-perfect boundary cases are
tested on the full physical Born report, not on a scalar helper alone.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Tests.FreshDeviceQubitRegression

open Matrix
open QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open FreshDevice FreshDeviceReference FreshDeviceQubitReadout
open scoped BigOperators InnerProductSpace

/-- Every finite rectangular readout of the actual two-query run has the
literal qubit bound sqrt(15)/4, for arbitrary finite entangled references. -/
example (R J : Type) [Fintype R] [DecidableEq R] [Fintype J] [DecidableEq J]
    (control : ∀ n, Space R 2 n →ₗᵢ[ℂ] Space R 2 n)
    (initial : Space R 2 0) (hnorm : ‖initial‖ = 1)
    (A : Matrix J (FlagIndex (Fin 2 × R) 2) ℂ) (hA : Aᴴ * A = 1) :
    (1 / 2 : ℝ) * ∑ z : J,
      |BornProb (A *ᵥ (queryRun (queryIso2 R 0) control initial 2).ofLp) z -
        BornProb (A *ᵥ (queryRun (queryIso2 R (Real.pi / 3)) control initial 2).ofLp) z| ≤
      Real.sqrt 15 / 4 :=
  actual_reference_run2_two_call_third_gap R J control initial hnorm A hA

/-- Before a query, actual reports coincide for every angle pair, even without
assuming normalization or a physically isometric readout. -/
example (R J : Type) [Fintype R] [DecidableEq R] [Fintype J] [DecidableEq J]
    (theta phi : ℝ)
    (control : ∀ n, Space R 2 n →ₗᵢ[ℂ] Space R 2 n)
    (initial : Space R 2 0)
    (A : Matrix J (FlagIndex (Fin 2 × R) 0) ℂ) :
    (1 / 2 : ℝ) * ∑ z : J,
      |BornProb (A *ᵥ (queryRun (queryIso2 R theta) control initial 0).ofLp) z -
        BornProb (A *ᵥ (queryRun (queryIso2 R phi) control initial 0).ofLp) z| = 0 :=
  actual_reference_run2_zero_query_born_tv R J theta phi control initial A

/-- Positive cosine prevents a perfect complete report at every finite query
budget, including zero calls and arbitrary common pure control sequences. -/
example (R J : Type) [Fintype R] [DecidableEq R] [Fintype J] [DecidableEq J]
    (theta phi : ℝ) (hc : 0 < Real.cos (phi - theta))
    (control : ∀ n, Space R 2 n →ₗᵢ[ℂ] Space R 2 n)
    (initial : Space R 2 0) (hnorm : ‖initial‖ = 1) (T : ℕ)
    (A : Matrix J (FlagIndex (Fin 2 × R) T) ℂ) (hA : Aᴴ * A = 1) :
    (1 / 2 : ℝ) * ∑ z : J,
      |BornProb (A *ᵥ (queryRun (queryIso2 R theta) control initial T).ofLp) z -
        BornProb (A *ᵥ (queryRun (queryIso2 R phi) control initial T).ofLp) z| < 1 :=
  actual_reference_run2_no_finite_perfect R J theta phi hc control initial hnorm T A hA

/-- Cosine one gives identical actual reports at every budget, including
angle pairs separated by a period rather than only literally equal angles. -/
example (R J : Type) [Fintype R] [DecidableEq R] [Fintype J] [DecidableEq J]
    (theta phi : ℝ) (hc : Real.cos (phi - theta) = 1)
    (control : ∀ n, Space R 2 n →ₗᵢ[ℂ] Space R 2 n)
    (initial : Space R 2 0) (hnorm : ‖initial‖ = 1) (T : ℕ)
    (A : Matrix J (FlagIndex (Fin 2 × R) T) ℂ) (hA : Aᴴ * A = 1) :
    (1 / 2 : ℝ) * ∑ z : J,
      |BornProb (A *ᵥ (queryRun (queryIso2 R theta) control initial T).ofLp) z -
        BornProb (A *ᵥ (queryRun (queryIso2 R phi) control initial T).ofLp) z| = 0 := by
  have hc0 : 0 ≤ Real.cos (phi - theta) := by rw [hc]; norm_num
  have h := actual_reference_run2_isometric_born_tv R J theta phi hc0
    control initial hnorm T A hA
  rw [hc, one_pow, sub_self, Real.sqrt_zero] at h
  exact le_antisymm h (mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun _ _ => abs_nonneg _))

end Qatlib.Tests.FreshDeviceQubitRegression
