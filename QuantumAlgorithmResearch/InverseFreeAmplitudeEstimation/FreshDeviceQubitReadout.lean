import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceBornBound
import Qatlib.Concepts.MixedFidelity.FidelityMetric.ChannelHelpers.RectangularPureDistance
import Qatlib.Foundations.PureStateMath.Qubit
open Qatlib.Foundations.PureStateMath

/-!
# Actual corrected-qubit readout and the finite-perfect obstruction

The actual corrected two-dimensional device has scalar cross Gram, so its
terminal inner product is exactly `cos (phi-theta)^T` for every finite
reference and every sequence of common pure isometries. Applying any finite
rectangular Gram-one readout and measuring all coordinates gives the sharp
Born-TV upper curve. Positive cosine excludes perfect readout at every
finite query budget, including zero calls.

This consumes the actual query run and its exact inner-product theorem; no
desired output Gram, overlap, or probability is a premise. The model is the
corrected qubit device with pure common isometries and an isometric final
readout. No arbitrary-CP compiler, mixed protocol, or unbounded stopping
model is asserted. This file does not assert that every readout attains the
upper bound; the zero-call and two-call consumers use actual event sums.
-/

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceQubitReadout

open Matrix Qatlib
open FreshDevice FreshDeviceReference FreshDeviceBornBound
open scoped BigOperators InnerProductSpace

/-- The complete actual Born report after arbitrary common pure controls and
any finite rectangular final readout has the scalar-qubit upper curve. -/
theorem actual_reference_run2_isometric_born_tv
    (R J : Type) [Fintype R] [DecidableEq R] [Fintype J] [DecidableEq J]
    (theta phi : ℝ) (hc : 0 ≤ Real.cos (phi - theta))
    (control : ∀ n, Space R 2 n →ₗᵢ[ℂ] Space R 2 n)
    (initial : Space R 2 0) (hnorm : ‖initial‖ = 1) (T : ℕ)
    (A : Matrix J (FlagIndex (Fin 2 × R) T) ℂ) (hA : Aᴴ * A = 1) :
    (1 / 2 : ℝ) * ∑ z : J,
      |BornProb (A *ᵥ (queryRun (queryIso2 R theta) control initial T).ofLp) z -
        BornProb (A *ᵥ (queryRun (queryIso2 R phi) control initial T).ofLp) z| ≤
      Real.sqrt (1 - Real.cos (phi - theta) ^ (2 * T)) := by
  have hx : ‖queryRun (queryIso2 R theta) control initial T‖ = 1 := by
    rw [queryRun_norm, hnorm]
  have hy : ‖queryRun (queryIso2 R phi) control initial T‖ = 1 := by
    rw [queryRun_norm, hnorm]
  have hborn := Qatlib.Concepts.MixedFidelity.FidelityMetric.InstrumentPureDistance.rectangular_born_tv_le_sqrt_fidelity A hA
    (queryRun (queryIso2 R theta) control initial T)
    (queryRun (queryIso2 R phi) control initial T) hx hy
  rw [actual_reference_run2_inner R theta phi control initial hnorm T] at hborn
  have hpower : ‖(Real.cos (phi - theta) : ℂ) ^ T‖ ^ 2 =
      Real.cos (phi - theta) ^ (2 * T) := by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc,
      ← pow_mul, Nat.mul_comm T 2]
  simpa only [hpower] using hborn

/-- A strictly positive scalar cross coefficient leaves nonzero ambiguity
after every finite budget. All data, reference, and flag outcomes are counted. -/
theorem actual_reference_run2_no_finite_perfect
    (R J : Type) [Fintype R] [DecidableEq R] [Fintype J] [DecidableEq J]
    (theta phi : ℝ) (hc : 0 < Real.cos (phi - theta))
    (control : ∀ n, Space R 2 n →ₗᵢ[ℂ] Space R 2 n)
    (initial : Space R 2 0) (hnorm : ‖initial‖ = 1) (T : ℕ)
    (A : Matrix J (FlagIndex (Fin 2 × R) T) ℂ) (hA : Aᴴ * A = 1) :
    (1 / 2 : ℝ) * ∑ z : J,
      |BornProb (A *ᵥ (queryRun (queryIso2 R theta) control initial T).ofLp) z -
        BornProb (A *ᵥ (queryRun (queryIso2 R phi) control initial T).ofLp) z| < 1 := by
  have hb := actual_reference_run2_isometric_born_tv R J theta phi hc.le
    control initial hnorm T A hA
  have hstrict : Real.sqrt (1 - Real.cos (phi - theta) ^ (2 * T)) < 1 := by
    apply (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1)).mpr
    have hp := pow_pos hc (2 * T)
    nlinarith
  exact hb.trans_lt hstrict

/-- Before any query, the same initial state and common readout give identical
actual complete reports. This also covers coincident hypotheses. -/
theorem actual_reference_run2_zero_query_born_tv
    (R J : Type) [Fintype R] [DecidableEq R] [Fintype J] [DecidableEq J]
    (theta phi : ℝ)
    (control : ∀ n, Space R 2 n →ₗᵢ[ℂ] Space R 2 n)
    (initial : Space R 2 0)
    (A : Matrix J (FlagIndex (Fin 2 × R) 0) ℂ) :
    (1 / 2 : ℝ) * ∑ z : J,
      |BornProb (A *ᵥ (queryRun (queryIso2 R theta) control initial 0).ofLp) z -
        BornProb (A *ᵥ (queryRun (queryIso2 R phi) control initial 0).ofLp) z| = 0 := by
  simp only [queryRun, sub_self, abs_zero, Finset.sum_const_zero, mul_zero]

/-- A literal two-query consumer: the qubit bound is sqrt(15)/4, whereas the
active/dormant three-dimensional device has the distinct sqrt(63)/8 curve. -/
theorem actual_reference_run2_two_call_third_gap
    (R J : Type) [Fintype R] [DecidableEq R] [Fintype J] [DecidableEq J]
    (control : ∀ n, Space R 2 n →ₗᵢ[ℂ] Space R 2 n)
    (initial : Space R 2 0) (hnorm : ‖initial‖ = 1)
    (A : Matrix J (FlagIndex (Fin 2 × R) 2) ℂ) (hA : Aᴴ * A = 1) :
    (1 / 2 : ℝ) * ∑ z : J,
      |BornProb (A *ᵥ (queryRun (queryIso2 R 0) control initial 2).ofLp) z -
        BornProb (A *ᵥ (queryRun (queryIso2 R (Real.pi / 3)) control initial 2).ofLp) z| ≤
      Real.sqrt 15 / 4 := by
  have hc : 0 ≤ Real.cos (Real.pi / 3 - 0) := by
    rw [sub_zero, Real.cos_pi_div_three]
    norm_num
  have h := actual_reference_run2_isometric_born_tv R J 0 (Real.pi / 3) hc
    control initial hnorm 2 A hA
  have hcurve : Real.sqrt (1 - Real.cos (Real.pi / 3 - 0) ^ (2 * 2)) =
      Real.sqrt 15 / 4 := by
    calc
      _ = Real.sqrt (15 / 16 : ℝ) := by norm_num [Real.cos_pi_div_three]
      _ = _ := by
        rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 15)]
        rw [show (16 : ℝ) = (4 : ℝ) ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
  rw [hcurve] at h
  exact h

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceQubitReadout
