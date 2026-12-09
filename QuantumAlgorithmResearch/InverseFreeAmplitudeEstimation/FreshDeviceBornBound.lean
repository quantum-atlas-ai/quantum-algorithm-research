import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceReference
import Qatlib.Concepts.MonteCarloMean.FinDistBounds.PureStateTV
import Qatlib.Concepts.MixedFidelity.FidelityMetric.ChannelHelpers.RectangularPureDistance
import Qatlib.Foundations.PureStateMath.Qubit
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

/-!
# Actual fresh-device Born TV after a finite isometric readout

The terminal vectors below come from the actual raw three-dimensional query
matrices, arbitrary finite references, all retained flags, and common known
pure controls. Their physical normalization is obtained from the Euclidean
norm of the run. The bare function-space supremum norm is never used.

A final rectangular matrix with Gram one may append a finite readout register
and apply a common isometry before complete basis measurement. No desired
output Gram, probability, or TV bound is a hypothesis. This is not an arbitrary
CP-program purification compiler or a producer for every finite POVM.
-/

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceBornBound

open Matrix Qatlib
open FreshDeviceKernel FreshDevice FreshDeviceReference
open scoped BigOperators InnerProductSpace

/-- Frozen full readout contract: the actual raw3 run has complete terminal
Born TV at most the overlap-floor curve after any finite rectangular isometry.
The only readout assumption is its actual matrix identity `Aᴴ * A = 1`. -/
theorem actual_reference_run3_isometric_born_tv
    (R J : Type) [Fintype R] [DecidableEq R] [Fintype J] [DecidableEq J]
    (K : M3) (hK : K ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (theta phi : ℝ) (hc : 0 ≤ Real.cos (phi - theta))
    (control : ∀ n, Space R 3 n →ₗᵢ[ℂ] Space R 3 n)
    (initial : Space R 3 0) (hnorm : ‖initial‖ = 1) (T : ℕ)
    (A : Matrix J (FlagIndex (Fin 3 × R) T) ℂ) (hA : Aᴴ * A = 1) :
    (1 / 2 : ℝ) * ∑ z : J,
      |BornProb (A *ᵥ (queryRun (queryIso3 R K hK theta) control initial T).ofLp) z -
        BornProb (A *ᵥ (queryRun (queryIso3 R K hK phi) control initial T).ofLp) z| ≤
      Real.sqrt (1 - (overlapFloor (Real.cos (phi - theta)) T) ^ 2) := by
  have hx : ‖queryRun (queryIso3 R K hK theta) control initial T‖ = 1 := by
    rw [queryRun_norm, hnorm]
  have hy : ‖queryRun (queryIso3 R K hK phi) control initial T‖ = 1 := by
    rw [queryRun_norm, hnorm]
  have hborn := Qatlib.Concepts.MixedFidelity.FidelityMetric.InstrumentPureDistance.rectangular_born_tv_le_sqrt_fidelity A hA
    (queryRun (queryIso3 R K hK theta) control initial T)
    (queryRun (queryIso3 R K hK phi) control initial T) hx hy
  have hoverlap := actual_reference_run3_overlap R K hK theta phi hc control initial hnorm T
  have hsquare := (sq_le_sq₀
    (overlapFloor_nonneg (Real.cos (phi - theta)) T)
    (norm_nonneg (inner ℂ
      (queryRun (queryIso3 R K hK theta) control initial T)
      (queryRun (queryIso3 R K hK phi) control initial T)))).mpr hoverlap
  exact hborn.trans (Real.sqrt_le_sqrt (sub_le_sub_left hsquare 1))

/-- Complete basis measurement of every actual terminal flag/reference/data
coordinate is the identity-readout instance of the same full contract. -/
theorem actual_reference_run3_basis_born_tv
    (R : Type) [Fintype R] [DecidableEq R]
    (K : M3) (hK : K ∈ Matrix.unitaryGroup (Fin 3) ℂ)
    (theta phi : ℝ) (hc : 0 ≤ Real.cos (phi - theta))
    (control : ∀ n, Space R 3 n →ₗᵢ[ℂ] Space R 3 n)
    (initial : Space R 3 0) (hnorm : ‖initial‖ = 1) (T : ℕ) :
    (1 / 2 : ℝ) * ∑ z : FlagIndex (Fin 3 × R) T,
      |BornProb (queryRun (queryIso3 R K hK theta) control initial T).ofLp z -
        BornProb (queryRun (queryIso3 R K hK phi) control initial T).ofLp z| ≤
      Real.sqrt (1 - (overlapFloor (Real.cos (phi - theta)) T) ^ 2) := by
  have h := actual_reference_run3_isometric_born_tv R (FlagIndex (Fin 3 × R) T)
    K hK theta phi hc control initial hnorm T (1 : Matrix (FlagIndex (Fin 3 × R) T)
      (FlagIndex (Fin 3 × R) T) ℂ) (by simp)
  simpa only [Matrix.one_mulVec] using h

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDeviceBornBound
