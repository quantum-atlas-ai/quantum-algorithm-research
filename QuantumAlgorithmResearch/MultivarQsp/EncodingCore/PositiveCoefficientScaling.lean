/-
Copyright (c) 2026 Quantum Atlas Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quantum Atlas Contributors
-/

import Qatlib.Concepts.BlockEncoding.EncodingCore.PrepareUnitary
set_option warningAsError false
open Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection

set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.MultivarQsp.EncodingCore
open Matrix

/-- Scaling all coefficients by a positive real scales their total mass by the same factor. -/
theorem coefficientMass_positive_scale {J : Type} [Fintype J]
    (c : J → ℂ) (u : ℝ) (hu : 0 < u) :
    coefficientMass (fun j => (u : ℂ) * c j) = u * coefficientMass c := by
  simp only [coefficientMass, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hu.le, Finset.mul_sum]

/-- Positive real scaling leaves the phase of a complex coefficient unchanged. -/
theorem coefficientPhase_positive_scale (z : ℂ) (u : ℝ) (hu : 0 < u) :
    coefficientPhase ((u : ℂ) * z) = coefficientPhase z := by
  have huC : (u : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
  by_cases hz : z = 0
  · simp [hz]
  have hp : (u : ℂ) * z ≠ 0 := mul_ne_zero huC hz
  simp only [coefficientPhase, if_neg hp, if_neg hz, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg hu.le, Complex.ofReal_mul]
  exact mul_div_mul_left z (‖z‖ : ℂ) huC

/-- Positive real scaling of all coefficients leaves the coefficient preparation matrix
unchanged. -/
theorem coefficientPrepare_positive_scale {J : Type} [Fintype J] [DecidableEq J]
    (c : J → ℂ) (j₀ : J) (u : ℝ) (hu : 0 < u) :
    coefficientPrepare (fun j => (u : ℂ) * c j) j₀ = coefficientPrepare c j₀ := by
  unfold coefficientPrepare
  congr 1
  funext j
  rw [coefficientMass_positive_scale c u hu, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hu.le, mul_div_mul_left _ _ hu.ne']

/-- Positive real scaling scales coefficient mass and preserves the preparation, phase-absorbed
gates, and LCU unitary. -/
theorem coefficient_lcu_positive_scale :
    ∀ (J I : Type) [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]
      (c : J → ℂ) (U : J → Matrix I I ℂ) (j₀ : J) (u : ℝ),
      0 < u →
      let scaled := fun j => (u : ℂ) * c j
      coefficientMass scaled = u * coefficientMass c ∧
      coefficientPrepare scaled j₀ = coefficientPrepare c j₀ ∧
      phaseAbsorbed scaled U = phaseAbsorbed c U ∧
      coefficientLCUUnitary scaled U j₀ = coefficientLCUUnitary c U j₀ := by
  intro J I _ _ _ _ c U j₀ u hu
  (try dsimp only)
  have hp := coefficientPrepare_positive_scale c j₀ u hu
  have hs : phaseAbsorbed (fun j => (u : ℂ) * c j) U = phaseAbsorbed c U := by
    funext j
    simp only [phaseAbsorbed, coefficientPhase_positive_scale _ u hu]
  refine ⟨coefficientMass_positive_scale c u hu, hp, hs, ?_⟩
  simp only [coefficientLCUUnitary, hp, hs]

end QuantumAlgorithmResearch.MultivarQsp.EncodingCore
