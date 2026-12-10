/-
Copyright (c) 2026 Quantum Atlas Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quantum Atlas Contributors
-/

import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# A two-query restricted M-QSP corner certificate

This round-1 module records an exact narrow sufficient input for the restricted
single-ancilla M-QSP model.  The signal is
`A(z) = ((z+z⁻¹)/2 (z-z⁻¹)/2; (z-z⁻¹)/2 (z+z⁻¹)/2)` and processing gates are
diagonal Z rotations.  The supplied P has a full-rank corner coefficient table,
hence is not a product of a univariate Laurent polynomial in `z₁` by one in `z₂`.
The explicit complement and the signal order/phases are the theorem below.

This is a partial certificate, not a characterization of P-only completion and
not a stability theorem.
-/

namespace QuantumAlgorithmResearch.RestrictedMQSPCompletion

open Complex Matrix

set_option autoImplicit false

/-- A diagonal Z-processing gate represented by a unit complex scalar. -/
noncomputable def phaseGate (u : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![u, 0; 0, u⁻¹]

/-- A diagonal gate with independently supplied diagonal entries. -/
noncomputable def diagonalGate (u v : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![u, 0; 0, v]

/-- The restricted M-QSP signal corresponding to `exp(iθX)` in Laurent form. -/
noncomputable def signalGate (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(z + z⁻¹) / 2, (z - z⁻¹) / 2;
     (z - z⁻¹) / 2, (z + z⁻¹) / 2]

/-- The algebraic value `exp(iπ/4) = (1+i)/√2`. -/
noncomputable def cornerPhaseUnit : ℂ :=
  ((Real.sqrt 2 : ℂ) / 2) * (1 + Complex.I)

/-- The complex conjugate of `cornerPhaseUnit`. -/
noncomputable def cornerPhaseConj : ℂ :=
  ((Real.sqrt 2 : ℂ) / 2) * (1 - Complex.I)

/-- The algebraic phase used above is exactly the middle `Z` rotation angle. -/
theorem cornerPhaseUnit_eq_exp_pi_div_four :
    cornerPhaseUnit = Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) := by
  rw [cornerPhaseUnit, Complex.exp_ofReal_mul_I,
    Real.cos_pi_div_four, Real.sin_pi_div_four]
  push_cast
  ring

/-- Signal order `(1,2)`, phases `0, π/4, 0`, represented algebraically. -/
noncomputable def cornerCircuit (z₁ z₂ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  diagonalGate 1 1 * signalGate z₁ *
    diagonalGate cornerPhaseUnit cornerPhaseConj *
    signalGate z₂ * diagonalGate 1 1

/-- The P-only corner input checked by this module. -/
noncomputable def cornerP (z₁ z₂ : ℂ) : ℂ :=
  (z₁ * z₂ + Complex.I * (z₁ * z₂⁻¹ + z₁⁻¹ * z₂) + z₁⁻¹ * z₂⁻¹) /
    (2 * Real.sqrt 2)

/-- The explicit complementary polynomial for `cornerP`. -/
noncomputable def cornerQ (z₁ z₂ : ℂ) : ℂ :=
  (z₁ * z₂ - Complex.I * z₁ * z₂⁻¹ + Complex.I * z₁⁻¹ * z₂ - z₁⁻¹ * z₂⁻¹) /
    (2 * Real.sqrt 2)

/-- The corner input is actually implemented by the restricted two-query
circuit; this is stronger than a torus norm identity. -/
theorem cornerCircuit_top_row (z₁ z₂ : ℂ) (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) :
    cornerCircuit z₁ z₂ 0 0 = cornerP z₁ z₂ ∧
      cornerCircuit z₁ z₂ 0 1 = cornerQ z₁ z₂ := by
  have hsqrt : ((Real.sqrt 2 : ℂ) ^ 2) = 2 := by
    rw [pow_two, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  constructor
  · simp [cornerCircuit, cornerP, cornerPhaseUnit, cornerPhaseConj,
      diagonalGate, signalGate, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply]
    field_simp
    rw [hsqrt]
    ring
  · simp [cornerCircuit, cornerQ, cornerPhaseUnit, cornerPhaseConj,
      diagonalGate, signalGate, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply]
    field_simp
    rw [hsqrt]
    ring

end QuantumAlgorithmResearch.RestrictedMQSPCompletion
