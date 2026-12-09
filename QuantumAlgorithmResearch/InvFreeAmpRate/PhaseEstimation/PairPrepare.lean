/-
Copyright (c) 2026 Quantum Atlas Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quantum Atlas Contributors
-/

import Qatlib.Concepts.BlockEncoding.EncodingCore.PrepareUnitary
import Qatlib.Concepts.AmplitudeCore.InvFreePhase.Qubitization
set_option warningAsError false
open Qatlib.Concepts.AmplitudeCore.InvFreePhase Qatlib.Concepts.BlockEncoding Qatlib.Concepts.BlockEncoding.Encoding Qatlib.Concepts.BlockEncoding.EncodingCore Qatlib.Concepts.BlockEncoding.LCU Qatlib.Concepts.BlockEncoding.LinearCombination Qatlib.Concepts.BlockEncoding.StateBlockEncoding Qatlib.Foundations.InstrumentCore.Measurement Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement Qatlib.Foundations.PureStateMath Qatlib.Foundations.PureStateMath.Reflection

open Qatlib.Foundations.PureStateMath.Reflection

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.BlockEncoding.EncodingCore

set_option autoImplicit false
open Qatlib.Concepts.Execution.WorkspaceCP

namespace QuantumAlgorithmResearch.InvFreeAmpRate.PhaseEstimation
open Matrix
open scoped Matrix.Norms.L2Operator
variable {J : Type*} [Fintype J] [DecidableEq J]

/-- Shows that `complexPrepare` negates a basis vector at a zero coordinate distinct from its
preparation index. -/
theorem complexPrepare_zero_column (v : J → ℂ) (m p : J)
    (hpm : p ≠ m) (hvp : v p = 0) :
    complexPrepare v m *ᵥ Ket p = -Ket p := by
  have haxis : preparationAxis (fun j => ‖v j‖) m p = 0 := by
    simp [preparationAxis, hpm, hvp]
  funext j
  by_cases hj : j = p
  · subst j
    simp [complexPrepare, nonnegativePrepare, ReflectionAbout, rangeProjector,
      Matrix.mulVec, dotProduct, Ket, Matrix.mul_apply,
      Matrix.diagonal_apply, haxis, hvp, coefficientPhase]
  · simp [complexPrepare, nonnegativePrepare, ReflectionAbout, rangeProjector,
      Matrix.mulVec, dotProduct, Ket, Matrix.mul_apply, Matrix.one_apply,
      Matrix.diagonal_apply, haxis, coefficientPhase, hj]

noncomputable def pairSign (p : J) : Matrix J J ℂ :=
  Matrix.diagonal (fun j => if j = p then -1 else 1)

/-- Shows that the single-coordinate sign gate `pairSign` is unitary. -/
theorem pairSign_unitary (p : J) : pairSign p ∈ Matrix.unitaryGroup J ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
    pairSign, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
    ← Matrix.diagonal_one]
  congr 1
  funext j
  split_ifs with h <;> simp [h]

/-- Shows that `pairSign` negates the basis vector at its selected coordinate. -/
@[simp] theorem pairSign_self (p : J) : pairSign p *ᵥ Ket p = -Ket p := by
  funext j
  by_cases hj : j = p <;> simp [pairSign, Matrix.mulVec_diagonal, Ket, hj]

/-- Shows that `pairSign` fixes basis vectors at other coordinates. -/
theorem pairSign_other (p m : J) (hpm : p ≠ m) : pairSign p *ᵥ Ket m = Ket m := by
  funext j
  by_cases hj : j = m
  · subst j; simp [pairSign, Matrix.mulVec_diagonal, Ket, Ne.symm hpm]
  · simp [pairSign, Matrix.mulVec_diagonal, Ket, hj]

noncomputable def pairPrepare (v w : J → ℂ) (p m : J) : Matrix J J ℂ :=
  let W := complexPrepare v p
  W * complexPrepare (W.conjTranspose *ᵥ w) m * pairSign p

/-- Shows that `pairPrepare` is unitary for normalized input vectors. -/
theorem pairPrepare_unitary (v w : J → ℂ) (p m : J)
    (hv : Normalized v) (hw : Normalized w) :
    pairPrepare v w p m ∈ Matrix.unitaryGroup J ℂ := by
  have hW := complexPrepare_unitary v p hv
  have hu := normalized_applyGate (adjoint_unitary hW) hw
  exact (Matrix.unitaryGroup J ℂ).mul_mem
    ((Matrix.unitaryGroup J ℂ).mul_mem hW (complexPrepare_unitary _ m hu))
    (pairSign_unitary p)

/-- Shows that the transformed second vector has zero preparation coordinate when the two
vectors are orthogonal. -/
theorem pairPrepare_orthogonal_coordinate (v w : J → ℂ) (p : J)
    (hvw : Inner v w = 0) : (complexPrepare v p).conjTranspose.mulVec w p = 0 := by
  have h := inner_mulVec_left (complexPrepare v p) (Ket p) w
  rw [complexPrepare_mulVec_ket, hvw] at h
  simpa [Qatlib.Foundations.PureStateMath.Inner, dotProduct, Ket] using h.symm

/-- Shows that `pairPrepare` maps the two designated basis vectors to the given orthogonal
vectors under the stated normalization assumption. -/
theorem pairPrepare_columns (v w : J → ℂ) (p m : J) (hpm : p ≠ m)
    (hv : Normalized v) (hvw : Inner v w = 0) :
    pairPrepare v w p m *ᵥ Ket p = v ∧ pairPrepare v w p m *ᵥ Ket m = w := by
  have hW := complexPrepare_unitary v p hv
  have hWW : complexPrepare v p * (complexPrepare v p).conjTranspose = 1 :=
    Matrix.mem_unitaryGroup_iff.mp hW
  have hz := pairPrepare_orthogonal_coordinate v w p hvw
  constructor
  · simp only [pairPrepare, ← Matrix.mulVec_mulVec, pairSign_self,
      Matrix.mulVec_neg, complexPrepare_zero_column _ m p hpm hz, neg_neg,
      complexPrepare_mulVec_ket]
  · simp only [pairPrepare, ← Matrix.mulVec_mulVec, pairSign_other p m hpm,
      complexPrepare_mulVec_ket]
    rw [Matrix.mulVec_mulVec, hWW, Matrix.one_mulVec]

end QuantumAlgorithmResearch.InvFreeAmpRate.PhaseEstimation
