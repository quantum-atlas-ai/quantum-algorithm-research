module

public import QuantumAlgorithmResearch.MultivarNorm.QuadraticFilter
public import QuantumAlgorithmResearch.MultivarNorm.QuadraticRaw
public import Qatlib.Concepts.BlockEncoding.Postselection
public import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement

@[expose] public section

set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BlockEncoding.Postselection.Encoding
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.BlockEncoding.Postselection

/-! # Nonvacuous positive-degree execution with two distinct ordered-product outputs -/
namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix

/-- Different xy/yx coefficients give genuinely different diagonal responses. -/
theorem quadratic_target_tuple : quadraticTarget quadraticTuple =
    !![129/512,0; 0,65/256] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [quadraticTarget, quadraticTuple, Matrix.mul_apply, Fin.sum_univ_succ]

theorem quadratic_basis_zero :
    quadraticTarget quadraticTuple *ᵥ Pi.single 0 1 =
      (129/512 : ℂ) • Pi.single 0 1 := by
  rw [quadratic_target_tuple]
  ext i
  fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Pi.single_apply]

theorem quadratic_basis_one :
    quadraticTarget quadraticTuple *ᵥ Pi.single 1 1 =
      (65/256 : ℂ) • Pi.single 1 1 := by
  rw [quadratic_target_tuple]
  ext i
  fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Pi.single_apply]

/-- G37: the original raw oracle exists, and the same five-query word is actually consumed. -/
theorem quadratic_actual_consumer : ∃ (D P : Matrix QuadraticWorkspace QuadraticWorkspace ℂ)
    (U : Matrix (QuadraticAux × Fin 2) (QuadraticAux × Fin 2) ℂ),
  U ∈ Matrix.unitaryGroup (QuadraticAux × Fin 2) ℂ ∧
  (Matrix.kronecker quadraticFrame (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ * U *
    Matrix.kronecker quadraticFrame (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      packingJointBlock quadraticF quadraticTuple ∧
  quadraticTuple false * quadraticTuple true ≠ quadraticTuple true * quadraticTuple false ∧
  let cs := quadraticWord (S := Fin 2) D P
  let E := quadraticExternal (S := Fin 2)
  let V := quadraticRaw U
  ProjectedUnitaryEncoding (quadraticTarget quadraticTuple) (evaluate V cs) E E ∧
  WellFormedAdjointCircuit cs ∧ adjointQueryCount cs = 5 ∧ adjointGateCount cs = 16 ∧
  Fintype.card QuadraticWorkspace = 64 ∧
  postselectionVector (evaluate V cs) E E (Pi.single 0 1) =
    (129/512 : ℂ) • Pi.single 0 1 ∧
  postselectionProbability (evaluate V cs) E E (Pi.single 0 1) = 16641/262144 ∧
  postselectionOutput (evaluate V cs) E E (Pi.single 0 1) =
    Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement.ConditionalState ((129/512 : ℂ) • Pi.single 0 1) ∧
  postselectionVector (evaluate V cs) E E (Pi.single 1 1) =
    (65/256 : ℂ) • Pi.single 1 1 ∧
  postselectionProbability (evaluate V cs) E E (Pi.single 1 1) = 4225/65536 := by
  obtain ⟨D,P,h⟩ := quadratic_polynomial_filter
  obtain ⟨U,hU,hspec⟩ := quadratic_raw_exists
  obtain ⟨he,hw,hq,hg,hd,hb⟩ := h (Fin 2) quadraticTuple U hU hspec
  obtain ⟨hv0,hp0,ho0,_,_⟩ := hb (Pi.single 0 1)
  obtain ⟨hv1,hp1,_,_,_⟩ := hb (Pi.single 1 1)
  rw [quadratic_basis_zero] at hv0 hp0 ho0
  rw [quadratic_basis_one] at hv1 hp1
  refine ⟨D,P,U,hU,hspec,quadratic_tuple_noncommuting,he,hw,hq,hg,hd,hv0,?_,ho0,hv1,?_⟩
  · rw [hp0]
    norm_num [Qatlib.Concepts.BlockEncoding.Postselection.stateVector, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_succ, Pi.single_apply]
  · rw [hp1]
    norm_num [Qatlib.Concepts.BlockEncoding.Postselection.stateVector, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_succ, Pi.single_apply]

end QuantumAlgorithmResearch.MultivarNorm
