import QuantumAlgorithmResearch.MultivarNorm.QuadraticConsumer
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.BlockEncoding.Postselection
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BlockEncoding.Postselection.Encoding
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.BlockEncoding.Postselection

/-! Full frozen types and nonvacuous positive-degree original-query executions. -/
namespace Tests.MultivarNormQuadratic
open Matrix QuantumAlgorithmResearch.MultivarNorm

-- G36: all signals, tuples and compatible completions follow the same numerical gate choice.
example : ∃ D P : Matrix QuadraticWorkspace QuadraticWorkspace ℂ,
  ∀ (S : Type) [Fintype S] [DecidableEq S] (A : Bool → Matrix S S ℂ)
    (U : Matrix (QuadraticAux × S) (QuadraticAux × S) ℂ),
  U ∈ Matrix.unitaryGroup (QuadraticAux × S) ℂ →
  (Matrix.kronecker quadraticFrame (1 : Matrix S S ℂ))ᴴ * U *
    Matrix.kronecker quadraticFrame (1 : Matrix S S ℂ) = packingJointBlock quadraticF A →
  let cs := quadraticWord (S := S) D P
  let E := quadraticExternal (S := S)
  let V := quadraticRaw U
  ProjectedUnitaryEncoding (quadraticTarget A) (evaluate V cs) E E ∧
  WellFormedAdjointCircuit cs ∧ adjointQueryCount cs = 5 ∧ adjointGateCount cs = 16 ∧
  Fintype.card QuadraticWorkspace = 64 ∧
  ∀ ψ : Qatlib.Foundations.PureStateMath.QState S,
    postselectionVector (evaluate V cs) E E ψ = quadraticTarget A *ᵥ ψ ∧
    postselectionProbability (evaluate V cs) E E ψ =
      ‖Qatlib.Concepts.BlockEncoding.Postselection.stateVector (quadraticTarget A *ᵥ ψ)‖ ^ 2 ∧
    postselectionOutput (evaluate V cs) E E ψ =
      Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement.ConditionalState (quadraticTarget A *ᵥ ψ) ∧
    (Qatlib.Foundations.PureStateMath.Normalized ψ → postselectionProbability (evaluate V cs) E E ψ ∈
      Set.Icc (0 : ℝ) 1) ∧
    (quadraticTarget A *ᵥ ψ = 0 → postselectionProbability (evaluate V cs) E E ψ = 0 ∧
      postselectionOutput (evaluate V cs) E E ψ = none) := quadratic_polynomial_filter

-- G37: the source access exists and the same word has the claimed physical Born masses.
example : ∃ (D P : Matrix QuadraticWorkspace QuadraticWorkspace ℂ)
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
  postselectionProbability (evaluate V cs) E E (Pi.single 1 1) = 4225/65536 :=
  quadratic_actual_consumer

#print axioms QuantumAlgorithmResearch.MultivarNorm.quadratic_polynomial_filter
#print axioms QuantumAlgorithmResearch.MultivarNorm.quadratic_actual_consumer
#print axioms QuantumAlgorithmResearch.MultivarNorm.quadratic_raw_exists

-- This is not a constant or one-letter response in disguise.
example : quadraticH [false] ≠ 0 := by
  intro h
  have hc := congrArg (fun v : EuclideanSpace ℂ (Fin 3) => v 1) h
  norm_num [quadraticH] at hc
example : quadraticH [true] ≠ 0 := by
  intro h
  have hc := congrArg (fun v : EuclideanSpace ℂ (Fin 3) => v 2) h
  norm_num [quadraticH, Matrix.cons_val_two] at hc
example (w : List Bool) : quadraticH (false :: true :: w) = 0 :=
  quadratic_truncation _ (by simp)
example : quadraticPoly [false,true] ≠ quadraticPoly [true,false] := by
  have hxy : ([false,true] : List Bool) ≠ [] := by decide
  have hyx : ([true,false] : List Bool) ≠ [] := by decide
  norm_num [quadraticPoly, Finsupp.single_apply, hxy, hyx]

-- Swapping the ordered coefficients changes a concrete matrix entry.
example : quadraticTarget quadraticTuple 0 0 ≠ quadraticTarget quadraticTuple 1 1 := by
  rw [quadratic_target_tuple]
  norm_num

-- Empty signal spaces do not erase the executed query word's costs.
example : ∃ D P : Matrix QuadraticWorkspace QuadraticWorkspace ℂ,
    adjointQueryCount (quadraticWord (S := Fin 0) D P) = 5 ∧
    adjointGateCount (quadraticWord (S := Fin 0) D P) = 16 := by
  obtain ⟨D,P,h⟩ := quadratic_polynomial_filter
  have hs : (Matrix.kronecker quadraticFrame (1 : Matrix (Fin 0) (Fin 0) ℂ))ᴴ *
      (1 : Matrix (QuadraticAux × Fin 0) (QuadraticAux × Fin 0) ℂ) *
      Matrix.kronecker quadraticFrame (1 : Matrix (Fin 0) (Fin 0) ℂ) =
      packingJointBlock quadraticF (fun _ : Bool => (0 : Matrix (Fin 0) (Fin 0) ℂ)) := by
    ext ⟨i,s⟩ j
    exact Fin.elim0 s
  obtain ⟨_,_,hq,hg,_,_⟩ := h (Fin 0) (fun _ => 0) 1 (by simp) hs
  exact ⟨D,P,hq,hg⟩

-- The displayed test tuple is not realized by an identity selected block.
example : packingJointBlock quadraticF quadraticTuple ≠ 1 := by
  intro h
  have hc := congrArg (fun M : Matrix (QuadraticPort × Fin 2) (QuadraticPort × Fin 2) ℂ =>
    M (Sum.inl 0,0) (Sum.inl 0,0)) h
  norm_num [packingJointBlock, quadraticF, quadraticTuple] at hc

end Tests.MultivarNormQuadratic
