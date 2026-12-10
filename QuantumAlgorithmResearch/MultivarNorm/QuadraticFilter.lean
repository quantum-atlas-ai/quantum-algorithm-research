module

public import QuantumAlgorithmResearch.MultivarNorm.QuadraticCertificate
public import QuantumAlgorithmResearch.MultivarNorm.JointMemoryFilter
public import Qatlib.Foundations.PureStateMath.Qubit
public import Qatlib.Concepts.BlockEncoding.Postselection
public import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement

@[expose] public section

set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BlockEncoding.Postselection.Encoding
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.BlockEncoding.Postselection

/-! # An actual original-query filter from the explicit rational quadratic data -/
namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix

/-- G36: no realization, response, norm certificate or saved bank is an input. -/
theorem quadratic_polynomial_filter : ∃ D P : Matrix QuadraticWorkspace QuadraticWorkspace ℂ,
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
      postselectionOutput (evaluate V cs) E E ψ = none) := by
  obtain ⟨D,P,h⟩ := packing_memory_polynomial_filter (Fin 3) (Fin 3) Bool QuadraticAux
    quadraticA quadraticC (1/4) quadraticF quadraticH quadraticPoly 2
    quadraticFrame quadraticFrame quadratic_recurrence quadratic_truncation
    (by simp [quadraticPoly]) quadratic_coefficients
    quadratic_frame_isometry quadratic_frame_isometry quadratic_transfer_bound
  refine ⟨D,P,?_⟩
  intro S _ _ A U hU hspec
  obtain ⟨he,hw,hq,hg,_,hb⟩ := h S A U hU hspec
  refine ⟨?_,hw,hq,hg,by decide,?_⟩
  · rw [quadratic_evaluation] at he
    exact he
  · intro ψ
    have hψ := hb ψ
    rw [quadratic_evaluation] at hψ
    exact hψ

end QuantumAlgorithmResearch.MultivarNorm
