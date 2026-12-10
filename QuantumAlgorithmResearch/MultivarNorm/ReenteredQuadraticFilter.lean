module

public import QuantumAlgorithmResearch.MultivarNorm.ReenteredQuadraticCertificate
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

/-! # Same original-query filter, with the weighted-corner response -/
namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix

/-- G44: all compatible original completions share the same numerical gates. -/
theorem reentered_quadratic_filter : ∀ (t : ℝ) (d u : ℂ),
  0 ≤ t → ‖u‖ ≤ 1 → t^2 + ‖d‖ ≤ 1 →
  ∃ D P : Matrix QuadraticWorkspace QuadraticWorkspace ℂ,
  ∀ (S : Type) [Fintype S] [DecidableEq S] (A : Bool → Matrix S S ℂ)
    (U : Matrix (QuadraticAux × S) (QuadraticAux × S) ℂ),
  U ∈ Matrix.unitaryGroup (QuadraticAux × S) ℂ →
  (Matrix.kronecker quadraticFrame (1 : Matrix S S ℂ))ᴴ * U *
    Matrix.kronecker quadraticFrame (1 : Matrix S S ℂ) = packingJointBlock quadraticF A →
  let cs := reenteredQuadraticWord (S := S) t u D P
  let E := quadraticExternal (S := S)
  let V := quadraticRaw U
  let Q := reenteredQuadraticTarget d (2*(t : ℂ)^2*u) A
  ProjectedUnitaryEncoding Q (evaluate V cs) E E ∧
  WellFormedAdjointCircuit cs ∧ adjointQueryCount cs = 5 ∧ adjointGateCount cs = 16 ∧
  Fintype.card QuadraticWorkspace = 64 ∧
  ∀ ψ : Qatlib.Foundations.PureStateMath.QState S,
    postselectionVector (evaluate V cs) E E ψ = Q *ᵥ ψ ∧
    postselectionProbability (evaluate V cs) E E ψ =
      ‖Qatlib.Concepts.BlockEncoding.Postselection.stateVector (Q *ᵥ ψ)‖ ^ 2 ∧
    postselectionOutput (evaluate V cs) E E ψ = Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement.ConditionalState (Q *ᵥ ψ) ∧
    (Qatlib.Foundations.PureStateMath.Normalized ψ → postselectionProbability (evaluate V cs) E E ψ ∈
      Set.Icc (0 : ℝ) 1) ∧
    (Q *ᵥ ψ = 0 → postselectionProbability (evaluate V cs) E E ψ = 0 ∧
      postselectionOutput (evaluate V cs) E E ψ = none) := by
  intro t d u ht hu hd
  obtain ⟨D,P,h⟩ := packing_memory_polynomial_filter (Fin 3) (Fin 3) Bool QuadraticAux
    (reenteredQuadraticA u) (reenteredQuadraticC t) d quadraticF
    (reenteredQuadraticH t u) (reenteredQuadraticPoly d (2*(t : ℂ)^2*u)) 2
    quadraticFrame quadraticFrame (reentered_recurrence t u) (reentered_truncation t u)
    (by simp [reenteredQuadraticPoly]) (reentered_coefficients t d u)
    quadratic_frame_isometry quadratic_frame_isometry (reentered_transfer_bound t d u ht hu hd)
  refine ⟨D,P,?_⟩
  intro S _ _ A U hU hspec
  obtain ⟨he,hw,hq,hg,_,hb⟩ := h S A U hU hspec
  refine ⟨?_,hw,hq,hg,by decide,?_⟩
  · rw [reentered_evaluation] at he
    exact he
  · intro ψ
    have hψ := hb ψ
    rw [reentered_evaluation] at hψ
    exact hψ

end QuantumAlgorithmResearch.MultivarNorm
