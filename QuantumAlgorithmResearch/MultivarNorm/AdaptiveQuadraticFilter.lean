module

public import QuantumAlgorithmResearch.MultivarNorm.AdaptiveQuadraticCertificate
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

/-! # The variable certificate produces the same original-query filter model -/
namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix

/-- G41: direct operator-norm certification, followed by the original G35 construction. -/
theorem adaptive_quadratic_filter : ∀ (t d u v : ℚ), adaptiveQuadraticCheck t d u v = true →
  ∃ D P : Matrix QuadraticWorkspace QuadraticWorkspace ℂ,
  ∀ (S : Type) [Fintype S] [DecidableEq S] (A : Bool → Matrix S S ℂ)
    (U : Matrix (QuadraticAux × S) (QuadraticAux × S) ℂ),
  U ∈ Matrix.unitaryGroup (QuadraticAux × S) ℂ →
  (Matrix.kronecker quadraticFrame (1 : Matrix S S ℂ))ᴴ * U *
    Matrix.kronecker quadraticFrame (1 : Matrix S S ℂ) = packingJointBlock quadraticF A →
  let cs := adaptiveQuadraticWord (S := S) t u v D P
  let E := quadraticExternal (S := S)
  let V := quadraticRaw U
  let Q := quadraticFamilyTarget d (t^2*v) (2*t^2*u) A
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
  intro t d u v hcheck
  obtain ⟨D,P,h⟩ := packing_memory_polynomial_filter (Fin 3) (Fin 3) Bool QuadraticAux
    (adaptiveQuadraticA u v) (adaptiveQuadraticC t) (d : ℂ) quadraticF
    (adaptiveQuadraticH t u v) (quadraticFamilyPoly d (t^2*v) (2*t^2*u)) 2
    quadraticFrame quadraticFrame (adaptive_quadratic_recurrence t u v)
    (adaptive_quadratic_truncation t u v)
    (by simp [quadraticFamilyPoly]) (adaptive_quadratic_coefficients t d u v)
    quadratic_frame_isometry quadratic_frame_isometry
    (adaptive_quadratic_transfer_bound t d u v hcheck)
  refine ⟨D,P,?_⟩
  intro S _ _ A U hU hspec
  obtain ⟨he,hw,hq,hg,_,hb⟩ := h S A U hU hspec
  refine ⟨?_,hw,hq,hg,by decide,?_⟩
  · rw [quadratic_family_evaluation] at he
    exact he
  · intro ψ
    have hψ := hb ψ
    rw [quadratic_family_evaluation] at hψ
    exact hψ

end QuantumAlgorithmResearch.MultivarNorm
