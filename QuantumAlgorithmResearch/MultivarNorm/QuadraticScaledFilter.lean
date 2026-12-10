module

public import QuantumAlgorithmResearch.MultivarNorm.QuadraticScaling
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

/-! # An explicit sufficient normalization for every rational three-term quadratic -/
namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix

/-- G39: arbitrary rational coefficients, generated certificate and the actual original-query word. -/
theorem quadratic_scaled_filter : ∀ (d xy yx : ℚ),
  let β := quadraticScale d xy yx
  0 < β ∧ quadraticCertificateCheck (d/β) (xy/β) (yx/β) = true ∧
  ∃ D P : Matrix QuadraticWorkspace QuadraticWorkspace ℂ,
  ∀ (S : Type) [Fintype S] [DecidableEq S] (A : Bool → Matrix S S ℂ)
    (U : Matrix (QuadraticAux × S) (QuadraticAux × S) ℂ),
  U ∈ Matrix.unitaryGroup (QuadraticAux × S) ℂ →
  (Matrix.kronecker quadraticFrame (1 : Matrix S S ℂ))ᴴ * U *
    Matrix.kronecker quadraticFrame (1 : Matrix S S ℂ) = packingJointBlock quadraticF A →
  let cs := quadraticFamilyWord (S := S) (xy/β) (yx/β) D P
  let E := quadraticExternal (S := S)
  let V := quadraticRaw U
  let Q := (β : ℂ)⁻¹ • quadraticFamilyTarget d xy yx A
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
  intro d xy yx
  let β := quadraticScale d xy yx
  have hcheck := quadratic_scaled_check d xy yx
  obtain ⟨D,P,h⟩ := quadratic_family_filter (d/β) (xy/β) (yx/β) hcheck
  refine ⟨quadratic_scale_pos d xy yx,hcheck,D,P,?_⟩
  intro S _ _ A U hU hspec
  obtain ⟨he,hw,hq,hg,hd,hb⟩ := h S A U hU hspec
  refine ⟨?_,hw,hq,hg,hd,?_⟩
  · simpa only [quadratic_family_target_scale] using he
  · intro ψ
    simpa only [quadratic_family_target_scale] using hb ψ

end QuantumAlgorithmResearch.MultivarNorm
