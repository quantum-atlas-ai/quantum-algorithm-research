module

public import QuantumAlgorithmResearch.MultivarNorm.QuadraticFamilyCertificate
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

/-! # From rational coefficients and an executable guard to a same-oracle filter -/
namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix

/-- G38: the input checker generates the complete finite certificate used by the word. -/
theorem quadratic_family_filter : ∀ (d xy yx : ℚ), quadraticCertificateCheck d xy yx = true →
  ∃ D P : Matrix QuadraticWorkspace QuadraticWorkspace ℂ,
  ∀ (S : Type) [Fintype S] [DecidableEq S] (A : Bool → Matrix S S ℂ)
    (U : Matrix (QuadraticAux × S) (QuadraticAux × S) ℂ),
  U ∈ Matrix.unitaryGroup (QuadraticAux × S) ℂ →
  (Matrix.kronecker quadraticFrame (1 : Matrix S S ℂ))ᴴ * U *
    Matrix.kronecker quadraticFrame (1 : Matrix S S ℂ) = packingJointBlock quadraticF A →
  let cs := quadraticFamilyWord (S := S) xy yx D P
  let E := quadraticExternal (S := S)
  let V := quadraticRaw U
  ProjectedUnitaryEncoding (quadraticFamilyTarget d xy yx A) (evaluate V cs) E E ∧
  WellFormedAdjointCircuit cs ∧ adjointQueryCount cs = 5 ∧ adjointGateCount cs = 16 ∧
  Fintype.card QuadraticWorkspace = 64 ∧
  ∀ ψ : Qatlib.Foundations.PureStateMath.QState S,
    postselectionVector (evaluate V cs) E E ψ = quadraticFamilyTarget d xy yx A *ᵥ ψ ∧
    postselectionProbability (evaluate V cs) E E ψ =
      ‖Qatlib.Concepts.BlockEncoding.Postselection.stateVector (quadraticFamilyTarget d xy yx A *ᵥ ψ)‖ ^ 2 ∧
    postselectionOutput (evaluate V cs) E E ψ =
      Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement.ConditionalState (quadraticFamilyTarget d xy yx A *ᵥ ψ) ∧
    (Qatlib.Foundations.PureStateMath.Normalized ψ → postselectionProbability (evaluate V cs) E E ψ ∈
      Set.Icc (0 : ℝ) 1) ∧
    (quadraticFamilyTarget d xy yx A *ᵥ ψ = 0 →
      postselectionProbability (evaluate V cs) E E ψ = 0 ∧
      postselectionOutput (evaluate V cs) E E ψ = none) := by
  intro d xy yx hcheck
  obtain ⟨D,P,h⟩ := packing_memory_polynomial_filter (Fin 3) (Fin 3) Bool QuadraticAux
    (quadraticFamilyA xy yx) quadraticC (d : ℂ) quadraticF (quadraticFamilyH xy yx)
    (quadraticFamilyPoly d xy yx) 2 quadraticFrame quadraticFrame
    (quadratic_family_recurrence xy yx) (quadratic_family_truncation xy yx)
    (by simp [quadraticFamilyPoly]) (quadratic_family_coefficients d xy yx)
    quadratic_frame_isometry quadratic_frame_isometry (quadratic_family_transfer_bound d xy yx hcheck)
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
