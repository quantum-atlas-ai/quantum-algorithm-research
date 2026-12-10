module

public import QuantumAlgorithmResearch.MultivarNorm.QuadraticBinomialCertificate
public import QuantumAlgorithmResearch.MultivarNorm.ReenteredQuadraticFilter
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

/-! # Exact ideal normalization of the constant-plus-xy family -/
namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix

/-- G45: generated numerical data precede all signals and compatible raw completions. -/
theorem quadratic_binomial_filter : ∀ (d z : ℂ), 0 < quadraticBinomialScale d z →
  ∃ D P : Matrix QuadraticWorkspace QuadraticWorkspace ℂ,
  ∀ (S : Type) [Fintype S] [DecidableEq S] (A : Bool → Matrix S S ℂ)
    (U : Matrix (QuadraticAux × S) (QuadraticAux × S) ℂ),
  U ∈ Matrix.unitaryGroup (QuadraticAux × S) ℂ →
  (Matrix.kronecker quadraticFrame (1 : Matrix S S ℂ))ᴴ * U *
    Matrix.kronecker quadraticFrame (1 : Matrix S S ℂ) = packingJointBlock quadraticF A →
  let cs := quadraticBinomialWord (S := S) d z D P
  let E := quadraticExternal (S := S)
  let V := quadraticRaw U
  let Q := (quadraticBinomialScale d z : ℂ)⁻¹ • reenteredQuadraticTarget d z A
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
  intro d z hB
  obtain ⟨D,P,h⟩ := reentered_quadratic_filter (quadraticBinomialAmplitude d z)
    (d / (quadraticBinomialScale d z : ℂ)) (quadraticBinomialPhase z)
    (Real.sqrt_nonneg _) (quadratic_binomial_phase_bound z) (quadratic_binomial_guard d z hB)
  refine ⟨D,P,?_⟩
  intro S _ _ A U hU hs
  obtain ⟨he,hw,hq,hg,hdim,hb⟩ := h S A U hU hs
  have htarget : reenteredQuadraticTarget (d / (quadraticBinomialScale d z : ℂ))
      (2*(quadraticBinomialAmplitude d z : ℂ)^2*quadraticBinomialPhase z) A =
      (quadraticBinomialScale d z : ℂ)⁻¹ • reenteredQuadraticTarget d z A := by
    rw [quadratic_binomial_coefficient d z hB, reentered_target_div]
  refine ⟨?_,hw,hq,hg,hdim,?_⟩
  · simpa only [htarget, quadraticBinomialWord] using he
  · intro ψ
    simpa only [htarget, quadraticBinomialWord] using hb ψ

end QuantumAlgorithmResearch.MultivarNorm
