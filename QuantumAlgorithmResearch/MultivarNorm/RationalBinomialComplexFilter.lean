module

public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialComplexCheck
public import QuantumAlgorithmResearch.MultivarNorm.ReenteredQuadraticFilter
public import QuantumAlgorithmResearch.MultivarNorm.QuadraticBinomialCertificate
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

/-! # Executable Gaussian-rational certificates consume the unchanged original oracle -/
namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix

/-- G49: relative norm enclosures and exact coefficient correction yield the actual filter. -/
theorem rational_binomial_complex_filter : ∀ (d z : ℚ × ℚ) (τ : ℚ), 0 < τ →
  0 < rationalBinomialComplexSize d + rationalBinomialComplexSize z →
  let β := rationalBinomialComplexScale d z τ
  let B := quadraticBinomialScale (rationalBinomialComplex d) (rationalBinomialComplex z)
  0 < β ∧ B ≤ (β : ℝ) ∧ (β : ℝ) ≤ (1+(τ : ℝ))*B ∧
  rationalBinomialComplexCheck d z τ = true ∧
  ∃ D P : Matrix QuadraticWorkspace QuadraticWorkspace ℂ,
  ∀ (S : Type) [Fintype S] [DecidableEq S] (A : Bool → Matrix S S ℂ)
    (U : Matrix (QuadraticAux × S) (QuadraticAux × S) ℂ),
  U ∈ Matrix.unitaryGroup (QuadraticAux × S) ℂ →
  (Matrix.kronecker quadraticFrame (1 : Matrix S S ℂ))ᴴ * U *
    Matrix.kronecker quadraticFrame (1 : Matrix S S ℂ) = packingJointBlock quadraticF A →
  let cs := rationalBinomialComplexWord (S := S) d z τ D P
  let E := quadraticExternal (S := S)
  let V := quadraticRaw U
  let Q := (β : ℂ)⁻¹ • reenteredQuadraticTarget
    (rationalBinomialComplex d) (rationalBinomialComplex z) A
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
  intro d z τ hτ hc
  obtain ⟨hβ,hlo,hhi⟩ := rational_binomial_complex_scale_bounds d z τ hτ hc
  have hcheck := rational_binomial_complex_check d z τ hτ hc
  obtain ⟨_,ht,hu,hd,he⟩ := rational_binomial_complex_parameters d z τ hτ hc
  let β := rationalBinomialComplexScale d z τ
  let t := rationalBinomialComplexAmplitude d z τ
  let u := rationalBinomialComplex (rationalBinomialComplexInternal d z τ)
  have ht' : (0 : ℝ) ≤ t := by exact_mod_cast ht
  obtain ⟨D,P,h⟩ := reentered_quadratic_filter (t : ℝ)
    (rationalBinomialComplex d / (β : ℂ)) u ht' hu hd
  refine ⟨hβ,hlo,hhi,hcheck,D,P,?_⟩
  intro S _ _ A U hU hspec
  have htcast : ((t : ℝ) : ℂ) = (t : ℂ) := by norm_cast
  have htarget : reenteredQuadraticTarget (rationalBinomialComplex d / (β : ℂ))
      (2*((t : ℝ) : ℂ)^2*u) A =
      (β : ℂ)⁻¹ • reenteredQuadraticTarget (rationalBinomialComplex d)
        (rationalBinomialComplex z) A := by
    rw [htcast, he]
    exact reentered_target_div _ _ _ A
  have hs := h S A U hU hspec
  dsimp only at hs ⊢
  simpa only [htarget, rationalBinomialComplexWord, β, t, u] using hs

end QuantumAlgorithmResearch.MultivarNorm
