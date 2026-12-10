module

public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialComplexFilter
public import Qatlib.Concepts.MatrixAccess.RitzPipeline.KnownGatePerturbation
public import Qatlib.Foundations.PureStateMath.Qubit
public import Qatlib.Concepts.BlockEncoding.Basic
public import Qatlib.Concepts.BlockEncoding.Postselection
public import Qatlib.Concepts.MatrixAccess.RitzPipeline.KnownGateApproximationData

@[expose] public section

open Qatlib.Concepts.MatrixAccess.RitzPipeline
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BlockEncoding.Postselection.Encoding
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.BlockEncoding
open Qatlib.Concepts.BlockEncoding.Postselection

/-! # Finite numerical gate accuracy for the actual generated binomial word

This is a conditional approximation theorem, not an elementary-gate compiler.
In a kernel, only a quadratic leakage bound survives; exact `none` need not.
-/
namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix

open scoped Matrix.Norms.L2Operator

/-- G70: known-gate approximation preserves queries and bounds the actual Born branch. -/
theorem rational_binomial_gate_accuracy : ∀ (d z : ℚ × ℚ) (τ : ℚ), 0 < τ →
  0 < rationalBinomialComplexSize d + rationalBinomialComplexSize z →
  ∃ D P : Matrix QuadraticWorkspace QuadraticWorkspace ℂ,
  ∀ (S : Type) [Fintype S] [DecidableEq S] (η : ℝ)
    (f : Matrix (QuadraticWorkspace × S) (QuadraticWorkspace × S) ℂ →
      Matrix (QuadraticWorkspace × S) (QuadraticWorkspace × S) ℂ),
  0 ≤ η →
  let cs := rationalBinomialComplexWord (S := S) d z τ D P
  KnownGateApproximation cs f η →
  ∀ (A : Bool → Matrix S S ℂ) (U : Matrix (QuadraticAux × S) (QuadraticAux × S) ℂ),
  U ∈ Matrix.unitaryGroup (QuadraticAux × S) ℂ →
  (Matrix.kronecker quadraticFrame (1 : Matrix S S ℂ))ᴴ * U *
    Matrix.kronecker quadraticFrame (1 : Matrix S S ℂ) = packingJointBlock quadraticF A →
  let ds := replaceKnownGates f cs
  let W := evaluate (quadraticRaw U) ds
  let E := quadraticExternal (S := S)
  let Q := (rationalBinomialComplexScale d z τ : ℂ)⁻¹ •
    reenteredQuadraticTarget (rationalBinomialComplex d) (rationalBinomialComplex z) A
  WellFormedAdjointCircuit ds ∧ adjointQueryCount ds = 5 ∧ adjointGateCount ds = 16 ∧
  BlockEncoding Q W E E 1 (16*η) ∧
  ∀ ψ : Qatlib.Foundations.PureStateMath.QState S, Qatlib.Foundations.PureStateMath.Normalized ψ →
    ‖stateVector (postselectionVector W E E ψ) - stateVector (Q *ᵥ ψ)‖ ≤ 16*η ∧
    |postselectionProbability W E E ψ - ‖stateVector (Q *ᵥ ψ)‖^2| ≤
      (16*η)*(2*‖stateVector (Q *ᵥ ψ)‖+16*η) ∧
    (Q *ᵥ ψ = 0 → postselectionProbability W E E ψ ≤ (16*η)^2) ∧
    (16*η < ‖stateVector (Q *ᵥ ψ)‖ →
      0 < postselectionProbability W E E ψ ∧
      ∃ φ : Qatlib.Foundations.PureStateMath.QState S, postselectionOutput W E E ψ = some φ ∧
        IsNormalizedApplication Q ψ φ (2*(16*η)/‖stateVector (Q *ᵥ ψ)‖)) := by
  intro d z τ hτ hc
  obtain ⟨_,_,_,_,D,P,h⟩ := rational_binomial_complex_filter d z τ hτ hc
  refine ⟨D,P,?_⟩
  intro S _ _ η f hη
  dsimp only
  intro hf A U hU hspec
  obtain ⟨he,hw,hq,hg,_,_⟩ := h S A U hU hspec
  let cs := rationalBinomialComplexWord (S := S) d z τ D P
  let ds := replaceKnownGates f cs
  let E := quadraticExternal (S := S)
  let Q := (rationalBinomialComplexScale d z τ : ℂ)⁻¹ •
    reenteredQuadraticTarget (rationalBinomialComplex d) (rationalBinomialComplex z) A
  have hraw : quadraticRaw U ∈ Matrix.unitaryGroup (QuadraticWorkspace × S) ℂ :=
    oneQuerySignalRaw_unitary (packing_memory_raw_unitary hU)
  have hnew : WellFormedAdjointCircuit ds := replaceKnownGates_wellFormed cs f η hf
  have hb : BlockEncoding Q (evaluate (quadraticRaw U) ds) E E 1 (16*η) := by
    have hh := known_gate_block_encoding cs f η (quadraticRaw U) hw hraw hf hη he
    simpa only [cs, hg, Nat.cast_ofNat] using hh
  refine ⟨hnew,?_,?_,hb,?_⟩
  · simpa only [replaceKnownGates_queryCount] using hq
  · simpa only [replaceKnownGates_gateCount] using hg
  · intro ψ hψ
    have hp := (Qatlib.Concepts.BlockEncoding.Postselection.Encoding.BlockEncoding.postselection_probability_error hb) hψ
    simp only [one_pow, one_mul] at hp
    refine ⟨?_,hp,?_,?_⟩
    · rw [norm_sub_rev]
      simpa only [one_smul] using (Qatlib.Concepts.BlockEncoding.Postselection.Encoding.BlockEncoding.postselection_error hb) hψ
    · intro hz
      change Q *ᵥ ψ = 0 at hz
      have hk : |postselectionProbability (evaluate (quadraticRaw U) ds) E E ψ| ≤ (16*η)^2 := by
        simpa [hz, stateVector, pow_two] using hp
      exact (le_abs_self _).trans hk
    · intro hgap
      exact (Qatlib.Concepts.BlockEncoding.Postselection.Encoding.BlockEncoding.postselection_output_of_gap hb) hψ hgap

end QuantumAlgorithmResearch.MultivarNorm
