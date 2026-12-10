module

public import QuantumAlgorithmResearch.MultivarNorm.PolynomialFeedbackWord
public import Qatlib.Concepts.BlockEncoding.Postselection

@[expose] public section

open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.MatrixAlgebra.ResponseAlgebra
open Qatlib.Concepts.BlockEncoding.Postselection
open Qatlib.Concepts.BlockEncoding.Postselection.Encoding

/-! # Actual heralded NC polynomial filters

The measurement is the output-frame projective measurement of the emitted
original-query word. Zero-mass branches remain genuine failed outcomes.
-/
namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix

variable {Aux S J : Type} [Fintype Aux] [DecidableEq Aux]
  [Fintype S] [DecidableEq S]

/-- Polynomial evaluation is complex linear in its actual finite coefficients. -/
theorem nc_poly_eval_smul (A : J → Matrix S S ℂ) (q : NCPoly J) (a : ℂ) :
    ncPolyEval A (a • q) = a • ncPolyEval A q :=
  (Finsupp.linearCombination ℂ (ncWordEval A)).map_smul a q

/-- Decode the actual original-word successful branch, its Born mass and state. -/
theorem polynomial_word_postselection (U : Matrix (Aux × S) (Aux × S) ℂ)
    (cs : List (AdjointStep (Aux × S))) (E : Matrix (Aux × S) S ℂ)
    (A : J → Matrix S S ℂ) (q : NCPoly J) (ψ : Qatlib.Foundations.PureStateMath.QState S)
    (henc : ProjectedUnitaryEncoding (ncPolyEval A q) (evaluate U cs) E E) :
    postselectionVector (evaluate U cs) E E ψ = (ncPolyEval A q) *ᵥ ψ ∧
    postselectionProbability (evaluate U cs) E E ψ =
      ‖stateVector ((ncPolyEval A q) *ᵥ ψ)‖ ^ 2 ∧
    postselectionOutput (evaluate U cs) E E ψ = ConditionalState ((ncPolyEval A q) *ᵥ ψ) := by
  have hv : postselectionVector (evaluate U cs) E E ψ = (ncPolyEval A q) *ᵥ ψ := by
    simp only [postselectionVector, henc.encoded]
  refine ⟨hv, ?_, ?_⟩
  · rw [postselectionProbability_eq_norm_sq henc.left_isometry, hv]
  · simp only [postselectionOutput, hv]

/-- A kernel input has exactly zero mass and no successful conditional state. -/
theorem polynomial_word_kernel (U : Matrix (Aux × S) (Aux × S) ℂ)
    (cs : List (AdjointStep (Aux × S))) (E : Matrix (Aux × S) S ℂ)
    (A : J → Matrix S S ℂ) (q : NCPoly J) (ψ : Qatlib.Foundations.PureStateMath.QState S)
    (henc : ProjectedUnitaryEncoding (ncPolyEval A q) (evaluate U cs) E E)
    (hker : (ncPolyEval A q) *ᵥ ψ = 0) :
    postselectionProbability (evaluate U cs) E E ψ = 0 ∧
    postselectionOutput (evaluate U cs) E E ψ = none := by
  obtain ⟨_, hp, ho⟩ := polynomial_word_postselection U cs E A q ψ henc
  constructor
  · rw [hp, hker]
    simp [stateVector]
  · rw [ho, hker]
    simp [ConditionalState, Qatlib.Foundations.PureStateMath.MeasureProb, BornProb]

/-- Normalized inputs retain the actual physical probability bounds. -/
theorem polynomial_word_probability (U : Matrix (Aux × S) (Aux × S) ℂ)
    (cs : List (AdjointStep (Aux × S))) (E : Matrix (Aux × S) S ℂ)
    (A : J → Matrix S S ℂ) (q : NCPoly J) (ψ : Qatlib.Foundations.PureStateMath.QState S)
    (henc : ProjectedUnitaryEncoding (ncPolyEval A q) (evaluate U cs) E E)
    (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) : postselectionProbability (evaluate U cs) E E ψ ∈ Set.Icc 0 1 :=
  postselectionProbability_mem_Icc henc.unitary henc.left_isometry henc.right_isometry hψ

end QuantumAlgorithmResearch.MultivarNorm
