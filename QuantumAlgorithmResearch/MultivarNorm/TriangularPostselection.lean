module

public import QuantumAlgorithmResearch.MultivarNorm.TriangularFeedback
public import Qatlib.Concepts.BlockEncoding.Postselection
public import Qatlib.Foundations.PureStateMath.Qubit
public import Qatlib.Concepts.CoherentSim.CoherentOAA.AdjointWord
public import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement

@[expose] public section

open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Concepts.BlockEncoding.Postselection
open Qatlib.Concepts.BlockEncoding.Postselection.Encoding
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.Execution.WorkspaceCP

/-! # The triangular polynomial as an actual heralded filter

Success is the existing projective measurement of the emitted oracle word,
including zero-probability inputs. No uniform positive success is assumed.
-/
namespace QuantumAlgorithmResearch.MultivarNorm

open Matrix

variable {H R : Type} [Fintype H] [Fintype R] [DecidableEq H] [DecidableEq R]

/-- The original-oracle word realizes the polynomial's vector, Born mass and
conditional state under the actual output-frame measurement. -/
theorem triangular_feedback_postselection (U : Matrix H H ℂ) (a b s : Matrix H R ℂ)
    (A B : Matrix R R ℂ) (ψ : Qatlib.Foundations.PureStateMath.QState R) (hU : U ∈ Matrix.unitaryGroup H ℂ)
    (ha : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry a) (hb : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry b) (hs : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry s)
    (hab : aᴴ * b = 0) (has : aᴴ * s = 0) (hbs : bᴴ * s = 0)
    (hUs : U * s = s) (hzero : bᴴ * U * a = 0)
    (hAleft : aᴴ * U * a = A) (hAright : bᴴ * U * b = A)
    (hB : aᴴ * U * b = B) :
    postselectionVector (evaluate U (triangularFeedbackWord a b s)) a b ψ =
        (B + A * A) *ᵥ ψ ∧
    postselectionProbability (evaluate U (triangularFeedbackWord a b s)) a b ψ =
        ‖stateVector ((B + A * A) *ᵥ ψ)‖ ^ 2 ∧
    postselectionOutput (evaluate U (triangularFeedbackWord a b s)) a b ψ =
        ConditionalState ((B + A * A) *ᵥ ψ) := by
  have henc := triangular_feedback_encoding U a b s A B hU ha hb hs hab has hbs
    hUs hzero hAleft hAright hB
  have hv : postselectionVector (evaluate U (triangularFeedbackWord a b s)) a b ψ =
      (B + A * A) *ᵥ ψ := by
    simp only [postselectionVector, henc.encoded]
  refine ⟨hv, ?_, ?_⟩
  · rw [postselectionProbability_eq_norm_sq ha, hv]
  · simp only [postselectionOutput, hv]

/-- A polynomial kernel really is an impossible successful branch. -/
theorem triangular_feedback_kernel (U : Matrix H H ℂ) (a b s : Matrix H R ℂ)
    (A B : Matrix R R ℂ) (ψ : Qatlib.Foundations.PureStateMath.QState R) (hU : U ∈ Matrix.unitaryGroup H ℂ)
    (ha : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry a) (hb : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry b) (hs : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry s)
    (hab : aᴴ * b = 0) (has : aᴴ * s = 0) (hbs : bᴴ * s = 0)
    (hUs : U * s = s) (hzero : bᴴ * U * a = 0)
    (hAleft : aᴴ * U * a = A) (hAright : bᴴ * U * b = A)
    (hB : aᴴ * U * b = B) (hker : (B + A * A) *ᵥ ψ = 0) :
    postselectionProbability (evaluate U (triangularFeedbackWord a b s)) a b ψ = 0 ∧
    postselectionOutput (evaluate U (triangularFeedbackWord a b s)) a b ψ = none := by
  obtain ⟨_, hp, ho⟩ := triangular_feedback_postselection U a b s A B ψ
    hU ha hb hs hab has hbs hUs hzero hAleft hAright hB
  constructor
  · rw [hp, hker]
    simp [stateVector]
  · rw [ho, hker]
    simp [ConditionalState, Qatlib.Foundations.PureStateMath.MeasureProb, BornProb]

end QuantumAlgorithmResearch.MultivarNorm
