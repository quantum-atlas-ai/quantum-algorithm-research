module

public import QuantumAlgorithmResearch.MultivarNorm.FeedbackData
public import Qatlib.Concepts.QspSimulation.Achievability.CircuitWellFormed

@[expose] public section

open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.Execution.WorkspaceCP

/-! # Ordered nilpotent-layer feedback words

All swaps use known frames; the word calls the same unknown full unitary in
both directions. Correctness requires its exact strictly triangular corners
and reducing identity saved banks, supplied as explicit theorem hypotheses.
-/
namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix

/-- A feedback layer and an equal-rank reserved identity bank. -/
structure FeedbackPort (H : Type*) where
  rank : ℕ
  active : Matrix H (Fin rank) ℂ
  saved : Matrix H (Fin rank) ℂ

variable {H : Type*} [Fintype H] [DecidableEq H]

/-- Product-order code for layers closed in list order. -/
noncomputable def feedbackLayersWord : List (FeedbackPort H) → List (AdjointStep H)
  | [] => []
  | p :: ps => feedbackLayersWord ps ++ feedbackStepWord p.active p.saved

/-- Closing L layers uses the same original unitary, with one initial forward call. -/
noncomputable def feedbackCircuit (ps : List (FeedbackPort H)) : List (AdjointStep H) :=
  feedbackLayersWord ps ++ [.forward]

/-- Complete layer geometry; the final pairwise condition is ordered. -/
def OrderedFeedbackPorts (U : Matrix H H ℂ) (ps : List (FeedbackPort H)) : Prop :=
  (∀ p ∈ ps, Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry p.active ∧ Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry p.saved ∧
    p.activeᴴ * p.saved = 0 ∧ U * p.saved = p.saved ∧ p.activeᴴ * U * p.active = 0) ∧
  ps.Pairwise (fun p q =>
    p.activeᴴ * q.active = (0 : Matrix (Fin p.rank) (Fin q.rank) ℂ) ∧ p.savedᴴ * q.saved = (0 : Matrix (Fin p.rank) (Fin q.rank) ℂ) ∧
    p.activeᴴ * q.saved = (0 : Matrix (Fin p.rank) (Fin q.rank) ℂ) ∧ p.savedᴴ * q.active = (0 : Matrix (Fin p.rank) (Fin q.rank) ℂ) ∧
    p.activeᴴ * U * q.active = (0 : Matrix (Fin p.rank) (Fin q.rank) ℂ))

end QuantumAlgorithmResearch.MultivarNorm
