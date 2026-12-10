module

public import QuantumAlgorithmResearch.MultivarNorm.FeedbackMacroData
public import QuantumAlgorithmResearch.MultivarNorm.FeedbackLayers

@[expose] public section

open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.QspSimulation.Achievability.WellFormedAdjointCircuit

/-! # Original-oracle semantics and cost of expanded feedback

Every backward macro is expanded into the full reversed adjoint word. A macro
containing one original query really costs one query in either direction.
This does not construct the required signal-local macro from a certificate.
-/
namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix

variable {H : Type} [Fintype H] [DecidableEq H]

/-- Inlining and evaluating commute, including the full inverse macro. -/
theorem feedback_expand_evaluate (U : Matrix H H ℂ)
    (word cs : List (AdjointStep H)) :
    evaluate U (feedbackExpandWord word cs) = evaluate (evaluate U word) cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
      cases c <;> simp only [feedbackExpandWord, evaluate_append, evaluate_adjointCircuit,
        evaluate, instructionMatrix, ih]

omit [Fintype H] [DecidableEq H] in
/-- Counts refer to every actual original-oracle instruction and known gate. -/
theorem feedback_expand_counts (word cs : List (AdjointStep H)) :
    adjointQueryCount (feedbackExpandWord word cs) =
      adjointQueryCount cs * adjointQueryCount word ∧
    adjointGateCount (feedbackExpandWord word cs) =
      adjointGateCount cs + adjointQueryCount cs * adjointGateCount word := by
  induction cs with
  | nil => simp [feedbackExpandWord, adjointQueryCount, adjointGateCount]
  | cons c cs ih =>
      cases c <;> simp [feedbackExpandWord, adjointQueryCount, adjointGateCount,
        ih.1, ih.2, Nat.add_mul, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]

/-- Gatewise legality survives actual macro expansion. -/
theorem feedback_expand_wellFormed (word cs : List (AdjointStep H))
    (hw : WellFormedAdjointCircuit word) (hc : WellFormedAdjointCircuit cs) :
    WellFormedAdjointCircuit (feedbackExpandWord word cs) := by
  induction cs with
  | nil => exact Qatlib.Concepts.QspSimulation.Achievability.WellFormedAdjointCircuit.nil
  | cons c cs ih =>
      cases c with
      | gate V =>
          simp only [Qatlib.Concepts.QspSimulation.Achievability.WellFormedAdjointCircuit.gate_cons_iff] at hc
          exact Qatlib.Concepts.QspSimulation.Achievability.WellFormedAdjointCircuit.cons (by simp [hc.1]) (ih hc.2)
      | forward =>
          simp only [Qatlib.Concepts.QspSimulation.Achievability.WellFormedAdjointCircuit.forward_cons_iff] at hc
          exact hw.append (ih hc)
      | backward =>
          simp only [Qatlib.Concepts.QspSimulation.Achievability.WellFormedAdjointCircuit.backward_cons_iff] at hc
          exact hw.adjointCircuit.append (ih hc)

/-- G18, with no free unknown-matrix instruction substituted for the macro. -/
theorem feedback_expand (U : Matrix H H ℂ) (word cs : List (AdjointStep H)) :
    evaluate U (feedbackExpandWord word cs) = evaluate (evaluate U word) cs ∧
    adjointQueryCount (feedbackExpandWord word cs) =
      adjointQueryCount cs * adjointQueryCount word ∧
    adjointGateCount (feedbackExpandWord word cs) =
      adjointGateCount cs + adjointQueryCount cs * adjointGateCount word ∧
    (WellFormedAdjointCircuit word → WellFormedAdjointCircuit cs →
      WellFormedAdjointCircuit (feedbackExpandWord word cs)) := by
  exact ⟨feedback_expand_evaluate U word cs, (feedback_expand_counts word cs).1,
    (feedback_expand_counts word cs).2, feedback_expand_wellFormed word cs⟩

/-- A one-original-query macro gives the promised original-query feedback ledger. -/
theorem feedback_expanded_layers (U : Matrix H H ℂ) (word : List (AdjointStep H))
    (ps : List (FeedbackPort H)) (hU : U ∈ Matrix.unitaryGroup H ℂ)
    (hw : WellFormedAdjointCircuit word) (hq : adjointQueryCount word = 1)
    (hps : OrderedFeedbackPorts (evaluate U word) ps) :
    WellFormedAdjointCircuit (feedbackExpandWord word (feedbackCircuit ps)) ∧
    adjointQueryCount (feedbackExpandWord word (feedbackCircuit ps)) = 2 * ps.length + 1 ∧
    adjointGateCount (feedbackExpandWord word (feedbackCircuit ps)) =
      3 * ps.length + (2 * ps.length + 1) * adjointGateCount word ∧
    evaluate U (feedbackExpandWord word (feedbackCircuit ps)) =
      evaluate (evaluate U word) (feedbackCircuit ps) := by
  have hl := feedback_layers (evaluate U word) ps (hw.evaluate_unitary hU) hps
  have hcounts := feedback_expand_counts word (feedbackCircuit ps)
  refine ⟨feedback_expand_wellFormed word _ hw hl.1, ?_, ?_,
    feedback_expand_evaluate U word _⟩
  · rw [hcounts.1, hl.2.1, hq, Nat.mul_one]
  · rw [hcounts.2, hl.2.1, hl.2.2.1]

end QuantumAlgorithmResearch.MultivarNorm
