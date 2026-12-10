module

public import QuantumAlgorithmResearch.MultivarNorm.FeedbackPaths
public import QuantumAlgorithmResearch.MultivarNorm.FeedbackMacro

@[expose] public section

open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.QspSimulation.Achievability.WellFormedAdjointCircuit

/-! # External corners of actual expanded feedback circuits

The finite path sum describes the output of the emitted original-query word;
it is not supplied as an unknown fixed matrix gate.
-/
namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix

variable {H I O : Type} [Fintype H] [DecidableEq H]

/-- All internal paths contribute to the real external rectangular corner. -/
theorem feedback_paths_compress (U : Matrix H H ℂ) (ps : List (FeedbackPort H))
    (L : Matrix H O ℂ) (J : Matrix H I ℂ)
    (hU : U ∈ Matrix.unitaryGroup H ℂ) (hps : OrderedFeedbackPorts U ps)
    (hLN : Lᴴ * feedbackActiveProjector ps = 0)
    (hNJ : feedbackActiveProjector ps * J = 0) :
    compress L (evaluate U (feedbackCircuit ps)) J =
      compress L U J + Lᴴ * U * feedbackActiveProjector ps * feedbackPathSum U ps *
        feedbackActiveProjector ps * U * J := by
  let N := feedbackActiveProjector ps
  let Q := 1 - N
  have hLQ : Lᴴ * Q = Lᴴ := by
    dsimp only [Q]; rw [Matrix.mul_sub, Matrix.mul_one, hLN, sub_zero]
  have hQJ : Q * J = J := by
    dsimp only [Q]; rw [Matrix.sub_mul, Matrix.one_mul, hNJ, sub_zero]
  have hF := feedback_paths U ps hU hps
  change evaluate U (feedbackCircuit ps) =
    N + Q * U * Q + Q * U * N * feedbackPathSum U ps * N * U * Q at hF
  calc
    compress L (evaluate U (feedbackCircuit ps)) J =
        Lᴴ * N * J + (Lᴴ * Q) * U * (Q * J) +
          (Lᴴ * Q) * U * N * feedbackPathSum U ps * N * U * (Q * J) := by
      rw [hF]
      simp only [compress, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    _ = compress L U J + Lᴴ * U * N * feedbackPathSum U ps * N * U * J := by
      rw [hLN, hLQ, hQJ, Matrix.zero_mul, zero_add]
      rfl

/-- Conditional one-original-query macro compilation with full external semantics. -/
theorem feedback_expanded_path_compress (U : Matrix H H ℂ)
    (word : List (AdjointStep H)) (ps : List (FeedbackPort H))
    (L : Matrix H O ℂ) (J : Matrix H I ℂ)
    (hU : U ∈ Matrix.unitaryGroup H ℂ) (hw : WellFormedAdjointCircuit word)
    (hq : adjointQueryCount word = 1) (hps : OrderedFeedbackPorts (evaluate U word) ps)
    (hLN : Lᴴ * feedbackActiveProjector ps = 0)
    (hNJ : feedbackActiveProjector ps * J = 0) :
    WellFormedAdjointCircuit (feedbackExpandWord word (feedbackCircuit ps)) ∧
    adjointQueryCount (feedbackExpandWord word (feedbackCircuit ps)) = 2 * ps.length + 1 ∧
    adjointGateCount (feedbackExpandWord word (feedbackCircuit ps)) =
      3 * ps.length + (2 * ps.length + 1) * adjointGateCount word ∧
    compress L (evaluate U (feedbackExpandWord word (feedbackCircuit ps))) J =
      compress L (evaluate U word) J + Lᴴ * evaluate U word * feedbackActiveProjector ps *
        feedbackPathSum (evaluate U word) ps * feedbackActiveProjector ps * evaluate U word * J := by
  have hl := feedback_expanded_layers U word ps hU hw hq hps
  refine ⟨hl.1, hl.2.1, hl.2.2.1, ?_⟩
  rw [hl.2.2.2]
  exact feedback_paths_compress (evaluate U word) ps L J (hw.evaluate_unitary hU) hps hLN hNJ

end QuantumAlgorithmResearch.MultivarNorm
