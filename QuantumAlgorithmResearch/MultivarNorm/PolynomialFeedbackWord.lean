module

public import QuantumAlgorithmResearch.MultivarNorm.PolynomialFeedback
public import QuantumAlgorithmResearch.MultivarNorm.FeedbackMacro

@[expose] public section

open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Foundations.MatrixAlgebra.ResponseAlgebra
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.QspSimulation.Achievability.WellFormedAdjointCircuit

/-! # Exact polynomial semantics of the original-query word

Every macro call and its full adjoint are expanded into the original-oracle
instruction list. The coefficient-defined feedback frames remain unchanged.
-/
namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix

theorem polynomial_feedback_expanded : ∀ (X J Aux : Type) [Fintype X] [DecidableEq X] [Fintype J]
    [Fintype Aux] [DecidableEq Aux] (T : J → Matrix X X ℂ)
    (H : List J → EuclideanSpace ℂ X) (C : J → X → ℂ)
    (d : ℂ) (q : NCPoly J) (D : ℕ) (Jst Jsave : Matrix Aux X ℂ),
  (∀ j w, (T j).toEuclideanLin (H w) = H (j :: w)) →
  (∀ w, D ≤ w.length → H w = 0) →
  q [] = d → (∀ j w, q (j :: w) = ∑ x, C j x * H w x) →
  Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry Jst → Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry Jsave → Jstᴴ * Jsave = 0 →
  ∀ (S : Type) [Fintype S] [DecidableEq S] (A : J → Matrix S S ℂ)
    (U : Matrix (Aux × S) (Aux × S) ℂ)
    (word : List (AdjointStep (Aux × S))) (E : Matrix (Aux × S) S ℂ),
    U ∈ Matrix.unitaryGroup (Aux × S) ℂ → WellFormedAdjointCircuit word →
    adjointQueryCount word = 1 → Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry E →
    let W := evaluate U word

    (Matrix.kronecker Jst (1 : Matrix S S ℂ))ᴴ * E = 0 →
    W * Matrix.kronecker Jsave (1 : Matrix S S ℂ) =
      Matrix.kronecker Jsave (1 : Matrix S S ℂ) →
    (Matrix.kronecker Jst (1 : Matrix S S ℂ))ᴴ * W *
      Matrix.kronecker Jst (1 : Matrix S S ℂ) = ncTransition T A →
    (Matrix.kronecker Jst (1 : Matrix S S ℂ))ᴴ * W * E = ncInjection H →
    Eᴴ * W * Matrix.kronecker Jst (1 : Matrix S S ℂ) = ncCollection C A →
    compress E W E = d • (1 : Matrix S S ℂ) →
    let ps := responseFeedbackPorts S Jst Jsave H D
    ProjectedUnitaryEncoding (ncPolyEval A q) (evaluate U (feedbackExpandWord word (feedbackCircuit ps))) E E ∧
    WellFormedAdjointCircuit (feedbackExpandWord word (feedbackCircuit ps)) ∧
    adjointQueryCount (feedbackExpandWord word (feedbackCircuit ps)) = 2 * D + 1 ∧
    adjointGateCount (feedbackExpandWord word (feedbackCircuit ps)) =
      3 * D + (2 * D + 1) * adjointGateCount word := by
  intro X J Aux _ _ _ _ _ T H C d q D Jst Jsave hrec htruncate hqnil hq hJst hJsave hcross S _ _ A U word E hU hw hqueries hE
  dsimp only
  intro horth hfix hT hB hC hd
  let ps := responseFeedbackPorts S Jst Jsave H D
  have hp := polynomial_feedback T H C d q D Jst Jsave hrec htruncate hqnil hq
    hJst hJsave hcross S A (evaluate U word) E (hw.evaluate_unitary hU) hE
    horth hfix hT hB hC hd
  have he := feedback_expand_evaluate U word (feedbackCircuit ps)
  have henc : ProjectedUnitaryEncoding (ncPolyEval A q)
      (evaluate U (feedbackExpandWord word (feedbackCircuit ps))) E E := by
    rw [he]
    exact hp.1
  have hcounts := feedback_expand_counts word (feedbackCircuit ps)
  refine ⟨henc, feedback_expand_wellFormed word (feedbackCircuit ps) hw hp.2.1, ?_, ?_⟩
  · rw [hcounts.1, hp.2.2.1, hqueries, Nat.mul_one]
  · rw [hcounts.2, hp.2.2.1, hp.2.2.2]

end QuantumAlgorithmResearch.MultivarNorm
