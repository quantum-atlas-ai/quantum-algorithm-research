module

public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialGradeProjectors
public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialGradeCircuitData
public import QuantumAlgorithmResearch.MultivarNorm.ResponsePorts
public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialConstructedFilter

@[expose] public section

open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.QspSimulation.Achievability

/-! # The complete original word is independent of every grade-basis choice -/
namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix

private theorem grade_swap {Aux : Type} [Fintype Aux] [DecidableEq Aux]
    (Jst Jsave : Matrix Aux (Fin 3) ℂ) (t : ℝ) (u : ℂ) (s : Fin 2) :
    feedbackFrameSwap (Jst*responseGradeFrame (reenteredQuadraticH t u) s)
      (Jsave*responseGradeFrame (reenteredQuadraticH t u) s) =
      binomialMaskSwap Jst Jsave (binomialGradeProjector t u s) := by
  calc
    _ = binomialMaskSwap Jst Jsave
        (responseGradeFrame (reenteredQuadraticH t u) s *
          (responseGradeFrame (reenteredQuadraticH t u) s)ᴴ) := by
      simp only [feedbackFrameSwap, binomialMaskSwap, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = _ := by rw [binomial_grade_projectors]

/-- Even flattened, arbitrary-size signal ports use the same numerical auxiliary gate. -/
theorem binomial_grade_port_swap {Aux S : Type} [Fintype Aux] [DecidableEq Aux]
    [Fintype S] [DecidableEq S] (Jst Jsave : Matrix Aux (Fin 3) ℂ)
    (t : ℝ) (u : ℂ) (s : Fin 2) :
    feedbackFrameSwap (responseFeedbackPort S Jst Jsave (reenteredQuadraticH t u) s).active
      (responseFeedbackPort S Jst Jsave (reenteredQuadraticH t u) s).saved =
      Matrix.kronecker (binomialMaskSwap Jst Jsave (binomialGradeProjector t u s))
        (1 : Matrix S S ℂ) := by
  rw [response_feedback_port_swap, grade_swap]

/-- G76: this is equality of instruction lists, so every completion and every input agree. -/
theorem binomial_coordinate_word (t : ℝ) (u : ℂ)
    (D P : Matrix QuadraticWorkspace QuadraticWorkspace ℂ)
    (S : Type) [Fintype S] [DecidableEq S] :
    reenteredQuadraticWord (S := S) t u D P = binomialCoordinateWord (S := S) t u D P := by
  unfold reenteredQuadraticWord packingFeedbackWord binomialCoordinateWord
  congr 1
  simp [responseFeedbackPorts, List.ofFn_succ, feedbackCircuit, feedbackLayersWord,
    feedbackStepWord, binomialCoordinateStep,
    binomialGradeGate, binomialWorkFrame, binomialSavedFrame]
  exact ⟨binomial_grade_port_swap (S := S) _ _ t u 1,
    binomial_grade_port_swap (S := S) _ _ t u 0⟩

/-- The fully specified scalar-root D and coordinate grade gates implement the original target. -/
theorem binomial_coordinate_circuit (t : ℝ) (d u : ℂ) (ht : 0 ≤ t)
    (hu : ‖u‖ ≤ 1) (hd : t^2+‖d‖ ≤ 1)
    (S : Type) [Fintype S] [DecidableEq S] (A : Bool → Matrix S S ℂ)
    (U : Matrix (QuadraticAux × S) (QuadraticAux × S) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (QuadraticAux × S) ℂ)
    (hs : (Matrix.kronecker quadraticFrame (1 : Matrix S S ℂ))ᴴ * U *
      Matrix.kronecker quadraticFrame (1 : Matrix S S ℂ) = packingJointBlock quadraticF A) :
    let cs := binomialCoordinateWord (S := S) t u (binomialNumericalGate t d u) 1
    ProjectedUnitaryEncoding (reenteredQuadraticTarget d (2*(t : ℂ)^2*u) A)
      (evaluate (quadraticRaw U) cs) quadraticExternal quadraticExternal ∧
    WellFormedAdjointCircuit cs ∧ adjointQueryCount cs = 5 ∧ adjointGateCount cs = 16 := by
  simpa only [binomial_coordinate_word] using binomial_constructed_circuit t d u ht hu hd S A U hU hs

end QuantumAlgorithmResearch.MultivarNorm
