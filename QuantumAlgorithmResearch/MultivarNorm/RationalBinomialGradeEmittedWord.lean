module

public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialGradePermutation

@[expose] public section

open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.QspSimulation.Achievability

/-! # The actual feedback word with rationally emitted grade gates -/
namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix

noncomputable def binomialEmittedStep {S : Type} [_unusedFintypeS : Fintype S] [DecidableEq S]
    (t : ℚ) (u : ℚ × ℚ) (s : Fin 2) : List (AdjointStep (QuadraticWorkspace × S)) :=
  let G := Matrix.kronecker ((binomialGradeGateRat t u s).map (fun q => (q : ℂ)))
    (1 : Matrix S S ℂ)
  [.gate G, .forward, .gate G, .backward, .gate G]

noncomputable def binomialEmittedWord {S : Type} [Fintype S] [DecidableEq S]
    (t : ℚ) (u : ℚ × ℚ) (D P : Matrix QuadraticWorkspace QuadraticWorkspace ℂ) :
    List (AdjointStep (QuadraticWorkspace × S)) :=
  feedbackExpandWord (oneQuerySignalWord D P)
    (binomialEmittedStep t u 1 ++ binomialEmittedStep t u 0 ++ [.forward])

/-- The executable permutation tables are actually consumed by the same original word. -/
theorem binomial_emitted_word (t : ℚ) (u : ℚ × ℚ)
    (D P : Matrix QuadraticWorkspace QuadraticWorkspace ℂ)
    (S : Type) [Fintype S] [DecidableEq S] :
    binomialEmittedWord (S := S) t u D P =
      reenteredQuadraticWord (S := S) (t : ℝ) (rationalBinomialComplex u) D P := by
  rw [binomial_coordinate_word]
  simp only [binomialEmittedWord, binomialCoordinateWord, binomialEmittedStep,
    binomialCoordinateStep, (binomial_grade_emit t u 0).1, (binomial_grade_emit t u 1).1]

/-- Every finite coefficient input fixes the entire ideal word, without a grade basis oracle. -/
theorem rational_binomial_emitted_circuit (d z : ℚ × ℚ) (τ : ℚ) (hτ : 0 < τ)
    (hc : 0 < rationalBinomialComplexSize d + rationalBinomialComplexSize z)
    (S : Type) [Fintype S] [DecidableEq S] (A : Bool → Matrix S S ℂ)
    (U : Matrix (QuadraticAux × S) (QuadraticAux × S) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (QuadraticAux × S) ℂ)
    (hs : (Matrix.kronecker quadraticFrame (1 : Matrix S S ℂ))ᴴ * U *
      Matrix.kronecker quadraticFrame (1 : Matrix S S ℂ) = packingJointBlock quadraticF A) :
    let β := rationalBinomialComplexScale d z τ
    let t := rationalBinomialComplexAmplitude d z τ
    let u := rationalBinomialComplexInternal d z τ
    let D := binomialNumericalGate (t : ℝ) (rationalBinomialComplex d / (β : ℂ))
      (rationalBinomialComplex u)
    let cs := binomialEmittedWord (S := S) t u D 1
    let Q := (β : ℂ)⁻¹ • reenteredQuadraticTarget (rationalBinomialComplex d) (rationalBinomialComplex z) A
    ProjectedUnitaryEncoding Q (evaluate (quadraticRaw U) cs) quadraticExternal quadraticExternal ∧
    WellFormedAdjointCircuit cs ∧ adjointQueryCount cs = 5 ∧ adjointGateCount cs = 16 := by
  simpa only [binomial_emitted_word, rationalBinomialComplexWord] using
    rational_binomial_computed_circuit d z τ hτ hc S A U hU hs

end QuantumAlgorithmResearch.MultivarNorm
