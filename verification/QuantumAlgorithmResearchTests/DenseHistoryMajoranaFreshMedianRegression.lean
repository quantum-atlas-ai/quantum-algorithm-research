import QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaFreshMedian
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.ReferenceError.MixturePaths

/-! An actual whole-zero fresh program and rational median against the raw
original full-chain Bochner integral. No iid law, reset primitive, free
purification or repeated systematic error is passed into the consumer. -/

set_option autoImplicit false

namespace QuantumAlgorithmResearchTests.DenseHistoryMajoranaFreshMedianRegression

open Matrix MeasureTheory
open QuantumAlgorithmResearch.DenseHistory
open TaylorFiniteInstructions FiniteKnownControlWord
open BoundaryMajoranaSparseGenerator (Input n fieldsReal bondsReal)
open scoped Classical BigOperators Matrix.Norms.L2Operator

example {e : ℕ} (x : Input) (T eps eta : ℚ)
    (heps : 0 < eps) (heta : 0 < eta) (hn : 0 < n x)
    (Pprep : List (Instruction (n x+e))) (hP : reflectionLegal (Pprep.map interpret)) :
    let r := BoundaryMajoranaFreshMedian.confidenceRounds eta
    let ψ := Run 1 (reflectionCompile
      ((BoundaryMajoranaFreshMedian.confidenceInstructions x T eps hn Pprep eta).map interpret))
        (Ket (ZeroStr (BoundaryMajoranaFreshMedian.width x e T eps r)))
    Normalized ψ ∧
      MeasureProb ψ (Finset.univ.filter (fun z =>
        (eps : ℝ) < |(BoundaryMajoranaFreshMedian.confidenceEstimate x e T eps eta z : ℝ)-
          (Matrix.trace (PauliClockSignalExpectation.rhoPrep Pprep*
            (∫ t in (0 : ℝ)..(T : ℝ),
              (FilteredEvolution.hamiltonianDynamics
                (FilteredEvolution.PauliChain.full (n x) (fieldsReal x) (bondsReal x))
                (FilteredEvolution.PauliChain.full_hermitian (n x) (fieldsReal x) (bondsReal x))).flow t
                  (FilteredEvolution.PauliChain.single (n x) .Y 0)))).re|)) ≤ (eta : ℝ) := by
  dsimp only [BoundaryMajoranaFreshMedian.confidenceInstructions]
  rw [← BoundaryMajoranaFreshMedian.output_execution x T eps hn Pprep]
  exact ⟨BoundaryMajoranaFreshMedian.output_normalized x T eps hn Pprep _ hP,
    BoundaryMajoranaFreshMedian.confidence_original_integral_failure x T eps heps hn Pprep hP eta heta⟩

-- Copies include the complete data/purifier/AE workspace. All P/control-P
-- occurrences are inside each single-trial word, whose actual length is paid.
example {e : ℕ} (x : Input) (T eps : ℚ) (hn : 0 < n x)
    (Pprep : List (Instruction (n x+e))) (hP : reflectionLegal (Pprep.map interpret)) (r : ℕ) :
    let w := BoundaryMajoranaFreshMedian.instructions x T eps hn Pprep r
    GateCount (reflectionCompile (w.map interpret))=
        (2*r+1)*(BoundaryMajoranaFreshMedian.word x T eps hn Pprep).length ∧
      GateCount (reflectionCompile ((wordAdjoint w).map interpret))=
        (2*r+1)*(BoundaryMajoranaFreshMedian.word x T eps hn Pprep).length ∧
      matrix (wordAdjoint w)=(matrix w)ᴴ := by
  dsimp only
  exact ⟨(BoundaryMajoranaFreshMedian.exact_counts x T eps hn Pprep r hP).2.2.2,
    (BoundaryMajoranaFreshMedian.inverse_exact_counts x T eps hn Pprep r hP).2.2,
    BoundaryMajoranaFreshMedian.inverse_matrix x T eps hn Pprep r hP⟩

end QuantumAlgorithmResearchTests.DenseHistoryMajoranaFreshMedianRegression
