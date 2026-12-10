import QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaAEStatistics
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.ReferenceError.MixturePaths

/-! End-to-end single native trial against the raw original Bochner integral.
The actual finite decoder consumes the whole measured output record; the
preparation, its purifier and the complete zero seed are fixed by the word.
No ideal output law or successful ODE/AE witness is supplied by the caller. -/

set_option autoImplicit false

namespace QuantumAlgorithmResearchTests.DenseHistoryMajoranaAERegression

open Matrix MeasureTheory
open QuantumAlgorithmResearch.DenseHistory
open TaylorFiniteInstructions FiniteKnownControlWord
open BoundaryMajoranaSparseGenerator (Input n fieldsReal bondsReal)
open scoped Classical BigOperators Matrix.Norms.L2Operator

example {e : ℕ} (x : Input) (T eps : ℚ) (heps : 0 < eps) (hn : 0 < n x)
    (Pprep : List (Instruction (n x+e))) (hP : reflectionLegal (Pprep.map interpret)) :
    let ψ := Run 1 (reflectionCompile
      ((BoundaryMajoranaAEStatistics.instructions x T eps hn Pprep).map interpret))
        (Ket (ZeroStr (BoundaryMajoranaAEStatistics.physicalWidth x e T eps)))
    Normalized ψ ∧
      MeasureProb ψ (Finset.univ.filter (fun z =>
        |(BoundaryMajoranaAEStatistics.estimate x e T eps z : ℝ)-
          (Matrix.trace (PauliClockSignalExpectation.rhoPrep Pprep*
            (∫ t in (0 : ℝ)..(T : ℝ),
              (FilteredEvolution.hamiltonianDynamics
                (FilteredEvolution.PauliChain.full (n x) (fieldsReal x) (bondsReal x))
                (FilteredEvolution.PauliChain.full_hermitian (n x) (fieldsReal x) (bondsReal x))).flow t
                  (FilteredEvolution.PauliChain.single (n x) .Y 0)))).re| ≤
                    7*(eps : ℝ)/16)) ≥ 3/4 := by
  dsimp only
  rw [← BoundaryMajoranaAEStatistics.output_execution x T eps hn Pprep]
  exact ⟨BoundaryMajoranaAEStatistics.output_normalized x T eps hn Pprep hP,
    BoundaryMajoranaAEStatistics.success_three_quarters x T eps heps hn Pprep hP⟩

-- The full purifier participates in the seed reflection; each use of the
-- forward, inverse, or controlled preparation remains inside the budget.
example {e : ℕ} (x : Input) (T eps : ℚ) (hn : 0 < n x)
    (Pprep : List (Instruction (n x+e))) (hP : reflectionLegal (Pprep.map interpret)) :
    let w := BoundaryMajoranaAEStatistics.instructions x T eps hn Pprep
    let G := PaidAEProgram.gateBudget (BoundaryMajoranaAEStatistics.gridBits x T eps)
      (n x+e) (BoundaryMajoranaAEStatistics.Aword x T eps hn Pprep)
    QueryCount (reflectionCompile (w.map interpret))=0 ∧
      GateCount (reflectionCompile (w.map interpret)) ≤ G ∧
      QueryCount (reflectionCompile ((wordAdjoint w).map interpret))=0 ∧
      GateCount (reflectionCompile ((wordAdjoint w).map interpret)) ≤ G := by
  dsimp only
  obtain ⟨_,hq,hg⟩ := BoundaryMajoranaAEStatistics.resources x T eps hn Pprep hP
  obtain ⟨_,_,hqi,hgi⟩ := BoundaryMajoranaAEStatistics.inverse_resources x T eps hn Pprep hP
  exact ⟨hq,hg,hqi,hgi⟩

end QuantumAlgorithmResearchTests.DenseHistoryMajoranaAERegression
