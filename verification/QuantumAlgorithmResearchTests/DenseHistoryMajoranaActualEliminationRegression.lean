import QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaObservableError
set_option backward.isDefEq.respectTransparency false
/-! The actual physical word, actual signed array and whole-matrix residual
are consumed together; the empty and negative-singleton branches are retained. -/

set_option autoImplicit false

namespace QuantumAlgorithmResearchTests.DenseHistoryMajoranaActualEliminationRegression

open Matrix
open QuantumAlgorithmResearch.DenseHistory
open TaylorFiniteInstructions FiniteKnownControlWord
open BoundaryMajoranaAlgebra BoundaryMajoranaLinear
open scoped Classical Matrix.Norms.L2Operator

example {n : ℕ} (x : BoundaryMajoranaTailWord.Input n) (b : ℕ) :
    matrix (BoundaryMajoranaTailWord.instructions x b)*
      observable (BoundaryMajoranaArrayNorm.arrayCoefficients x)*
      (matrix (BoundaryMajoranaTailWord.instructions x b))ᴴ=
      observable (BoundaryMajoranaActualFold.reindex x
        ((BoundaryMajoranaTailData.produce x.v b).foldl
          (fun u p => BoundaryMajoranaActualFold.actualStep x.v b p.pivot u)
            (BoundaryMajoranaIdealFold.original x.v))) :=
  BoundaryMajoranaActualFold.actual_array_action x b

example {n : ℕ} (x : BoundaryMajoranaTailWord.Input n) (b bn : ℕ) (hn : 0 < n) :
    ‖observable (BoundaryMajoranaArrayNorm.arrayCoefficients x)-
      (BoundaryMajoranaNormData.normUpper x.v bn:ℝ) •
        ((matrix (BoundaryMajoranaReadoutBasis.measurementWord x b hn))ᴴ*
          FilteredEvolution.PauliChain.single n .Z 0*
            matrix (BoundaryMajoranaReadoutBasis.measurementWord x b hn))‖ ≤
      ((x.v.size-1:ℕ):ℝ)*(4/(2:ℝ)^b)*(BoundaryMajoranaNormData.normUpper x.v bn:ℝ)+
        1/(2:ℝ)^bn :=
  BoundaryMajoranaObservableError.finite_norm_measurementWord_error x b bn hn

example : BoundaryMajoranaActualFold.actualFold (#[-1]:Array ℚ) 0 ⟨0,by decide⟩=(-1:ℝ) := by
  have hp : BoundaryMajoranaTailData.produce (#[-1]:Array ℚ) 0=[] := by decide
  simp only [BoundaryMajoranaActualFold.actualFold,hp,List.foldl_nil]
  norm_num [BoundaryMajoranaIdealFold.original,BoundaryMajoranaTailData.coefficient]

example (x : BoundaryMajoranaTailWord.Input 0) (b : ℕ) :
    observable (BoundaryMajoranaActualFold.reindex x
      (BoundaryMajoranaActualFold.actualFold x.v b))=0 :=
  observable_zero_qubits _

end QuantumAlgorithmResearchTests.DenseHistoryMajoranaActualEliminationRegression
