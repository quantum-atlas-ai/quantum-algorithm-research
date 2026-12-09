import QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaPrecision
import QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaTailCost
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.ReferenceError.MixturePaths

/-! Actual automatically generated finite readout, exact complete-matrix
error and literal positive-n cost. Zero payload gates remain paid. -/

set_option autoImplicit false

namespace QuantumAlgorithmResearchTests.DenseHistoryMajoranaFiniteReadoutRegression

open Matrix
open QuantumAlgorithmResearch.DenseHistory
open TaylorFiniteInstructions FiniteKnownControlWord BoundaryMajoranaLinear
open BoundaryMajoranaPrecision
open scoped Classical Matrix.Norms.L2Operator

example {n : ℕ} (x : BoundaryMajoranaTailWord.Input n) (eps : ℚ) (heps : 0 < eps)
    (hn : 0 < n) :
    ‖observable (BoundaryMajoranaArrayNorm.arrayCoefficients x)-
      (BoundaryMajoranaNormData.normUpper x.v
        (FilteredEvolution.Clock.dyadicBits (16/eps)):ℝ) •
      ((matrix (measurementInstructions x eps hn))ᴴ*
        FilteredEvolution.PauliChain.single n .Z 0*matrix (measurementInstructions x eps hn))‖ ≤
      (eps:ℝ)/8 := measurementInstructions_error x eps heps hn

example {n : ℕ} (x : BoundaryMajoranaTailWord.Input n) (eps : ℚ) (hn : 0 < n) :
    (measurementInstructions x eps hn).length=14*n-2 ∧
      (wordAdjoint (measurementInstructions x eps hn)).length=14*n-2 ∧
      QueryCount (reflectionCompile ((measurementInstructions x eps hn).map interpret))=0 :=
  ⟨BoundaryMajoranaTailCost.measurementWord_length_exact x (planeBits x.v eps) hn,
    BoundaryMajoranaTailCost.measurementWord_inverse_length_exact x (planeBits x.v eps) hn,
    (BoundaryMajoranaTailCost.measurementWord_counts_exact x (planeBits x.v eps) hn).1⟩

example (eps : ℚ) : upper (#[(0:ℚ),0]:Array ℚ) eps=0 := by
  apply upper_zero_mass
  change (∑ i : Fin 2, (BoundaryMajoranaTailData.coefficient (#[(0:ℚ),0]:Array ℚ) i.val)^2)=0
  rw [Fin.sum_univ_two]
  norm_num [BoundaryMajoranaTailData.coefficient]

example (x : BoundaryMajoranaTailWord.Input 0) (b : ℕ) :
    (BoundaryMajoranaTailWord.instructions x b).length=0 :=
  (BoundaryMajoranaTailCost.instructions_zero_counts x b).1

end QuantumAlgorithmResearchTests.DenseHistoryMajoranaFiniteReadoutRegression
