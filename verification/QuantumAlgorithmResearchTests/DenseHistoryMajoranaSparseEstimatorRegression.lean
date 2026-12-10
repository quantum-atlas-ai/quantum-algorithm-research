import QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaSparseIntegralAlgorithm
import QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaSparseAECost
import QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaPrimitiveNorm
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.ReferenceError.MixturePaths

/-! The actual sparse-output estimator targets the original full integral,
not the different dense array. All local center/single-run conditions are
discharged internally; the final caller has no positive-chain or iid premise. -/

set_option autoImplicit false

namespace QuantumAlgorithmResearchTests.DenseHistoryMajoranaSparseEstimatorRegression

open Matrix MeasureTheory
open QuantumAlgorithmResearch.DenseHistory
open TaylorFiniteInstructions FiniteKnownControlWord
open BoundaryMajoranaSparseGenerator (Input n fieldsReal bondsReal)
open scoped Classical Matrix.Norms.L2Operator

example {e : ℕ} (x : Input) (T eps eta : ℚ) (heps : 0 < eps) (heta : 0 < eta)
    (Pprep : List (Instruction (n x+e))) (hP : reflectionLegal (Pprep.map interpret)) :
    let ψ := Run 1 (reflectionCompile
      ((BoundaryMajoranaSparseIntegralAlgorithm.instructions x T eps Pprep eta).map interpret))
        (Ket (ZeroStr (BoundaryMajoranaSparseIntegralAlgorithm.width x T eps Pprep eta)))
    Normalized ψ ∧
      MeasureProb ψ (Finset.univ.filter (fun z =>
        (eps : ℝ) < |(BoundaryMajoranaSparseIntegralAlgorithm.estimate x T eps Pprep eta z : ℝ)-
          (Matrix.trace (PauliClockSignalExpectation.rhoPrep Pprep*
            (∫ t in (0 : ℝ)..(T : ℝ),
              (FilteredEvolution.hamiltonianDynamics
                (FilteredEvolution.PauliChain.full (n x) (fieldsReal x) (bondsReal x))
                (FilteredEvolution.PauliChain.full_hermitian (n x) (fieldsReal x) (bondsReal x))).flow t
                  (FilteredEvolution.PauliChain.single (n x) .Y 0)))).re|)) ≤ (eta : ℝ) := by
  dsimp only
  rw [← BoundaryMajoranaSparseIntegralAlgorithm.output_execution x T eps Pprep eta]
  exact ⟨BoundaryMajoranaSparseIntegralAlgorithm.output_normalized x T eps Pprep eta hP,
    BoundaryMajoranaSparseIntegralAlgorithm.original_integral_failure x T eps heps Pprep eta heta hP⟩

-- These finite sizes are selected from the sparse output itself. The
-- classical time-step count and quantum counter cardinality remain distinct.
example (x : Input) (T eps : ℚ) (heps : 0 < eps) (hn : 0 < n x) :
    (BoundaryMajoranaSparseBootstrap.steps x T : ℚ) ≤
        6+4*BoundaryMajoranaSparseGenerator.B x*|T| ∧
      BoundaryMajoranaArrayAE.weight (BoundaryMajoranaSparseData.tailInput x T eps) eps ≤
        |T|+eps/8 ∧
      ((2^(BoundaryMajoranaArrayAE.gridBits
          (BoundaryMajoranaSparseData.tailInput x T eps) eps) : ℕ) : ℚ) ≤ 36+256*|T|/eps :=
  ⟨BoundaryMajoranaSparseAECost.steps_bound_rat x T,
    BoundaryMajoranaSparseAECost.weight_le_abs_time_rat x T eps heps hn,
    BoundaryMajoranaSparseAECost.grid_size_bound_rat x T eps heps hn⟩

-- The conditional improvement uses the actual first input field, not a
-- global inverse or a new assumption in the unconditional estimator above.
example (x : Input) (T eps : ℚ) (heps : 0 < eps) (hn : 0 < n x)
    (hh : BoundaryMajoranaSparseGenerator.field x 0 ≠ 0) :
    BoundaryMajoranaArrayAE.weight (BoundaryMajoranaSparseData.tailInput x T eps) eps ≤
        min |T| (1/|BoundaryMajoranaSparseGenerator.field x 0|)+eps/8 ∧
      ((2^(BoundaryMajoranaArrayAE.gridBits
          (BoundaryMajoranaSparseData.tailInput x T eps) eps) : ℕ) : ℚ) ≤
        36+256*min |T| (1/|BoundaryMajoranaSparseGenerator.field x 0|)/eps :=
  ⟨BoundaryMajoranaPrimitiveNorm.weight_le_min_rat x T eps heps hn hh,
    BoundaryMajoranaPrimitiveNorm.grid_size_bound_rat x T eps heps hn hh⟩

-- Exact forward/literal-inverse fees include every preparation/control and
-- all purifier reflections. The larger symbolic budget is a separate bound.
example {e : ℕ} (x : Input) (T eps eta : ℚ)
    (Pprep : List (Instruction (n x+e))) (hP : reflectionLegal (Pprep.map interpret)) :
    let w := BoundaryMajoranaSparseIntegralAlgorithm.instructions x T eps Pprep eta
    GateCount (reflectionCompile (w.map interpret))=
        BoundaryMajoranaSparseIntegralAlgorithm.tagFee x T eps Pprep eta ∧
      GateCount (reflectionCompile ((wordAdjoint w).map interpret))=
        BoundaryMajoranaSparseIntegralAlgorithm.tagFee x T eps Pprep eta ∧
      matrix (wordAdjoint w)=(matrix w)ᴴ := by
  dsimp only
  exact ⟨(BoundaryMajoranaSparseIntegralAlgorithm.resources x T eps Pprep eta hP).2.2.2.1,
    (BoundaryMajoranaSparseIntegralAlgorithm.inverse_resources x T eps Pprep eta hP).2.2.2.1,
    BoundaryMajoranaSparseIntegralAlgorithm.inverse_matrix x T eps Pprep eta hP⟩

end QuantumAlgorithmResearchTests.DenseHistoryMajoranaSparseEstimatorRegression
