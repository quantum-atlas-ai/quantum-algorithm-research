import QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaIntegralAlgorithm
import QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaAECost
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.ReferenceError.MixturePaths

/-! Total original-input estimator, including genuine zero-width constant
programs. The target is the same original full Hamiltonian and Pprep marginal
in every branch; the caller supplies neither a boundary wire nor a law. -/

set_option autoImplicit false

namespace QuantumAlgorithmResearchTests.DenseHistoryMajoranaIntegralAlgorithmRegression

open Matrix MeasureTheory
open QuantumAlgorithmResearch.DenseHistory
open TaylorFiniteInstructions FiniteKnownControlWord
open BoundaryMajoranaSparseGenerator (Input n fieldsReal bondsReal)
open scoped Classical Matrix.Norms.L2Operator

example {e : ℕ} (x : Input) (T eps eta : ℚ) (heps : 0 < eps) (heta : 0 < eta)
    (Pprep : List (Instruction (n x+e))) (hP : reflectionLegal (Pprep.map interpret)) :
    let ψ := Run 1 (reflectionCompile
      ((BoundaryMajoranaIntegralAlgorithm.instructions x T eps Pprep eta).map interpret))
        (Ket (ZeroStr (BoundaryMajoranaIntegralAlgorithm.width x T eps Pprep eta)))
    Normalized ψ ∧
      MeasureProb ψ (Finset.univ.filter (fun z =>
        (eps : ℝ) < |(BoundaryMajoranaIntegralAlgorithm.estimate x T eps Pprep eta z : ℝ)-
          (Matrix.trace (PauliClockSignalExpectation.rhoPrep Pprep*
            (∫ t in (0 : ℝ)..(T : ℝ),
              (FilteredEvolution.hamiltonianDynamics
                (FilteredEvolution.PauliChain.full (n x) (fieldsReal x) (bondsReal x))
                (FilteredEvolution.PauliChain.full_hermitian (n x) (fieldsReal x) (bondsReal x))).flow t
                  (FilteredEvolution.PauliChain.single (n x) .Y 0)))).re|)) ≤ (eta : ℝ) := by
  dsimp only
  rw [← BoundaryMajoranaIntegralAlgorithm.output_execution x T eps Pprep eta]
  exact ⟨BoundaryMajoranaIntegralAlgorithm.output_normalized x T eps Pprep eta hP,
    BoundaryMajoranaIntegralAlgorithm.original_integral_failure x T eps heps Pprep eta heta hP⟩

-- Both short-circuit branches select the entire real finite packet before
-- any ODE/normalization/counter construction; the empty-chain output is T.
example {e : ℕ} (x : Input) (T eps eta : ℚ)
    (Pprep : List (Instruction (n x+e))) (hn : n x=0) :
    BoundaryMajoranaIntegralAlgorithm.program x T eps Pprep eta=
      BoundaryMajoranaIntegralAlgorithm.constantProgram T :=
  BoundaryMajoranaIntegralAlgorithm.program_of_zero_chain x T eps Pprep eta hn

example {e : ℕ} (x : Input) (eps eta : ℚ) (Pprep : List (Instruction (n x+e))) :
    BoundaryMajoranaIntegralAlgorithm.program x 0 eps Pprep eta=
      BoundaryMajoranaIntegralAlgorithm.constantProgram 0 :=
  BoundaryMajoranaIntegralAlgorithm.program_of_zero_time x eps Pprep eta

-- Actual normalization and actual counter cardinality retain stationary
-- time growth. No gap, supplied envelope, or finite-size certificate is input.
example (x : Input) (T eps : ℚ) (heps : 0 < eps) (hn : 0 < n x) :
    BoundaryMajoranaAEStatistics.weight x T eps ≤ |T|+eps/8 ∧
      ((2^(BoundaryMajoranaAEStatistics.gridBits x T eps) : ℕ) : ℚ) ≤ 36+256*|T|/eps :=
  ⟨BoundaryMajoranaAECost.weight_le_abs_time_rat x T eps heps hn,
    BoundaryMajoranaAECost.grid_size_bound_rat x T eps heps hn⟩

end QuantumAlgorithmResearchTests.DenseHistoryMajoranaIntegralAlgorithmRegression
