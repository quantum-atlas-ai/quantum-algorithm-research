import QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaOriginalReadout
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.ReferenceError.MixturePaths

/-! Actual same-P preparation/full-zero execution and the signed complete
Born event mean for the original integral. This locks a mean/bias consumer,
not samples, concentration, AE, fixed-alphabet synthesis or CPU costs. -/

set_option autoImplicit false

namespace QuantumAlgorithmResearchTests.DenseHistoryMajoranaOriginalReadoutRegression

open Matrix MeasureTheory
open QuantumAlgorithmResearch.DenseHistory
open TaylorFiniteInstructions FiniteKnownControlWord
open BoundaryMajoranaSparseGenerator (Input n fieldsReal bondsReal)
open scoped Classical BigOperators Matrix.Norms.L2Operator

-- No supplied prepared density or output state: run the actual finite word
-- once from the complete zero seed. Purifier and all other data outcomes
-- are summed freely in each single-wire event. The same actual P defines rho.
example {e : ℕ} (x : Input) (T eps : ℚ) (heps : 0 < eps) (hn : 0 < n x)
    (Pprep : List (Instruction (n x+e))) (hP : reflectionLegal (Pprep.map interpret)) :
    let ψ := Run 1 (reflectionCompile
      ((BoundaryMajoranaOriginalReadout.instructions x T eps hn Pprep).map interpret))
        (Ket (ZeroStr (n x+e)))
    Normalized ψ ∧
      |(BoundaryMajoranaPrecision.upper (BoundaryMajoranaODEData.produce x T eps).v eps : ℝ)*
        (MeasureProb ψ (Finset.univ.filter (fun z : Reg (n x+e) =>
          z (Fin.castAdd e (⟨0,hn⟩ : Fin (n x)))=false))-
         MeasureProb ψ (Finset.univ.filter (fun z : Reg (n x+e) =>
          z (Fin.castAdd e (⟨0,hn⟩ : Fin (n x)))=true)))-
        (Matrix.trace (PauliClockSignalExpectation.rhoPrep Pprep*
          (∫ t in (0 : ℝ)..(T : ℝ),
            (FilteredEvolution.hamiltonianDynamics
              (FilteredEvolution.PauliChain.full (n x) (fieldsReal x) (bondsReal x))
              (FilteredEvolution.PauliChain.full_hermitian (n x) (fieldsReal x) (bondsReal x))).flow t
                (FilteredEvolution.PauliChain.single (n x) .Y 0)))).re| ≤ 3*(eps : ℝ)/16 := by
  dsimp only
  rw [BoundaryMajoranaOriginalReadout.output_execution x T eps hn Pprep]
  exact ⟨BoundaryMajoranaOriginalReadout.output_normalized x T eps hn Pprep hP,
    BoundaryMajoranaOriginalReadout.scaledMean_error x T eps heps hn Pprep hP⟩

-- The full forward and literal inverse each pay preparation and all actual
-- 5/9-tag steps plus the seven readout tags. This is not a free inverse oracle.
example {e : ℕ} (x : Input) (T eps : ℚ) (hn : 0 < n x)
    (Pprep : List (Instruction (n x+e))) (hP : reflectionLegal (Pprep.map interpret)) :
    let w := BoundaryMajoranaOriginalReadout.instructions x T eps hn Pprep
    QueryCount (reflectionCompile (w.map interpret))=0 ∧
      GateCount (reflectionCompile (w.map interpret))=Pprep.length+(14*n x-2) ∧
      QueryCount (reflectionCompile ((wordAdjoint w).map interpret))=0 ∧
      GateCount (reflectionCompile ((wordAdjoint w).map interpret))=Pprep.length+(14*n x-2) ∧
      matrix (wordAdjoint w)=(matrix w)ᴴ := by
  dsimp only
  obtain ⟨_,hq,hg,_,_,hqi,hgi⟩ := BoundaryMajoranaOriginalReadout.resources x T eps hn Pprep hP
  exact ⟨hq,hg,hqi,hgi,BoundaryMajoranaOriginalReadout.inverse_matrix x T eps hn Pprep hP⟩

-- Zero-spin expectation uses the actual T*I integral and this same legal
-- preparation's trace-one marginal, without a wire-zero or sampling branch.
example {e : ℕ} (h J : ℕ → ℝ) (T : ℝ)
    (Pprep : List (Instruction (0+e))) (hP : reflectionLegal (Pprep.map interpret)) :
    (Matrix.trace (PauliClockSignalExpectation.rhoPrep Pprep*
      (∫ t in (0 : ℝ)..T,
        (FilteredEvolution.hamiltonianDynamics (FilteredEvolution.PauliChain.full 0 h J)
          (FilteredEvolution.PauliChain.full_hermitian 0 h J)).flow t
            (FilteredEvolution.PauliChain.single 0 .Y 0)))).re=T :=
  BoundaryMajoranaOriginalReadout.zero_chain_integral_expectation h J T Pprep hP

end QuantumAlgorithmResearchTests.DenseHistoryMajoranaOriginalReadoutRegression
