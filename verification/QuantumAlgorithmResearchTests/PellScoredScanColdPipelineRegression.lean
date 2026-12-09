import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellScoredScanColdPipeline
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

-- One fixed machine receives only the original matrix and precision; every
-- denominator, seed/cache, candidate stream, count and frame is produced.
example : ∃ (states : ℕ) (P : PellScoredScanColdPipeline.Constants) (coef : ℕ)
    (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
    ∀ (k : ℕ) (A : MatrixCodec.Matrix),
    Runs M (MatrixCodec.encode A++natBits k)
      (PellScoredScanState.encode k A ⟨RedundantPellSelection.selected k A,[]⟩)
      (coef*PellScoredScanColdPipeline.sizeBudget P (MatrixCodec.encode A++natBits k).length
        (PellGateParameters.denominator k))
      (coef*PellScoredScanColdPipeline.sizeBudget P (MatrixCodec.encode A++natBits k).length
        (PellGateParameters.denominator k)) := PellScoredScanColdPipeline.raw_selected_state

-- Literal output ABI makes the selected original index and cached original
-- score visible; it is not yet the emitted mesh opcode word.
example : ∃ (states : ℕ) (P : PellScoredScanColdPipeline.Constants) (coef : ℕ)
    (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
    ∀ (k : ℕ) (A : MatrixCodec.Matrix),
    Runs M (MatrixCodec.encode A++natBits k)
      (let i:=RedundantPellSelection.selected k A
       framed (MatrixCodec.encode A)++(natBits k++
         (framed (IndexedScoreResources.input A i.2 k i.1.1 i.1.2.1 i.1.2.2)++
           RedundantGridTable.encode (RedundantPellSelection.scores k A i))))
      (coef*PellScoredScanColdPipeline.sizeBudget P (MatrixCodec.encode A++natBits k).length
        (PellGateParameters.denominator k))
      (coef*PellScoredScanColdPipeline.sizeBudget P (MatrixCodec.encode A++natBits k).length
        (PellGateParameters.denominator k)) := by
  obtain ⟨states,P,coef,M,hcoef,hM⟩:=PellScoredScanColdPipeline.raw_selected_state
  refine ⟨states,P,coef,M,hcoef,?_⟩
  intro k A
  simpa only [PellScoredScanState.encode,PellScoredScanState.record,PellScoredScanState.pendingWord,
    List.flatMap_nil,List.append_nil,PaidScoredRecordSelection.record,
    PaidScoredRecordUpdate.indexedInput,PaidScoredRecordUpdate.currentInput] using hM k A
