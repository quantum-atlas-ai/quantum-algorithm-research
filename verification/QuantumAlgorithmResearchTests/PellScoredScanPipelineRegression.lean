import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellScoredScanPipeline
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

-- Literal prepared-state input only: no external count, outer loop frame,
-- current score or subroutine execution. One fixed machine precedes all data.
example : ∃ (states : ℕ) (P : PaidScoredRecordUpdate.Constants) (CU CB CC coef : ℕ)
    (M : TM0.Machine Symbol (Fin (states+1))),0<CU ∧ 0<CB ∧ 0<CC ∧ 0<coef ∧
    ∀ (k : ℕ) (A : MatrixCodec.Matrix) (s : PellScoredScanState.State k),
    Runs M
      (framed (MatrixCodec.encode A)++(natBits k++
        ((framed (IndexedScoreResources.input A s.incumbent.2 k s.incumbent.1.1 s.incumbent.1.2.1 s.incumbent.1.2.2)++
          RedundantGridTable.encode (RedundantPellSelection.scores k A s.incumbent))++
          s.pending.flatMap PaidPellIndexEnumeration.encodeIndex)))
      (PellScoredScanState.encode k A
        ⟨RedundantOrder.scan (RedundantPellSelection.scores k A) s.incumbent s.pending,[]⟩)
      (coef*PellScoredScanPipeline.sizeBudget P CU CB CC (PellScoredScanState.encode k A s).length
        (PellGateParameters.denominator k))
      (coef*PellScoredScanPipeline.sizeBudget P CU CB CC (PellScoredScanState.encode k A s).length
        (PellGateParameters.denominator k)) := PellScoredScanPipeline.raw_scan

-- The actual original full enumeration returns the original selected record,
-- including ties, from the prepared seed state without supplied count/header.
example : ∃ (states : ℕ) (P : PaidScoredRecordUpdate.Constants) (CU CB CC coef : ℕ)
    (M : TM0.Machine Symbol (Fin (states+1))),0<CU ∧ 0<CB ∧ 0<CC ∧ 0<coef ∧
    ∀ (k : ℕ) (A : MatrixCodec.Matrix),
    Runs M (PellScoredScanState.encode k A (PellScoredScanState.initial k))
      (PellScoredScanState.encode k A ⟨RedundantPellSelection.selected k A,[]⟩)
      (coef*PellScoredScanPipeline.sizeBudget P CU CB CC
        (PellScoredScanState.encode k A (PellScoredScanState.initial k)).length (PellGateParameters.denominator k))
      (coef*PellScoredScanPipeline.sizeBudget P CU CB CC
        (PellScoredScanState.encode k A (PellScoredScanState.initial k)).length (PellGateParameters.denominator k)) :=
  PellScoredScanPipeline.raw_initial_scan

example (k : ℕ) (A : MatrixCodec.Matrix) (s : PellScoredScanState.State k) :
    s.pending.length≤(PellScoredScanState.encode k A s).length := PellScoredScanPipeline.pending_length_le k A s
