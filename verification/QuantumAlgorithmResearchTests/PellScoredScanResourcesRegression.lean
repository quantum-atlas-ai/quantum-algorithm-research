import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellScoredScanResources
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

-- Literal prepared-state ABI, with the old original score as cache and the
-- original pending index tokens. The current score and child executions are
-- not inputs or premises. One fixed machine handles every state.
example : ∃ (states : ℕ) (P : PaidScoredRecordUpdate.Constants) (CU coef : ℕ)
    (N : TM0.Machine Symbol (Fin (states+1))), 0<CU ∧ 0<coef ∧
    ∀ (k : ℕ) (A : MatrixCodec.Matrix) (s : PellScoredScanState.State k),
    Runs N
      (framed (MatrixCodec.encode A) ++ (natBits k ++
        ((framed (IndexedScoreResources.input A s.incumbent.2 k s.incumbent.1.1
          s.incumbent.1.2.1 s.incumbent.1.2.2) ++
          RedundantGridTable.encode (RedundantPellSelection.scores k A s.incumbent)) ++
          s.pending.flatMap PaidPellIndexEnumeration.encodeIndex)))
      (let next:=PellScoredScanState.step k A s
       framed (MatrixCodec.encode A) ++ (natBits k ++
        ((framed (IndexedScoreResources.input A next.incumbent.2 k next.incumbent.1.1
          next.incumbent.1.2.1 next.incumbent.1.2.2) ++
          RedundantGridTable.encode (RedundantPellSelection.scores k A next.incumbent)) ++
          next.pending.flatMap PaidPellIndexEnumeration.encodeIndex)))
      (coef*PellScoredScanCost.sizeBudget P CU (PellScoredScanState.encode k A s).length
        (PellGateParameters.denominator k))
      (coef*PellScoredScanCost.sizeBudget P CU (PellScoredScanState.encode k A s).length
        (PellGateParameters.denominator k)) := PellScoredScanResources.raw_step

-- The same actual contract includes an empty stream: the state is physically
-- reconstructed with its old incumbent record, rather than calling a score
-- producer on a nonexistent token.
example : ∃ (states : ℕ) (P : PaidScoredRecordUpdate.Constants) (CU coef : ℕ)
    (N : TM0.Machine Symbol (Fin (states+1))), 0<CU ∧ 0<coef ∧
    ∀ (k : ℕ) (A : MatrixCodec.Matrix) (inc : PellRationalSelection.Index k),
    Runs N (PellScoredScanState.encode k A ⟨inc,[]⟩)
      (PellScoredScanState.encode k A ⟨inc,[]⟩)
      (coef*PellScoredScanCost.sizeBudget P CU (PellScoredScanState.encode k A ⟨inc,[]⟩).length
        (PellGateParameters.denominator k))
      (coef*PellScoredScanCost.sizeBudget P CU (PellScoredScanState.encode k A ⟨inc,[]⟩).length
        (PellGateParameters.denominator k)) := by
  obtain ⟨states,P,CU,coef,N,hCU,hcoef,hN⟩:=PellScoredScanResources.raw_step
  exact ⟨states,P,CU,coef,N,hCU,hcoef,fun k A inc=>hN k A ⟨inc,[]⟩⟩
