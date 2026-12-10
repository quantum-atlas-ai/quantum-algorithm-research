import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellSelectedIndicesPipeline
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

-- This width covers every possible incumbent cache and payload, independently
-- of which candidate wins the original strict scan.
example (k : ℕ) (A : MatrixCodec.Matrix) (i : PellRationalSelection.Index k) :
 (PellScoredScanState.encode k A ⟨i,[]⟩).length≤
 PellSelectedIndicesPipeline.width (MatrixCodec.encode A++natBits k).length (PellGateParameters.denominator k) :=
 PellSelectedIndicesPipeline.completed_state_length k A i
example (k : ℕ) (A : MatrixCodec.Matrix) :
 (PellScoredScanState.encode k A ⟨RedundantPellSelection.selected k A,[]⟩).length≤
 PellScoredScanState.stateWidth (MatrixCodec.encode A++natBits k).length
  (MatrixCodec.encode A++natBits k).length 0 (PellGateParameters.denominator k) :=
 PellSelectedIndicesPipeline.selected_state_length k A

-- The only runtime input is the original matrix followed by the original
-- precision. State, cache, score, selected coordinates and executions are not
-- premises, and the same machine precedes every matrix/precision pair.
example : ∃ (states : ℕ) (P : PellScoredScanColdPipeline.Constants) (coef : ℕ)
 (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧ ∀ (k : ℕ) (A : MatrixCodec.Matrix),
 Runs M (MatrixCodec.encode A++natBits k)
  (natBits k++(natBits (RedundantPellSelection.selected k A).1.1++
   (natBits (RedundantPellSelection.selected k A).1.2.1++natBits (RedundantPellSelection.selected k A).1.2.2)))
  (coef*PellSelectedIndicesPipeline.budget P (MatrixCodec.encode A++natBits k).length (PellGateParameters.denominator k))
  (coef*PellSelectedIndicesPipeline.budget P (MatrixCodec.encode A++natBits k).length (PellGateParameters.denominator k)) :=
 PellSelectedIndicesPipeline.raw_selected_indices
example (P : PellScoredScanColdPipeline.Constants) (n q : ℕ) : PellSelectedIndicesPipeline.budget P n q=
 PellScoredScanColdPipeline.sizeBudget P n q+(1+PellScoredScanState.stateWidth n n 0 q)^3+1 := rfl
