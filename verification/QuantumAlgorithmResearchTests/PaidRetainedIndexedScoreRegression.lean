import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidRetainedIndexedScore
import Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.PaidRawMachineCall
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

-- Fixed actual score/copy/framing machine before every original input. No
-- copied input, computed candidate, score, header or Runs premise is supplied.
example : ∃ (states : ℕ) (P : IndexedScoreResources.Constants) (CIS ScoreCoef coef : ℕ)
    (M : TM0.Machine Symbol (Fin (states+1))),0<CIS ∧ 0<ScoreCoef ∧ 0<coef ∧
    ∀ (k : ℕ) (i : PellRationalSelection.Triple k) (b : Bool) (A : MatrixCodec.Matrix),
      Runs M (IndexedScoreResources.input A b k i.1 i.2.1 i.2.2)
        (framed (IndexedScoreResources.input A b k i.1 i.2.1 i.2.2)++
          RedundantGridTable.encode (RedundantPellSelection.scores k A (i,b)))
        (coef*PaidRetainedIndexedScore.sizeBudget P CIS ScoreCoef
          (IndexedScoreResources.input A b k i.1 i.2.1 i.2.2).length (PellGateParameters.denominator k))
        (coef*PaidRetainedIndexedScore.sizeBudget P CIS ScoreCoef
          (IndexedScoreResources.input A b k i.1 i.2.1 i.2.2).length (PellGateParameters.denominator k)) :=
  PaidRetainedIndexedScore.raw_scored_input

example (word result : Bits) : PaidRetainedIndexedScore.finalState word result PaidRetainedIndexedScore.outputSlot =
    (framed word++result).reverse := PaidRetainedIndexedScore.output word result
example (word result : Bits) :
    PaidRetainedIndexedScore.finalState word result (.copy PaidWordCopy.sourceSlot)=[] := by
  simp [PaidRetainedIndexedScore.finalState,PaidRetainedIndexedScore.outputSlot]
example (word result : Bits) :
    PaidRetainedIndexedScore.finalState word result (.call Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.outputSlot)=[] := by
  simp [PaidRetainedIndexedScore.finalState,PaidRetainedIndexedScore.outputSlot]
example {word result : Bits} {q : ℕ}
    (h : result.length≤IndexedScoreResources.outputWidth word.length q) :
    (framed word++result).length≤3*word.length+1+IndexedScoreResources.outputWidth word.length q :=
  PaidRetainedIndexedScore.output_length_bound word result q h
example : Fintype PaidRetainedIndexedScore.Slot := inferInstance
example (q : ℕ) : Fintype (PaidRetainedIndexedScore.Label q) := inferInstance
example : Fintype PaidRetainedIndexedScore.Local := inferInstance
