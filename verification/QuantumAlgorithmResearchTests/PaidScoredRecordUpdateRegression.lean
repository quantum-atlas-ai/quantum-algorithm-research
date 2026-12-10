import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidScoredRecordUpdate
import Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.PaidRawMachineCall
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

-- Only the old original record and the current unscored original input enter.
-- One actual machine computes the current score and performs strict selection.
example : ∃ (states : ℕ) (P : PaidScoredRecordUpdate.Constants) (coef : ℕ)
    (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
    ∀ (k : ℕ) (i : PellRationalSelection.Triple k) (b : Bool) (A : MatrixCodec.Matrix)
      (u : Bits) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac),
      Runs M (framed u++(RedundantGridTable.encode x++IndexedScoreResources.input A b k i.1 i.2.1 i.2.2))
        (if decide (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (RedundantPellSelection.scores k A (i,b))<Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value x)
          then framed (IndexedScoreResources.input A b k i.1 i.2.1 i.2.2)++
            RedundantGridTable.encode (RedundantPellSelection.scores k A (i,b))
          else framed u++RedundantGridTable.encode x)
        (coef*PaidScoredRecordUpdate.sizeBudget P
          (PaidScoredRecordUpdate.input u x (IndexedScoreResources.input A b k i.1 i.2.1 i.2.2)).length
          (PellGateParameters.denominator k))
        (coef*PaidScoredRecordUpdate.sizeBudget P
          (PaidScoredRecordUpdate.input u x (IndexedScoreResources.input A b k i.1 i.2.1 i.2.2)).length
          (PellGateParameters.denominator k)) := PaidScoredRecordUpdate.raw_update

-- Actual same-machine consumer of the original indexed scan step; the
-- current input has no supplied score field. The old score is cached state.
example : ∃ (states : ℕ) (P : PaidScoredRecordUpdate.Constants) (coef : ℕ)
    (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
    ∀ (k : ℕ) (A : MatrixCodec.Matrix) (inc cur : PellRationalSelection.Index k),
      Runs M
        ((framed (IndexedScoreResources.input A inc.2 k inc.1.1 inc.1.2.1 inc.1.2.2)++
          RedundantGridTable.encode (RedundantPellSelection.scores k A inc))++
          IndexedScoreResources.input A cur.2 k cur.1.1 cur.1.2.1 cur.1.2.2)
        (let chosen:=RedundantOrder.scanStep (RedundantPellSelection.scores k A) inc cur;
          framed (IndexedScoreResources.input A chosen.2 k chosen.1.1 chosen.1.2.1 chosen.1.2.2)++
            RedundantGridTable.encode (RedundantPellSelection.scores k A chosen))
        (coef*PaidScoredRecordUpdate.sizeBudget P
          (((framed (IndexedScoreResources.input A inc.2 k inc.1.1 inc.1.2.1 inc.1.2.2)++
            RedundantGridTable.encode (RedundantPellSelection.scores k A inc))++
            IndexedScoreResources.input A cur.2 k cur.1.1 cur.1.2.1 cur.1.2.2).length)
          (PellGateParameters.denominator k))
        (coef*PaidScoredRecordUpdate.sizeBudget P
          (((framed (IndexedScoreResources.input A inc.2 k inc.1.1 inc.1.2.1 inc.1.2.2)++
            RedundantGridTable.encode (RedundantPellSelection.scores k A inc))++
            IndexedScoreResources.input A cur.2 k cur.1.1 cur.1.2.1 cur.1.2.2).length)
          (PellGateParameters.denominator k)) := PaidScoredRecordUpdate.raw_scanStep

-- The result is the original scanStep on indices and original scores.
example (k : ℕ) (A : MatrixCodec.Matrix) (inc cur : PellRationalSelection.Index k) :
    PaidScoredRecordUpdate.outputWord
      (PaidScoredRecordUpdate.indexedInput k A inc) (RedundantPellSelection.scores k A inc) k cur.1 cur.2 A =
    framed (PaidScoredRecordUpdate.indexedInput k A (RedundantOrder.scanStep (RedundantPellSelection.scores k A) inc cur))++
      RedundantGridTable.encode (RedundantPellSelection.scores k A
        (RedundantOrder.scanStep (RedundantPellSelection.scores k A) inc cur)) :=
  PaidScoredRecordUpdate.output_scanStep k A inc cur

-- Equal rational scores retain the old record, even for different payloads.
example (u : Bits) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (k : ℕ) (i : PellRationalSelection.Triple k)
    (b : Bool) (A : MatrixCodec.Matrix)
    (h : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value (RedundantPellSelection.scores k A (i,b))=Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.value x) :
    PaidScoredRecordUpdate.outputWord u x k i b A=framed u++RedundantGridTable.encode x := by
  simp [PaidScoredRecordUpdate.outputWord,PaidScoredRecordSelection.selected,PaidScoredRecordSelection.record,h]
example (out : Bits) : PaidScoredRecordUpdate.finalState out PaidScoredRecordUpdate.outputSlot=out.reverse := by
  simp [PaidScoredRecordUpdate.finalState]
example (out : Bits) : PaidScoredRecordUpdate.finalState out (.record PaidScoredRecordInput.payloadSlot)=[] := by
  simp [PaidScoredRecordUpdate.finalState,PaidScoredRecordUpdate.outputSlot]
example (out : Bits) : PaidScoredRecordUpdate.finalState out (.retained Qatlib.Concepts.BitWordCompiler.WordComposition.PaidMachineSupport.RawCall.outputSlot)=[] := by
  simp [PaidScoredRecordUpdate.finalState,PaidScoredRecordUpdate.outputSlot]
example : Fintype PaidScoredRecordUpdate.Slot := inferInstance
example (qR qS : ℕ) : Fintype (PaidScoredRecordUpdate.Label qR qS) := inferInstance
example : Finite PaidScoredRecordUpdate.Local := inferInstance
