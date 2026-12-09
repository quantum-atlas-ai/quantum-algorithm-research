import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellScoredScanStep
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellScoredScanState
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellScoredScanCost
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM

/-! Actual raw execution of the canonical pending-preserving scan body.
The existing scored update machine is obtained internally. The prepared state
is an explicit input; initialization and production of a loop count remain
separate obligations. -/
set_option autoImplicit false
open Turing
namespace QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellScoredScanResources

private theorem raw_machine {qU : ℕ} (U : TM0.Machine Symbol (Fin (qU+1))) :
 ∃ (states : ℕ) (N : TM0.Machine Symbol (Fin (states+1))) (coef : ℕ), 0<coef ∧
 (∀ (P : PaidScoredRecordUpdate.Constants) (CU q : ℕ) (Aword : Bits) (k : ℕ)
   (u : Bits) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac),
   let word:=PaidPellScoredScanStep.input Aword k u x []
   Runs N word word
    (coef*PellScoredScanCost.sizeBudget P CU word.length q)
    (coef*PellScoredScanCost.sizeBudget P CU word.length q)) ∧
 (∀ (P : PaidScoredRecordUpdate.Constants) (CU q : ℕ) (Aword : Bits) (k : ℕ)
   (u : Bits) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (r s t : ℕ) (b : Bool) (tail out : Bits),
   let word:=PaidPellScoredScanStep.input Aword k u x (PaidPellTokenInput.input r s t b tail)
   Runs U (PaidPellScoredScanStep.recordWord u x++PaidPellScoredScanStep.currentInput Aword k r s t b) out
    (PellScoredScanCost.updateTime P CU word.length q)
    (PellScoredScanCost.updateTime P CU word.length q) →
   out.length≤PellScoredScanCost.recordWidth word.length q →
   Runs N word (PaidPellScanStatePack.outputWord Aword (natBits k) out tail)
    (coef*PellScoredScanCost.sizeBudget P CU word.length q)
    (coef*PellScoredScanCost.sizeBudget P CU word.length q)) := by
 obtain ⟨states,N,coef,hcoef,hN⟩:=Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.raw_compiler (PaidPellScoredScanStep.program U)
  PaidPellScoredScanStep.rawSlot PaidPellScoredScanStep.outputSlot
 refine ⟨states,N,coef,hcoef,?_,?_⟩
 · intro P CU q Aword k u x
   let word:=PaidPellScoredScanStep.input Aword k u x []
   obtain ⟨ticks,hr,hcost⟩:=PaidPellScoredScanStep.source_exec_empty U Aword k u x
   have h:=hN word word ticks default hr
   have hb:=PellScoredScanCost.budgetEmpty_bound P CU Aword k u x (q:=q)
   change PaidPellScoredScanStep.budgetEmpty Aword k u x≤PellScoredScanCost.sourceSize P CU word.length q at hb
   have ho:=PellScoredScanCost.empty_output_width word.length q
   have hf : (1+word.length)^2+
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock (PaidPellScoredScanStep.program U) ticks (TM2.init PaidPellScoredScanStep.rawSlot word.reverse)+
     (1+word.length)^2≤PellScoredScanCost.sizeBudget P CU word.length q := by
    change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock (PaidPellScoredScanStep.program U) ticks (TM2.init PaidPellScoredScanStep.rawSlot word.reverse)≤
     PaidPellScoredScanStep.budgetEmpty Aword k u x at hcost
    have hp:=Nat.pow_le_pow_left (Nat.add_le_add_left ho 1) 2
    change _≤(1+word.length)^2+PellScoredScanCost.sourceSize P CU word.length q+
     (1+PellScoredScanCost.outputWidth word.length q)^2
    exact Nat.add_le_add (Nat.add_le_add_left (hcost.trans hb) _) hp
   exact runs_mono h (Nat.mul_le_mul_left coef hf) (Nat.mul_le_mul_left coef hf)
 · intro P CU q Aword k u x r s t b tail out
   dsimp only
   intro hU ho
   let word:=PaidPellScoredScanStep.input Aword k u x (PaidPellTokenInput.input r s t b tail)
   let result:=PaidPellScanStatePack.outputWord Aword (natBits k) out tail
   let time:=PellScoredScanCost.updateTime P CU word.length q
   obtain ⟨ticks,hr,hcost⟩:=PaidPellScoredScanStep.source_exec_cons U Aword k u x r s t b tail out time time hU
   have h:=hN word result ticks default hr
   have hb:=PellScoredScanCost.budgetCons_bound P CU Aword k u x r s t b tail out (q:=q) ho
   change PaidPellScoredScanStep.budgetCons Aword k u x r s t b tail out time≤
    PellScoredScanCost.sourceSize P CU word.length q at hb
   obtain ⟨ha,hk,_,_,ht,_⟩:=PellScoredScanBounds.component_lengths Aword k u x r s t b tail
   have he : (framed Aword++natBits k++(framed u++RedundantGridTable.encode x)++
     PaidPellTokenInput.input r s t b tail).length=word.length := by
    simp only [word,PaidPellScanStateInput.input,
     PaidScoredRecordInput.input,List.append_assoc]
   rw [he] at ha hk ht
   have hout:=PellScoredScanCost.output_length_bound Aword k out tail ha hk ht ho
   have hf : (1+word.length)^2+
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock (PaidPellScoredScanStep.program U) ticks (TM2.init PaidPellScoredScanStep.rawSlot word.reverse)+
     (1+result.length)^2≤PellScoredScanCost.sizeBudget P CU word.length q := by
    change Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRunClock (PaidPellScoredScanStep.program U) ticks (TM2.init PaidPellScoredScanStep.rawSlot word.reverse)≤
     PaidPellScoredScanStep.budgetCons Aword k u x r s t b tail out time at hcost
    have hp:=Nat.pow_le_pow_left (Nat.add_le_add_left hout 1) 2
    change _≤(1+word.length)^2+PellScoredScanCost.sourceSize P CU word.length q+
     (1+PellScoredScanCost.outputWidth word.length q)^2
    exact Nat.add_le_add (Nat.add_le_add_left (hcost.trans hb) _) hp
   exact runs_mono h (Nat.mul_le_mul_left coef hf) (Nat.mul_le_mul_left coef hf)

/-- One fixed actual machine consumes one original pending token, computes
its original score, updates the incumbent and preserves the remaining stream.
No current score, decoded banks, branch flag or subroutine run is supplied. -/
theorem raw_step :
 ∃ (states : ℕ) (P : PaidScoredRecordUpdate.Constants) (CU coef : ℕ)
   (N : TM0.Machine Symbol (Fin (states+1))), 0<CU ∧ 0<coef ∧
 ∀ (k : ℕ) (A : MatrixCodec.Matrix) (s : PellScoredScanState.State k),
 Runs N (PellScoredScanState.encode k A s) (PellScoredScanState.encode k A (PellScoredScanState.step k A s))
  (coef*PellScoredScanCost.sizeBudget P CU (PellScoredScanState.encode k A s).length (PellGateParameters.denominator k))
  (coef*PellScoredScanCost.sizeBudget P CU (PellScoredScanState.encode k A s).length (PellGateParameters.denominator k)) := by
 obtain ⟨qU,P,CU,U,hCU,hU⟩:=PaidScoredRecordUpdate.raw_update
 obtain ⟨states,N,coef,hcoef,hEmpty,hCons⟩:=raw_machine U
 refine ⟨states,P,CU,coef,N,hCU,hcoef,?_⟩
 intro k A state
 rcases state with ⟨inc,pending⟩
 let u:=PaidScoredRecordUpdate.indexedInput k A inc
 let x:=RedundantPellSelection.scores k A inc
 cases pending with
 | nil =>
   have h:=hEmpty P CU (PellGateParameters.denominator k) (MatrixCodec.encode A) k u x
   simpa only [PellScoredScanState.encode,PellScoredScanState.record,PellScoredScanState.pendingWord,
    List.flatMap_nil,List.append_nil,PellScoredScanState.step,
    PaidPellScanStateInput.input,PaidScoredRecordInput.input,PaidScoredRecordSelection.record,
    u,x,List.append_assoc] using h
 | cons cur tail =>
   rcases cur with ⟨i,b⟩
   let rest:=PellScoredScanState.pendingWord tail
   let word:=PaidPellScoredScanStep.input (MatrixCodec.encode A) k u x
    (PaidPellTokenInput.input i.1 i.2.1 i.2.2 b rest)
   let q:=PellGateParameters.denominator k
   let out:=PaidScoredRecordUpdate.outputWord u x k i b A
   have hc0:=PellScoredScanBounds.child_input_length (MatrixCodec.encode A) k u x i.1 i.2.1 i.2.2 b rest
   have he : (framed (MatrixCodec.encode A)++natBits k++(framed u++RedundantGridTable.encode x)++
     PaidPellTokenInput.input i.1 i.2.1 i.2.2 b rest).length=word.length := by
    simp only [word,PaidPellScanStateInput.input,
      PaidScoredRecordInput.input,List.append_assoc]
   rw [he] at hc0
   have hw : PaidPellScoredScanStep.currentInput (MatrixCodec.encode A) k i.1 i.2.1 i.2.2 b=
     PaidScoredRecordUpdate.currentInput k i b A := by
    simp only [PaidPellScoredScanStep.currentInput,PaidIndexedScoreInputPack.outputWord,
     PaidPellTokenInput.rstWord,PaidScoredRecordUpdate.currentInput,IndexedScoreResources.input,
     PaidIndexedSignedMatrix.input,PaidIndexedMatrixInput.input,PaidIndexedMatrixInput.tailWord,List.append_assoc]
   have hc : (PaidScoredRecordUpdate.input u x (PaidScoredRecordUpdate.currentInput k i b A)).length≤
     PellScoredScanCost.childWidth word.length := by
    simpa only [PaidScoredRecordUpdate.input,PaidScoredRecordUpdate.currentInput,
     IndexedScoreResources.input,PaidIndexedSignedMatrix.input,PaidIndexedMatrixInput.input,PaidIndexedMatrixInput.tailWord,
     PaidPellTokenInput.rstWord,PellScoredScanCost.childWidth,List.append_assoc] using hc0
   have hm:=Nat.mul_le_mul_left CU (PellScoredScanBounds.update_budget_mono P q hc)
   have hr:=runs_mono (hU k i b A u x) hm hm
   have hcall : Runs U (PaidPellScoredScanStep.recordWord u x++
     PaidPellScoredScanStep.currentInput (MatrixCodec.encode A) k i.1 i.2.1 i.2.2 b) out
     (PellScoredScanCost.updateTime P CU word.length q)
     (PellScoredScanCost.updateTime P CU word.length q) := by
    simpa only [PaidPellScoredScanStep.recordWord,hw,PaidScoredRecordUpdate.input,
      PellScoredScanCost.updateTime,List.append_assoc,out] using hr
   have ho : out.length≤PellScoredScanCost.recordWidth word.length q :=
    PellScoredScanBounds.output_record_length u x k i b A hc
   have h:=hCons P CU q (MatrixCodec.encode A) k u x i.1 i.2.1 i.2.2 b rest out hcall ho
   have hin : word=PellScoredScanState.encode k A ⟨inc,(i,b)::tail⟩ := by
    simp only [word,PaidPellScanStateInput.input,PaidScoredRecordInput.input,
     PellScoredScanState.encode,PellScoredScanState.record,PaidScoredRecordSelection.record,
     PellScoredScanState.pendingWord,List.flatMap_cons,PaidPellIndexEnumeration.encodeIndex,
     PaidPellIndexEnumeration.encodeNatural,PaidPellTokenInput.input,PaidPellTokenInput.rstWord,
     PaidPellTokenInput.signNatural,u,x,rest,List.append_assoc]
   have hout : PaidPellScanStatePack.outputWord (MatrixCodec.encode A) (natBits k) out rest=
     PellScoredScanState.encode k A (PellScoredScanState.step k A ⟨inc,(i,b)::tail⟩) := by
    have ho:=PaidScoredRecordUpdate.output_scanStep k A inc (i,b)
    change out=PellScoredScanState.record k A
      (RedundantOrder.scanStep (RedundantPellSelection.scores k A) inc (i,b)) at ho
    simp only [PaidPellScanStatePack.outputWord,PellScoredScanState.encode,PellScoredScanState.step,
     ho,rest]
   change Runs N word (PaidPellScanStatePack.outputWord (MatrixCodec.encode A) (natBits k) out rest)
    (coef*PellScoredScanCost.sizeBudget P CU word.length q)
    (coef*PellScoredScanCost.sizeBudget P CU word.length q) at h
   rw [hin,hout] at h
   exact h

end QuantumAlgorithmResearch.QuantumMaxCutConstructive.PellScoredScanResources
