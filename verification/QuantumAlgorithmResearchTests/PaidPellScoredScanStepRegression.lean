import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellScoredScanStep
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

-- The empty state is really parsed and rebuilt by the same program M. All
-- context, cached record and precision banks are consumed into the output.
example {q : ℕ} (M : TM0.Machine Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol (Fin (q+1))) (Aword u : Bits)
    (k : ℕ) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (PaidPellScoredScanStep.program M)
      (TM2.init PaidPellScoredScanStep.rawSlot (PaidPellScanStateInput.input Aword k u x []).reverse)
      ⟨none,default,Function.update (fun _=>[]) PaidPellScoredScanStep.outputSlot
        (PaidPellScanStateInput.input Aword k u x []).reverse⟩
      (PaidPellScoredScanStep.budgetEmpty Aword k u x) :=
  PaidPellScoredScanStep.source_exec_empty M Aword k u x

-- Only the actual update machine's raw contract is an intermediate premise.
-- Its input has the rebuilt old record followed by the actual target, runtime
-- sign bit, original k field and the three parsed coordinate fields.
example {q : ℕ} (M : TM0.Machine Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol (Fin (q+1))) (Aword u tail out : Bits)
    (k r s t : ℕ) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (b : Bool) (time space : ℕ)
    (h : Runs M
      ((framed u++RedundantGridTable.encode x)++
        (Aword++([b]++(natBits k++(natBits r++natBits s++natBits t))))) out time space) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (PaidPellScoredScanStep.program M)
      (TM2.init PaidPellScoredScanStep.rawSlot
        (PaidPellScanStateInput.input Aword k u x (PaidPellTokenInput.input r s t b tail)).reverse)
      ⟨none,default,Function.update (fun _=>[]) PaidPellScoredScanStep.outputSlot
        (framed Aword++(natBits k++(out++tail))).reverse⟩
      (PaidPellScoredScanStep.budgetCons Aword k u x r s t b tail out time) :=
  PaidPellScoredScanStep.source_exec_cons M Aword k u x r s t b tail out time space h

-- Leading false is a present pending bit, hence cannot be mistaken for empty.
example {q : ℕ} (M : TM0.Machine Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Symbol (Fin (q+1))) (S : PaidPellScoredScanStep.Store)
    (tail : Bits) (h:S.pending=false::tail) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (PaidPellScoredScanStep.program M) ⟨some .inspect,default,PaidPellScoredScanStep.state S⟩
      ⟨some (.bridge 0),default,PaidPellScoredScanStep.state S⟩ (20*(1+(false::tail).length)^2) :=
  PaidPellScoredScanStep.inspect_cons M S false tail h

-- Arbitrary pending tails, including another whole token, remain in the state.
example (Aword out tail : Bits) (k r s t : ℕ) (b : Bool) :
    PaidPellScanStatePack.outputWord Aword (natBits k) out (PaidPellTokenInput.input r s t b tail)=
      framed Aword++(natBits k++(out++PaidPellTokenInput.input r s t b tail)) := rfl
example (out : Bits) : PaidPellScoredScanStep.finalState out PaidPellScoredScanStep.outputSlot=out.reverse :=
  PaidPellScoredScanStep.output out
example (out : Bits) : PaidPellScoredScanStep.finalState out (.front PaidPellScanStateInput.contextSlot)=[] := by
  simp [PaidPellScoredScanStep.finalState,PaidPellScoredScanStep.outputSlot]
example (out : Bits) : PaidPellScoredScanStep.finalState out (.token PaidPellTokenInput.readerSlot)=[] := by
  simp [PaidPellScoredScanStep.finalState,PaidPellScoredScanStep.outputSlot]
example (out : Bits) : PaidPellScoredScanStep.finalState out .result=[] := by
  simp [PaidPellScoredScanStep.finalState,PaidPellScoredScanStep.outputSlot]
example : Fintype PaidPellScoredScanStep.Slot := inferInstance
example (q : ℕ) : Fintype (PaidPellScoredScanStep.Label q) := inferInstance
example : Fintype PaidPellScoredScanStep.Local := inferInstance
