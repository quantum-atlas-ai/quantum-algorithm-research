import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellScanStateInput
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

-- One sole state word supplies both actual frames, the original k field,
-- original cached score fields and arbitrary pending stream. No banks, frame
-- lengths, semantic relations or subroutine runs are provided.
example (Aword u pending : Bits) (k : ℕ) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidPellScanStateInput.program
      (TM2.init PaidPellScanStateInput.rawSlot
        (framed Aword++(natBits k++(framed u++(RedundantGridTable.encode x++pending)))).reverse)
      ⟨none,default,PaidPellScanStateInput.finalState Aword k u x pending⟩
      (200000*(1+(framed Aword++(natBits k++(framed u++(RedundantGridTable.encode x++pending)))).length)^3) :=
  PaidPellScanStateInput.source_exec Aword k u x pending

example (Aword u pending : Bits) (k : ℕ) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
    (PaidPellScanStateInput.initial Aword k u x pending).stk=
      Function.update (fun _=>[]) PaidPellScanStateInput.rawSlot
        (framed Aword++(natBits k++(framed u++(RedundantGridTable.encode x++pending)))).reverse :=
  PaidPellScanStateInput.initial_state Aword k u x pending
example (Aword u pending : Bits) (k : ℕ) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
    PaidPellScanStateInput.finalState Aword k u x pending PaidPellScanStateInput.contextSlot=Aword.reverse :=
  PaidPellScanStateInput.context_output Aword k u x pending
example (Aword u pending : Bits) (k : ℕ) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
    PaidPellScanStateInput.finalState Aword k u x pending PaidPellScanStateInput.precisionSlot=(natBits k).reverse :=
  PaidPellScanStateInput.precision_output Aword k u x pending
example (Aword u pending : Bits) (k : ℕ) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
    PaidPellScanStateInput.finalState Aword k u x pending PaidPellScanStateInput.incPayloadSlot=u.reverse :=
  PaidPellScanStateInput.incPayload_output Aword k u x pending
example (Aword u pending : Bits) (k : ℕ) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
    PaidPellScanStateInput.finalState Aword k u x pending PaidPellScanStateInput.incScoreSlot=
      (natBits x.num.1++natBits x.num.2++natBits x.den.1++natBits x.den.2).reverse :=
  PaidPellScanStateInput.incScore_output Aword k u x pending
example (Aword u pending : Bits) (k : ℕ) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
    PaidPellScanStateInput.finalState Aword k u x pending PaidPellScanStateInput.readerSlot=pending :=
  PaidPellScanStateInput.tail_output Aword k u x pending

-- The remaining stream stays the actual forward tail, even when it begins
-- with another frame and fields. Empty frames do not consume any pending bit.
example (Aword u next rest : Bits) (k n : ℕ) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
    PaidPellScanStateInput.finalState Aword k u x (framed next++(natBits n++rest))
      PaidPellScanStateInput.readerSlot=framed next++(natBits n++rest) := rfl
example (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (pending : Bits) :
    PaidPellScanStateInput.finalState [] 0 [] x pending PaidPellScanStateInput.contextSlot=[] := rfl
example (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (pending : Bits) :
    PaidPellScanStateInput.finalState [] 0 [] x pending PaidPellScanStateInput.precisionSlot=[false] := rfl
example (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (pending : Bits) :
    PaidPellScanStateInput.finalState [] 0 [] x pending PaidPellScanStateInput.incPayloadSlot=[] := rfl
example (Aword u : Bits) (k : ℕ) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
    PaidPellScanStateInput.finalState Aword k u x [] PaidPellScanStateInput.readerSlot=[] := rfl

example (Aword u pending : Bits) (k : ℕ) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (j : PaidPellScanStateInput.Slot)
    (hc:j≠PaidPellScanStateInput.contextSlot) (hk:j≠PaidPellScanStateInput.precisionSlot)
    (hu:j≠PaidPellScanStateInput.incPayloadSlot) (hx:j≠PaidPellScanStateInput.incScoreSlot)
    (hr:j≠PaidPellScanStateInput.readerSlot) : PaidPellScanStateInput.finalState Aword k u x pending j=[] :=
  PaidPellScanStateInput.outside Aword k u x pending j hc hk hu hx hr
example (Aword u pending : Bits) (k : ℕ) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
    PaidPellScanStateInput.finalState Aword k u x pending (.frame .header)=[] := rfl
example (Aword u pending : Bits) (k : ℕ) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
    PaidPellScanStateInput.finalState Aword k u x pending (.frame .count)=[] := rfl
example (Aword u pending : Bits) (k : ℕ) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
    PaidPellScanStateInput.finalState Aword k u x pending (.frame .reader)=[] := rfl
example (Aword u pending : Bits) (k : ℕ) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
    PaidPellScanStateInput.finalState Aword k u x pending .value=[] := rfl
example (Aword u pending : Bits) (k : ℕ) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
    PaidPellScanStateInput.finalState Aword k u x pending (.record (.frame .header))=[] := rfl

private def negativeDen : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac:=⟨(3,1),(0,2),by decide⟩
example : PaidPellScanStateInput.finalState [false,false,true] 0 [true,false] negativeDen [false,true]
    PaidPellScanStateInput.contextSlot=[true,false,false] := rfl
example : PaidPellScanStateInput.finalState [false,false,true] 0 [true,false] negativeDen [false,true]
    PaidPellScanStateInput.incPayloadSlot=[false,true] := rfl
example : PaidPellScanStateInput.finalState [false,false,true] 0 [true,false] negativeDen [false,true]
    PaidPellScanStateInput.incScoreSlot=(natBits 3++natBits 1++natBits 0++natBits 2).reverse := rfl
example : Fintype PaidPellScanStateInput.Slot := inferInstance
example : Fintype PaidPellScanStateInput.Label := inferInstance
example : Fintype PaidPellScanStateInput.Local := inferInstance
