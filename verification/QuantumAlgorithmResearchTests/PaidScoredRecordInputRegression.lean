import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidScoredRecordInput
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

-- One original word contains the actual frame header, arbitrary payload,
-- unreduced four-field score and untouched tail. No parsed bank is supplied.
example (word tail : Bits) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidScoredRecordInput.program
      (TM2.init PaidScoredRecordInput.rawSlot
        (framed word++(RedundantGridTable.encode x++tail)).reverse)
      ⟨none,default,PaidScoredRecordInput.finalState word x tail⟩
      (100000*(1+(framed word++(RedundantGridTable.encode x++tail)).length)^3) :=
  PaidScoredRecordInput.source_exec word x tail

example (word tail : Bits) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
    (PaidScoredRecordInput.initial word x tail).stk =
      Function.update (fun _=>[]) PaidScoredRecordInput.rawSlot
        (framed word++(RedundantGridTable.encode x++tail)).reverse :=
  PaidScoredRecordInput.initial_state word x tail
example (word tail : Bits) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
    PaidScoredRecordInput.finalState word x tail PaidScoredRecordInput.payloadSlot=word.reverse :=
  PaidScoredRecordInput.payload_output word x tail
example (word tail : Bits) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
    PaidScoredRecordInput.finalState word x tail PaidScoredRecordInput.scoreSlot=
      (natBits x.num.1++natBits x.num.2++natBits x.den.1++natBits x.den.2).reverse :=
  PaidScoredRecordInput.score_output word x tail
example (word tail : Bits) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
    PaidScoredRecordInput.finalState word x tail PaidScoredRecordInput.readerSlot=tail :=
  PaidScoredRecordInput.tail_output word x tail

-- A second complete record remains the real forward reader, without slicing.
example (a b tail : Bits) (x y : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
    PaidScoredRecordInput.finalState a x (framed b++(RedundantGridTable.encode y++tail))
      PaidScoredRecordInput.readerSlot=framed b++(RedundantGridTable.encode y++tail) := rfl
example (tail : Bits) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
    PaidScoredRecordInput.finalState [] x tail PaidScoredRecordInput.payloadSlot=[] := rfl
example (word : Bits) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
    PaidScoredRecordInput.finalState word x [] PaidScoredRecordInput.readerSlot=[] := rfl

example (word tail : Bits) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) (k : PaidScoredRecordInput.Slot)
    (hp:k≠PaidScoredRecordInput.payloadSlot) (hs:k≠PaidScoredRecordInput.scoreSlot)
    (hr:k≠PaidScoredRecordInput.readerSlot) : PaidScoredRecordInput.finalState word x tail k=[] :=
  PaidScoredRecordInput.outside word x tail k hp hs hr
example (word tail : Bits) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
    PaidScoredRecordInput.finalState word x tail (.frame .header)=[] := rfl
example (word tail : Bits) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
    PaidScoredRecordInput.finalState word x tail (.frame .count)=[] := rfl
example (word tail : Bits) (x : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac) :
    PaidScoredRecordInput.finalState word x tail .value=[] := rfl

private def negativeDen : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac :=
  Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.div
    (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 3) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1))
    (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofInt (-2))
-- Payload bits have no number-code interpretation; denominator fields retain
-- their exact original order, including a negative redundant denominator.
example (tail : Bits) : PaidScoredRecordInput.finalState [false,false,true] negativeDen tail
    PaidScoredRecordInput.payloadSlot=[true,false,false] := rfl
example (tail : Bits) : PaidScoredRecordInput.finalState [true,false] negativeDen tail
    PaidScoredRecordInput.scoreSlot=(natBits 3++natBits 1++natBits 0++natBits 2).reverse := rfl
example : Fintype PaidScoredRecordInput.Slot := inferInstance
example : Fintype PaidScoredRecordInput.Label := inferInstance
example : Fintype PaidScoredRecordInput.Local := inferInstance
