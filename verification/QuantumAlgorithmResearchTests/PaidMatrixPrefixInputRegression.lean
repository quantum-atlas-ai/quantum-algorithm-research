import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidMatrixPrefixInput
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

-- The sole physical input is the unframed original matrix followed by the
-- actual arbitrary suffix. No bank, split, field count or run is supplied.
example (A : MatrixCodec.Matrix) (tail : Bits) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidMatrixPrefixInput.program
  (TM2.init PaidMatrixPrefixInput.rawSlot (MatrixCodec.encode A++tail).reverse)
  ⟨none,default,PaidMatrixPrefixInput.finalState A tail⟩
  (50000*(1+(MatrixCodec.encode A++tail).length)^2) :=
 PaidMatrixPrefixInput.source_exec A tail
example (A : MatrixCodec.Matrix) (tail : Bits) :
 (PaidMatrixPrefixInput.initial A tail).stk=
 Function.update (fun _=>[]) PaidMatrixPrefixInput.rawSlot (MatrixCodec.encode A++tail).reverse :=
 PaidMatrixPrefixInput.initial_state A tail
example (A : MatrixCodec.Matrix) (tail : Bits) (row col imag : Bool) :
 PaidMatrixPrefixInput.finalState A tail (PaidMatrixPrefixInput.bankSlot row col imag)=
 (RedundantGridTable.encode (MatrixCodec.coordinate A row col imag)).reverse :=
 PaidMatrixPrefixInput.bank_output A tail row col imag

-- Row-major routing, with real then imaginary for each Gaussian.
example (A : MatrixCodec.Matrix) (tail : Bits) :
 PaidMatrixPrefixInput.finalState A tail (PaidMatrixPrefixInput.bankSlot false false false)=
 (RedundantGridTable.encode (A 0 0).1).reverse := PaidMatrixPrefixInput.bank_output A tail false false false
example (A : MatrixCodec.Matrix) (tail : Bits) :
 PaidMatrixPrefixInput.finalState A tail (PaidMatrixPrefixInput.bankSlot false true true)=
 (RedundantGridTable.encode (A 0 1).2).reverse := PaidMatrixPrefixInput.bank_output A tail false true true
example (A : MatrixCodec.Matrix) (tail : Bits) :
 PaidMatrixPrefixInput.finalState A tail (PaidMatrixPrefixInput.bankSlot true false false)=
 (RedundantGridTable.encode (A 1 0).1).reverse := PaidMatrixPrefixInput.bank_output A tail true false false
example (A : MatrixCodec.Matrix) (tail : Bits) :
 PaidMatrixPrefixInput.finalState A tail (PaidMatrixPrefixInput.bankSlot true true true)=
 (RedundantGridTable.encode (A 1 1).2).reverse := PaidMatrixPrefixInput.bank_output A tail true true true

example (A : MatrixCodec.Matrix) (tail : Bits) :
 PaidMatrixPrefixInput.finalState A tail PaidMatrixPrefixInput.readerSlot=tail :=
 PaidMatrixPrefixInput.tail_output A tail
example (A B : MatrixCodec.Matrix) (tail : Bits) :
 PaidMatrixPrefixInput.finalState A (MatrixCodec.encode B++tail) PaidMatrixPrefixInput.readerSlot=
 MatrixCodec.encode B++tail := PaidMatrixPrefixInput.tail_output A _
example (A : MatrixCodec.Matrix) :
 PaidMatrixPrefixInput.finalState A [] PaidMatrixPrefixInput.readerSlot=[] :=
 PaidMatrixPrefixInput.tail_output A []
example (A : MatrixCodec.Matrix) (tail : Bits) (k : PaidMatrixPrefixInput.Slot)
 (hr:k≠PaidMatrixPrefixInput.readerSlot) (hb:∀b,k≠.bank b) :
 PaidMatrixPrefixInput.finalState A tail k=[] := PaidMatrixPrefixInput.outside A tail k hr hb

example (A : MatrixCodec.Matrix) (tail : Bits) :
 PaidMatrixPrefixInput.finalState A tail .raw=[] ∧
 PaidMatrixPrefixInput.finalState A tail .markers=[] ∧
 PaidMatrixPrefixInput.finalState A tail .payload=[] ∧
 PaidMatrixPrefixInput.finalState A tail .value=[] ∧
 PaidMatrixPrefixInput.finalState A tail .temporary=[] := ⟨rfl,rfl,rfl,rfl,rfl⟩

private def negativeDen : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac :=
 Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.div (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 3) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1))
  (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofInt (-2))
private def cancellation : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac :=
 Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.sub (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1) (Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.ofNat 1)
private def sample : MatrixCodec.Matrix := fun _ _=>(negativeDen,cancellation)
example : PaidMatrixPrefixInput.finalState sample [true,false,true]
 (PaidMatrixPrefixInput.bankSlot false false false)=
 (natBits 3++(natBits 1++(natBits 0++natBits 2))).reverse := rfl
example : PaidMatrixPrefixInput.finalState sample [true,false,true]
 (PaidMatrixPrefixInput.bankSlot false false true)=
 (natBits 1++(natBits 1++(natBits 1++natBits 0))).reverse := rfl
example : PaidMatrixPrefixInput.finalState sample [true,false,true]
 PaidMatrixPrefixInput.readerSlot=[true,false,true] := rfl

example : Fintype PaidMatrixPrefixInput.Slot := inferInstance
example : Fintype PaidMatrixPrefixInput.Label := inferInstance
example : Fintype PaidMatrixPrefixInput.Local := inferInstance
