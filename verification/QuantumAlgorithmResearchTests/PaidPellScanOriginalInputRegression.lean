import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellScanOriginalInput
import Qatlib.Concepts.FinitePrecision.ComputableInput.NativeArithmetic.SignedNatMachine.RedundantRational
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

-- The two physical outputs come from one original matrix-and-k word, without
-- a frame, pre-parsed coordinates or a separately initialized precision bank.
example (A : MatrixCodec.Matrix) (k : ℕ) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidPellScanOriginalInput.program
      (TM2.init PaidPellScanOriginalInput.rawSlot (MatrixCodec.encode A++natBits k).reverse)
      ⟨none,default,Function.update
        (Function.update (fun _=>[]) PaidPellScanOriginalInput.contextSlot (MatrixCodec.encode A).reverse)
        PaidPellScanOriginalInput.precisionSlot (natBits k).reverse⟩
      (100000*(1+(MatrixCodec.encode A++natBits k).length)^2) := by
  have h:=PaidPellScanOriginalInput.source_exec A k
  rw [PaidPellScanOriginalInput.finalState_eq_updates] at h
  exact h

example (A : MatrixCodec.Matrix) (k : ℕ) :
    (PaidPellScanOriginalInput.initial A k).stk=
      Function.update (fun _=>[]) PaidPellScanOriginalInput.rawSlot (MatrixCodec.encode A++natBits k).reverse :=
  PaidPellScanOriginalInput.initial_state A k

-- All eight original fraction codecs are returned in row-major real/imaginary
-- order, including each original unreduced denominator field.
example (A : MatrixCodec.Matrix) (k : ℕ) :
    PaidPellScanOriginalInput.finalState A k PaidPellScanOriginalInput.contextSlot=
      (RedundantGridTable.encode (A 0 0).1++
        (RedundantGridTable.encode (A 0 0).2++
        (RedundantGridTable.encode (A 0 1).1++
        (RedundantGridTable.encode (A 0 1).2++
        (RedundantGridTable.encode (A 1 0).1++
        (RedundantGridTable.encode (A 1 0).2++
        (RedundantGridTable.encode (A 1 1).1++RedundantGridTable.encode (A 1 1).2))))))).reverse := by
  simpa only [MatrixCodec.encode,GaussianCodec.encode,List.append_assoc] using
    PaidPellScanOriginalInput.context_output A k
example (A : MatrixCodec.Matrix) (k : ℕ) :
    PaidPellScanOriginalInput.finalState A k PaidPellScanOriginalInput.precisionSlot=(natBits k).reverse :=
  PaidPellScanOriginalInput.precision_output A k
example (A : MatrixCodec.Matrix) :
    PaidPellScanOriginalInput.finalState A 0 PaidPellScanOriginalInput.precisionSlot=[false] := rfl

-- The actual parser banks are consumed by the eight transfers, while the
-- reader, binary byproduct and forward buffer are also physically cleared.
example (A : MatrixCodec.Matrix) (k : ℕ) (b : PaidMatrixPrefixInput.Bank) :
    PaidPellScanOriginalInput.finalState A k (.parse (.bank b))=[] := rfl
example (A : MatrixCodec.Matrix) (k : ℕ) :
    PaidPellScanOriginalInput.finalState A k (.parse .reader)=[] := rfl
example (A : MatrixCodec.Matrix) (k : ℕ) :
    PaidPellScanOriginalInput.finalState A k .value=[] := rfl
example (A : MatrixCodec.Matrix) (k : ℕ) :
    PaidPellScanOriginalInput.finalState A k .buffer=[] := rfl
example (A : MatrixCodec.Matrix) (k : ℕ) (j : PaidPellScanOriginalInput.Slot)
    (hc:j≠PaidPellScanOriginalInput.contextSlot) (hp:j≠PaidPellScanOriginalInput.precisionSlot) :
    PaidPellScanOriginalInput.finalState A k j=[] := PaidPellScanOriginalInput.outside A k j hc hp

private def f0 : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac:=⟨(3,1),(0,2),by decide⟩
private def f1 : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac:=⟨(7,7),(3,1),by decide⟩
private def f2 : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac:=⟨(1,0),(2,0),by decide⟩
private def f3 : Qatlib.Concepts.FinitePrecision.ComputableInput.Arithmetic.SignedNatMachine.RedundantRational.Frac:=⟨(0,2),(4,1),by decide⟩
private def sample : MatrixCodec.Matrix := fun r c=>
  if r=0 then (if c=0 then (f0,f1) else (f2,f3))
  else (if c=0 then (f1,f3) else (f2,f0))
example : PaidPellScanOriginalInput.finalState sample 0 PaidPellScanOriginalInput.contextSlot=
    ((RedundantGridTable.encode f0++RedundantGridTable.encode f1)++
      ((RedundantGridTable.encode f2++RedundantGridTable.encode f3)++
      ((RedundantGridTable.encode f1++RedundantGridTable.encode f3)++
       (RedundantGridTable.encode f2++RedundantGridTable.encode f0)))).reverse := rfl
example : f0.den=(0,2) := rfl
example : f1.num=(7,7) := rfl
example : Fintype PaidPellScanOriginalInput.Slot := inferInstance
example : Fintype PaidPellScanOriginalInput.Label := inferInstance
example : Fintype PaidPellScanOriginalInput.Local := inferInstance
