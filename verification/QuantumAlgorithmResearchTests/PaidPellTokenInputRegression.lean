import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellTokenInput
import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellIndexEnumeration
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

-- Exact original emitter ABI: r/s/t/sign are four natural fields.
example (r s t : ℕ) (b : Bool) (tail : Bits) :
 PaidPellTokenInput.input r s t b tail=
 PaidPellIndexEnumeration.encodeNatural r s t b++tail := rfl

-- The same fixed program reads both signs and preserves arbitrary tail bytes.
-- No split fields, sign bit, field count or child run is an input premise.
example (r s t : ℕ) (b : Bool) (tail : Bits) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidPellTokenInput.program
  (TM2.init PaidPellTokenInput.rawSlot
   (PaidPellIndexEnumeration.encodeNatural r s t b++tail).reverse)
  ⟨none,default,PaidPellTokenInput.state [] tail []
   (natBits r++natBits s++natBits t).reverse [] [b]⟩
  (50000*(1+(PaidPellIndexEnumeration.encodeNatural r s t b++tail).length)^2) :=
 PaidPellTokenInput.source_exec r s t b tail

example (r s t : ℕ) (tail : Bits) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidPellTokenInput.program
  (PaidPellTokenInput.initial r s t false tail)
  ⟨none,default,PaidPellTokenInput.finalState r s t false tail⟩
  (PaidPellTokenInput.budget r s t false tail) ∧
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidPellTokenInput.program
  (PaidPellTokenInput.initial r s t true tail)
  ⟨none,default,PaidPellTokenInput.finalState r s t true tail⟩
  (PaidPellTokenInput.budget r s t true tail) :=
 ⟨PaidPellTokenInput.source_exec r s t false tail,
  PaidPellTokenInput.source_exec r s t true tail⟩

example (r s t : ℕ) (b : Bool) (tail : Bits) :
 (PaidPellTokenInput.initial r s t b tail).stk=
 Function.update (fun _=>[]) PaidPellTokenInput.rawSlot
  (PaidPellIndexEnumeration.encodeNatural r s t b++tail).reverse :=
 PaidPellTokenInput.initial_state r s t b tail
example (r s t : ℕ) (b : Bool) (tail : Bits) :
 PaidPellTokenInput.finalState r s t b tail PaidPellTokenInput.rstSlot=
  (natBits r++natBits s++natBits t).reverse :=
 PaidPellTokenInput.rst_output r s t b tail
example (r s t : ℕ) (b : Bool) (tail : Bits) :
 PaidPellTokenInput.finalState r s t b tail PaidPellTokenInput.signSlot=[b] :=
 PaidPellTokenInput.sign_output r s t b tail
example (r s t : ℕ) (b : Bool) (tail : Bits) :
 PaidPellTokenInput.finalState r s t b tail PaidPellTokenInput.readerSlot=tail :=
 PaidPellTokenInput.tail_output r s t b tail

-- The true token has a three-bit final Nat codec, all of which is consumed.
example : (PaidPellTokenInput.input 0 0 0 false []).length=4 := rfl
example : (PaidPellTokenInput.input 0 0 0 true []).length=6 := rfl
example (tail : Bits) :
 PaidPellTokenInput.finalState 0 0 0 true tail PaidPellTokenInput.readerSlot=tail := rfl
example : PaidPellTokenInput.finalState 2 1 3 true [] PaidPellTokenInput.readerSlot=[] := rfl
example (r s t : ℕ) (tail : Bits) :
 PaidPellTokenInput.finalState r s t false
  (PaidPellIndexEnumeration.encodeNatural r s t true++tail) PaidPellTokenInput.readerSlot=
 PaidPellIndexEnumeration.encodeNatural r s t true++tail := rfl

-- All parser banks and the re-emitted fourth Nat codec are actually empty.
example (r s t : ℕ) (b : Bool) (tail : Bits) :
 PaidPellTokenInput.finalState r s t b tail .raw=[] ∧
 PaidPellTokenInput.finalState r s t b tail .markers=[] ∧
 PaidPellTokenInput.finalState r s t b tail .payload=[] ∧
 PaidPellTokenInput.finalState r s t b tail .value=[] ∧
 PaidPellTokenInput.finalState r s t b tail .temporary=[] ∧
 PaidPellTokenInput.finalState r s t b tail .signCodec=[] :=
 ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
example (r s t : ℕ) (b : Bool) (tail : Bits) (k : PaidPellTokenInput.Slot)
 (hr:k≠PaidPellTokenInput.rstSlot) (hs:k≠PaidPellTokenInput.signSlot)
 (ht:k≠PaidPellTokenInput.readerSlot) : PaidPellTokenInput.finalState r s t b tail k=[] :=
 PaidPellTokenInput.outside r s t b tail k hr hs ht
example : Fintype PaidPellTokenInput.Slot := inferInstance
example : Fintype PaidPellTokenInput.Label := inferInstance
example : Fintype PaidPellTokenInput.Local := inferInstance
