import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellPrecisionParity
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

-- The sole original precision field and arbitrary actual suffix are parsed by
-- one fixed program, without a supplied bit, flag, binary word or execution.
example (k : ℕ) (tail : Bits) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidPellPrecisionParity.program
  (TM2.init PaidPellPrecisionParity.rawSlot (natBits k++tail).reverse)
  ⟨none,default,PaidPellPrecisionParity.finalState k tail⟩
  (PaidPellPrecisionParity.budget k tail) := PaidPellPrecisionParity.source_exec k tail
example (k : ℕ) (tail : Bits) :
 PaidPellPrecisionParity.finalState k tail PaidPellPrecisionParity.precisionSlot=(natBits k).reverse :=
 PaidPellPrecisionParity.precision_output k tail
example (k : ℕ) (tail : Bits) :
 PaidPellPrecisionParity.finalState k tail PaidPellPrecisionParity.paritySlot=[decide (Even k)] :=
 PaidPellPrecisionParity.parity_output k tail
example (k : ℕ) (tail : Bits) :
 PaidPellPrecisionParity.finalState k tail PaidPellPrecisionParity.tailSlot=tail.reverse :=
 PaidPellPrecisionParity.tail_output k tail
example (k : ℕ) (tail : Bits) (j : PaidPellPrecisionParity.Slot)
 (hp:j≠PaidPellPrecisionParity.precisionSlot) (he:j≠PaidPellPrecisionParity.paritySlot)
 (ht:j≠PaidPellPrecisionParity.tailSlot) : PaidPellPrecisionParity.finalState k tail j=[] :=
 PaidPellPrecisionParity.outside k tail j hp he ht
example (k : ℕ) (tail : Bits) : PaidPellPrecisionParity.budget k tail≤1000*(1+(natBits k++tail).length)^2 :=
 PaidPellPrecisionParity.budget_bound k tail
example (k : ℕ) : (!(k.bits.head?.getD false)) = decide (Even k) := PaidPellPrecisionParity.parity_spec k
example (tail : Bits) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidPellPrecisionParity.program (PaidPellPrecisionParity.initial 0 tail)
  ⟨none,default,PaidPellPrecisionParity.finalState 0 tail⟩ (PaidPellPrecisionParity.budget 0 tail) :=
 PaidPellPrecisionParity.source_exec 0 tail
example : PaidPellPrecisionParity.finalState 0 [true,false,false]
 PaidPellPrecisionParity.paritySlot=[true] := by decide
example : PaidPellPrecisionParity.finalState 1 [true,false,false]
 PaidPellPrecisionParity.paritySlot=[false] := by decide
example : PaidPellPrecisionParity.finalState 6 [true,false,false]
 PaidPellPrecisionParity.paritySlot=[true] := by decide
example : PaidPellPrecisionParity.finalState 5 [true,false,false]
 PaidPellPrecisionParity.tailSlot=[false,false,true] := by decide
example : Fintype PaidPellPrecisionParity.Slot := inferInstance
example : Fintype PaidPellPrecisionParity.Label := inferInstance
example : Fintype PaidPellPrecisionParity.Local := inferInstance
