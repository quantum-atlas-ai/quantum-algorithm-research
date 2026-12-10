import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidNaturalComparison
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.BinaryCompare
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

-- The original two fields are the sole input; there are no supplied binary
-- value words, comparison Tags, flags or subroutine execution premises.
example (a b : ℕ) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidNaturalComparison.program
  (TM2.init PaidNaturalComparison.rawSlot (natBits a++natBits b).reverse)
  ⟨none,default,Function.update (fun _=>[]) PaidNaturalComparison.outputSlot [decide (a≤b)]⟩
  (10000*(1+(natBits a++natBits b).length)^2) :=
 PaidNaturalComparison.source_exec a b

example :
 ∃ (states coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
 ∀ a b : ℕ, Runs M (natBits a++natBits b) [decide (a≤b)]
  (coef*(1+(natBits a++natBits b).length)^2)
  (coef*(1+(natBits a++natBits b).length)^2) :=
 PaidNaturalComparison.raw_le

-- Inclusive comparison: zero and all ties return true on the same source.
example (a : ℕ) : PaidNaturalComparison.finalState a a PaidNaturalComparison.outputSlot=[true] := by
 simp [PaidNaturalComparison.finalState,PaidNaturalComparison.outputSlot]
example : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidNaturalComparison.program
 (PaidNaturalComparison.initial 0 0)
 ⟨none,default,Function.update (fun _=>[]) PaidNaturalComparison.outputSlot [true]⟩
 (PaidNaturalComparison.budget 0 0) := PaidNaturalComparison.source_exec 0 0
example : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidNaturalComparison.program
 (PaidNaturalComparison.initial 0 7)
 ⟨none,default,Function.update (fun _=>[]) PaidNaturalComparison.outputSlot [true]⟩
 (PaidNaturalComparison.budget 0 7) := PaidNaturalComparison.source_exec 0 7
example : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidNaturalComparison.program
 (PaidNaturalComparison.initial 8 7)
 ⟨none,default,Function.update (fun _=>[]) PaidNaturalComparison.outputSlot [false]⟩
 (PaidNaturalComparison.budget 8 7) := PaidNaturalComparison.source_exec 8 7

-- The mathematical bridge uses the verified little-endian binary comparator.
example (a b : ℕ) :
 PaidNaturalComparison.tagLe (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.BinaryCompare.compareAux .eq a.bits b.bits)=decide (a≤b) :=
 PaidNaturalComparison.tag_spec a b
example (a b : ℕ) : PaidNaturalComparison.finalState a b .raw=[] := by
 simp [PaidNaturalComparison.finalState,PaidNaturalComparison.outputSlot]
example (a b : ℕ) : PaidNaturalComparison.finalState a b .reader=[] := by
 simp [PaidNaturalComparison.finalState,PaidNaturalComparison.outputSlot]
example (a b : ℕ) : PaidNaturalComparison.finalState a b .junk=[] := by
 simp [PaidNaturalComparison.finalState,PaidNaturalComparison.outputSlot]
example (a b : ℕ) (side : Bool) : PaidNaturalComparison.finalState a b (.bank side)=[] := by
 simp [PaidNaturalComparison.finalState,PaidNaturalComparison.outputSlot]
example : Fintype PaidNaturalComparison.Slot := inferInstance
example : Fintype PaidNaturalComparison.Label := inferInstance
example : Fintype PaidNaturalComparison.Local := inferInstance
