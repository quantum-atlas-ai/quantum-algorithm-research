import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidNaturalPrefix
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

-- The whole arbitrary tail is physically drained, rather than supplied as a
-- slice or assumed empty. The finite parser register is reset after draining.
example (n : ℕ) (tail : Bits) :
    Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidNaturalPrefix.program
      (TM2.init PaidNaturalPrefix.rawSlot (natBits n++tail).reverse)
      ⟨none,default,Function.update (fun _=>[]) PaidNaturalPrefix.outputSlot (natBits n).reverse⟩
      (PaidNaturalPrefix.budget n tail) := PaidNaturalPrefix.source_exec n tail
example : ∃ (states coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧
    ∀ (n : ℕ) (tail : Bits),Runs M (natBits n++tail) (natBits n)
      (coef*(1+(natBits n++tail).length)^2) (coef*(1+(natBits n++tail).length)^2) :=
  PaidNaturalPrefix.raw_prefix
example (n : ℕ) (tail : Bits) : PaidNaturalPrefix.budget n tail≤1000*(1+(natBits n++tail).length)^2 :=
  PaidNaturalPrefix.budget_bound n tail
example (n : ℕ) : PaidNaturalPrefix.finalState n .reader=[] := by simp [PaidNaturalPrefix.finalState,PaidNaturalPrefix.outputSlot]
example (n : ℕ) : PaidNaturalPrefix.finalState n .value=[] := by simp [PaidNaturalPrefix.finalState,PaidNaturalPrefix.outputSlot]
example : PaidNaturalPrefix.finalState 0 PaidNaturalPrefix.outputSlot=[false] := rfl
example : PaidNaturalPrefix.input 0 [true,false,true]=[false,true,false,true] := rfl
example (n : ℕ) : PaidNaturalPrefix.input n []=natBits n := by simp [PaidNaturalPrefix.input]
example : Fintype PaidNaturalPrefix.Slot := inferInstance
example : Fintype PaidNaturalPrefix.Label := inferInstance
example : Fintype PaidNaturalPrefix.Local := inferInstance
