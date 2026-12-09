import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidNaturalTripleInput
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidNaturalTripleInput

-- Sole original tape, three separate original codec outputs, no byproducts.
example (q c a : ℕ) : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
 (TM2.init rawSlot (natBits q++(natBits c++natBits a)).reverse)
 ⟨none,default,finalState q c a⟩ (budget q c a) := source_exec q c a
example (q c a : ℕ) : finalState q c a (fieldSlot 0)=(natBits q).reverse := rfl
example (q c a : ℕ) : finalState q c a (fieldSlot 1)=(natBits c).reverse := rfl
example (q c a : ℕ) : finalState q c a (fieldSlot 2)=(natBits a).reverse := rfl
example (q c a : ℕ) (j : Slot) (h:∀ i,fieldSlot i≠j) : finalState q c a j=[] :=
 scratch_clear q c a j h
example (q c a : ℕ) : budget q c a ≤ 2000*(1+(natBits q++(natBits c++natBits a)).length)^2 :=
 budget_bound q c a
-- An empty Nat.bits payload still has a nonempty canonical field.
example : input 0 0 0=natBits 0++(natBits 0++natBits 0) := rfl
example : finalState 1 1 0 (fieldSlot 0)=(natBits 1).reverse := rfl
example : finalState 1 1 0 (fieldSlot 1)=(natBits 1).reverse := rfl
example : finalState 1 1 0 (fieldSlot 2)=(natBits 0).reverse := rfl
example : input 0 0 0=[false,false,false] := by decide
example : finalState 1 1 0 (fieldSlot 0)=[true,false,true] := by decide
example : finalState 1 1 0 (fieldSlot 2)=[false] := by decide
