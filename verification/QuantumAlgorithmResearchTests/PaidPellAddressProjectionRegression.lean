import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellAddressProjection
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive
example (q c m : ℕ) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidPellAddressProjection.program
  (TM2.init PaidPellAddressProjection.rawSlot (natBits q++(natBits c++natBits m)).reverse)
  ⟨none,default,Function.update (fun _=>[]) PaidPellAddressProjection.outputSlot (natBits m).reverse⟩
  (PaidPellAddressProjection.budget q c m) := PaidPellAddressProjection.source_exec q c m
example : ∃ (states coef : ℕ) (M : TM0.Machine Symbol (Fin (states+1))),0<coef ∧ ∀ q c m : ℕ,
 Runs M (natBits q++(natBits c++natBits m)) (natBits m)
  (coef*(1+(natBits q++(natBits c++natBits m)).length)^2)
  (coef*(1+(natBits q++(natBits c++natBits m)).length)^2) := PaidPellAddressProjection.raw_projection
example : PaidPellAddressProjection.outputSlot=PaidNaturalTripleInput.fieldSlot 2 := rfl
example (q c m : ℕ) : PaidPellAddressProjection.budget q c m≤
 3000*(1+(natBits q++(natBits c++natBits m)).length)^2 := PaidPellAddressProjection.budget_bound q c m
example (m : ℕ) : PaidPellAddressProjection.finalState m (PaidNaturalTripleInput.fieldSlot 0)=[] := by
 simp [PaidPellAddressProjection.finalState,PaidPellAddressProjection.outputSlot,PaidNaturalTripleInput.fieldSlot]
example (m : ℕ) : PaidPellAddressProjection.finalState m (PaidNaturalTripleInput.fieldSlot 1)=[] := by
 simp [PaidPellAddressProjection.finalState,PaidPellAddressProjection.outputSlot,PaidNaturalTripleInput.fieldSlot]
example : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidPellAddressProjection.program (PaidPellAddressProjection.initial 0 1 0)
 ⟨none,default,PaidPellAddressProjection.finalState 0⟩ (PaidPellAddressProjection.budget 0 1 0) :=
 PaidPellAddressProjection.source_exec 0 1 0
example : Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution PaidPellAddressProjection.program (PaidPellAddressProjection.initial 1 0 6)
 ⟨none,default,PaidPellAddressProjection.finalState 6⟩ (PaidPellAddressProjection.budget 1 0 6) :=
 PaidPellAddressProjection.source_exec 1 0 6
