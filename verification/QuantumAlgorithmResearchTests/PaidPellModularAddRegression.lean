import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellModularAdd
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks

set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

-- Generic source consumers have three actual fixed child contracts. The raw
-- resource consumer selects those machines; no parsed input bank is supplied.
example {qD qE qS : ℕ}
 (R : TM0.Machine Symbol (Fin (qD+1))) (E : TM0.Machine Symbol (Fin (qE+1)))
 (S : TM0.Machine Symbol (Fin (qS+1))) (q c a tA tC tS : ℕ)
 (hA:Runs R (natBits a++natBits c) (natBits (a+c)) tA tA)
 (hC:Runs E (natBits q++natBits (a+c)) [decide (q ≤ a+c)] tC tC)
 (hS:Runs S (natBits (a+c)++natBits q) (natBits (a+c-q)) tS tS) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (PaidPellModularAdd.program R E S)
  (TM2.init PaidPellModularAdd.rawSlot (natBits q++(natBits c++natBits a)).reverse)
  ⟨none,default,Function.update (fun _=>[]) PaidPellModularAdd.outputSlot
   (natBits q++(natBits c++natBits (if q ≤ a+c then a+c-q else a+c))).reverse⟩
  (PaidPellModularAdd.budget q c a tA tC tS) :=
 PaidPellModularAdd.source_exec R E S q c a tA tC tS hA hC hS

-- Equality must really take the subtraction branch: c=q=1 and a=0 returns 0.
example {qD qE qS : ℕ}
 (R : TM0.Machine Symbol (Fin (qD+1))) (E : TM0.Machine Symbol (Fin (qE+1)))
 (S : TM0.Machine Symbol (Fin (qS+1))) (tA tC tS : ℕ)
 (hA:Runs R (natBits 0++natBits 1) (natBits 1) tA tA)
 (hC:Runs E (natBits 1++natBits 1) [true] tC tC)
 (hS:Runs S (natBits 1++natBits 1) (natBits 0) tS tS) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (PaidPellModularAdd.program R E S) (PaidPellModularAdd.initial 1 1 0)
  ⟨none,default,PaidPellModularAdd.finalState (natBits 1++(natBits 1++natBits 0))⟩
  (PaidPellModularAdd.budget 1 1 0 tA tC tS) :=
 PaidPellModularAdd.source_exec R E S 1 1 0 tA tC tS hA hC hS

-- A false singleton comparison flag preserves the sum, including zero.
example {qD qE qS : ℕ}
 (R : TM0.Machine Symbol (Fin (qD+1))) (E : TM0.Machine Symbol (Fin (qE+1)))
 (S : TM0.Machine Symbol (Fin (qS+1))) (tA tC tS : ℕ)
 (hA:Runs R (natBits 0++natBits 0) (natBits 0) tA tA)
 (hC:Runs E (natBits 5++natBits 0) [false] tC tC)
 (hS:Runs S (natBits 0++natBits 5) (natBits 0) tS tS) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (PaidPellModularAdd.program R E S) (PaidPellModularAdd.initial 5 0 0)
  ⟨none,default,PaidPellModularAdd.finalState (natBits 5++(natBits 0++natBits 0))⟩
  (PaidPellModularAdd.budget 5 0 0 tA tC tS) :=
 PaidPellModularAdd.source_exec R E S 5 0 0 tA tC tS hA hC hS

example (word : Bits) : PaidPellModularAdd.finalState word PaidPellModularAdd.rawSlot=[] := by
 simp [PaidPellModularAdd.finalState,PaidPellModularAdd.outputSlot,PaidPellModularAdd.rawSlot]
example (word : Bits) : PaidPellModularAdd.finalState word .flag=[] := by
 simp [PaidPellModularAdd.finalState,PaidPellModularAdd.outputSlot]
example (word : Bits) : PaidPellModularAdd.finalState word .sum=[] := by
 simp [PaidPellModularAdd.finalState,PaidPellModularAdd.outputSlot]
example (word : Bits) : PaidPellModularAdd.finalState word .reduced=[] := by
 simp [PaidPellModularAdd.finalState,PaidPellModularAdd.outputSlot]
example : Fintype PaidPellModularAdd.Slot := inferInstance
example (qD qE qS : ℕ) : Fintype (PaidPellModularAdd.Label qD qE qS) := inferInstance
example : Fintype PaidPellModularAdd.Local := inferInstance
