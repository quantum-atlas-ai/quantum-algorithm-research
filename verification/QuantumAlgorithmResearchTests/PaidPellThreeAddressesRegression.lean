import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellThreeAddresses
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

-- The same child address machine is used on all three original coordinates;
-- only the generic source retains these three actual child-run contracts.
example {qM : ℕ} (M : TM0.Machine Symbol (Fin (qM+1))) (k r s t tR tS tT : ℕ)
 (hR:Runs M (natBits k++natBits r) (natBits (PellGateParameters.meshIndex k r)) tR tR)
 (hS:Runs M (natBits k++natBits s) (natBits (PellGateParameters.meshIndex k s)) tS tS)
 (hT:Runs M (natBits k++natBits t) (natBits (PellGateParameters.meshIndex k t)) tT tT) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (PaidPellThreeAddresses.program M)
  (TM2.init PaidPellThreeAddresses.rawSlot (natBits k++(natBits r++(natBits s++natBits t))).reverse)
  ⟨none,default,Function.update (fun _=>[]) PaidPellThreeAddresses.outputSlot
   (natBits (PellGateParameters.meshIndex k t)++(natBits (PellGateParameters.meshIndex k s)++
    natBits (PellGateParameters.meshIndex k r))).reverse⟩
  (PaidPellThreeAddresses.budget k r s t tR tS tT) :=
 PaidPellThreeAddresses.source_exec M k r s t tR tS tT hR hS hT
example : PaidPellThreeAddresses.coordinate 0=2 ∧ PaidPellThreeAddresses.coordinate 1=1 ∧
 PaidPellThreeAddresses.coordinate 2=0 := by decide
example (k r s t : ℕ) : PaidPellThreeAddresses.output k r s t=
 natBits (PellGateParameters.meshIndex k t)++(natBits (PellGateParameters.meshIndex k s)++
 natBits (PellGateParameters.meshIndex k r)) := rfl
example (word : Bits) (j : PaidPellThreeAddresses.Slot) (h:j≠PaidPellThreeAddresses.outputSlot) :
 PaidPellThreeAddresses.finalState word j=[] := by simp [PaidPellThreeAddresses.finalState,h]
example (word : Bits) : PaidPellThreeAddresses.finalState word PaidPellThreeAddresses.outputSlot=word.reverse :=
 PaidPellThreeAddresses.output_slot word
example : PaidPellThreeAddresses.input 0 1 2 3=natBits 0++(natBits 1++(natBits 2++natBits 3)) := rfl
example (k r s t tR tS tT : ℕ) : PaidPellThreeAddresses.budget k r s t tR tS tT=
 PaidPellPrecisionParity.budget k (PaidPellThreeAddresses.rest r s t)+20+
 PaidNaturalTripleInput.budget r s t+3*PaidWordCopy.budget (natBits k)+
 PaidBinaryMachineCall.budget (natBits k) (natBits r) tR+
 PaidBinaryMachineCall.budget (natBits k) (natBits s) tS+
 PaidBinaryMachineCall.budget (natBits k) (natBits t) tT+
 ((natBits k).length^2+3*(natBits k).length+3)+
 PaidIndexedScoreInputPack.budget (PaidPellThreeAddresses.address k t)
  (PaidPellThreeAddresses.address k s) (PaidPellThreeAddresses.address k r) []+1 := rfl
example : Fintype PaidPellThreeAddresses.Slot := inferInstance
example : Fintype PaidPellThreeAddresses.Local := inferInstance
