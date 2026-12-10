import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidPellMeshColdInput
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive

-- Three fixed child contracts are the only generic premises. The source starts
-- on just the two original canonical natural fields, without prepared q/c,
-- frames, binary banks or a supplied parity flag.
example {qC qF qL : ℕ}
 (C : TM0.Machine Symbol (Fin (qC+1))) (F : TM0.Machine Symbol (Fin (qF+1)))
 (L : TM0.Machine Symbol (Fin (qL+1))) (k r tC tF tL : ℕ)
 (hC:Runs C (natBits k) (PaidPellMeshColdInput.coefficientWord k) tC tC)
 (hF:Runs F (PaidPellMeshColdInput.prepWord k r) (PaidPellMeshColdInput.loopWord k r) tF tF)
 (hL:Runs L (PaidPellMeshColdInput.loopWord k r) (PaidPellMeshColdInput.output k r) tL tL) :
 Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution (PaidPellMeshColdInput.program C F L)
  (TM2.init PaidPellMeshColdInput.rawSlot (natBits k++natBits r).reverse)
  ⟨none,default,Function.update (fun _=>[]) PaidPellMeshColdInput.outputSlot
    (PaidPellMeshColdInput.output k r).reverse⟩
  (PaidPellMeshColdInput.budget k r tC tF tL) :=
 PaidPellMeshColdInput.source_exec C F L k r tC tF tL hC hF hL
example (k r : ℕ) : PaidPellMeshColdInput.finalState (PaidPellMeshColdInput.output k r)
 PaidPellMeshColdInput.outputSlot=(PaidPellMeshColdInput.output k r).reverse :=
 PaidPellMeshColdInput.output_slot _
example (word : Bits) (j : PaidPellMeshColdInput.Slot) (h:j≠PaidPellMeshColdInput.outputSlot) :
 PaidPellMeshColdInput.finalState word j=[] := by simp [PaidPellMeshColdInput.finalState,h]
example (k r : ℕ) : PaidPellMeshColdInput.output k r=
 natBits (PellGateParameters.denominator k)++(natBits (PellMeshAddressRecurrence.coefficient k)++
 natBits (PellGateParameters.meshIndex k r)) := rfl
example (k r : ℕ) : PaidPellMeshColdInput.loopWord k r=
 natBits r++framed (natBits (PellGateParameters.denominator k)++
 (natBits (PellMeshAddressRecurrence.coefficient k)++natBits 0)) := rfl
example : PaidPellMeshColdInput.input 0 0=natBits 0++natBits 0 := rfl
example : Fintype PaidPellMeshColdInput.Slot := inferInstance
example : Fintype PaidPellMeshColdInput.Local := inferInstance
