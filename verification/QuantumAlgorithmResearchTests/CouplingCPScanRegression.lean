import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanDepth
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanProbability
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGAdder
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGAdderData
open Qatlib.Concepts.MatrixAccess.RitzPipeline
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.ReferenceError.RefTraceError
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! Independent symbolic consumers of the actual arbitrary-height leaf scan,
registered word, target-only transfers, full-row reference error and fees.
p=0 means one actual RR depth and two leaves, not the outer height-zero case.
No claim of normalized leaf preparation or original source-channel closure is
made here. Actual selector failures remain in the shared physical core. -/
namespace Qatlib.CouplingCPScanRegression
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000
open Matrix
open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open RegisteredScanMass
open scoped BigOperators Classical Kronecker Matrix.Norms.L2Operator
attribute [local irreducible] RegisteredScanChooser.choose RegisteredScanLayer.width RegisteredScanLayer.word
  RegisteredScanDepth.treeWord RegisteredScanDepth.treeIdeal
  RegisteredArithmetic.arithmetic RegisteredFrame.width RegisteredFrame.full

-- Literal actual node bill, shared across stages rather than a supplied oracle.
example (c p : ℕ) (stage : Fin (p+1)) :
    (RegisteredScanChooser.choose c p stage).nodes=
      slots p*(16*massWidth c p+3*(p+1))+16*massWidth c p+6 := by
  exact RegisteredScanChooser.choose_nodes c p stage
example (c p : ℕ) (stage : Fin (p+1)) (x : Reg (bankWidth c p)) :
    (RegisteredScanChooser.choose c p stage).value x=
      booleanWordAdderInput (massWidth c p)
        (if parentMass c p stage x≠0 then
          booleanWordEncode (massWidth c p) (rightMass c p stage x) else fun _=>false)
        (if parentMass c p stage x≠0 then
          booleanWordEncode (massWidth c p) (parentMass c p stage x)
         else fun j=>decide (j.val=0)) := by
  exact RegisteredScanChooser.choose_value c p stage x

-- Exact fractions come from the constructed graph's output and its executed guard.
example (c p : ℕ) (stage : Fin (p+1)) (x : Reg (bankWidth c p)) :
    RegisteredFrame.probability (massWidth c p) ((RegisteredScanChooser.choose c p stage).value x)=
      if parentMass c p stage x=0 then 0 else
        (rightMass c p stage x : ℚ)/(parentMass c p stage x : ℚ) := by
  exact RegisteredScanProbability.chosen_probability c p stage x

-- Every unknown bank is legal; no positivity/count/overflow certificate is supplied.
example (c p : ℕ) (stage : Fin (p+1)) (x : Reg (bankWidth c p)) :
    0<booleanWordLSBValue (massWidth c p)
      (booleanWordAdderRight (massWidth c p) ((RegisteredScanChooser.choose c p stage).value x)) ∧
    booleanWordLSBValue (massWidth c p)
      (booleanWordAdderLeft (massWidth c p) ((RegisteredScanChooser.choose c p stage).value x))≤
      booleanWordLSBValue (massWidth c p)
        (booleanWordAdderRight (massWidth c p) ((RegisteredScanChooser.choose c p stage).value x)) := by
  rw [RegisteredScanChooser.choose_value]
  exact RegisteredScanChooser.returned_legal c p stage x
example (c p : ℕ) (stage : Fin (p+1)) (x : Reg (bankWidth c p))
    (n : ℕ) (hn : n<slots p) :
    partialParentMass c p stage x n+
      (if prefixHit c p stage x ⟨n,hn⟩ then leafMass c p x ⟨n,hn⟩ else 0)<2^(massWidth c p) := by
  exact partialParentMass_add_lt_pow c p stage x n hn

-- MSB-first scan convention, including the final low bit and empty prefix.
example (p : ℕ) (r : Fin (slots p)) : slotBit p r 0=r.val.testBit p := by
  simp [slotBit]
example (p : ℕ) (r : Fin (slots p)) : slotBit p r p=r.val.testBit 0 := by
  simp [slotBit]
example (c p : ℕ) (x : Reg (bankWidth c p)) (r : Fin (slots p)) :
    prefixHit c p ⟨0,by omega⟩ x r=true := by
  exact prefixHit_zero c p x r

-- Zero-width leaves have zero mass even with arbitrary stored prefix values.
example (p : ℕ) (x : Reg (bankWidth 0 p)) (r : Fin (slots p)) : leafMass 0 p x r=0 := by
  simp [leafMass,boolean_word_lsb_value]
private theorem zero_parent (p : ℕ) (stage : Fin (p+1)) (x : Reg (bankWidth 0 p)) :
    parentMass 0 p stage x=0 := by
  simp [parentMass,parentTerm,leafMass,boolean_word_lsb_value]
example (p : ℕ) (stage : Fin (p+1)) (x : Reg (bankWidth 0 p)) :
    (RegisteredScanChooser.choose 0 p stage).value x=
      booleanWordAdderInput (massWidth 0 p) (fun _=>false) (fun j=>decide (j.val=0)) := by
  rw [RegisteredScanChooser.choose_value]
  simp [RegisteredScanChooser.returnedRaw,RegisteredScanChooser.numerator,
    RegisteredScanChooser.denominator,zero_parent]
example (p : ℕ) (stage : Fin (p+1)) (x : Reg (bankWidth 0 p)) :
    RegisteredFrame.probability (massWidth 0 p) ((RegisteredScanChooser.choose 0 p stage).value x)=0 := by
  rw [RegisteredScanChooser.choose_value]
  exact RegisteredScanProbability.zero_width_probability p stage x

-- Sixteen unequal leaves, with only the three stored prefix bits changed.
-- The LSB-first two-bit counts are [0,0,3,1,0,0,0,0,1,2,0,0,0,0,0,0].
private def sixteenLeafBits : Reg 32 :=
  ![false,false,false,false,true,true,true,false,
    false,false,false,false,false,false,false,false,
    true,false,false,true,false,false,false,false,
    false,false,false,false,false,false,false,false]
private def sixteenBank (pref : Reg 3) : Reg 35 :=
  (regAppendEquiv 32 3).symm (sixteenLeafBits,pref)
private def bank100 : Reg (bankWidth 2 3) := sixteenBank ![true,false,false]
private def bank001 : Reg (bankWidth 2 3) := sixteenBank ![false,false,true]

example : ((regAppendEquiv 32 3) bank100).1=sixteenLeafBits ∧
    ((regAppendEquiv 32 3) bank001).1=sixteenLeafBits := by
  simp [bank100,bank001,sixteenBank]
-- These kernel computations inspect only sixteen Mass slots, never the large DAG.
example : (List.finRange (slots 3)).filter (fun r => prefixHit 2 3 3 bank100 r)=
    [⟨8,by decide⟩,⟨9,by decide⟩] := by
  decide +kernel
example : (List.finRange (slots 3)).filter (fun r => prefixHit 2 3 3 bank001 r)=
    [⟨2,by decide⟩,⟨3,by decide⟩] := by
  decide +kernel
private theorem bank100_parent : parentMass 2 3 3 bank100=3 := by decide +kernel
private theorem bank100_right : rightMass 2 3 3 bank100=2 := by decide +kernel
private theorem bank001_parent : parentMass 2 3 3 bank001=4 := by decide +kernel
private theorem bank001_right : rightMass 2 3 3 bank001=1 := by decide +kernel

private theorem bank100_probability :
    RegisteredFrame.probability (massWidth 2 3) ((RegisteredScanChooser.choose 2 3 3).value bank100)=
      (2/3 : ℚ) := by
  rw [RegisteredScanProbability.chosen_probability,bank100_parent,bank100_right]
  norm_num
private theorem bank001_probability :
    RegisteredFrame.probability (massWidth 2 3) ((RegisteredScanChooser.choose 2 3 3).value bank001)=
      (1/4 : ℚ) := by
  rw [RegisteredScanProbability.chosen_probability,bank001_parent,bank001_right]
  norm_num
-- Reversing the stored MSB order changes the actual graph's returned fraction.
example : RegisteredFrame.probability (massWidth 2 3)
      ((RegisteredScanChooser.choose 2 3 3).value bank100)≠
    RegisteredFrame.probability (massWidth 2 3)
      ((RegisteredScanChooser.choose 2 3 3).value bank001) := by
  rw [bank100_probability,bank001_probability]
  norm_num

-- p=0 is still a real one-stage word; there are no transfer wires to allocate.
example : slots 0=2 := rfl
example (c b : ℕ) (hb : 0<b) :
    RegisteredScanDepth.treeWord c 0 b hb=RegisteredScanLayer.word c 0 b hb 0 := by
  simp [RegisteredScanDepth.treeWord,RegisteredScanDepth.wordFrom]
example (c : ℕ) :
    RegisteredScanDepth.treeIdeal c 0=RegisteredScanIdeal.rotation c 0 0 := by
  simp [RegisteredScanDepth.treeIdeal,RegisteredScanDepth.idealFrom]

-- No spill and no fresh-prefix/selector restriction in this physical action.
example (c p b : ℕ) (hb : 0<b) (i : Fin p) (x : Reg (bankWidth c p))
    (raw : Reg (2*massWidth c p)) (y : Reg b) (t : Bool) :
    ApplyGate (finiteCodeWordMatrix (RegisteredScanLayer.width c p b hb)
      (RegisteredScanTransfer.transferWord c p b hb i))
      (Qatlib.Foundations.PureStateMath.Ket (RegisteredScanLayer.frame c p b hb x raw y t))=
      Qatlib.Foundations.PureStateMath.Ket (RegisteredScanLayer.frame c p b hb (RegisteredScanTransfer.action c p i (t,x)).2 raw y
        (RegisteredScanTransfer.action c p i (t,x)).1) := by
  exact RegisteredScanTransfer.transfer_basis c p b hb i x raw y t
example (c p b : ℕ) (hb : 0<b) (i : Fin p) :
    finiteCodeWordMatrix (RegisteredScanLayer.width c p b hb)
      (RegisteredScanTransfer.transferWord c p b hb i)*RegisteredScanLayer.allInputs c p b hb=
    RegisteredScanLayer.allInputs c p b hb*RegisteredScanTransfer.actionMatrix c p i := by
  exact RegisteredScanTransfer.transfer_E c p b hb i
example (c p b : ℕ) (hb : 0<b) (i : Fin p) :
    finiteWordLegal (RegisteredScanLayer.width c p b hb)
      (RegisteredScanTransfer.transferWord c p b hb i)=true ∧
      (RegisteredScanTransfer.transferWord c p b hb i).length=2 := by
  exact RegisteredScanTransfer.transfer_resources c p b hb i

-- The two-CX transfer is not its own inverse, including at a symbolic bank size.
example (c p : ℕ) (i : Fin p) :
    RegisteredScanTransfer.action c p i
      (RegisteredScanTransfer.action c p i (true,fun _=>false))≠(true,fun _=>false) := by
  intro h
  have hh:=congrArg (fun v : Bool × Reg (bankWidth c p) => v.2 (prefixSlot c p i)) h
  simp [RegisteredScanTransfer.action] at hh

-- Independent complete operator type: all physical rows, banks/targets, finite references.
example {R : Type} [Fintype R] [DecidableEq R]
    (c p b : ℕ) (hb : 0<b) (hb2 : 2≤b) :
    ‖((finiteCodeWordMatrix (RegisteredScanLayer.width c p b hb)
      (RegisteredScanDepth.treeWord c p b hb)*RegisteredScanLayer.allInputs c p b hb-
      RegisteredScanLayer.allInputs c p b hb*RegisteredScanDepth.treeIdeal c p) ⊗ₖ
      (1 : Matrix R R ℂ))‖≤12*((p+1 : ℕ) : ℝ)/((2^b : ℕ) : ℝ) := by
  exact RegisteredScanDepth.tree_reference_error c p b hb hb2
example {R : Type} [Fintype R] [DecidableEq R]
    (c p b : ℕ) (hb : 0<b) (hb2 : 2≤b)
    (ψ : Qatlib.Foundations.PureStateMath.QState ((Bool × Reg (bankWidth c p)) × R)) :
    ‖toEuclidean_fromVec (((finiteCodeWordMatrix (RegisteredScanLayer.width c p b hb)
      (RegisteredScanDepth.treeWord c p b hb)*RegisteredScanLayer.allInputs c p b hb-
      RegisteredScanLayer.allInputs c p b hb*RegisteredScanDepth.treeIdeal c p) ⊗ₖ
      (1 : Matrix R R ℂ)) *ᵥ ψ)‖≤
      (12*((p+1 : ℕ) : ℝ)/((2^b : ℕ) : ℝ))*‖toEuclidean_fromVec ψ‖ := by
  exact (l2_norm_mulVec_fromVec_le _ ψ).trans
    (mul_le_mul_of_nonneg_right
      (RegisteredScanDepth.tree_reference_error c p b hb hb2) (norm_nonneg _))

-- The actual word in that error statement pays for every stage and each two-CX move.
example (c p b : ℕ) (hb : 0<b) :
    finiteWordLegal (RegisteredScanLayer.width c p b hb) (RegisteredScanDepth.treeWord c p b hb)=true ∧
    QueryCount (finiteCodeCircuit (RegisteredScanLayer.width c p b hb)
      (RegisteredScanDepth.treeWord c p b hb))=0 ∧
    GateCount (finiteCodeCircuit (RegisteredScanLayer.width c p b hb)
      (RegisteredScanDepth.treeWord c p b hb))=(RegisteredScanDepth.treeWord c p b hb).length ∧
    (RegisteredScanDepth.treeWord c p b hb).length=(RegisteredScanLayer.word c p b hb 0).length+
      ((List.finRange p).map (fun i => 2+(RegisteredScanLayer.word c p b hb i.succ).length)).sum := by
  exact RegisteredScanDepth.tree_resources c p b hb

example (c p b : ℕ) (hb : 0<b) :
    GateCount (finiteCodeCircuit (RegisteredScanLayer.width c p b hb)
      (RegisteredScanDepth.treeWord c p b hb))≤
      (p+1)*RegisteredScanDepth.stageGateBound c p b+2*p := by
  exact RegisteredScanDepth.tree_gate_bound c p b hb

end Qatlib.CouplingCPScanRegression
