import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredEightDepth
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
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
open Qatlib.Concepts.ReferenceError.MixturePaths
open Qatlib.Concepts.ReferenceError.RefTraceError
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! Independent consumers of the actual eight-leaf stage, including MSB order,
the zero-width count boundary, arbitrary coherent banks and physical failures.
The three-stage error includes both paid transfers; general depth remains open. -/
namespace Qatlib.CouplingCPEightLayerRegression
set_option autoImplicit false
set_option maxHeartbeats 500000
open Matrix
open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open RegisteredEight
open scoped BigOperators Classical Kronecker Matrix.Norms.L2Operator
attribute [local irreducible] choose RegisteredEightLayer.width RegisteredEightLayer.word
  RegisteredArithmetic.arithmetic RegisteredFrame.width RegisteredFrame.full

-- First stored prefix is the high bit: H=1,L=0 selects leaves 4 and 5.
example (c : ℕ) (x : Reg (bankWidth c))
    (hH : x (highSlot c)=true) (hL : x (lowSlot c)=false) :
    booleanWordLSBValue (massWidth c) (parent c 2 x)=leafMass c x 4+leafMass c x 5 ∧
    booleanWordLSBValue (massWidth c) (right c 2 x)=leafMass c x 5 := by
  simp only [parent_last_value,right_last_value,hH,hL,Bool.false_eq_true,
    ite_true,ite_false]
  exact ⟨True.intro,True.intro⟩

-- No positive-count or correct-output certificate is passed into this consumer.
example (c : ℕ) (stage : Fin 3) (x : Reg (bankWidth c)) :
    0<booleanWordLSBValue (massWidth c)
      (booleanWordAdderRight (massWidth c) ((choose c stage).value x)) ∧
    booleanWordLSBValue (massWidth c)
      (booleanWordAdderLeft (massWidth c) ((choose c stage).value x))≤
    booleanWordLSBValue (massWidth c)
      (booleanWordAdderRight (massWidth c) ((choose c stage).value x)) := by
  rw [choose_value]
  exact returned_legal c stage x

example (x : Reg (bankWidth 0)) (r : Fin 8) : leafMass 0 x r=0 := by
  simp [leafMass,boolean_word_lsb_value]

-- A non-symmetric bank catches reversing the two stored prefix bits.
def bank : Reg 10 := ![false,false,true,true,true,false,false,false,true,false]
private theorem bank_parent :
    booleanWordLSBValue (massWidth 1) (parent 1 2 bank)=1 := by
  rw [parent_last_value]
  decide +kernel
private theorem bank_right :
    booleanWordLSBValue (massWidth 1) (right 1 2 bank)=0 := by
  rw [right_last_value]
  decide +kernel
example : RegisteredFrame.probability (massWidth 1) ((choose 1 2).value bank)=0 := by
  rw [RegisteredEightLayer.chosen_probability,bank_parent,bank_right]
  norm_num

-- The actual finite word, including all selector/target output columns.
example (c b : ℕ) (hb : 0<b) (stage : Fin 3) (x : Reg (bankWidth c)) :
    finiteCodeWordMatrix (RegisteredEightLayer.width c b hb)
        (RegisteredEightLayer.word c b hb stage)*
      RegisteredEightLayer.columns c b hb x (fun _ => false)=
    RegisteredEightLayer.columns c b hb x (fun _ => false)*
      RegisteredFrame.smallOAA b (RegisteredFrame.smallBlock b
        (RegisteredFrame.probability (massWidth c) (returnedRaw c stage x))) := by
  exact RegisteredEightLayer.word_columns c b hb stage x

-- Same physical input frame for all three bank-controlled rotations.
example (c b : ℕ) (hb : 0<b) (stage : Fin 3) :
    RegisteredEightLayer.allIdeal c b hb stage=
      RegisteredEightLayer.allInputs c b hb*RegisteredEightIdeal.rotation c stage := by
  exact RegisteredEightIdeal.allIdeal_factor c b hb stage

-- Full physical outputs, every bank/prefix/target and every finite reference.
example {R : Type} [Fintype R] [DecidableEq R]
    (c b : ℕ) (hb : 0<b) (hb2 : 2≤b) (stage : Fin 3)
    (ψ : Qatlib.Foundations.PureStateMath.QState ((Bool × Reg (bankWidth c)) × R)) :
    ‖toEuclidean_fromVec (((finiteCodeWordMatrix (RegisteredEightLayer.width c b hb)
        (RegisteredEightLayer.word c b hb stage)*RegisteredEightLayer.allInputs c b hb-
        RegisteredEightLayer.allIdeal c b hb stage) ⊗ₖ (1 : Matrix R R ℂ)) *ᵥ ψ)‖≤
      (12/((2^b : ℕ) : ℝ))*‖toEuclidean_fromVec ψ‖ := by
  exact (l2_norm_mulVec_fromVec_le _ ψ).trans
    (mul_le_mul_of_nonneg_right
      (RegisteredEightLayer.all_reference_error c b hb hb2 stage) (norm_nonneg _))

-- Fees refer to the same physical word in the preceding error statement.
example (c b : ℕ) (hb : 0<b) (stage : Fin 3) :
    (RegisteredEightLayer.word c b hb stage).length=
      2*(RegisteredEightLayer.load c b hb stage).length+
        (RegisteredFrame.full (massWidth c) b hb).length ∧
    GateCount (finiteCodeCircuit (RegisteredEightLayer.width c b hb)
      (RegisteredEightLayer.word c b hb stage))=(RegisteredEightLayer.word c b hb stage).length ∧
    QueryCount (finiteCodeCircuit (RegisteredEightLayer.width c b hb)
      (RegisteredEightLayer.word c b hb stage))=0 := by
  have h:=RegisteredEightLayer.word_resources c b hb stage
  exact ⟨h.2.2.2.1,h.2.2.1,h.2.1⟩

-- No fresh-prefix restriction: the transfer has its complete reversible action.
example (c b : ℕ) (hb : 0<b) (i : Fin 2) :
    finiteCodeWordMatrix (RegisteredEightTransfer.width c b hb)
      (RegisteredEightTransfer.transferWord c b hb i)*RegisteredEightTransfer.E c b hb=
    RegisteredEightTransfer.E c b hb*RegisteredEightTransfer.actionMatrix c i := by
  exact RegisteredEightTransfer.transfer_E c b hb i

example {R : Type} [Fintype R] [DecidableEq R]
    (c b : ℕ) (hb : 0<b) (hb2 : 2≤b) :
    ‖((finiteCodeWordMatrix (RegisteredEightTransfer.width c b hb)
      (RegisteredEightTransfer.threeWord c b hb)*RegisteredEightTransfer.E c b hb-
      RegisteredEightTransfer.E c b hb*RegisteredEightDepth.ideal c) ⊗ₖ
      (1 : Matrix R R ℂ))‖≤36/((2^b : ℕ) : ℝ) := by
  exact RegisteredEightDepth.three_reference_error c b hb hb2

example (c b : ℕ) (hb : 0<b) :
    (RegisteredEightTransfer.threeWord c b hb).length=
      2*((RegisteredEightLayer.load c b hb 0).length+(RegisteredEightLayer.load c b hb 1).length+
        (RegisteredEightLayer.load c b hb 2).length)+
      3*(RegisteredFrame.full (massWidth c) b hb).length+4*(b+1) := by
  exact (RegisteredEightTransfer.three_resources c b hb).2.2.2

end Qatlib.CouplingCPEightLayerRegression
