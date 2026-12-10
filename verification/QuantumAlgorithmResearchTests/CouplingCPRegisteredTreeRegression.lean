import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredTreeLayer
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.QueryWordCore.Circuit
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

/-! Actual sums/mux/guard/load/full OAA/paid unload on a nonempty prefix.
The two concrete addresses include a zero parent with nonzero coherent input;
its (0,1) fallback is executed by the graph rather than assumed as a witness. -/
namespace Qatlib.CouplingCPRegisteredTreeRegression
set_option autoImplicit false
set_option maxHeartbeats 500000
open Matrix
open QuantumAlgorithmResearch.CouplingCPCharacterization
open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredTree
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open scoped BigOperators Classical Matrix.Norms.L2Operator Kronecker
attribute [local irreducible] choose width coreWidth word RegisteredArithmetic.arithmetic RegisteredFrame.width RegisteredFrame.full

-- Every original unsigned bank, arbitrary initial selector/target columns.
example (c b : ℕ) (hb : 0<b) (x : Reg (bankWidth c)) :
    finiteCodeWordMatrix (width c b hb) (word c b hb)*columns c b hb x (fun _ => false)=
      columns c b hb x (fun _ => false)*RegisteredFrame.smallOAA b
        (RegisteredFrame.smallBlock b (RegisteredFrame.probability (massWidth c) (returnedRaw c x))) := by
  exact word_columns c b hb x

example {R : Type} [Fintype R] [DecidableEq R] (c b : ℕ) (hb : 0<b) (hb2 : 2≤b)
    (ψ : Qatlib.Foundations.PureStateMath.QState ((Bool × Reg (bankWidth c)) × R)) :
    ‖toEuclidean_fromVec (((finiteCodeWordMatrix (width c b hb) (word c b hb)*allInputs c b hb-
        allIdeal c b hb) ⊗ₖ (1 : Matrix R R ℂ)) *ᵥ ψ)‖≤
      (12/((2^b : ℕ) : ℝ))*‖toEuclidean_fromVec ψ‖ := by
  exact (l2_norm_mulVec_fromVec_le _ ψ).trans
    (mul_le_mul_of_nonneg_right (all_reference_error c b hb hb2) (norm_nonneg _))

-- Four 1-bit counts (0,0,1,1); the last bit is the actual nonempty prefix.
def bank (t : Bool) : Reg 5 := ![false,false,true,true,t]

private theorem bank_parent (t : Bool) :
    booleanWordLSBValue (massWidth 1) (parent 1 (bank t))=(if t then 2 else 0) := by
  have hc : bank t (branchSlot 1)=t := by cases t <;> rfl
  unfold parent
  rw [hc]
  cases t
  · rw [ite_eq_right (by decide),parent_value]
    decide
  · rw [ite_eq_left rfl,parent_value]
    decide

private theorem bank_right (t : Bool) :
    booleanWordLSBValue (massWidth 1) (right 1 (bank t))=(if t then 1 else 0) := by
  cases t <;> decide

-- Actual graph output is a legal positive-denominator raw pair, even at zero.
example (t : Bool) :
    0<booleanWordLSBValue (massWidth 1) (booleanWordAdderRight (massWidth 1) ((choose 1).value (bank t))) ∧
    booleanWordLSBValue (massWidth 1) (booleanWordAdderLeft (massWidth 1) ((choose 1).value (bank t)))≤
      booleanWordLSBValue (massWidth 1) (booleanWordAdderRight (massWidth 1) ((choose 1).value (bank t))) := by
  rw [choose_value]
  exact returned_legal 1 (bank t)

example (t : Bool) : RegisteredFrame.probability (massWidth 1) ((choose 1).value (bank t))=
    (if t then 1/2 else 0 : ℚ) := by
  rw [chosen_probability,bank_parent,bank_right]
  cases t <;> norm_num

-- Nonzero amplitudes on both addresses, correlated with target and reference.
example (b : ℕ) (hb : 0<b) (hb2 : 2≤b) (a z : ℂ) :
    let ψ : Qatlib.Foundations.PureStateMath.QState ((Bool × Reg (bankWidth 1)) × Bool) :=
      a • Qatlib.Foundations.PureStateMath.Ket ((false,bank false),false)+z • Qatlib.Foundations.PureStateMath.Ket ((true,bank true),true)
    ‖toEuclidean_fromVec (((finiteCodeWordMatrix (width 1 b hb) (word 1 b hb)*allInputs 1 b hb-
      allIdeal 1 b hb) ⊗ₖ (1 : Matrix Bool Bool ℂ)) *ᵥ ψ)‖≤
      (12/((2^b : ℕ) : ℝ))*‖toEuclidean_fromVec ψ‖ := by
  dsimp only
  exact (l2_norm_mulVec_fromVec_le _ _).trans
    (mul_le_mul_of_nonneg_right (all_reference_error 1 b hb hb2) (norm_nonneg _))

-- The same executed whole word pays source computation/copy in both directions.
example (c b : ℕ) (hb : 0<b) :
    (word c b hb).length=2*(load c b hb).length+(RegisteredFrame.full (massWidth c) b hb).length ∧
      GateCount (finiteCodeCircuit (width c b hb) (word c b hb))=(word c b hb).length ∧
      QueryCount (finiteCodeCircuit (width c b hb) (word c b hb))=0 := by
  have h:=word_resources c b hb
  exact ⟨h.2.2.2.1,h.2.2.1,h.2.1⟩

end Qatlib.CouplingCPRegisteredTreeRegression
