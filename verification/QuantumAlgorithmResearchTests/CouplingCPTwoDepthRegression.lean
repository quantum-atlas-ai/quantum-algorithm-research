import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredTreeLayer
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.QueryWordCore.Circuit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.ReferenceError.MixturePaths
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! Full two-depth executed word on the same bank, including paid transfer
and all failure outputs. The concrete coherent family mixes a zero-total
bank with a nonuniform positive-total bank; no output witness is supplied. -/
namespace Qatlib.CouplingCPTwoDepthRegression
set_option autoImplicit false
set_option maxHeartbeats 500000
open Matrix
open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredTree
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open scoped BigOperators Classical Matrix.Norms.L2Operator Kronecker
attribute [local irreducible] choose rootGraph rootOut width coreWidth word rootWord
  twoDepthWord RegisteredArithmetic.arithmetic RegisteredFrame.width RegisteredFrame.full

example {R : Type} [Fintype R] [DecidableEq R] (c b : ℕ) (hb : 0<b) (hb2 : 2≤b)
    (ψ : Qatlib.Foundations.PureStateMath.QState ((Bool × Reg (4*c)) × R)) :
    ‖toEuclidean_fromVec (((finiteCodeWordMatrix (width c b hb+b) (twoDepthWord c b hb)*
      twoInputs c b hb-twoIdeal c b hb) ⊗ₖ (1 : Matrix R R ℂ)) *ᵥ ψ)‖≤
      (24/((2^b : ℕ) : ℝ))*‖toEuclidean_fromVec ψ‖ := by
  exact (l2_norm_mulVec_fromVec_le _ ψ).trans
    (mul_le_mul_of_nonneg_right (twoDepth_reference_error c b hb hb2) (norm_nonneg _))

example (c b : ℕ) (hb : 0<b) : (twoInputs c b hb).conjTranspose*twoInputs c b hb=1 :=
  twoInputs_gram c b hb

-- Unsigned two-bit leaves (0,0,1,2), whose left parent is zero.
def nonuniform : Reg 8 := ![false,false,false,false,true,false,false,true]
def emptyBank : Reg 8 := fun _ => false
private theorem nonuniform_total : totalMass 2 nonuniform=3 := by decide
private theorem empty_total : totalMass 2 emptyBank=0 := by decide

example (b : ℕ) (hb : 0<b) :
    twoIdeal 2 b hb *ᵥ Qatlib.Foundations.PureStateMath.Ket (false,nonuniform)=
      ∑ p : Bool, ∑ q : Bool,
        (Real.sqrt ((leafMass 2 nonuniform (if p then (if q then 3 else 2) else (if q then 1 else 0)) : ℝ)/3) : ℂ) •
          Qatlib.Foundations.PureStateMath.Ket (leafOutput 2 b hb nonuniform p q) := by
  simpa only [nonuniform_total, Nat.cast_ofNat] using
    twoIdeal_normalized 2 b hb nonuniform (by rw [nonuniform_total]; decide)

-- The all-zero extension is a unit vector, never a zero coefficient frame.
example (b : ℕ) (hb : 0<b) :
    twoIdeal 2 b hb *ᵥ Qatlib.Foundations.PureStateMath.Ket (false,emptyBank)=Qatlib.Foundations.PureStateMath.Ket (leafOutput 2 b hb emptyBank false false) :=
  twoIdeal_zero_total 2 b hb emptyBank empty_total

-- Physical root/MSB and child/LSB are actual prefix and target wires.
example (c b : ℕ) (hb : 0<b) (x : Reg (4*c)) (p q : Bool) :
    leafOutput c b hb x p q ((treePrefix c b hb).castAdd b)=p ∧
      leafOutput c b hb x p q ((treeTarget c b hb).castAdd b)=q :=
  leafOutput_labels c b hb x p q

-- Arbitrary nonzero amplitudes on positive and zero total sectors/reference.
example (b : ℕ) (hb : 0<b) (hb2 : 2≤b) (a z : ℂ) :
    let ψ : Qatlib.Foundations.PureStateMath.QState ((Bool × Reg 8) × Bool) :=
      a • Qatlib.Foundations.PureStateMath.Ket ((false,nonuniform),false)+z • Qatlib.Foundations.PureStateMath.Ket ((false,emptyBank),true)
    ‖toEuclidean_fromVec (((finiteCodeWordMatrix (width 2 b hb+b) (twoDepthWord 2 b hb)*
      twoInputs 2 b hb-twoIdeal 2 b hb) ⊗ₖ (1 : Matrix Bool Bool ℂ)) *ᵥ ψ)‖≤
      (24/((2^b : ℕ) : ℝ))*‖toEuclidean_fromVec ψ‖ := by
  dsimp only
  exact (l2_norm_mulVec_fromVec_le _ _).trans
    (mul_le_mul_of_nonneg_right (twoDepth_reference_error 2 b hb hb2) (norm_nonneg _))

-- Paid transfer preserves the full relative phase of an arbitrary superposition.
example {L : ℕ} (a d : Fin L) (had : a≠d) (x y : Reg L)
    (hx : x d=false) (hy : y d=false) (u v : ℂ) :
    ApplyGate (finiteCodeWordMatrix L (moveWord a d)) (u • Qatlib.Foundations.PureStateMath.Ket x+v • Qatlib.Foundations.PureStateMath.Ket y)=
      u • Qatlib.Foundations.PureStateMath.Ket (Function.update (Function.update x d (x a)) a false)+
      v • Qatlib.Foundations.PureStateMath.Ket (Function.update (Function.update y d (y a)) a false) := by
  simp only [reflectionApplyGate_add,reflectionApplyGate_smul,moveWord_fresh a d had x hx,
    moveWord_fresh a d had y hy]

-- Both full RR words, both directions of both loads, and all b+1 transfers.
example (c b : ℕ) (hb : 0<b) :
    (twoDepthWord c b hb).length=2*(rootLoad c b hb).length+2*(load c b hb).length+
      2*(RegisteredFrame.full (massWidth c) b hb).length+2*(b+1) ∧
    QueryCount (finiteCodeCircuit (width c b hb+b) (twoDepthWord c b hb))=0 ∧
    GateCount (finiteCodeCircuit (width c b hb+b) (twoDepthWord c b hb))=(twoDepthWord c b hb).length := by
  have h:=twoDepth_resources c b hb
  exact ⟨h.2.2.2,h.2.1,h.2.2.1⟩

end Qatlib.CouplingCPTwoDepthRegression
