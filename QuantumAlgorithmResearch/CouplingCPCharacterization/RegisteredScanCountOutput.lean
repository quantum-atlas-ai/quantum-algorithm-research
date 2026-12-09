import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanCountWord
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanSourceBank
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGData
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-! The explicit cleaned ideal column of the same count-load / scan / paid
count-adjoint word. Only the ideal column has its count leaves zero. Actual
failure rows remain in the previously established full-output error bound;
this module does not assert exact cleanup of the approximate actual output. -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanCountOutput
set_option autoImplicit false
set_option maxHeartbeats 500000
open Matrix RegisteredScanMass RegisteredScanFrontierBank RegisteredScanCountFrame
open RegisteredScanCountWord
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open scoped BigOperators Classical Kronecker
attribute [local irreducible] RegisteredScanChooser.choose RegisteredScanLayer.width
  RegisteredScanLayer.word RegisteredArithmetic.arithmetic RegisteredFrame.width RegisteredFrame.full

theorem frameBank_bank (c p : ℕ) (x : Reg (slots p*c)) (v u : Reg p) :
    frameBank c p p (Nat.le_refl p) (bank c p x v) u=bank c p x u := by
  funext j
  refine Fin.addCases (m:=slots p*c) (n:=p) (fun i => ?_) (fun k => ?_) j
  · simp only [frameBank,Fin.val_castAdd,if_pos i.isLt,bank_leaf]
  · have he : Fin.natAdd (slots p*c) k=prefixSlot c p k := Fin.ext rfl
    rw [he,frameBank_prefix,dif_pos k.isLt,bank_prefix]

theorem initialBank_bank (c p : ℕ) (x : Reg (slots p*c)) :
    RegisteredScanPreparedError.initialBank c p (bank c p x (fun _ => false))=
      bank c p x (fun _ => false) := by
  unfold RegisteredScanPreparedError.initialBank
  apply frameBank_zero
  intro k
  exact bank_prefix c p x (fun _ => false) k

/-- The append-zero convention in SourceBank is the same physical bank
coordinate used by CountFrame, with no extra reset operation. -/
theorem bank_zero_eq_bankOfArray (c p : ℕ) (x : Reg (slots p*c)) :
    bank c p x (fun _ => false)=RegisteredScanSourceBank.bankOfArray c p x := by
  funext j
  refine Fin.addCases (m:=slots p*c) (n:=p) (fun i => ?_) (fun k => ?_) j
  · rw [bank_leaf]
    change x i=Fin.addCases x (fun _ : Fin p => false) (i.castAdd p)
    simp only [Fin.addCases_left]
  · have he : Fin.natAdd (slots p*c) k=prefixSlot c p k := Fin.ext rfl
    rw [he,bank_prefix,RegisteredScanSourceBank.bankOfArray_prefix]

variable {m c p : ℕ}

theorem initialBank_bank0 (g : GrandDAGBlock m (Fin (slots p*c))) (s : Reg m) :
    RegisteredScanPreparedError.initialBank c p (bank0 g s)=bank0 g s :=
  initialBank_bank c p (g.value s)

theorem frameBank_bank0 (g : GrandDAGBlock m (Fin (slots p*c))) (s : Reg m) (u : Reg p) :
    frameBank c p p (Nat.le_refl p) (bank0 g s) u=bank c p (g.value s) u :=
  frameBank_bank c p (g.value s) (fun _ => false) u

private theorem front_ket (n k : ℕ) (v : Reg n × Reg k) :
    CountTree.frontProduct n k *ᵥ Qatlib.Foundations.PureStateMath.Ket v=Qatlib.Foundations.PureStateMath.Ket ((regAppendEquiv n k).symm v) := by
  funext r
  simp [CountTree.frontProduct,Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket]
private theorem tensor_ket {I O T : Type} [Fintype I] [DecidableEq I] [Fintype T] [DecidableEq T]
    (A : Matrix O I ℂ) (v : I) (t : T) :
    (A ⊗ₖ (1 : Matrix T T ℂ)) *ᵥ Qatlib.Foundations.PureStateMath.Ket (v,t)=TensorState (A *ᵥ Qatlib.Foundations.PureStateMath.Ket v) (Qatlib.Foundations.PureStateMath.Ket t) := by
  funext r
  rcases r with ⟨a,b⟩
  simp [Matrix.mulVec,dotProduct,Matrix.one_apply,TensorState,Qatlib.Foundations.PureStateMath.Ket]
private theorem tensor_sum_left {I T K : Type} [Fintype K] (ψ : K → Qatlib.Foundations.PureStateMath.QState I) (φ : Qatlib.Foundations.PureStateMath.QState T) :
    TensorState (∑ k,ψ k) φ=∑ k,TensorState (ψ k) φ := by
  funext r
  simp only [TensorState,Finset.sum_apply,Finset.sum_mul]
private theorem tensor_smul_left {I T : Type} (ψ : Qatlib.Foundations.PureStateMath.QState I) (φ : Qatlib.Foundations.PureStateMath.QState T) (a : ℂ) :
    TensorState (a • ψ) φ=a • TensorState ψ φ := by
  funext r
  simp [TensorState,mul_assoc]

private noncomputable def liftState (g : GrandDAGBlock m (Fin (slots p*c)))
    (b : ℕ) (hb : 0 < b) (s : Reg m) (ψ : Qatlib.Foundations.PureStateMath.QState (Bool × Reg (bankWidth c p))) :
    Qatlib.Foundations.PureStateMath.QState (Reg (width g b hb)) :=
  CountTree.frontProduct (treeSize c p b hb) (m+g.nodes) *ᵥ
    TensorState (RegisteredScanLayer.allInputs c p b hb *ᵥ ψ)
      (Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput m g.nodes 0 s (fun _ => false)))

private theorem lift_sum {U : Type} [Fintype U]
    (g : GrandDAGBlock m (Fin (slots p*c))) (b : ℕ) (hb : 0 < b) (s : Reg m)
    (ψ : U → Qatlib.Foundations.PureStateMath.QState (Bool × Reg (bankWidth c p))) :
    liftState g b hb s (∑ u,ψ u)=∑ u,liftState g b hb s (ψ u) := by
  simp only [liftState,Matrix.mulVec_sum,tensor_sum_left]
private theorem lift_smul (g : GrandDAGBlock m (Fin (slots p*c)))
    (b : ℕ) (hb : 0 < b) (s : Reg m) (a : ℂ) (ψ : Qatlib.Foundations.PureStateMath.QState (Bool × Reg (bankWidth c p))) :
    liftState g b hb s (a • ψ)=a • liftState g b hb s ψ := by
  simp only [liftState,Matrix.mulVec_smul,tensor_smul_left]

private theorem lift_ket (g : GrandDAGBlock m (Fin (slots p*c)))
    (b : ℕ) (hb : 0 < b) (s : Reg m) (u : Reg p) (t : Bool) :
    liftState g b hb s (Qatlib.Foundations.PureStateMath.Ket (t,bank c p (g.value s) u))=
      Qatlib.Foundations.PureStateMath.Ket (pack g b hb s (g.value s) u (fun _ => false) (fun _ => false) t) := by
  rw [liftState,RegisteredScanIdeal.allInputs_ket,tensorState_ket_ket,front_ket]
  rfl

private theorem loadedIdeal_column (g : GrandDAGBlock m (Fin (slots p*c)))
    (b : ℕ) (hb : 0 < b) (s : Reg m) :
    loadedIdeal g b hb *ᵥ Qatlib.Foundations.PureStateMath.Ket s=
      liftState g b hb s (RegisteredScanPreparedError.logicalTarget c p (bank0 g s)) := by
  have ht := RegisteredScanPreparedError.tree_column c p (bank0 g s)
  rw [initialBank_bank0] at ht
  rw [loadedIdeal,← Matrix.mulVec_mulVec,pullback_ket,← Matrix.mulVec_mulVec,tensor_ket,
    ← Matrix.mulVec_mulVec,ht]
  rfl

/-- Paid count unloading preserves every ideal prefix label and either
target value. Count/node cleanup is derived from the actual word theorem. -/
theorem unload_lift_label (g : GrandDAGBlock m (Fin (slots p*c)))
    (b : ℕ) (hb : 0 < b) (s : Reg m) (u : Reg p) (t : Bool) :
    finiteCodeWordMatrix (width g b hb) (finiteWordAdjoint (countLoad g b hb)) *ᵥ
      (CountTree.frontProduct (treeSize c p b hb) (m+g.nodes) *ᵥ
        TensorState (RegisteredScanLayer.allInputs c p b hb *ᵥ Qatlib.Foundations.PureStateMath.Ket (t,bank c p (g.value s) u))
          (Qatlib.Foundations.PureStateMath.Ket (booleanDAGInput m g.nodes 0 s (fun _ => false))))=
      Qatlib.Foundations.PureStateMath.Ket (pack g b hb s (fun _ => false) u (fun _ => false) (fun _ => false) t) := by
  change finiteCodeWordMatrix (width g b hb) (finiteWordAdjoint (countLoad g b hb)) *ᵥ
    liftState g b hb s (Qatlib.Foundations.PureStateMath.Ket (t,bank c p (g.value s) u))=_
  rw [lift_ket]
  exact countUnload_basis g b hb s u (fun _ => false) (fun _ => false) t

private theorem unload_lift (g : GrandDAGBlock m (Fin (slots p*c)))
    (b : ℕ) (hb : 0 < b) (s : Reg m) (u : Reg p) (t : Bool) :
    finiteCodeWordMatrix (width g b hb) (finiteWordAdjoint (countLoad g b hb)) *ᵥ
      liftState g b hb s (Qatlib.Foundations.PureStateMath.Ket (t,bank c p (g.value s) u))=
      Qatlib.Foundations.PureStateMath.Ket (pack g b hb s (fun _ => false) u (fun _ => false) (fun _ => false) t) :=
  unload_lift_label g b hb s u t

/-- The complete ideal output has no retained count leaf or node record.
The source input and the actual MSB-prefix/LSB-target label are retained.
Zero total returns a unit ket, not a normalized zero vector. -/
theorem idealOutput_ket (g : GrandDAGBlock m (Fin (slots p*c)))
    (b : ℕ) (hb : 0 < b) (s : Reg m) :
    idealOutput g b hb *ᵥ Qatlib.Foundations.PureStateMath.Ket s=
      if leafTotal c p (bank0 g s)=0 then
        Qatlib.Foundations.PureStateMath.Ket (pack g b hb s (fun _ => false) (fun _ => false) (fun _ => false) (fun _ => false) false)
      else ∑ r : Fin (slots p),
        (Real.sqrt ((leafMass c p (bank0 g s) r : ℝ)/leafTotal c p (bank0 g s)) : ℂ) •
          Qatlib.Foundations.PureStateMath.Ket (pack g b hb s (fun _ => false) (fun k => slotBit p r k.val)
            (fun _ => false) (fun _ => false) (slotBit p r p)) := by
  rw [idealOutput,← Matrix.mulVec_mulVec,loadedIdeal_column]
  by_cases ht : leafTotal c p (bank0 g s)=0
  · rw [if_pos ht,RegisteredScanPreparedError.logicalTarget,if_pos ht,initialBank_bank0]
    exact unload_lift g b hb s (fun _ => false) false
  · rw [if_neg ht,RegisteredScanPreparedError.logicalTarget,if_neg ht,lift_sum,Matrix.mulVec_sum]
    apply Finset.sum_congr rfl
    intro r _
    rw [lift_smul,Matrix.mulVec_smul,frameBank_bank0,unload_lift]

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanCountOutput
