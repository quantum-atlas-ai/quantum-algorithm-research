import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanLayer
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.ReferenceError.MixturePaths

/-! Paid target-to-prefix transfers on the actual shared scan RR core.
No selector is moved, measured, or erased, and no spill register is allocated.
The full reversible two-CX action is exact on every bank/raw/selector/target
column. Its common-input-frame specialization is the ideal anchor needed by
the full-row hybrid; it does not assume that actual selector outputs are clean.
This is a different emitted word from the earlier eight-leaf two-spill word. -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanTransfer
set_option autoImplicit false
set_option maxHeartbeats 500000
open Matrix
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open RegisteredScanMass
open RegisteredScanLayer (width frame allInputs)
open scoped BigOperators Classical Kronecker Matrix.Norms.L2Operator

abbrev targetWire (c p b : ℕ) (hb : 0<b) : Fin (width c p b hb) :=
  RegisteredScanLayer.targetWire c p b hb
def prefixWire (c p b : ℕ) (hb : 0<b) (i : Fin p) : Fin (width c p b hb) :=
  RegisteredScanLayer.bankWire c p b hb (prefixSlot c p i)
theorem target_prefix_ne (c p b : ℕ) (hb : 0<b) (i : Fin p) :
    targetWire c p b hb≠prefixWire c p b hb i :=
  RegisteredScanLayer.targetWire_bank_ne c p b hb (prefixSlot c p i)

/-- The logical full two-CX permutation, including nonzero destination prefixes. -/
def action (c p : ℕ) (i : Fin p) (v : Bool × Reg (bankWidth c p)) :
    Bool × Reg (bankWidth c p) :=
  (v.2 (prefixSlot c p i),
    Function.update v.2 (prefixSlot c p i) (v.1 ^^ v.2 (prefixSlot c p i)))
def inverseAction (c p : ℕ) (i : Fin p) (v : Bool × Reg (bankWidth c p)) :
    Bool × Reg (bankWidth c p) :=
  (v.1 ^^ v.2 (prefixSlot c p i), Function.update v.2 (prefixSlot c p i) v.1)
theorem inverse_action (c p : ℕ) (i : Fin p) (v : Bool × Reg (bankWidth c p)) :
    inverseAction c p i (action c p i v)=v := by
  apply Prod.ext
  · change ((v.2 (prefixSlot c p i)) ^^ ((Function.update v.2 (prefixSlot c p i)
      (v.1 ^^ v.2 (prefixSlot c p i))) (prefixSlot c p i)))=v.1
    rw [Function.update_self]
    cases v.1 <;> cases v.2 (prefixSlot c p i) <;> rfl
  · funext j
    by_cases hj : j=prefixSlot c p i
    · subst j; simp [inverseAction,action]
    · simp [inverseAction,action]
theorem action_inverse (c p : ℕ) (i : Fin p) (v : Bool × Reg (bankWidth c p)) :
    action c p i (inverseAction c p i v)=v := by
  apply Prod.ext
  · simp [action,inverseAction]
  · funext j
    by_cases hj : j=prefixSlot c p i
    · subst j
      simp only [action,inverseAction,Function.update_self]
      cases v.1 <;> cases v.2 (prefixSlot c p i) <;> rfl
    · simp [inverseAction,action,Function.update_of_ne hj]
def actionEquiv (c p : ℕ) (i : Fin p) :
    (Bool × Reg (bankWidth c p)) ≃ (Bool × Reg (bankWidth c p)) where
  toFun := action c p i
  invFun := inverseAction c p i
  left_inv := inverse_action c p i
  right_inv := action_inverse c p i
noncomputable def actionMatrix (c p : ℕ) (i : Fin p) :
    Matrix (Bool × Reg (bankWidth c p)) (Bool × Reg (bankWidth c p)) ℂ :=
  fun r v => if r=action c p i v then 1 else 0
theorem actionMatrix_ket (c p : ℕ) (i : Fin p) (v : Bool × Reg (bankWidth c p)) :
    actionMatrix c p i *ᵥ Qatlib.Foundations.PureStateMath.Ket v=Qatlib.Foundations.PureStateMath.Ket (action c p i v) := by
  funext r
  simp [actionMatrix,Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket]
theorem actionMatrix_gram (c p : ℕ) (i : Fin p) :
    (actionMatrix c p i).conjTranspose*actionMatrix c p i=1 := by
  have hf : Function.Injective (action c p i) := (actionEquiv c p i).injective
  ext a d
  simp [actionMatrix,Matrix.mul_apply,Matrix.conjTranspose_apply,hf.eq_iff,Matrix.one_apply,eq_comm]

def transferWord (c p b : ℕ) (hb : 0<b) (i : Fin p) : List FiniteGateCode :=
  RegisteredTree.moveWord (targetWire c p b hb) (prefixWire c p b hb i)

/-- Exact phase-one action on arbitrary raw parameters and selectors. No zero
prefix or fresh-selector assumption is used; selectors remain in the core. -/
theorem transfer_basis (c p b : ℕ) (hb : 0<b) (i : Fin p)
    (x : Reg (bankWidth c p)) (r : Reg (2*massWidth c p)) (y : Reg b) (t : Bool) :
    ApplyGate (finiteCodeWordMatrix (width c p b hb) (transferWord c p b hb i))
      (Qatlib.Foundations.PureStateMath.Ket (frame c p b hb x r y t))=
      Qatlib.Foundations.PureStateMath.Ket (frame c p b hb (action c p i (t,x)).2 r y (action c p i (t,x)).1) := by
  rw [transferWord,RegisteredTree.moveWord_basis _ _ (target_prefix_ne c p b hb i)]
  unfold prefixWire
  rw [RegisteredTree.moveState,RegisteredScanLayer.frame_target,RegisteredScanLayer.frame_bank]
  apply congrArg Qatlib.Foundations.PureStateMath.Ket
  let x' : Reg (bankWidth c p) := Function.update x (prefixSlot c p i) (t ^^ x (prefixSlot c p i))
  have hinner : Function.update (frame c p b hb x r y t)
      (RegisteredScanLayer.bankWire c p b hb (prefixSlot c p i)) (t ^^ x (prefixSlot c p i))=
      frame c p b hb x' r y t :=
    RegisteredScanLayer.frame_update_bank c p b hb x r y t (t ^^ x (prefixSlot c p i)) (prefixSlot c p i)
  have houter : Function.update (frame c p b hb x' r y t)
      (RegisteredScanLayer.targetWire c p b hb) (x (prefixSlot c p i))=
      frame c p b hb x' r y (x (prefixSlot c p i)) :=
    RegisteredScanLayer.frame_update_target c p b hb x' r y t (x (prefixSlot c p i))
  exact (congrArg (fun s : Reg (width c p b hb) => Function.update s
      (RegisteredScanLayer.targetWire c p b hb) (x (prefixSlot c p i))) hinner).trans houter

theorem allInputs_ket (c p b : ℕ) (hb : 0<b) (v : Bool × Reg (bankWidth c p)) :
    allInputs c p b hb *ᵥ Qatlib.Foundations.PureStateMath.Ket v=
      Qatlib.Foundations.PureStateMath.Ket (frame c p b hb v.2 (fun _=>false) (fun _=>false) v.1) := by
  funext s
  simp [RegisteredScanLayer.allInputs,RegisteredScanLayer.inputColumns,Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket]

/-- All banks and arbitrary target/prefix columns in the shared ideal anchor.
This identity never asserts that an actual preceding RR output equals that
anchor; full-row hybrid transport retains its entire selector error. -/
theorem transfer_E (c p b : ℕ) (hb : 0<b) (i : Fin p) :
    finiteCodeWordMatrix (width c p b hb) (transferWord c p b hb i)*allInputs c p b hb=
      allInputs c p b hb*actionMatrix c p i := by
  apply Qatlib.Concepts.GateVocabulary.GateVocab.matrix_ext_on_kets
  intro v
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,allInputs_ket,actionMatrix_ket,allInputs_ket]
  exact transfer_basis c p b hb i v.2 (fun _=>false) (fun _=>false) v.1

theorem transfer_resources (c p b : ℕ) (hb : 0<b) (i : Fin p) :
    finiteWordLegal (width c p b hb) (transferWord c p b hb i)=true ∧
      (transferWord c p b hb i).length=2 :=
  RegisteredTree.moveWord_resources (targetWire c p b hb) (prefixWire c p b hb i)
    (target_prefix_ne c p b hb i)
theorem transfer_counts (c p b : ℕ) (hb : 0<b) (i : Fin p) :
    QueryCount (finiteCodeCircuit (width c p b hb) (transferWord c p b hb i))=0 ∧
      GateCount (finiteCodeCircuit (width c p b hb) (transferWord c p b hb i))=2 := by
  exact ⟨(finiteCodeCircuit_counts _ _).1,
    (finiteCodeCircuit_counts _ _).2.trans (transfer_resources c p b hb i).2⟩

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanTransfer
