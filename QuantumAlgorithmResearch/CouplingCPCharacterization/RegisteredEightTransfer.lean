import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredEightLayer
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.ReferenceError.MixturePaths

/-! Two paid transfers for the same eight-leaf RR core. Each transfer uses its
own b-bit spill and a different physical prefix wire. The column identity below
is on every bank and target value; its logical action is the full reversible
two-CX permutation, rather than a fresh-prefix assumption. Actual failure rows
remain physical outputs. The three-stage quantitative hybrid is separate. -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredEightTransfer
set_option autoImplicit false
set_option maxHeartbeats 500000
open Matrix
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open RegisteredEight
open scoped BigOperators Classical Kronecker Matrix.Norms.L2Operator

def width (c b : ℕ) (hb : 0<b) := RegisteredEightLayer.width c b hb+2*b

def append {n k : ℕ} (s : Reg n) (t : Reg k) : Reg (n+k) :=
  (regAppendEquiv n k).symm (s,t)
theorem append_left {n k : ℕ} (s : Reg n) (t : Reg k) (i : Fin n) :
    append s t (i.castAdd k)=s i := by
  change ((regAppendEquiv n k) ((regAppendEquiv n k).symm (s,t))).1 i=_
  rw [Equiv.apply_symm_apply]
theorem append_right {n k : ℕ} (s : Reg n) (t : Reg k) (i : Fin k) :
    append s t (Fin.natAdd n i)=t i := by
  change ((regAppendEquiv n k) ((regAppendEquiv n k).symm (s,t))).2 i=_
  rw [Equiv.apply_symm_apply]
private theorem append_update_left {n k : ℕ} (s : Reg n) (t : Reg k) (i : Fin n) (v : Bool) :
    Function.update (append s t) (i.castAdd k) v=append (Function.update s i v) t := by
  funext j
  refine Fin.addCases (fun a => ?_) (fun a => ?_) j
  · by_cases ha : a=i
    · subst a; simp only [Function.update_self,append_left]
    · have hn : a.castAdd k≠i.castAdd k := fun h => ha (Fin.castAdd_injective n k h)
      simp only [Function.update_of_ne hn,append_left,Function.update_of_ne ha]
  · have hn : Fin.natAdd n a≠i.castAdd k := by
      intro h
      have hv:=congrArg Fin.val h
      have hi:=i.isLt
      dsimp at hv
      omega
    simp only [Function.update_of_ne hn,append_right]

noncomputable def zeroExtension (n k : ℕ) : Matrix (Reg (n+k)) (Reg n) ℂ :=
  fun r s => if r=append s (fun _=>false) then 1 else 0
theorem zeroExtension_ket (n k : ℕ) (s : Reg n) :
    zeroExtension n k *ᵥ Qatlib.Foundations.PureStateMath.Ket s=Qatlib.Foundations.PureStateMath.Ket (append s (fun _=>false)) := by
  funext r
  simp [zeroExtension,Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket]
theorem zeroExtension_gram (n k : ℕ) :
    (zeroExtension n k).conjTranspose*zeroExtension n k=1 := by
  have hf : Function.Injective (fun s : Reg n => append s (fun _ : Fin k=>false)) := by
    intro s t h
    funext i
    simpa only [append_left] using congrFun h (i.castAdd k)
  ext s t
  simp [zeroExtension,Matrix.mul_apply,Matrix.conjTranspose_apply,hf.eq_iff,Matrix.one_apply,eq_comm]

def prefixSlot (c : ℕ) (i : Fin 2) : Fin (bankWidth c) :=
  ⟨8*c+i.val,by have hi:=i.isLt; unfold bankWidth; omega⟩
theorem prefixSlot_injective (c : ℕ) : Function.Injective (prefixSlot c) := by
  intro i j h
  apply Fin.ext
  have hv:=congrArg Fin.val h
  dsimp [prefixSlot] at hv
  omega

def targetWire (c b : ℕ) (hb : 0<b) : Fin (width c b hb) :=
  (RegisteredEightLayer.targetWire c b hb).castAdd (2*b)
def prefixWire (c b : ℕ) (hb : 0<b) (i : Fin 2) : Fin (width c b hb) :=
  (RegisteredEightLayer.bankWire c b hb (prefixSlot c i)).castAdd (2*b)
def selectorBase (c b : ℕ) (hb : 0<b) (j : Fin b) : Fin (RegisteredEightLayer.width c b hb) :=
  (RegisteredFrame.selector (massWidth c) b hb j).castAdd (RegisteredEightLayer.tailWidth c)
def selectorWire (c b : ℕ) (hb : 0<b) (j : Fin b) : Fin (width c b hb) :=
  (selectorBase c b hb j).castAdd (2*b)
def spillWire (c b : ℕ) (hb : 0<b) (i : Fin 2) (j : Fin b) : Fin (width c b hb) :=
  Fin.natAdd (RegisteredEightLayer.width c b hb)
    (⟨i.val*b+j.val,by
      have hi:=i.isLt
      have hj:=j.isLt
      have hi1 : i.val≤1 := by omega
      have hm : i.val*b≤1*b := Nat.mul_le_mul_right b hi1
      simp only [Nat.one_mul] at hm
      omega⟩ : Fin (2*b))
theorem target_prefix_ne (c b : ℕ) (hb : 0<b) (i : Fin 2) :
    targetWire c b hb≠prefixWire c b hb i := by
  intro h
  exact RegisteredEightLayer.targetWire_bank_ne c b hb (prefixSlot c i)
    (Fin.castAdd_injective _ _ h)
theorem selector_spill_ne (c b : ℕ) (hb : 0<b) (i : Fin 2) (j : Fin b) :
    selectorWire c b hb j≠spillWire c b hb i j := by
  intro h
  have hv:=congrArg Fin.val h
  have hs:=(selectorBase c b hb j).isLt
  change (selectorBase c b hb j).val=RegisteredEightLayer.width c b hb+(i.val*b+j.val) at hv
  omega
theorem spills_disjoint (c b : ℕ) (hb : 0<b) (i i' : Fin 2) (j j' : Fin b)
    (h : spillWire c b hb i j=spillWire c b hb i' j') : i=i' ∧ j=j' := by
  have hv:=congrArg Fin.val h
  change RegisteredEightLayer.width c b hb+(i.val*b+j.val)=
    RegisteredEightLayer.width c b hb+(i'.val*b+j'.val) at hv
  have hj:=j.isLt
  have hj':=j'.isLt
  have hi:=i.isLt
  have hi':=i'.isLt
  fin_cases i <;> fin_cases i'
  all_goals constructor <;> apply Fin.ext <;> norm_num at hv ⊢ <;> omega

def frame (c b : ℕ) (hb : 0<b) (x : Reg (bankWidth c))
    (r : Reg (2*massWidth c)) (y : Reg b) (t : Bool) (z : Reg (2*b)) : Reg (width c b hb) :=
  append (RegisteredEightLayer.frame c b hb x r y t) z

private theorem frame_target (c b : ℕ) (hb : 0<b) (x : Reg (bankWidth c))
    (r : Reg (2*massWidth c)) (y : Reg b) (t : Bool) (z : Reg (2*b)) :
    frame c b hb x r y t z (targetWire c b hb)=t := by
  exact (append_left _ _ _).trans (RegisteredEightLayer.frame_target c b hb x r y t)
private theorem frame_prefix (c b : ℕ) (hb : 0<b) (x : Reg (bankWidth c))
    (r : Reg (2*massWidth c)) (y : Reg b) (t : Bool) (z : Reg (2*b)) (i : Fin 2) :
    frame c b hb x r y t z (prefixWire c b hb i)=x (prefixSlot c i) := by
  exact (append_left _ _ _).trans (RegisteredEightLayer.frame_bank c b hb x r y t _)

def action (c : ℕ) (i : Fin 2) (v : Bool × Reg (bankWidth c)) : Bool × Reg (bankWidth c) :=
  (v.2 (prefixSlot c i), Function.update v.2 (prefixSlot c i) (v.1 ^^ v.2 (prefixSlot c i)))
def inverseAction (c : ℕ) (i : Fin 2) (v : Bool × Reg (bankWidth c)) : Bool × Reg (bankWidth c) :=
  (v.1 ^^ v.2 (prefixSlot c i), Function.update v.2 (prefixSlot c i) v.1)
theorem inverse_action (c : ℕ) (i : Fin 2) (v : Bool × Reg (bankWidth c)) :
    inverseAction c i (action c i v)=v := by
  apply Prod.ext
  · change ((v.2 (prefixSlot c i)) ^^ ((Function.update v.2 (prefixSlot c i)
      (v.1 ^^ v.2 (prefixSlot c i))) (prefixSlot c i)))=v.1
    rw [Function.update_self]
    cases v.1 <;> cases v.2 (prefixSlot c i) <;> rfl
  · funext j
    by_cases hj : j=prefixSlot c i
    · subst j; simp [inverseAction,action]
    · simp [inverseAction,action]
theorem action_inverse (c : ℕ) (i : Fin 2) (v : Bool × Reg (bankWidth c)) :
    action c i (inverseAction c i v)=v := by
  apply Prod.ext
  · simp [action,inverseAction]
  · funext j
    by_cases hj : j=prefixSlot c i
    · subst j
      simp only [action,inverseAction,Function.update_self]
      cases v.1 <;> cases v.2 (prefixSlot c i) <;> rfl
    · simp [inverseAction,action,Function.update_of_ne hj]
def actionEquiv (c : ℕ) (i : Fin 2) : (Bool × Reg (bankWidth c)) ≃ (Bool × Reg (bankWidth c)) where
  toFun := action c i
  invFun := inverseAction c i
  left_inv := inverse_action c i
  right_inv := action_inverse c i
noncomputable def actionMatrix (c : ℕ) (i : Fin 2) :
    Matrix (Bool × Reg (bankWidth c)) (Bool × Reg (bankWidth c)) ℂ :=
  fun r v => if r=action c i v then 1 else 0
theorem actionMatrix_ket (c : ℕ) (i : Fin 2) (v : Bool × Reg (bankWidth c)) :
    actionMatrix c i *ᵥ Qatlib.Foundations.PureStateMath.Ket v=Qatlib.Foundations.PureStateMath.Ket (action c i v) := by
  funext r
  simp [actionMatrix,Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket]
theorem actionMatrix_gram (c : ℕ) (i : Fin 2) :
    (actionMatrix c i).conjTranspose*actionMatrix c i=1 := by
  have hf : Function.Injective (action c i) := (actionEquiv c i).injective
  ext a d
  simp [actionMatrix,Matrix.mul_apply,Matrix.conjTranspose_apply,hf.eq_iff,Matrix.one_apply,eq_comm]

def spillList (c b : ℕ) (hb : 0<b) (i : Fin 2) (js : List (Fin b)) : List FiniteGateCode :=
  js.flatMap (fun j => RegisteredTree.moveWord (selectorWire c b hb j) (spillWire c b hb i j))
def spillWord (c b : ℕ) (hb : 0<b) (i : Fin 2) : List FiniteGateCode :=
  spillList c b hb i (List.finRange b)
def targetMove (c b : ℕ) (hb : 0<b) (i : Fin 2) : List FiniteGateCode :=
  RegisteredTree.moveWord (targetWire c b hb) (prefixWire c b hb i)
def transferWord (c b : ℕ) (hb : 0<b) (i : Fin 2) : List FiniteGateCode :=
  spillWord c b hb i++targetMove c b hb i

private theorem spillList_zero (c b : ℕ) (hb : 0<b) (i : Fin 2) (js : List (Fin b))
    (s : Reg (width c b hb))
    (hs : ∀ j, s (selectorWire c b hb j)=false)
    (hd : ∀ j, s (spillWire c b hb i j)=false) :
    ApplyGate (finiteCodeWordMatrix (width c b hb) (spillList c b hb i js)) (Qatlib.Foundations.PureStateMath.Ket s)=Qatlib.Foundations.PureStateMath.Ket s := by
  induction js with
  | nil => exact applyGate_one (Qatlib.Foundations.PureStateMath.Ket s)
  | cons j js ih =>
    change ApplyGate (finiteCodeWordMatrix _ (RegisteredTree.moveWord _ _++spillList c b hb i js)) (Qatlib.Foundations.PureStateMath.Ket s)=_
    rw [finiteWordMatrix_append,applyGate_mul,
      RegisteredTree.moveWord_zero _ _ (selector_spill_ne c b hb i j) s (hs j) (hd j)]
    exact ih
theorem spillWord_zero (c b : ℕ) (hb : 0<b) (i : Fin 2)
    (x : Reg (bankWidth c)) (t : Bool) :
    ApplyGate (finiteCodeWordMatrix (width c b hb) (spillWord c b hb i))
      (Qatlib.Foundations.PureStateMath.Ket (frame c b hb x (fun _=>false) (fun _=>false) t (fun _=>false)))=
      Qatlib.Foundations.PureStateMath.Ket (frame c b hb x (fun _=>false) (fun _=>false) t (fun _=>false)) := by
  apply spillList_zero
  · intro j
    exact (append_left _ _ _).trans (RegisteredEightLayer.frame_selector c b hb x
      (fun _=>false) (fun _=>false) t j)
  · intro j
    exact append_right _ _ _

theorem targetMove_basis (c b : ℕ) (hb : 0<b) (i : Fin 2)
    (x : Reg (bankWidth c)) (r : Reg (2*massWidth c)) (y : Reg b) (t : Bool) (z : Reg (2*b)) :
    ApplyGate (finiteCodeWordMatrix (width c b hb) (targetMove c b hb i))
      (Qatlib.Foundations.PureStateMath.Ket (frame c b hb x r y t z))=
      Qatlib.Foundations.PureStateMath.Ket (frame c b hb (action c i (t,x)).2 r y (action c i (t,x)).1 z) := by
  rw [targetMove,RegisteredTree.moveWord_basis _ _ (target_prefix_ne c b hb i)]
  rw [RegisteredTree.moveState,frame_target,frame_prefix]
  apply congrArg Qatlib.Foundations.PureStateMath.Ket
  let x' : Reg (bankWidth c) := Function.update x (prefixSlot c i) (t ^^ x (prefixSlot c i))
  have hinner : Function.update (append (RegisteredEightLayer.frame c b hb x r y t) z)
      ((RegisteredEightLayer.bankWire c b hb (prefixSlot c i)).castAdd (2*b))
      (t ^^ x (prefixSlot c i))=append (RegisteredEightLayer.frame c b hb x' r y t) z :=
    (append_update_left (RegisteredEightLayer.frame c b hb x r y t) z
      (RegisteredEightLayer.bankWire c b hb (prefixSlot c i)) (t ^^ x (prefixSlot c i))).trans
        (congrArg (fun s : Reg (RegisteredEightLayer.width c b hb) => append s z)
          (RegisteredEightLayer.frame_update_bank c b hb x r y t
            (t ^^ x (prefixSlot c i)) (prefixSlot c i)))
  have houter : Function.update (append (RegisteredEightLayer.frame c b hb x' r y t) z)
      ((RegisteredEightLayer.targetWire c b hb).castAdd (2*b)) (x (prefixSlot c i))=
      append (RegisteredEightLayer.frame c b hb x' r y (x (prefixSlot c i))) z :=
    (append_update_left (RegisteredEightLayer.frame c b hb x' r y t) z
      (RegisteredEightLayer.targetWire c b hb) (x (prefixSlot c i))).trans
        (congrArg (fun s : Reg (RegisteredEightLayer.width c b hb) => append s z)
          (RegisteredEightLayer.frame_update_target c b hb x' r y t (x (prefixSlot c i))))
  exact (congrArg (fun s : Reg (width c b hb) => Function.update s
      ((RegisteredEightLayer.targetWire c b hb).castAdd (2*b)) (x (prefixSlot c i))) hinner).trans houter
theorem transfer_basis (c b : ℕ) (hb : 0<b) (i : Fin 2)
    (x : Reg (bankWidth c)) (t : Bool) :
    ApplyGate (finiteCodeWordMatrix (width c b hb) (transferWord c b hb i))
      (Qatlib.Foundations.PureStateMath.Ket (frame c b hb x (fun _=>false) (fun _=>false) t (fun _=>false)))=
      Qatlib.Foundations.PureStateMath.Ket (frame c b hb (action c i (t,x)).2 (fun _=>false) (fun _=>false)
        (action c i (t,x)).1 (fun _=>false)) := by
  rw [transferWord,finiteWordMatrix_append,applyGate_mul,spillWord_zero,targetMove_basis]

noncomputable def E (c b : ℕ) (hb : 0<b) :
    Matrix (Reg (width c b hb)) (Bool × Reg (bankWidth c)) ℂ :=
  zeroExtension (RegisteredEightLayer.width c b hb) (2*b)*RegisteredEightLayer.allInputs c b hb
theorem E_ket (c b : ℕ) (hb : 0<b) (v : Bool × Reg (bankWidth c)) :
    E c b hb *ᵥ Qatlib.Foundations.PureStateMath.Ket v=
      Qatlib.Foundations.PureStateMath.Ket (frame c b hb v.2 (fun _=>false) (fun _=>false) v.1 (fun _=>false)) := by
  have h : RegisteredEightLayer.allInputs c b hb *ᵥ Qatlib.Foundations.PureStateMath.Ket v=
      Qatlib.Foundations.PureStateMath.Ket (RegisteredEightLayer.frame c b hb v.2 (fun _=>false) (fun _=>false) v.1) := by
    funext s
    simp [RegisteredEightLayer.allInputs,RegisteredEightLayer.inputColumns,Matrix.mulVec,dotProduct,Qatlib.Foundations.PureStateMath.Ket]
  let Z : Matrix (Reg (RegisteredEightLayer.width c b hb+2*b))
      (Reg (RegisteredEightLayer.width c b hb)) ℂ :=
    zeroExtension (RegisteredEightLayer.width c b hb) (2*b)
  let F : Matrix (Reg (RegisteredEightLayer.width c b hb))
      (Bool × Reg (bankWidth c)) ℂ := RegisteredEightLayer.allInputs c b hb
  change (Z*F)*ᵥ Qatlib.Foundations.PureStateMath.Ket v=Qatlib.Foundations.PureStateMath.Ket (append
    (RegisteredEightLayer.frame c b hb v.2 (fun _=>false) (fun _=>false) v.1) (fun _=>false))
  calc
    _ = Z *ᵥ (F *ᵥ Qatlib.Foundations.PureStateMath.Ket v) := (Matrix.mulVec_mulVec (Qatlib.Foundations.PureStateMath.Ket v) Z F).symm
    _ = _ := by
      change zeroExtension (RegisteredEightLayer.width c b hb) (2*b) *ᵥ
        (RegisteredEightLayer.allInputs c b hb *ᵥ Qatlib.Foundations.PureStateMath.Ket v)=_
      rw [h,zeroExtension_ket]
theorem E_gram (c b : ℕ) (hb : 0<b) : (E c b hb).conjTranspose*E c b hb=1 := by
  let Z : Matrix (Reg (RegisteredEightLayer.width c b hb+2*b))
      (Reg (RegisteredEightLayer.width c b hb)) ℂ :=
    zeroExtension (RegisteredEightLayer.width c b hb) (2*b)
  let F : Matrix (Reg (RegisteredEightLayer.width c b hb))
      (Bool × Reg (bankWidth c)) ℂ := RegisteredEightLayer.allInputs c b hb
  change (Z*F).conjTranspose*(Z*F)=1
  have hZ : Z.conjTranspose*Z=1 := zeroExtension_gram _ _
  have hF : F.conjTranspose*F=1 := RegisteredEightLayer.allInputs_gram c b hb
  calc
    _ = F.conjTranspose*(Z.conjTranspose*Z)*F := by
      simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
    _ = _ := by rw [hZ,Matrix.mul_one,hF]

/-- Every physical row and every logical bank/prefix/target column. Selector
zero here belongs to the ideal anchor E, not to an actual RR output premise. -/
theorem transfer_E (c b : ℕ) (hb : 0<b) (i : Fin 2) :
    finiteCodeWordMatrix (width c b hb) (transferWord c b hb i)*E c b hb=
      E c b hb*actionMatrix c i := by
  apply Qatlib.Concepts.GateVocabulary.GateVocab.matrix_ext_on_kets
  intro v
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,E_ket,actionMatrix_ket,E_ket]
  exact transfer_basis c b hb i v.2 v.1

private theorem spillList_resources (c b : ℕ) (hb : 0<b) (i : Fin 2) (js : List (Fin b)) :
    finiteWordLegal (width c b hb) (spillList c b hb i js)=true ∧
      (spillList c b hb i js).length=2*js.length := by
  induction js with
  | nil => simp [spillList,finiteWordLegal]
  | cons j js ih =>
    have h:=RegisteredTree.moveWord_resources (selectorWire c b hb j)
      (spillWire c b hb i j) (selector_spill_ne c b hb i j)
    change finiteWordLegal _ (RegisteredTree.moveWord _ _++spillList c b hb i js)=true ∧
      (RegisteredTree.moveWord _ _++spillList c b hb i js).length=2*(j::js).length
    simp only [finiteWordLegal,List.all_append,Bool.and_eq_true] at h ih ⊢
    exact ⟨⟨h.1,ih.1⟩,by rw [List.length_append,h.2,ih.2,List.length_cons]; omega⟩
theorem transfer_resources (c b : ℕ) (hb : 0<b) (i : Fin 2) :
    finiteWordLegal (width c b hb) (transferWord c b hb i)=true ∧
      (transferWord c b hb i).length=2*(b+1) := by
  have hs:=spillList_resources c b hb i (List.finRange b)
  have ht:=RegisteredTree.moveWord_resources (targetWire c b hb) (prefixWire c b hb i)
    (target_prefix_ne c b hb i)
  constructor
  · simpa only [transferWord,spillWord,targetMove,finiteWordLegal,List.all_append,Bool.and_eq_true]
      using ⟨hs.1,ht.1⟩
  · simp only [transferWord,List.length_append,spillWord,hs.2,List.length_finRange,targetMove,ht.2]
    omega

def threeWord (c b : ℕ) (hb : 0<b) : List FiniteGateCode :=
  RegisteredEightLayer.word c b hb 0++transferWord c b hb 0++
    RegisteredEightLayer.word c b hb 1++transferWord c b hb 1++RegisteredEightLayer.word c b hb 2
theorem three_resources (c b : ℕ) (hb : 0<b) :
    finiteWordLegal (width c b hb) (threeWord c b hb)=true ∧
      QueryCount (finiteCodeCircuit (width c b hb) (threeWord c b hb))=0 ∧
      GateCount (finiteCodeCircuit (width c b hb) (threeWord c b hb))=(threeWord c b hb).length ∧
      (threeWord c b hb).length=2*((RegisteredEightLayer.load c b hb 0).length+
        (RegisteredEightLayer.load c b hb 1).length+(RegisteredEightLayer.load c b hb 2).length)+
        3*(RegisteredFrame.full (massWidth c) b hb).length+4*(b+1) := by
  have h0:=RegisteredEightLayer.word_resources c b hb 0
  have h1:=RegisteredEightLayer.word_resources c b hb 1
  have h2:=RegisteredEightLayer.word_resources c b hb 2
  have hp0:=transfer_resources c b hb 0
  have hp1:=transfer_resources c b hb 1
  have hl0:=RegisteredTree.word_legal (n:=RegisteredEightLayer.width c b hb) (k:=2*b) _ h0.1
  have hl1:=RegisteredTree.word_legal (n:=RegisteredEightLayer.width c b hb) (k:=2*b) _ h1.1
  have hl2:=RegisteredTree.word_legal (n:=RegisteredEightLayer.width c b hb) (k:=2*b) _ h2.1
  have hl : finiteWordLegal (width c b hb) (threeWord c b hb)=true := by
    simpa only [threeWord,finiteWordLegal,List.all_append,Bool.and_eq_true] using
      ⟨⟨⟨⟨hl0,hp0.1⟩,hl1⟩,hp1.1⟩,hl2⟩
  refine ⟨hl,(finiteCodeCircuit_counts _ _).1,(finiteCodeCircuit_counts _ _).2,?_⟩
  simp only [threeWord,List.length_append,hp0.2,hp1.2]
  have he0:=h0.2.2.2.1
  have he1:=h1.2.2.2.1
  have he2:=h2.2.2.2.1
  omega

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredEightTransfer
