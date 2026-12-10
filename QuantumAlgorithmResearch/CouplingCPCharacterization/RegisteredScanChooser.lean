import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanMass
import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGCountProgram
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGThreshold
import QuantumAlgorithmResearch.RitzAccess.CircuitPipeline.BooleanDAGWordEncoding
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGAdder
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGAdderData
open Qatlib.Concepts.MatrixAccess.RitzPipeline
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline

/-! An actual bounded-slot sum/mask DAG. Every encoded slot and every prefix
bit is paid, including inactive comparisons. The finite program is a new
scanning backend, not the previous shared-subtree eight-leaf word. -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanChooser
set_option autoImplicit false
set_option maxHeartbeats 500000
open GrandDAGBlock GrandDAGCounts RegisteredScanMass
open scoped BigOperators Classical

inductive Signal (c h : ℕ) where
  | raw (i : Fin (bankWidth c h))
  | constant (v : Bool)
  | reg (r : Fin 4) (j : Fin (massWidth c h))
  | matched
  | rightHit
  | nz
  deriving DecidableEq

private def state (c h : ℕ) (x : Reg (bankWidth c h))
    (f : Fin 4 → Reg (massWidth c h)) (m r z : Bool) : Signal c h → Bool
  | .raw i => x i | .constant v => v | .reg i j => f i j
  | .matched => m | .rightHit => r | .nz => z
def initial (c h : ℕ) : GrandDAGBlock (bankWidth c h) (Signal c h) :=
  let g := ((GrandDAGBlock.input (bankWidth c h)).push (.constant false)).push (.constant true)
  g.select (fun s => match s with
    | .raw i => .inl (.inl i)
    | .constant false => .inl (.inr ())
    | .constant true => .inr ()
    | _ => .inl (.inr ()))
private theorem initial_value (c h : ℕ) (x : Reg (bankWidth c h)) :
    (initial c h).value x=state c h x (fun _ _ => false) false false false := by
  funext s
  cases s with
  | constant v => cases v <;> simp [initial,state,Op.value]
  | _ => simp [initial,state,Op.value]
def putReg (c h : ℕ) (r : Fin 4) : Signal c h → Option (Fin (massWidth c h))
  | .reg s j => if s=r then some j else none | _ => none
def putMatch (c h : ℕ) : Signal c h → Option (Fin 1)
  | .matched => some 0 | _ => none
def putRight (c h : ℕ) : Signal c h → Option Unit
  | .rightHit => some () | _ => none
def putNz (c h : ℕ) : Signal c h → Option Unit
  | .nz => some () | _ => none
def leafWire (c h : ℕ) (r : Fin (slots h)) : Fin (massWidth c h) → Signal c h :=
  fun j => if hj : j.val<c then .raw (leafSlot c h r ⟨j.val,hj⟩) else .constant false
def oneWire (c h : ℕ) : Fin (massWidth c h) → Signal c h :=
  fun j => .constant (decide (j.val=0))
def addLow (c h : ℕ) : GrandDAGBlock (2*massWidth c h) (Fin (massWidth c h)) :=
  ⟨5*massWidth c h+1,booleanWordAdderDAG (massWidth c h),
    fun j => booleanWordAdderSelect (massWidth c h) j.castSucc⟩
private theorem addLow_value (c h : ℕ) (a b : Reg (massWidth c h)) :
    booleanWordLSBValue (massWidth c h) ((addLow c h).value (booleanWordAdderInput (massWidth c h) a b))=
      (booleanWordLSBValue (massWidth c h) a+booleanWordLSBValue (massWidth c h) b)%2^(massWidth c h) := by
  change booleanWordLSBValue (massWidth c h)
    (booleanWordLow (massWidth c h+1) (massWidth c h) (by omega)
      (booleanWordAdderResult (massWidth c h) a b))=_
  rw [boolean_word_low_value,boolean_word_adder_value]

def prefixPairs (h : ℕ) : List (Fin (2*h) × Fin (2*h)) :=
  (List.finRange h).map (fun k =>
    (⟨k.val,by have hk := k.isLt; omega⟩,⟨h+k.val,by have hk := k.isLt; omega⟩))
def prefixKernel (h : ℕ) : GrandDAGBlock (2*h+1) (Fin 1) :=
  let g := (GrandDAGBlock.input (2*h+1)).select
    (Sum.elim Fin.castSucc (fun _ : Unit => Fin.last (2*h)))
  (g.equalLoop (prefixPairs h)).select (fun _ => .inr ())
private theorem prefixKernel_nodes (h : ℕ) : (prefixKernel h).nodes=3*h := by
  simp [prefixKernel,prefixPairs,GrandDAGBlock.input]
private theorem prefixKernel_value (h : ℕ) (a b : Reg h) (m : Bool) :
    (prefixKernel h).value (Fin.lastCases m (booleanWordAdderInput h a b)) 0=
      (m && (List.finRange h).all (fun k => !(a k ^^ b k))) := by
  have hn (k : Fin h) : ¬h+k.val<h := by omega
  simp [prefixKernel,prefixPairs,value_equalLoop_right,booleanWordAdderInput,Function.comp_def,hn]
def prefixArgs (c h : ℕ) (stage : Fin (h+1)) (r : Fin (slots h)) :
    Fin (2*h+1) → Signal c h :=
  Fin.lastCases .matched (pair h
    (fun k => if k.val<stage.val then .raw (prefixSlot c h k) else .constant (slotBit h r k.val))
    (fun k => .constant (slotBit h r k.val)))
private theorem state_prefix (c h : ℕ) (stage : Fin (h+1)) (x : Reg (bankWidth c h))
    (r : Fin (slots h)) (f : Fin 4 → Reg (massWidth c h)) (m q z : Bool) :
    state c h x f m q z ∘ prefixArgs c h stage r=
      Fin.lastCases m (booleanWordAdderInput h
        (fun k => if k.val<stage.val then x (prefixSlot c h k) else slotBit h r k.val)
        (fun k => slotBit h r k.val)) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [prefixArgs,state]
  · simp only [prefixArgs,Function.comp_apply,Fin.lastCases_castSucc]
    change (state c h x f m q z ∘ pair h _ _) j=_
    rw [pair_map]
    congr 1
    funext k
    simp only [Function.comp_apply]
    split_ifs <;> rfl
private theorem prefix_action (c h : ℕ) (stage : Fin (h+1)) (x : Reg (bankWidth c h))
    (r : Fin (slots h)) (f : Fin 4 → Reg (massWidth c h)) (q z : Bool) :
    (prefixKernel h).value (state c h x f true q z ∘ prefixArgs c h stage r)=
      (fun _ => prefixHit c h stage x r) := by
  rw [state_prefix]
  funext i
  have hi : i=(0 : Fin 1) := Subsingleton.elim _ _
  subst i
  rw [prefixKernel_value]
  simp only [Bool.true_and,prefixHit]
  congr 1
  funext k
  by_cases hk : k.val<stage.val
  · have he (a b : Bool) : (!(a ^^ b))=(a==b) := by cases a <;> cases b <;> decide
    simp [hk,he]
  · simp [hk]

def slotSteps (c h : ℕ) (stage : Fin (h+1)) (r : Fin (slots h)) :
    List (GrandDAGCounts.Step (Signal c h)) := [
  .call (GrandDAGBlock.input 1) (fun _ => .constant true) (putMatch c h),
  .call (prefixKernel h) (prefixArgs c h stage r) (putMatch c h),
  .conj .matched (.constant (slotBit h r stage.val)) (putRight c h),
  .mux (leafWire c h r) (fun _ => .constant false) .matched (putReg c h 2),
  .mux (leafWire c h r) (fun _ => .constant false) .rightHit (putReg c h 3),
  .call (addLow c h) (pair (massWidth c h) (.reg 0) (.reg 2)) (putReg c h 0),
  .call (addLow c h) (pair (massWidth c h) (.reg 1) (.reg 3)) (putReg c h 1)]
def finishSteps (c h : ℕ) : List (GrandDAGCounts.Step (Signal c h)) := [
  .nonzero (.reg 0) (putNz c h),
  .mux (.reg 1) (fun _ => .constant false) .nz (putReg c h 2),
  .mux (.reg 0) (oneWire c h) .nz (putReg c h 3)]
def scan (c h : ℕ) (stage : Fin (h+1)) : ℕ → GrandDAGBlock (bankWidth c h) (Signal c h)
  | 0 => initial c h
  | n+1 => if hn : n<slots h then run (scan c h stage n) (slotSteps c h stage ⟨n,hn⟩)
    else scan c h stage n

def choose (c h : ℕ) (stage : Fin (h+1)) : GrandDAGBlock (bankWidth c h) (Fin (2*massWidth c h)) :=
  (run (scan c h stage (slots h)) (finishSteps c h)).select
    (pair (massWidth c h) (.reg 2) (.reg 3))
def nodeCount (c h : ℕ) := slots h*(16*massWidth c h+3*(h+1))+16*massWidth c h+6

private theorem state_leaf (c h : ℕ) (x : Reg (bankWidth c h))
    (f : Fin 4 → Reg (massWidth c h)) (m q z : Bool) (r : Fin (slots h)) :
    state c h x f m q z ∘ leafWire c h r=leafBits c h x r := by
  funext j
  unfold Function.comp leafWire leafBits
  split_ifs <;> rfl
private theorem state_reg (c h : ℕ) (x : Reg (bankWidth c h))
    (f : Fin 4 → Reg (massWidth c h)) (m q z : Bool) (r : Fin 4) :
    state c h x f m q z ∘ Signal.reg r=f r := rfl
private theorem update_reg (c h : ℕ) (x : Reg (bankWidth c h))
    (f : Fin 4 → Reg (massWidth c h)) (m q z : Bool) (r : Fin 4) (v : Reg (massWidth c h)) :
    update (state c h x f m q z) v (putReg c h r)=state c h x (Function.update f r v) m q z := by
  funext s
  cases s with
  | reg t j => by_cases ht : t=r <;> simp [update,putReg,state,ht,Function.update]
  | _ => rfl
private theorem update_match (c h : ℕ) (x : Reg (bankWidth c h))
    (f : Fin 4 → Reg (massWidth c h)) (m q z : Bool) (v : Fin 1 → Bool) :
    update (state c h x f m q z) v (putMatch c h)=state c h x f (v 0) q z := by
  funext s; cases s <;> rfl
private theorem update_right (c h : ℕ) (x : Reg (bankWidth c h))
    (f : Fin 4 → Reg (massWidth c h)) (m q z : Bool) (v : Unit → Bool) :
    update (state c h x f m q z) v (putRight c h)=state c h x f m (v ()) z := by
  funext s; cases s <;> rfl
private theorem update_nz (c h : ℕ) (x : Reg (bankWidth c h))
    (f : Fin 4 → Reg (massWidth c h)) (m q z : Bool) (v : Unit → Bool) :
    update (state c h x f m q z) v (putNz c h)=state c h x f m q (v ()) := by
  funext s; cases s <;> rfl

private def piece (c h : ℕ) (x : Reg (bankWidth c h)) (r : Fin (slots h)) (hit : Bool) : Reg (massWidth c h) :=
  if hit then leafBits c h x r else fun _ => false
private def slotRegs (c h : ℕ) (stage : Fin (h+1)) (x : Reg (bankWidth c h))
    (r : Fin (slots h)) (f : Fin 4 → Reg (massWidth c h)) : Fin 4 → Reg (massWidth c h) :=
  let a := piece c h x r (prefixHit c h stage x r)
  let b := piece c h x r (prefixHit c h stage x r && slotBit h r stage.val)
  Function.update (Function.update (Function.update (Function.update f 2 a) 3 b)
    0 ((addLow c h).value (booleanWordAdderInput (massWidth c h) (f 0) a)))
    1 ((addLow c h).value (booleanWordAdderInput (massWidth c h) (f 1) b))
private theorem slot_eval (c h : ℕ) (stage : Fin (h+1)) (x : Reg (bankWidth c h))
    (r : Fin (slots h)) (f : Fin 4 → Reg (massWidth c h)) (m q z : Bool) :
    eval (state c h x f m q z) (slotSteps c h stage r)=
      state c h x (slotRegs c h stage x r f) (prefixHit c h stage x r)
        (prefixHit c h stage x r && slotBit h r stage.val) z := by
  have hk := congrFun (prefix_action c h stage x r f q z) (0 : Fin 1)
  simp only [Function.comp_def,state] at hk
  simp only [slotSteps,eval,GrandDAGCounts.Step.eval,GrandDAGBlock.value_input,update_match,
    update_right,update_reg,pair_map,state_reg,state_leaf]
  simp [slotRegs,piece,state,Function.update,Function.comp_def,hk]

private theorem zero_value (c h : ℕ) : booleanWordLSBValue (massWidth c h) (fun _ => false)=0 := by
  simp [boolean_word_lsb_value]
private theorem piece_value (c h : ℕ) (stage : Fin (h+1)) (x : Reg (bankWidth c h))
    (r : Fin (slots h)) :
    booleanWordLSBValue (massWidth c h) (piece c h x r (prefixHit c h stage x r))=parentTerm c h stage x r ∧
    booleanWordLSBValue (massWidth c h) (piece c h x r (prefixHit c h stage x r && slotBit h r stage.val))=
      rightTerm c h stage x r := by
  constructor <;> simp only [piece,parentTerm,rightTerm]
  all_goals split_ifs <;> simp [leaf_value,zero_value]

private theorem scan_state (c h : ℕ) (stage : Fin (h+1)) (x : Reg (bankWidth c h))
    (n : ℕ) (hn : n ≤ slots h) :
    ∃ f m q, (scan c h stage n).value x=state c h x f m q false ∧
      booleanWordLSBValue (massWidth c h) (f 0)=partialParentMass c h stage x n ∧
      booleanWordLSBValue (massWidth c h) (f 1)=partialRightMass c h stage x n := by
  induction n with
  | zero =>
    refine ⟨(fun _ _ => false),false,false,initial_value c h x,?_,?_⟩
    · rw [zero_value,partialParentMass_zero]
    · rw [zero_value,partialRightMass_zero]
  | succ n ih =>
    have hlt : n<slots h := by omega
    obtain ⟨f,m,q,hf,hp,hr⟩ := ih (by omega)
    let r : Fin (slots h) := ⟨n,hlt⟩
    refine ⟨slotRegs c h stage x r f,prefixHit c h stage x r,
      prefixHit c h stage x r && slotBit h r stage.val,?_,?_,?_⟩
    · rw [scan,dif_pos hlt,value_run,hf,slot_eval]
    · change booleanWordLSBValue (massWidth c h)
        ((addLow c h).value (booleanWordAdderInput (massWidth c h) (f 0)
          (piece c h x r (prefixHit c h stage x r))))=partialParentMass c h stage x (n+1)
      rw [addLow_value,hp,(piece_value c h stage x r).1,Nat.mod_eq_of_lt]
      · exact (partialParentMass_succ c h stage x n hlt).symm
      · exact partialParentMass_add_lt_pow c h stage x n hlt
    · change booleanWordLSBValue (massWidth c h)
        ((addLow c h).value (booleanWordAdderInput (massWidth c h) (f 1)
          (piece c h x r (prefixHit c h stage x r && slotBit h r stage.val))))=
        partialRightMass c h stage x (n+1)
      rw [addLow_value,hr,(piece_value c h stage x r).2,Nat.mod_eq_of_lt]
      · exact (partialRightMass_succ c h stage x n hlt).symm
      · exact partialRightMass_add_lt_pow c h stage x n hlt

private theorem bits_eq_encode (w n : ℕ) (a : Reg w) (ha : booleanWordLSBValue w a=n) :
    a=booleanWordEncode w n := by
  have inj {a b : Reg w} (he : booleanWordLSBValue w a=booleanWordLSBValue w b) : a=b := by
    have hb : bitVecEquiv w (fun j => a (Fin.rev j))=bitVecEquiv w (fun j => b (Fin.rev j)) := Fin.ext he
    have hf := (bitVecEquiv w).injective hb
    funext j
    simpa only [Fin.rev_rev] using congrFun hf (Fin.rev j)
  apply inj
  rw [boolean_word_encode_value,← ha]
  exact (Nat.mod_eq_of_lt (bitVecEquiv w (fun j => a (Fin.rev j))).isLt).symm

def numerator (c h : ℕ) (stage : Fin (h+1)) (x : Reg (bankWidth c h)) : Reg (massWidth c h) :=
  if parentMass c h stage x≠0 then booleanWordEncode (massWidth c h) (rightMass c h stage x)
  else fun _ => false
def denominator (c h : ℕ) (stage : Fin (h+1)) (x : Reg (bankWidth c h)) : Reg (massWidth c h) :=
  if parentMass c h stage x≠0 then booleanWordEncode (massWidth c h) (parentMass c h stage x)
  else fun j => decide (j.val=0)
def returnedRaw (c h : ℕ) (stage : Fin (h+1)) (x : Reg (bankWidth c h)) : Reg (2*massWidth c h) :=
  booleanWordAdderInput (massWidth c h) (numerator c h stage x) (denominator c h stage x)

theorem choose_value (c h : ℕ) (stage : Fin (h+1)) (x : Reg (bankWidth c h)) :
    (choose c h stage).value x=returnedRaw c h stage x := by
  obtain ⟨f,m,q,hf,hp,hr⟩ := scan_state c h stage x (slots h) (by omega)
  rw [partialParentMass_full] at hp
  rw [partialRightMass_full] at hr
  have hfp := bits_eq_encode (massWidth c h) _ (f 0) hp
  have hfr := bits_eq_encode (massWidth c h) _ (f 1) hr
  have he : booleanWordLSBValue (massWidth c h)
      (booleanWordEncode (massWidth c h) (parentMass c h stage x))=parentMass c h stage x := by
    rw [boolean_word_encode_value,Nat.mod_eq_of_lt (parent_lt_pow c h stage x)]
  simp only [choose,GrandDAGBlock.value_select,value_run,hf,finishSteps,eval,GrandDAGCounts.Step.eval,
    update_nz,update_reg,pair_map,state_reg]
  simp [returnedRaw,numerator,denominator,hfp,hfr,state,oneWire,Function.comp_def,Function.update,he]

private theorem slot_cost (c h : ℕ) (stage : Fin (h+1)) (r : Fin (slots h)) :
    ((slotSteps c h stage r).map GrandDAGCounts.Step.nodeCost).sum=
      16*massWidth c h+3*(h+1) := by
  simp [slotSteps,GrandDAGCounts.Step.nodeCost,prefixKernel_nodes,addLow,GrandDAGBlock.input]
  omega

private theorem scan_nodes (c h : ℕ) (stage : Fin (h+1)) (n : ℕ) (hn : n ≤ slots h) :
    (scan c h stage n).nodes=2+n*(16*massWidth c h+3*(h+1)) := by
  induction n with
  | zero => simp [scan,initial,GrandDAGBlock.input]
  | succ n ih =>
    have hlt : n<slots h := by omega
    have hs := ih (by omega)
    rw [scan,dif_pos hlt,nodes_run,slot_cost,hs]
    ring

theorem choose_nodes (c h : ℕ) (stage : Fin (h+1)) :
    (choose c h stage).nodes=slots h*(16*massWidth c h+3*(h+1))+16*massWidth c h+6 := by
  rw [choose,GrandDAGBlock.nodes_select,nodes_run,scan_nodes c h stage (slots h) (by omega)]
  simp [finishSteps,GrandDAGCounts.Step.nodeCost]
  omega

private theorem one_value (c h : ℕ) :
    booleanWordLSBValue (massWidth c h) (fun j => decide (j.val=0))=1 := by
  rw [boolean_word_lsb_value]
  rw [Finset.sum_eq_single (⟨0,by unfold massWidth; omega⟩ : Fin (massWidth c h))]
  · simp
  · intro j _ hj
    have hj0 : j.val≠0 := fun he => hj (Fin.ext he)
    simp [hj0]
  · simp

theorem returned_legal (c h : ℕ) (stage : Fin (h+1)) (x : Reg (bankWidth c h)) :
    0<booleanWordLSBValue (massWidth c h) (booleanWordAdderRight (massWidth c h) (returnedRaw c h stage x)) ∧
    booleanWordLSBValue (massWidth c h) (booleanWordAdderLeft (massWidth c h) (returnedRaw c h stage x))≤
      booleanWordLSBValue (massWidth c h) (booleanWordAdderRight (massWidth c h) (returnedRaw c h stage x)) := by
  have hl : booleanWordAdderLeft (massWidth c h) (returnedRaw c h stage x)=numerator c h stage x := by
    funext j; simp [returnedRaw,booleanWordAdderLeft,booleanWordAdderInput,j.isLt]
  have hr : booleanWordAdderRight (massWidth c h) (returnedRaw c h stage x)=denominator c h stage x := by
    funext j; simp [returnedRaw,booleanWordAdderRight,booleanWordAdderInput]
  rw [hl,hr]
  unfold numerator denominator
  split_ifs with hp
  · rw [boolean_word_encode_value,boolean_word_encode_value,
      Nat.mod_eq_of_lt (right_lt_pow c h stage x),Nat.mod_eq_of_lt (parent_lt_pow c h stage x)]
    exact ⟨by omega,right_le_parent c h stage x⟩
  · simp only [zero_value,one_value]
    omega

/-- The actual node count is linear in the encoded slot count and mass width.
This is a bound in `slots h`, rather than a polynomial bound in `h`. -/
theorem choose_nodes_le (c h : ℕ) (stage : Fin (h+1)) :
    (choose c h stage).nodes ≤ 30*slots h*massWidth c h := by
  have hm : 1 ≤ massWidth c h := by unfold massWidth; omega
  have hh : h+1 ≤ massWidth c h := by unfold massWidth; omega
  have hs : 2 ≤ slots h := by
    have hp : 0<2^h := Nat.pow_pos (by decide)
    unfold slots
    rw [pow_succ]
    omega
  have ha : slots h*(16*massWidth c h+3*(h+1)) ≤ slots h*(19*massWidth c h) :=
    Nat.mul_le_mul_left _ (by omega)
  have ht : 2*massWidth c h ≤ slots h*massWidth c h := Nat.mul_le_mul_right _ hs
  rw [choose_nodes]
  nlinarith

/-- With no prefix bits the scanner visits both encoded leaves. -/
theorem parent_two (c : ℕ) (x : Reg (bankWidth c 0)) :
    parentMass c 0 0 x=leafMass c 0 x ⟨0,by decide⟩+leafMass c 0 x ⟨1,by decide⟩ := by
  change (∑ r : Fin 2, parentTerm c 0 0 x r)=_
  rw [Fin.sum_univ_two]
  simp [parentTerm,prefixHit]

theorem right_two (c : ℕ) (x : Reg (bankWidth c 0)) :
    rightMass c 0 0 x=leafMass c 0 x ⟨1,by decide⟩ := by
  change (∑ r : Fin 2, rightTerm c 0 0 x r)=_
  rw [Fin.sum_univ_two]
  simp [rightTerm,prefixHit,slotBit,slots]

/-- Zero-width leaves force every stage's guarded raw pair to `(0,1)`,
irrespective of its retained prefix bank. -/
theorem returnedRaw_zero_width (h : ℕ) (stage : Fin (h+1)) (x : Reg (bankWidth 0 h)) :
    returnedRaw 0 h stage x=booleanWordAdderInput (massWidth 0 h)
      (fun _ => false) (fun j => decide (j.val=0)) := by
  have ht : leafTotal 0 h x=0 := by
    have hl : leafTotal 0 h x ≤ 0 := by simpa using leafTotal_le 0 h x
    exact Nat.eq_zero_of_le_zero hl
  have hp : parentMass 0 h stage x=0 := by
    have hl := parent_le_total 0 h stage x
    omega
  simp [returnedRaw,numerator,denominator,hp]

theorem choose_zero_width (h : ℕ) (stage : Fin (h+1)) (x : Reg (bankWidth 0 h)) :
    (choose 0 h stage).value x=booleanWordAdderInput (massWidth 0 h)
      (fun _ => false) (fun j => decide (j.val=0)) := by
  rw [choose_value,returnedRaw_zero_width]

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanChooser
