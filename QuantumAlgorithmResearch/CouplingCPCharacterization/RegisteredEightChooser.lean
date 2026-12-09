import QuantumAlgorithmResearch.CouplingCPCharacterization.GrandDAGCountProgram
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGThreshold
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGAdder
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGAdderData
open Qatlib.Concepts.MatrixAccess.RitzPipeline
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath

/-! A single actual sum/mux DAG for each of the three levels of an eight-leaf
tree. The bank stores eight little-endian `c`-bit leaves, followed by the first
and second MSB prefix bits. All three stages pay for the same seven sums and
eight intermediate muxes. The returned raw pair is guarded to `(0,1)` when
its parent has zero mass. This module is the classical parameter producer;
it does not assert a quantum preparation or cleanup theorem. -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredEight

set_option autoImplicit false
set_option maxHeartbeats 500000
open GrandDAGBlock GrandDAGCounts
open scoped BigOperators Classical

def massWidth (c : ℕ) := c+3
def bankWidth (c : ℕ) := 8*c+2

inductive BankSignal (c : ℕ) where
  | raw (i : Fin (bankWidth c))
  | constant (v : Bool)
  | reg (r : Fin 17) (j : Fin (massWidth c))
  | nz
  deriving DecidableEq

def leafSlot (c : ℕ) (r : Fin 8) (j : Fin c) : Fin (bankWidth c) :=
  ⟨r.val*c+j.val,by
    have hr := r.isLt
    have hj := j.isLt
    have hrc : r.val*c≤7*c := Nat.mul_le_mul_right c (by omega)
    unfold bankWidth
    omega⟩

def highSlot (c : ℕ) : Fin (bankWidth c) := ⟨8*c,by unfold bankWidth; omega⟩
def lowSlot (c : ℕ) : Fin (bankWidth c) := ⟨8*c+1,by unfold bankWidth; omega⟩

def leafBits (c : ℕ) (x : Reg (bankWidth c)) (r : Fin 8) : Reg (massWidth c) :=
  fun j => if h : j.val<c then x (leafSlot c r ⟨j.val,h⟩) else false

private def leafWire (c : ℕ) (r : Fin 8) : Fin (massWidth c) → BankSignal c :=
  fun j => if h : j.val<c then .raw (leafSlot c r ⟨j.val,h⟩) else .constant false
private def oneWire (c : ℕ) : Fin (massWidth c) → BankSignal c :=
  fun j => .constant (decide (j.val=0))
private def initialValue (c : ℕ) (x : Reg (bankWidth c)) : BankSignal c → Bool
  | .raw i => x i | .constant v => v | _ => false
private def initial (c : ℕ) : GrandDAGBlock (bankWidth c) (BankSignal c) :=
  let g := ((GrandDAGBlock.input (bankWidth c)).push (.constant false)).push (.constant true)
  g.select (fun s => match s with
    | .raw i => .inl (.inl i)
    | .constant false => .inl (.inr ())
    | .constant true => .inr ()
    | _ => .inl (.inr ()))
private theorem initial_value (c : ℕ) (x : Reg (bankWidth c)) :
    (initial c).value x=initialValue c x := by
  funext s
  cases s with
  | constant v => cases v <;> simp [initial,initialValue,Op.value]
  | _ => simp [initial,initialValue,Op.value]
private def putReg (c : ℕ) (r : Fin 17) : BankSignal c → Option (Fin (massWidth c))
  | .reg s j => if s=r then some j else none
  | _ => none
private def putNz (c : ℕ) : BankSignal c → Option Unit
  | .nz => some () | _ => none
private def addLow (c : ℕ) : GrandDAGBlock (2*massWidth c) (Fin (massWidth c)) :=
  ⟨5*massWidth c+1,booleanWordAdderDAG (massWidth c),
    fun j => booleanWordAdderSelect (massWidth c) j.castSucc⟩
private theorem addLow_value (c : ℕ) (a b : Reg (massWidth c)) :
    booleanWordLSBValue (massWidth c) ((addLow c).value (booleanWordAdderInput (massWidth c) a b))=
      (booleanWordLSBValue (massWidth c) a+booleanWordLSBValue (massWidth c) b)%2^(massWidth c) := by
  change booleanWordLSBValue (massWidth c)
    (booleanWordLow (massWidth c+1) (massWidth c) (by omega)
      (booleanWordAdderResult (massWidth c) a b))=_
  rw [boolean_word_low_value,boolean_word_adder_value]

private def parentWire (c : ℕ) (stage : Fin 3) : Fin (massWidth c) → BankSignal c :=
  if stage=0 then .reg 6 else if stage=1 then .reg 7 else .reg 11
private def rightWire (c : ℕ) (stage : Fin 3) : Fin (massWidth c) → BankSignal c :=
  if stage=0 then .reg 5 else if stage=1 then .reg 8 else .reg 14

private def steps (c : ℕ) (stage : Fin 3) : List (GrandDAGCounts.Step (BankSignal c)) := [
  .call (addLow c) (pair (massWidth c) (leafWire c 0) (leafWire c 1)) (putReg c 0),
  .call (addLow c) (pair (massWidth c) (leafWire c 2) (leafWire c 3)) (putReg c 1),
  .call (addLow c) (pair (massWidth c) (leafWire c 4) (leafWire c 5)) (putReg c 2),
  .call (addLow c) (pair (massWidth c) (leafWire c 6) (leafWire c 7)) (putReg c 3),
  .call (addLow c) (pair (massWidth c) (.reg 0) (.reg 1)) (putReg c 4),
  .call (addLow c) (pair (massWidth c) (.reg 2) (.reg 3)) (putReg c 5),
  .call (addLow c) (pair (massWidth c) (.reg 4) (.reg 5)) (putReg c 6),
  .mux (.reg 5) (.reg 4) (.raw (highSlot c)) (putReg c 7),
  .mux (.reg 3) (.reg 1) (.raw (highSlot c)) (putReg c 8),
  .mux (.reg 1) (.reg 0) (.raw (lowSlot c)) (putReg c 9),
  .mux (.reg 3) (.reg 2) (.raw (lowSlot c)) (putReg c 10),
  .mux (.reg 10) (.reg 9) (.raw (highSlot c)) (putReg c 11),
  .mux (leafWire c 3) (leafWire c 1) (.raw (lowSlot c)) (putReg c 12),
  .mux (leafWire c 7) (leafWire c 5) (.raw (lowSlot c)) (putReg c 13),
  .mux (.reg 13) (.reg 12) (.raw (highSlot c)) (putReg c 14),
  .nonzero (parentWire c stage) (putNz c),
  .mux (rightWire c stage) (fun _ => .constant false) .nz (putReg c 15),
  .mux (parentWire c stage) (oneWire c) .nz (putReg c 16)]

def choose (c : ℕ) (stage : Fin 3) : GrandDAGBlock (bankWidth c) (Fin (2*massWidth c)) :=
  (run (initial c) (steps c stage)).select (pair (massWidth c) (.reg 15) (.reg 16))

private def sumBits (c : ℕ) (a b : Reg (massWidth c)) : Reg (massWidth c) :=
  (addLow c).value (booleanWordAdderInput (massWidth c) a b)
private def pairBits (c : ℕ) (x : Reg (bankWidth c)) (r s : Fin 8) : Reg (massWidth c) :=
  sumBits c (leafBits c x r) (leafBits c x s)
private def quadBits (c : ℕ) (x : Reg (bankWidth c)) (a b d e : Fin 8) : Reg (massWidth c) :=
  sumBits c (pairBits c x a b) (pairBits c x d e)
private def totalBits (c : ℕ) (x : Reg (bankWidth c)) : Reg (massWidth c) :=
  sumBits c (quadBits c x 0 1 2 3) (quadBits c x 4 5 6 7)

def parent (c : ℕ) (stage : Fin 3) (x : Reg (bankWidth c)) : Reg (massWidth c) :=
  if stage=0 then totalBits c x
  else if stage=1 then
    if x (highSlot c) then quadBits c x 4 5 6 7 else quadBits c x 0 1 2 3
  else if x (highSlot c) then
    if x (lowSlot c) then pairBits c x 6 7 else pairBits c x 4 5
  else if x (lowSlot c) then pairBits c x 2 3 else pairBits c x 0 1

def right (c : ℕ) (stage : Fin 3) (x : Reg (bankWidth c)) : Reg (massWidth c) :=
  if stage=0 then quadBits c x 4 5 6 7
  else if stage=1 then
    if x (highSlot c) then pairBits c x 6 7 else pairBits c x 2 3
  else if x (highSlot c) then
    if x (lowSlot c) then leafBits c x 7 else leafBits c x 5
  else if x (lowSlot c) then leafBits c x 3 else leafBits c x 1

def numerator (c : ℕ) (stage : Fin 3) (x : Reg (bankWidth c)) : Reg (massWidth c) :=
  if booleanWordLSBValue (massWidth c) (parent c stage x)≠0 then right c stage x else fun _ => false
def denominator (c : ℕ) (stage : Fin 3) (x : Reg (bankWidth c)) : Reg (massWidth c) :=
  if booleanWordLSBValue (massWidth c) (parent c stage x)≠0 then parent c stage x
  else fun j => decide (j.val=0)
def returnedRaw (c : ℕ) (stage : Fin 3) (x : Reg (bankWidth c)) : Reg (2*massWidth c) :=
  booleanWordAdderInput (massWidth c) (numerator c stage x) (denominator c stage x)

private def bankState (c : ℕ) (x : Reg (bankWidth c))
    (f : Fin 17 → Reg (massWidth c)) (nz : Bool) : BankSignal c → Bool
  | .raw i => x i | .constant v => v | .reg r j => f r j | .nz => nz
private theorem initial_state (c : ℕ) (x : Reg (bankWidth c)) :
    initialValue c x=bankState c x (fun _ _ => false) false := by
  funext s; cases s <;> rfl
private theorem state_leaf (c : ℕ) (x : Reg (bankWidth c)) (f : Fin 17 → Reg (massWidth c))
    (nz : Bool) (r : Fin 8) : bankState c x f nz ∘ leafWire c r=leafBits c x r := by
  funext j
  unfold Function.comp leafWire leafBits
  split_ifs <;> rfl
private theorem state_regs (c : ℕ) (x : Reg (bankWidth c)) (f : Fin 17 → Reg (massWidth c))
    (nz : Bool) (r : Fin 17) : bankState c x f nz ∘ BankSignal.reg r=f r := rfl
private theorem state_zero (c : ℕ) (x : Reg (bankWidth c)) (f : Fin 17 → Reg (massWidth c))
    (nz : Bool) : bankState c x f nz ∘ (fun _ : Fin (massWidth c) => .constant false)=(fun _ => false) := rfl
private theorem state_one (c : ℕ) (x : Reg (bankWidth c)) (f : Fin 17 → Reg (massWidth c))
    (nz : Bool) : bankState c x f nz ∘ oneWire c=(fun j => decide (j.val=0)) := rfl
private theorem state_raw (c : ℕ) (x : Reg (bankWidth c)) (f : Fin 17 → Reg (massWidth c))
    (nz : Bool) (i : Fin (bankWidth c)) : bankState c x f nz (.raw i)=x i := rfl
private theorem state_nz (c : ℕ) (x : Reg (bankWidth c)) (f : Fin 17 → Reg (massWidth c))
    (nz : Bool) : bankState c x f nz .nz=nz := rfl
private theorem update_reg (c : ℕ) (x : Reg (bankWidth c)) (f : Fin 17 → Reg (massWidth c))
    (nz : Bool) (r : Fin 17) (v : Reg (massWidth c)) :
    update (bankState c x f nz) v (putReg c r)=bankState c x (Function.update f r v) nz := by
  funext s
  cases s with
  | reg t j => by_cases ht : t=r <;> simp [update,putReg,bankState,ht,Function.update]
  | _ => rfl
private theorem update_nz (c : ℕ) (x : Reg (bankWidth c)) (f : Fin 17 → Reg (massWidth c))
    (nz : Bool) (v : Unit → Bool) :
    update (bankState c x f nz) v (putNz c)=bankState c x f (v ()) := by
  funext s; cases s <;> rfl

theorem choose_value (c : ℕ) (stage : Fin 3) (x : Reg (bankWidth c)) :
    (choose c stage).value x=returnedRaw c stage x := by
  fin_cases stage <;>
    simp only [choose,GrandDAGBlock.value_select,value_run,initial_value,initial_state,
      steps,parentWire,rightWire,
      eval,GrandDAGCounts.Step.eval,pair_map,state_leaf,state_regs,state_raw,state_nz,
      state_zero,state_one,update_reg,update_nz]
  all_goals
    simp [returnedRaw,numerator,denominator,parent,right,totalBits,quadBits,pairBits,sumBits,
      state_regs,Function.update]

theorem choose_nodes (c : ℕ) (stage : Fin 3) : (choose c stage).nodes=75*massWidth c+13 := by
  simp [choose,nodes_run,initial,steps,GrandDAGCounts.Step.nodeCost,addLow,GrandDAGBlock.input]
  omega

theorem leaf_value (c : ℕ) (x : Reg (bankWidth c)) (r : Fin 8) :
    booleanWordLSBValue (massWidth c) (leafBits c x r)=
      booleanWordLSBValue c (fun j => x (leafSlot c r j)) := by
  rw [boolean_word_lsb_value]
  change (∑ i : Fin (c+3), (if leafBits c x r i then 1 else 0)*2^i.val)=_
  rw [Fin.sum_univ_add,boolean_word_lsb_value]
  have hn (j : Fin 3) : ¬c+j.val<c := by omega
  simp [leafBits,Fin.val_natAdd,hn]

theorem leaf_lt (c : ℕ) (x : Reg (bankWidth c)) (r : Fin 8) :
    booleanWordLSBValue (massWidth c) (leafBits c x r)<2^c := by
  rw [leaf_value]
  exact (bitVecEquiv c (fun j => x (leafSlot c r (Fin.rev j)))).isLt

private theorem pair_value (c : ℕ) (x : Reg (bankWidth c)) (r s : Fin 8) :
    booleanWordLSBValue (massWidth c) (pairBits c x r s)=
      booleanWordLSBValue (massWidth c) (leafBits c x r)+
      booleanWordLSBValue (massWidth c) (leafBits c x s) := by
  rw [pairBits,sumBits,addLow_value,Nat.mod_eq_of_lt]
  have hr := leaf_lt c x r
  have hs := leaf_lt c x s
  simp only [massWidth,pow_add,Nat.reducePow] at hr hs ⊢
  omega

private theorem pair_lt (c : ℕ) (x : Reg (bankWidth c)) (r s : Fin 8) :
    booleanWordLSBValue (massWidth c) (pairBits c x r s)<2^(c+1) := by
  rw [pair_value]
  have hr := leaf_lt c x r
  have hs := leaf_lt c x s
  simp only [pow_add,Nat.reducePow] at hr hs ⊢
  omega

private theorem quad_value (c : ℕ) (x : Reg (bankWidth c)) (a b d e : Fin 8) :
    booleanWordLSBValue (massWidth c) (quadBits c x a b d e)=
      booleanWordLSBValue (massWidth c) (pairBits c x a b)+
      booleanWordLSBValue (massWidth c) (pairBits c x d e) := by
  rw [quadBits,sumBits,addLow_value,Nat.mod_eq_of_lt]
  have hl := pair_lt c x a b
  have hr := pair_lt c x d e
  simp only [massWidth,pow_add,Nat.reducePow] at hl hr ⊢
  omega

private theorem quad_lt (c : ℕ) (x : Reg (bankWidth c)) (a b d e : Fin 8) :
    booleanWordLSBValue (massWidth c) (quadBits c x a b d e)<2^(c+2) := by
  rw [quad_value]
  have hl := pair_lt c x a b
  have hr := pair_lt c x d e
  simp only [pow_add,Nat.reducePow] at hl hr ⊢
  omega

private theorem total_value (c : ℕ) (x : Reg (bankWidth c)) :
    booleanWordLSBValue (massWidth c) (totalBits c x)=
      booleanWordLSBValue (massWidth c) (quadBits c x 0 1 2 3)+
      booleanWordLSBValue (massWidth c) (quadBits c x 4 5 6 7) := by
  rw [totalBits,sumBits,addLow_value,Nat.mod_eq_of_lt]
  have hl := quad_lt c x 0 1 2 3
  have hr := quad_lt c x 4 5 6 7
  simp only [massWidth,pow_add,Nat.reducePow] at hl hr ⊢
  omega

def leafMass (c : ℕ) (x : Reg (bankWidth c)) (r : Fin 8) : ℕ :=
  booleanWordLSBValue c (fun j => x (leafSlot c r j))

theorem parent_root_value (c : ℕ) (x : Reg (bankWidth c)) :
    booleanWordLSBValue (massWidth c) (parent c 0 x)=
      ((leafMass c x 0+leafMass c x 1)+(leafMass c x 2+leafMass c x 3))+
      ((leafMass c x 4+leafMass c x 5)+(leafMass c x 6+leafMass c x 7)) := by
  simp [parent,total_value,quad_value,pair_value,leaf_value,leafMass]

theorem right_root_value (c : ℕ) (x : Reg (bankWidth c)) :
    booleanWordLSBValue (massWidth c) (right c 0 x)=
      (leafMass c x 4+leafMass c x 5)+(leafMass c x 6+leafMass c x 7) := by
  simp [right,quad_value,pair_value,leaf_value,leafMass]

theorem parent_middle_value (c : ℕ) (x : Reg (bankWidth c)) :
    booleanWordLSBValue (massWidth c) (parent c 1 x)=
      if x (highSlot c) then
        (leafMass c x 4+leafMass c x 5)+(leafMass c x 6+leafMass c x 7)
      else (leafMass c x 0+leafMass c x 1)+(leafMass c x 2+leafMass c x 3) := by
  by_cases h : x (highSlot c) <;>
    simp [parent,h,quad_value,pair_value,leaf_value,leafMass]

theorem right_middle_value (c : ℕ) (x : Reg (bankWidth c)) :
    booleanWordLSBValue (massWidth c) (right c 1 x)=
      if x (highSlot c) then leafMass c x 6+leafMass c x 7
      else leafMass c x 2+leafMass c x 3 := by
  by_cases h : x (highSlot c) <;>
    simp [right,h,pair_value,leaf_value,leafMass]

theorem parent_last_value (c : ℕ) (x : Reg (bankWidth c)) :
    booleanWordLSBValue (massWidth c) (parent c 2 x)=
      if x (highSlot c) then
        if x (lowSlot c) then leafMass c x 6+leafMass c x 7
        else leafMass c x 4+leafMass c x 5
      else if x (lowSlot c) then leafMass c x 2+leafMass c x 3
        else leafMass c x 0+leafMass c x 1 := by
  by_cases h : x (highSlot c) <;> by_cases l : x (lowSlot c) <;>
    simp [parent,h,l,pair_value,leaf_value,leafMass]

theorem right_last_value (c : ℕ) (x : Reg (bankWidth c)) :
    booleanWordLSBValue (massWidth c) (right c 2 x)=
      if x (highSlot c) then
        if x (lowSlot c) then leafMass c x 7 else leafMass c x 5
      else if x (lowSlot c) then leafMass c x 3 else leafMass c x 1 := by
  by_cases h : x (highSlot c) <;> by_cases l : x (lowSlot c) <;>
    simp [right,h,l,leaf_value,leafMass]

theorem right_le_parent (c : ℕ) (stage : Fin 3) (x : Reg (bankWidth c)) :
    booleanWordLSBValue (massWidth c) (right c stage x)≤
      booleanWordLSBValue (massWidth c) (parent c stage x) := by
  fin_cases stage
  · change booleanWordLSBValue (massWidth c) (right c 0 x)≤
      booleanWordLSBValue (massWidth c) (parent c 0 x)
    rw [right_root_value,parent_root_value]
    omega
  · change booleanWordLSBValue (massWidth c) (right c 1 x)≤
      booleanWordLSBValue (massWidth c) (parent c 1 x)
    rw [right_middle_value,parent_middle_value]
    split_ifs <;> omega
  · change booleanWordLSBValue (massWidth c) (right c 2 x)≤
      booleanWordLSBValue (massWidth c) (parent c 2 x)
    rw [right_last_value,parent_last_value]
    split_ifs <;> omega

theorem zero_value (c : ℕ) : booleanWordLSBValue (massWidth c) (fun _ => false)=0 := by
  simp [boolean_word_lsb_value]
theorem one_value (c : ℕ) : booleanWordLSBValue (massWidth c) (fun j => decide (j.val=0))=1 := by
  rw [boolean_word_lsb_value]
  rw [Finset.sum_eq_single (⟨0,by unfold massWidth; omega⟩ : Fin (massWidth c))]
  · simp
  · intro j _ hj
    have hn : j.val≠0 := fun he => hj (Fin.ext he)
    simp [hn]
  · simp

theorem returned_legal (c : ℕ) (stage : Fin 3) (x : Reg (bankWidth c)) :
    0<booleanWordLSBValue (massWidth c) (booleanWordAdderRight (massWidth c) (returnedRaw c stage x)) ∧
    booleanWordLSBValue (massWidth c) (booleanWordAdderLeft (massWidth c) (returnedRaw c stage x))≤
      booleanWordLSBValue (massWidth c) (booleanWordAdderRight (massWidth c) (returnedRaw c stage x)) := by
  have hl : booleanWordAdderLeft (massWidth c) (returnedRaw c stage x)=numerator c stage x := by
    funext j; simp [returnedRaw,booleanWordAdderLeft,booleanWordAdderInput,j.isLt]
  have hr : booleanWordAdderRight (massWidth c) (returnedRaw c stage x)=denominator c stage x := by
    funext j; simp [returnedRaw,booleanWordAdderRight,booleanWordAdderInput]
  rw [hl,hr]
  unfold numerator denominator
  split_ifs with h
  · exact ⟨by omega,right_le_parent c stage x⟩
  · simp only [zero_value,one_value]; omega

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredEight
