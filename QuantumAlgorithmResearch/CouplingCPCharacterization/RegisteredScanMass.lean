import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGAdder
import Mathlib.Data.Nat.Bits
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.MatrixAccess.RitzPipeline.BooleanDAGAdderData
open Qatlib.Concepts.MatrixAccess.RitzPipeline
open Qatlib.Foundations.PureStateMath

/-! Computable unsigned bank and mass semantics for an ordered leaf scan.
The tree has h+1 real depths and h stored prefix bits. Every bound below holds
for every input bank, including zero mass and arbitrary prefixes; no correct
count, positive total, or no-overflow certificate is an input. -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanMass
set_option autoImplicit false
set_option maxHeartbeats 500000
open scoped BigOperators

def slots (h : ℕ) : ℕ := 2^(h+1)
def massWidth (c h : ℕ) : ℕ := c+(h+1)
def bankWidth (c h : ℕ) : ℕ := slots h*c+h

theorem slots_pos (h : ℕ) : 0<slots h := by
  unfold slots
  exact Nat.pow_pos (by decide)
theorem massWidth_eq (c h : ℕ) : massWidth c h=c+h+1 := by
  unfold massWidth
  omega

def leafSlot (c h : ℕ) (r : Fin (slots h)) (j : Fin c) : Fin (bankWidth c h) :=
  ⟨r.val*c+j.val,by
    have hr : r.val+1 ≤ slots h := by have hr:=r.isLt; omega
    have hm:=Nat.mul_le_mul_right c hr
    rw [Nat.add_mul,Nat.one_mul] at hm
    have hj:=j.isLt
    unfold bankWidth
    omega⟩
def prefixSlot (c h : ℕ) (k : Fin h) : Fin (bankWidth c h) :=
  ⟨slots h*c+k.val,by have hk:=k.isLt; unfold bankWidth; omega⟩

def leafBits (c h : ℕ) (x : Reg (bankWidth c h)) (r : Fin (slots h)) : Reg (massWidth c h) :=
  fun j => if hj : j.val<c then x (leafSlot c h r ⟨j.val,hj⟩) else false
def leafMass (c h : ℕ) (x : Reg (bankWidth c h)) (r : Fin (slots h)) : ℕ :=
  booleanWordLSBValue c (fun j => x (leafSlot c h r j))

theorem leaf_value (c h : ℕ) (x : Reg (bankWidth c h)) (r : Fin (slots h)) :
    booleanWordLSBValue (massWidth c h) (leafBits c h x r)=leafMass c h x r := by
  rw [boolean_word_lsb_value]
  change (∑ i : Fin (c+(h+1)), (if leafBits c h x r i then 1 else 0)*2^i.val)=_
  rw [Fin.sum_univ_add,leafMass,boolean_word_lsb_value]
  have hn (j : Fin (h+1)) : ¬c+j.val<c := by omega
  simp [leafBits,Fin.val_natAdd,hn]
theorem leaf_lt (c h : ℕ) (x : Reg (bankWidth c h)) (r : Fin (slots h)) :
    leafMass c h x r<2^c :=
  (bitVecEquiv c (fun j => x (leafSlot c h r (Fin.rev j)))).isLt

/-- k is an MSB-first depth; calls at an actual stage have k<=h. -/
def slotBit (h : ℕ) (r : Fin (slots h)) (k : ℕ) : Bool :=
  r.val.testBit (h-k)
def prefixHit (c h : ℕ) (stage : Fin (h+1)) (x : Reg (bankWidth c h))
    (r : Fin (slots h)) : Bool :=
  (List.finRange h).all (fun k =>
    if k.val<stage.val then (x (prefixSlot c h k)==slotBit h r k.val) else true)
theorem prefixHit_eq_all (c h : ℕ) (stage : Fin (h+1)) (x : Reg (bankWidth c h))
    (r : Fin (slots h)) :
    prefixHit c h stage x r=(List.finRange h).all (fun k =>
      if k.val<stage.val then (x (prefixSlot c h k)==slotBit h r k.val) else true) := rfl
theorem prefixHit_zero (c h : ℕ) (x : Reg (bankWidth c h)) (r : Fin (slots h)) :
    prefixHit c h ⟨0,by omega⟩ x r=true := by
  simp [prefixHit]

def parentTerm (c h : ℕ) (stage : Fin (h+1)) (x : Reg (bankWidth c h))
    (r : Fin (slots h)) : ℕ :=
  if prefixHit c h stage x r then leafMass c h x r else 0
def rightTerm (c h : ℕ) (stage : Fin (h+1)) (x : Reg (bankWidth c h))
    (r : Fin (slots h)) : ℕ :=
  if prefixHit c h stage x r && slotBit h r stage.val then leafMass c h x r else 0

def leafTotal (c h : ℕ) (x : Reg (bankWidth c h)) : ℕ :=
  ∑ r : Fin (slots h), leafMass c h x r
def parentMass (c h : ℕ) (stage : Fin (h+1)) (x : Reg (bankWidth c h)) : ℕ :=
  ∑ r : Fin (slots h), parentTerm c h stage x r
def rightMass (c h : ℕ) (stage : Fin (h+1)) (x : Reg (bankWidth c h)) : ℕ :=
  ∑ r : Fin (slots h), rightTerm c h stage x r

theorem parentTerm_le_leaf (c h : ℕ) (stage : Fin (h+1)) (x : Reg (bankWidth c h))
    (r : Fin (slots h)) : parentTerm c h stage x r≤leafMass c h x r := by
  unfold parentTerm
  cases prefixHit c h stage x r <;> simp
theorem rightTerm_le_parent (c h : ℕ) (stage : Fin (h+1)) (x : Reg (bankWidth c h))
    (r : Fin (slots h)) : rightTerm c h stage x r≤parentTerm c h stage x r := by
  unfold rightTerm parentTerm
  cases prefixHit c h stage x r <;> cases slotBit h r stage.val <;> simp
theorem parent_le_total (c h : ℕ) (stage : Fin (h+1)) (x : Reg (bankWidth c h)) :
    parentMass c h stage x≤leafTotal c h x :=
  Finset.sum_le_sum (fun r _ => parentTerm_le_leaf c h stage x r)
theorem right_le_parent (c h : ℕ) (stage : Fin (h+1)) (x : Reg (bankWidth c h)) :
    rightMass c h stage x≤parentMass c h stage x :=
  Finset.sum_le_sum (fun r _ => rightTerm_le_parent c h stage x r)
theorem leafTotal_le (c h : ℕ) (x : Reg (bankWidth c h)) :
    leafTotal c h x ≤ slots h*(2^c-1) := by
  calc
    _ ≤ ∑ _ : Fin (slots h), (2^c-1) :=
      Finset.sum_le_sum (fun r _ => by have hl:=leaf_lt c h x r; omega)
    _ = _ := by simp
theorem leafTotal_lt_pow (c h : ℕ) (x : Reg (bankWidth c h)) :
    leafTotal c h x<2^(massWidth c h) := by
  have hp : 0<2^c := Nat.pow_pos (by decide)
  have hl : 2^c-1<2^c := by omega
  calc
    _ ≤ slots h*(2^c-1) := leafTotal_le c h x
    _ < slots h*2^c := Nat.mul_lt_mul_of_pos_left hl (slots_pos h)
    _ = 2^(massWidth c h) := by rw [massWidth,pow_add,slots]; exact Nat.mul_comm _ _
theorem parent_lt_pow (c h : ℕ) (stage : Fin (h+1)) (x : Reg (bankWidth c h)) :
    parentMass c h stage x<2^(massWidth c h) :=
  (parent_le_total c h stage x).trans_lt (leafTotal_lt_pow c h x)
theorem right_lt_pow (c h : ℕ) (stage : Fin (h+1)) (x : Reg (bankWidth c h)) :
    rightMass c h stage x<2^(massWidth c h) :=
  (right_le_parent c h stage x).trans_lt (parent_lt_pow c h stage x)

/-- The first n distinct encoded slots, with saturation when n exceeds capacity. -/
def partialSum {S : ℕ} (f : Fin S → ℕ) (n : ℕ) : ℕ :=
  ∑ r : Fin S, if r.val<n then f r else 0
theorem partialSum_zero {S : ℕ} (f : Fin S → ℕ) : partialSum f 0=0 := by
  simp [partialSum]
theorem partialSum_eq_full_of_le {S : ℕ} (f : Fin S → ℕ) (n : ℕ) (hn : S≤n) :
    partialSum f n=∑ r, f r := by
  apply Finset.sum_congr rfl
  intro r _
  exact if_pos (r.isLt.trans_le hn)
theorem partialSum_full {S : ℕ} (f : Fin S → ℕ) : partialSum f S=∑ r, f r :=
  partialSum_eq_full_of_le f S (Nat.le_refl S)
theorem partialSum_le_total {S : ℕ} (f : Fin S → ℕ) (n : ℕ) :
    partialSum f n≤∑ r, f r := by
  apply Finset.sum_le_sum
  intro r _
  split <;> simp
theorem partialSum_succ {S : ℕ} (f : Fin S → ℕ) (n : ℕ) (hn : n<S) :
    partialSum f (n+1)=partialSum f n+f ⟨n,hn⟩ := by
  have hterm (r : Fin S) : (if r.val<n+1 then f r else 0)=
      (if r.val<n then f r else 0)+(if r=⟨n,hn⟩ then f r else 0) := by
    by_cases hl : r.val<n
    · have hs : r.val<n+1 := by omega
      have he : r≠⟨n,hn⟩ := by
        intro he
        have hv : r.val=n := congrArg Fin.val he
        omega
      simp [hl,hs,he]
    · by_cases he : r=⟨n,hn⟩
      · subst r; simp
      · have hne : r.val≠n := fun hv => he (Fin.ext hv)
        have hs : ¬r.val<n+1 := by omega
        simp [hl,he,hs]
  calc
    _ = ∑ r : Fin S, ((if r.val<n then f r else 0)+(if r=⟨n,hn⟩ then f r else 0)) :=
      Finset.sum_congr rfl (fun r _ => hterm r)
    _ = _ := by rw [Finset.sum_add_distrib]; simp [partialSum]
theorem partialSum_le_n_mul {S : ℕ} (f : Fin S → ℕ) (bound : ℕ)
    (hf : ∀ r, f r≤bound) (n : ℕ) : partialSum f n≤n*bound := by
  induction n with
  | zero => simp [partialSum_zero]
  | succ n ih =>
    by_cases hn : n<S
    · rw [partialSum_succ f n hn]
      calc
        _ ≤ n*bound+bound := Nat.add_le_add ih (hf ⟨n,hn⟩)
        _ = _ := by rw [Nat.add_mul,Nat.one_mul]
    · have hSn : S≤n+1 := by omega
      rw [partialSum_eq_full_of_le f (n+1) hSn]
      calc
        _ ≤ ∑ _ : Fin S, bound := Finset.sum_le_sum (fun r _ => hf r)
        _ = S*bound := by simp
        _ ≤ _ := Nat.mul_le_mul_right bound hSn

def partialParentMass (c h : ℕ) (stage : Fin (h+1)) (x : Reg (bankWidth c h)) (n : ℕ) : ℕ :=
  partialSum (parentTerm c h stage x) n
def partialRightMass (c h : ℕ) (stage : Fin (h+1)) (x : Reg (bankWidth c h)) (n : ℕ) : ℕ :=
  partialSum (rightTerm c h stage x) n
theorem partialParentMass_zero (c h : ℕ) (stage : Fin (h+1)) (x : Reg (bankWidth c h)) :
    partialParentMass c h stage x 0=0 := partialSum_zero _
theorem partialRightMass_zero (c h : ℕ) (stage : Fin (h+1)) (x : Reg (bankWidth c h)) :
    partialRightMass c h stage x 0=0 := partialSum_zero _
theorem partialParentMass_succ (c h : ℕ) (stage : Fin (h+1)) (x : Reg (bankWidth c h))
    (n : ℕ) (hn : n<slots h) :
    partialParentMass c h stage x (n+1)=partialParentMass c h stage x n+
      parentTerm c h stage x ⟨n,hn⟩ := partialSum_succ _ n hn
theorem partialRightMass_succ (c h : ℕ) (stage : Fin (h+1)) (x : Reg (bankWidth c h))
    (n : ℕ) (hn : n<slots h) :
    partialRightMass c h stage x (n+1)=partialRightMass c h stage x n+
      rightTerm c h stage x ⟨n,hn⟩ := partialSum_succ _ n hn
theorem partialParentMass_full (c h : ℕ) (stage : Fin (h+1)) (x : Reg (bankWidth c h)) :
    partialParentMass c h stage x (slots h)=parentMass c h stage x := partialSum_full _
theorem partialRightMass_full (c h : ℕ) (stage : Fin (h+1)) (x : Reg (bankWidth c h)) :
    partialRightMass c h stage x (slots h)=rightMass c h stage x := partialSum_full _
theorem partial_parent_le_parent (c h : ℕ) (stage : Fin (h+1)) (x : Reg (bankWidth c h)) (n : ℕ) :
    partialParentMass c h stage x n≤parentMass c h stage x := partialSum_le_total _ n
theorem partial_right_le_right (c h : ℕ) (stage : Fin (h+1)) (x : Reg (bankWidth c h)) (n : ℕ) :
    partialRightMass c h stage x n≤rightMass c h stage x := partialSum_le_total _ n
theorem partial_right_le_parent (c h : ℕ) (stage : Fin (h+1)) (x : Reg (bankWidth c h)) (n : ℕ) :
    partialRightMass c h stage x n≤partialParentMass c h stage x n := by
  unfold partialRightMass partialParentMass partialSum
  apply Finset.sum_le_sum
  intro r _
  by_cases hr : r.val<n
  · simpa only [if_pos hr] using rightTerm_le_parent c h stage x r
  · simp only [if_neg hr,le_refl]
theorem partialParentMass_le_n_mul (c h : ℕ) (stage : Fin (h+1)) (x : Reg (bankWidth c h)) (n : ℕ) :
    partialParentMass c h stage x n≤n*(2^c-1) :=
  partialSum_le_n_mul _ _ (fun r => by
    have ht:=parentTerm_le_leaf c h stage x r
    have hl:=leaf_lt c h x r
    omega) n
theorem partialRightMass_le_n_mul (c h : ℕ) (stage : Fin (h+1)) (x : Reg (bankWidth c h)) (n : ℕ) :
    partialRightMass c h stage x n≤n*(2^c-1) :=
  (partial_right_le_parent c h stage x n).trans (partialParentMass_le_n_mul c h stage x n)
theorem partialParentMass_lt_pow (c h : ℕ) (stage : Fin (h+1)) (x : Reg (bankWidth c h)) (n : ℕ) :
    partialParentMass c h stage x n<2^(massWidth c h) :=
  (partial_parent_le_parent c h stage x n).trans_lt (parent_lt_pow c h stage x)
theorem partialRightMass_lt_pow (c h : ℕ) (stage : Fin (h+1)) (x : Reg (bankWidth c h)) (n : ℕ) :
    partialRightMass c h stage x n<2^(massWidth c h) :=
  (partial_right_le_right c h stage x n).trans_lt (right_lt_pow c h stage x)
theorem partialParentMass_add_lt_pow (c h : ℕ) (stage : Fin (h+1)) (x : Reg (bankWidth c h))
    (n : ℕ) (hn : n<slots h) :
    partialParentMass c h stage x n+parentTerm c h stage x ⟨n,hn⟩<2^(massWidth c h) := by
  rw [← partialParentMass_succ c h stage x n hn]
  exact partialParentMass_lt_pow c h stage x (n+1)
theorem partialRightMass_add_lt_pow (c h : ℕ) (stage : Fin (h+1)) (x : Reg (bankWidth c h))
    (n : ℕ) (hn : n<slots h) :
    partialRightMass c h stage x n+rightTerm c h stage x ⟨n,hn⟩<2^(massWidth c h) := by
  rw [← partialRightMass_succ c h stage x n hn]
  exact partialRightMass_lt_pow c h stage x (n+1)

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanMass
