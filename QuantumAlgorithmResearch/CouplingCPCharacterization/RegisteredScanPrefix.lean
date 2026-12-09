import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanMass
import Qatlib.Foundations.PureStateMath.Qubit
open Qatlib.Foundations.PureStateMath

/-! Prefix-bank updates for the actual ordered scan semantics. Writing a
prefix never changes a leaf, and advancing one MSB splits the current hit set
into its left and right parts. All statements include zero-mass banks. -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanPrefix
set_option autoImplicit false
set_option maxHeartbeats 500000
open RegisteredScanMass
open scoped BigOperators Classical

theorem prefixSlot_injective (c p : ℕ) : Function.Injective (prefixSlot c p) := by
  intro i j hij
  apply Fin.ext
  have hv := congrArg Fin.val hij
  change slots p*c+i.val=slots p*c+j.val at hv
  omega

theorem leafSlot_ne_prefixSlot (c p : ℕ) (r : Fin (slots p)) (j : Fin c) (i : Fin p) :
    leafSlot c p r j≠prefixSlot c p i := by
  intro hij
  have hv := congrArg Fin.val hij
  change r.val*c+j.val=slots p*c+i.val at hv
  have hr : r.val+1 ≤ slots p := by have hr := r.isLt; omega
  have hm := Nat.mul_le_mul_right c hr
  rw [Nat.add_mul,Nat.one_mul] at hm
  have hj := j.isLt
  omega

theorem leafBits_update (c p : ℕ) (x : Reg (bankWidth c p)) (i : Fin p) (q : Bool)
    (r : Fin (slots p)) :
    leafBits c p (Function.update x (prefixSlot c p i) q) r=leafBits c p x r := by
  funext j
  unfold leafBits
  split_ifs with hj
  · exact Function.update_of_ne (leafSlot_ne_prefixSlot c p r ⟨j.val,hj⟩ i) q x
  · rfl

theorem leafMass_update (c p : ℕ) (x : Reg (bankWidth c p)) (i : Fin p) (q : Bool)
    (r : Fin (slots p)) :
    leafMass c p (Function.update x (prefixSlot c p i) q) r=leafMass c p x r := by
  unfold leafMass
  congr 1
  funext j
  exact Function.update_of_ne (leafSlot_ne_prefixSlot c p r j i) q x

theorem leafTotal_update (c p : ℕ) (x : Reg (bankWidth c p)) (i : Fin p) (q : Bool) :
    leafTotal c p (Function.update x (prefixSlot c p i) q)=leafTotal c p x := by
  unfold leafTotal
  exact Finset.sum_congr rfl (fun r _ => leafMass_update c p x i q r)

theorem hit_iff (c p : ℕ) (stage : Fin (p+1)) (x : Reg (bankWidth c p))
    (r : Fin (slots p)) :
    prefixHit c p stage x r=true ↔
      ∀ k : Fin p, k.val<stage.val → x (prefixSlot c p k)=slotBit p r k.val := by
  unfold prefixHit
  simp only [List.all_eq_true,List.mem_finRange,true_implies]
  constructor
  · intro hh k hk
    simpa [hk] using hh k
  · intro hh k
    by_cases hk : k.val<stage.val
    · simpa [hk] using hh k hk
    · simp [hk]

theorem hit_update_of_le (c p : ℕ) (stage : Fin (p+1)) (x : Reg (bankWidth c p))
    (i : Fin p) (q : Bool) (hsi : stage.val ≤ i.val) (r : Fin (slots p)) :
    prefixHit c p stage (Function.update x (prefixSlot c p i) q) r=prefixHit c p stage x r := by
  apply Bool.eq_iff_iff.mpr
  rw [hit_iff,hit_iff]
  have hne (k : Fin p) (hk : k.val<stage.val) : prefixSlot c p k≠prefixSlot c p i := by
    intro he
    have hv := congrArg Fin.val ((prefixSlot_injective c p) he)
    omega
  constructor
  · intro hh k hk
    simpa only [Function.update_of_ne (hne k hk)] using hh k hk
  · intro hh k hk
    simpa only [Function.update_of_ne (hne k hk)] using hh k hk

theorem parentTerm_update_of_le (c p : ℕ) (stage : Fin (p+1)) (x : Reg (bankWidth c p))
    (i : Fin p) (q : Bool) (hsi : stage.val ≤ i.val) (r : Fin (slots p)) :
    parentTerm c p stage (Function.update x (prefixSlot c p i) q) r=parentTerm c p stage x r := by
  unfold parentTerm
  rw [hit_update_of_le c p stage x i q hsi,leafMass_update]

theorem rightTerm_update_of_le (c p : ℕ) (stage : Fin (p+1)) (x : Reg (bankWidth c p))
    (i : Fin p) (q : Bool) (hsi : stage.val ≤ i.val) (r : Fin (slots p)) :
    rightTerm c p stage (Function.update x (prefixSlot c p i) q) r=rightTerm c p stage x r := by
  unfold rightTerm
  rw [hit_update_of_le c p stage x i q hsi,leafMass_update]

theorem parentMass_update_of_le (c p : ℕ) (stage : Fin (p+1)) (x : Reg (bankWidth c p))
    (i : Fin p) (q : Bool) (hsi : stage.val ≤ i.val) :
    parentMass c p stage (Function.update x (prefixSlot c p i) q)=parentMass c p stage x := by
  unfold parentMass
  exact Finset.sum_congr rfl (fun r _ => parentTerm_update_of_le c p stage x i q hsi r)

theorem rightMass_update_of_le (c p : ℕ) (stage : Fin (p+1)) (x : Reg (bankWidth c p))
    (i : Fin p) (q : Bool) (hsi : stage.val ≤ i.val) :
    rightMass c p stage (Function.update x (prefixSlot c p i) q)=rightMass c p stage x := by
  unfold rightMass
  exact Finset.sum_congr rfl (fun r _ => rightTerm_update_of_le c p stage x i q hsi r)

/-- Advancing one stage reads exactly the bit just written, with MSB index i. -/
theorem hit_next (c p : ℕ) (i : Fin p) (x : Reg (bankWidth c p)) (q : Bool)
    (r : Fin (slots p)) :
    prefixHit c p i.succ (Function.update x (prefixSlot c p i) q) r=
      (prefixHit c p i.castSucc x r && (slotBit p r i.val==q)) := by
  apply Bool.eq_iff_iff.mpr
  rw [Bool.and_eq_true,hit_iff,hit_iff]
  simp only [beq_iff_eq]
  have hne (k : Fin p) (hk : k.val < i.val) : prefixSlot c p k≠prefixSlot c p i := by
    intro he
    have hv := congrArg Fin.val ((prefixSlot_injective c p) he)
    omega
  constructor
  · intro hh
    refine ⟨?_,?_⟩
    · intro k hk
      change k.val < i.val at hk
      have he := hh k (by change k.val < i.val+1; omega)
      simpa only [Function.update_of_ne (hne k hk)] using he
    · have he := hh i (by change i.val < i.val+1; omega)
      simpa only [Function.update_self] using he.symm
  · rintro ⟨hh,hq⟩ k hk
    have hk' : k.val < i.val+1 := hk
    by_cases hki : k=i
    · subst k
      simpa only [Function.update_self] using hq.symm
    · have hlt : k.val < i.val := by
        have hval : k.val≠i.val := fun he => hki (Fin.ext he)
        omega
      simpa only [Function.update_of_ne (hne k hlt)] using hh k hlt

def leftTerm (c p : ℕ) (stage : Fin (p+1)) (x : Reg (bankWidth c p))
    (r : Fin (slots p)) : ℕ :=
  if prefixHit c p stage x r && (!(slotBit p r stage.val)) then leafMass c p x r else 0
def leftMass (c p : ℕ) (stage : Fin (p+1)) (x : Reg (bankWidth c p)) : ℕ :=
  ∑ r : Fin (slots p), leftTerm c p stage x r

theorem term_partition (c p : ℕ) (stage : Fin (p+1)) (x : Reg (bankWidth c p))
    (r : Fin (slots p)) :
    leftTerm c p stage x r+rightTerm c p stage x r=parentTerm c p stage x r := by
  unfold leftTerm rightTerm parentTerm
  cases hh : prefixHit c p stage x r <;> cases hb : slotBit p r stage.val <;> simp

theorem partition (c p : ℕ) (stage : Fin (p+1)) (x : Reg (bankWidth c p)) :
    leftMass c p stage x+rightMass c p stage x=parentMass c p stage x := by
  unfold leftMass rightMass parentMass
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun r _ => term_partition c p stage x r)

theorem parentTerm_next_true (c p : ℕ) (i : Fin p) (x : Reg (bankWidth c p))
    (r : Fin (slots p)) :
    parentTerm c p i.succ (Function.update x (prefixSlot c p i) true) r=
      rightTerm c p i.castSucc x r := by
  unfold parentTerm
  rw [hit_next,leafMass_update]
  simp [rightTerm]

theorem parentTerm_next_false (c p : ℕ) (i : Fin p) (x : Reg (bankWidth c p))
    (r : Fin (slots p)) :
    parentTerm c p i.succ (Function.update x (prefixSlot c p i) false) r=
      leftTerm c p i.castSucc x r := by
  unfold parentTerm
  rw [hit_next,leafMass_update]
  simp [leftTerm]

theorem parent_next_true (c p : ℕ) (i : Fin p) (x : Reg (bankWidth c p)) :
    parentMass c p i.succ (Function.update x (prefixSlot c p i) true)=rightMass c p i.castSucc x := by
  unfold parentMass rightMass
  exact Finset.sum_congr rfl (fun r _ => parentTerm_next_true c p i x r)

theorem parent_next_false (c p : ℕ) (i : Fin p) (x : Reg (bankWidth c p)) :
    parentMass c p i.succ (Function.update x (prefixSlot c p i) false)=leftMass c p i.castSucc x := by
  unfold parentMass leftMass
  exact Finset.sum_congr rfl (fun r _ => parentTerm_next_false c p i x r)

theorem parent_next (c p : ℕ) (i : Fin p) (x : Reg (bankWidth c p)) (q : Bool) :
    parentMass c p i.succ (Function.update x (prefixSlot c p i) q)=
      if q then rightMass c p i.castSucc x
      else parentMass c p i.castSucc x-rightMass c p i.castSucc x := by
  cases q
  · change parentMass c p i.succ (Function.update x (prefixSlot c p i) false)=
      parentMass c p i.castSucc x-rightMass c p i.castSucc x
    rw [parent_next_false]
    have hp := partition c p i.castSucc x
    omega
  · exact parent_next_true c p i x

theorem parent_zero (c p : ℕ) (x : Reg (bankWidth c p)) :
    parentMass c p ⟨0,by omega⟩ x=leafTotal c p x := by
  unfold parentMass leafTotal parentTerm
  simp only [prefixHit_zero,if_true]

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanPrefix
