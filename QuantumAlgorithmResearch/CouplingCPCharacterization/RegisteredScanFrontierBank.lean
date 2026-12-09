import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanPrefix
import Mathlib.Data.Fin.Tuple.Basic
import Qatlib.Foundations.PureStateMath.Qubit
open Qatlib.Foundations.PureStateMath

/-! Canonical banks at a saved-prefix frontier. The complete original leaf
area is retained, the first s prefix bits are supplied, and all future prefix
bits are zero. These are ordinary computable banks, not quantum output
certificates. No positive-mass hypothesis is needed. -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanFrontierBank
set_option autoImplicit false
set_option maxHeartbeats 500000
open RegisteredScanMass
open scoped BigOperators

def frameBank (c p s : ℕ) (_hs : s≤p) (x : Reg (bankWidth c p)) (u : Reg s) :
    Reg (bankWidth c p) :=
  fun j => if j.val<slots p*c then x j
    else if hk : j.val-slots p*c<s then u ⟨j.val-slots p*c,hk⟩ else false

theorem frameBank_leaf (c p s : ℕ) (hs : s≤p) (x : Reg (bankWidth c p))
    (u : Reg s) (r : Fin (slots p)) (j : Fin c) :
    frameBank c p s hs x u (leafSlot c p r j)=x (leafSlot c p r j) := by
  have hr : r.val+1 ≤ slots p := by have hr:=r.isLt; omega
  have hm := Nat.mul_le_mul_right c hr
  have hj := j.isLt
  rw [Nat.add_mul,Nat.one_mul] at hm
  have hl : (leafSlot c p r j).val<slots p*c := by
    change r.val*c+j.val<slots p*c
    omega
  simp only [frameBank,if_pos hl]

theorem frameBank_prefix (c p s : ℕ) (hs : s≤p) (x : Reg (bankWidth c p))
    (u : Reg s) (k : Fin p) :
    frameBank c p s hs x u (prefixSlot c p k)=
      if hk : k.val<s then u ⟨k.val,hk⟩ else false := by
  have hl : ¬slots p*c+k.val<slots p*c := by omega
  have hsub : slots p*c+k.val-slots p*c=k.val := by omega
  simp [frameBank,prefixSlot,hl,hsub]

theorem frameBank_future_false (c p s : ℕ) (hs : s≤p) (x : Reg (bankWidth c p))
    (u : Reg s) (k : Fin p) (hk : s≤k.val) :
    frameBank c p s hs x u (prefixSlot c p k)=false := by
  rw [frameBank_prefix]
  exact dif_neg (by omega)

theorem frameBank_current_false (c p s : ℕ) (hs : s<p) (x : Reg (bankWidth c p))
    (u : Reg s) :
    frameBank c p s (by omega) x u (prefixSlot c p ⟨s,hs⟩)=false :=
  frameBank_future_false c p s (by omega) x u ⟨s,hs⟩ (by
    change s ≤ s
    exact Nat.le_refl s)

theorem frameBank_leafBits (c p s : ℕ) (hs : s≤p) (x : Reg (bankWidth c p))
    (u : Reg s) (r : Fin (slots p)) :
    leafBits c p (frameBank c p s hs x u) r=leafBits c p x r := by
  funext j
  unfold leafBits
  split_ifs with hj
  · exact frameBank_leaf c p s hs x u r ⟨j.val,hj⟩
  · rfl

theorem frameBank_leafMass (c p s : ℕ) (hs : s≤p) (x : Reg (bankWidth c p))
    (u : Reg s) (r : Fin (slots p)) :
    leafMass c p (frameBank c p s hs x u) r=leafMass c p x r := by
  unfold leafMass
  congr 1
  funext j
  exact frameBank_leaf c p s hs x u r j

theorem frameBank_leafTotal (c p s : ℕ) (hs : s≤p) (x : Reg (bankWidth c p))
    (u : Reg s) : leafTotal c p (frameBank c p s hs x u)=leafTotal c p x := by
  unfold leafTotal
  exact Finset.sum_congr rfl (fun r _ => frameBank_leafMass c p s hs x u r)

theorem frameBank_zero (c p : ℕ) (x : Reg (bankWidth c p)) (u : Reg 0)
    (hx : ∀ k : Fin p, x (prefixSlot c p k)=false) :
    frameBank c p 0 (Nat.zero_le p) x u=x := by
  funext j
  by_cases hj : j.val<slots p*c
  · simp only [frameBank,if_pos hj]
  · have hbound := j.isLt
    have hk : j.val-slots p*c<p := by unfold bankWidth at hbound; omega
    let k : Fin p := ⟨j.val-slots p*c,hk⟩
    have he : j=prefixSlot c p k := by
      apply Fin.ext
      dsimp [prefixSlot,k]
      omega
    rw [he,frameBank_prefix]
    simpa using (hx k).symm

/-- Appending the next MSB-first saved bit is precisely one actual prefix
update. The destination was zero, independently of the original prefix area. -/
theorem frameBank_snoc (c p s : ℕ) (hs : s<p) (x : Reg (bankWidth c p))
    (u : Reg s) (q : Bool) :
    frameBank c p (s+1) (by omega) x (Fin.snoc u q)=
      Function.update (frameBank c p s (by omega) x u) (prefixSlot c p ⟨s,hs⟩) q := by
  funext j
  by_cases hj : j.val<slots p*c
  · have hne : j≠prefixSlot c p ⟨s,hs⟩ := by
      intro he
      have hv := congrArg Fin.val he
      change j.val=slots p*c+s at hv
      omega
    rw [Function.update_of_ne hne]
    simp only [frameBank,if_pos hj]
  · have hbound := j.isLt
    have hk : j.val-slots p*c<p := by unfold bankWidth at hbound; omega
    let k : Fin p := ⟨j.val-slots p*c,hk⟩
    have he : j=prefixSlot c p k := by
      apply Fin.ext
      dsimp [prefixSlot,k]
      omega
    rw [he,frameBank_prefix]
    by_cases hks : k.val<s
    · have hne : prefixSlot c p k≠prefixSlot c p ⟨s,hs⟩ := by
        intro heq
        have hv := congrArg Fin.val ((RegisteredScanPrefix.prefixSlot_injective c p) heq)
        change k.val=s at hv
        omega
      rw [Function.update_of_ne hne,frameBank_prefix]
      have hnext : k.val<s+1 := by omega
      simp only [dif_pos hnext,dif_pos hks]
      have hf : (⟨k.val,hnext⟩ : Fin (s+1))=(⟨k.val,hks⟩ : Fin s).castSucc := Fin.ext rfl
      rw [hf,Fin.snoc_castSucc]
    · by_cases heq : k.val=s
      · have hkEq : k=⟨s,hs⟩ := Fin.ext heq
        rw [hkEq,Function.update_self]
        have hnext : s<s+1 := by omega
        simp only [dif_pos hnext]
        exact Fin.snoc_last (n:=s) (α:=fun _ : Fin (s+1) => Bool) q u
      · have hne : prefixSlot c p k≠prefixSlot c p ⟨s,hs⟩ := by
          intro heq'
          have hv := congrArg Fin.val ((RegisteredScanPrefix.prefixSlot_injective c p) heq')
          exact heq hv
        rw [Function.update_of_ne hne,frameBank_prefix]
        have hnext : ¬k.val<s+1 := by omega
        simp only [dif_neg hnext,dif_neg hks]

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanFrontierBank
