import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanSourceBank
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanLeaf
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanFrontierBank
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath

/-! The scan's MSB-first saved labels expose the original source's LSB-first
rank/seed bits. This is an explicit injective layout for a new compiler. It
does not identify the old canonical cleanup layout or supply a free SWAP.
The formulas include empty rank and seed registers; the capacity equation
excludes only the separate one-slot height-zero case. -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanSourceBits
set_option autoImplicit false
set_option maxHeartbeats 500000
open RegisteredScanMass RegisteredScanFrontierBank

theorem leafIndex_testBit {R J p : ℕ} (hcap : R+J=p+1)
    (pos : GrandDAGCounts.Position R J) (i : ℕ) :
    (RegisteredScanSourceBank.leafIndex hcap pos).val.testBit i=
      if i < J then pos.2.val.testBit i else pos.1.val.testBit (i-J) := by
  rw [RegisteredScanSourceBank.leafIndex_value,Nat.add_comm]
  exact Nat.testBit_two_pow_mul_add pos.1.val pos.2.isLt i

private theorem bankWire_injective (c p b : ℕ) (hb : 0 < b) :
    Function.Injective (RegisteredScanLayer.bankWire c p b hb) := by
  intro i j hij
  apply Fin.ext
  have hv := congrArg Fin.val hij
  change RegisteredScanLayer.coreWidth c p b hb+i.val=
    RegisteredScanLayer.coreWidth c p b hb+j.val at hv
  omega

/-- Logical LSB 0 is the RR target. Every other LSB is read from the
corresponding reverse-ordered stored prefix wire. No gate is emitted here. -/
def labelWire (c p b : ℕ) (hb : 0 < b) : Fin (p+1) ↪ Fin (RegisteredScanLayer.width c p b hb) where
  toFun i := if hi : i.val=0 then RegisteredScanLayer.targetWire c p b hb
    else RegisteredScanLayer.bankWire c p b hb (prefixSlot c p ⟨p-i.val,by
      have hi' := i.isLt
      omega⟩)
  inj' := by
    intro i j hij
    by_cases hi : i.val=0
    · by_cases hj : j.val=0
      · apply Fin.ext
        omega
      · simp only [dif_pos hi,dif_neg hj] at hij
        exact ((RegisteredScanLayer.targetWire_bank_ne c p b hb _) hij).elim
    · by_cases hj : j.val=0
      · simp only [dif_neg hi,dif_pos hj] at hij
        exact ((RegisteredScanLayer.targetWire_bank_ne c p b hb _) hij.symm).elim
      · simp only [dif_neg hi,dif_neg hj] at hij
        have hp := (RegisteredScanPrefix.prefixSlot_injective c p)
          ((bankWire_injective c p b hb) hij)
        have hv := congrArg Fin.val hp
        have hi' := i.isLt
        have hj' := j.isLt
        apply Fin.ext
        change p-i.val=p-j.val at hv
        omega

theorem labelWire_zero (c p b : ℕ) (hb : 0 < b) :
    labelWire c p b hb 0=RegisteredScanLayer.targetWire c p b hb := rfl

theorem labelWire_positive (c p b : ℕ) (hb : 0 < b) (i : Fin (p+1)) (hi : i.val≠0) :
    labelWire c p b hb i=
      RegisteredScanLayer.bankWire c p b hb (prefixSlot c p ⟨p-i.val,by
        have hi' := i.isLt
        omega⟩) := by
  change (if h : i.val=0 then RegisteredScanLayer.targetWire c p b hb
    else RegisteredScanLayer.bankWire c p b hb (prefixSlot c p ⟨p-i.val,by
      have hi' := i.isLt
      omega⟩))=_
  exact dif_neg hi

/-- Every physical label bit is decoded on the full frame, for arbitrary
raw arithmetic inputs and selector values. This is a coordinate identity. -/
theorem frame_leaf_label (c p b : ℕ) (hb : 0 < b) (x : Reg (bankWidth c p))
    (raw : Reg (2*massWidth c p)) (y : Reg b) (r : Fin (slots p)) (i : Fin (p+1)) :
    RegisteredScanLayer.frame c p b hb
      (frameBank c p p (Nat.le_refl p) x (fun k => slotBit p r k.val)) raw y (slotBit p r p)
      (labelWire c p b hb i)=r.val.testBit i.val := by
  by_cases hi : i.val=0
  · have he : i=0 := Fin.ext hi
    subst i
    rw [labelWire_zero,RegisteredScanLayer.frame_target]
    change r.val.testBit (p-p)=r.val.testBit 0
    rw [Nat.sub_self]
  · rw [labelWire_positive c p b hb i hi,RegisteredScanLayer.frame_bank,frameBank_prefix]
    have hk : p-i.val < p := by have hi' := i.isLt; omega
    rw [dif_pos hk]
    change r.val.testBit (p-(p-i.val))=r.val.testBit i.val
    congr 1
    have hi' := i.isLt
    omega

def rankWire (c p b : ℕ) (hb : 0 < b) {R J : ℕ} (hcap : R+J=p+1) (j : Fin J) :
    Fin (RegisteredScanLayer.width c p b hb) :=
  labelWire c p b hb ⟨j.val,by have hj := j.isLt; omega⟩

def seedWire (c p b : ℕ) (hb : 0 < b) {R J : ℕ} (hcap : R+J=p+1) (r : Fin R) :
    Fin (RegisteredScanLayer.width c p b hb) :=
  labelWire c p b hb ⟨J+r.val,by have hr := r.isLt; omega⟩

theorem frame_source_rank (c p b : ℕ) (hb : 0 < b) {R J : ℕ} (hcap : R+J=p+1)
    (x : Reg (bankWidth c p)) (raw : Reg (2*massWidth c p)) (y : Reg b)
    (pos : GrandDAGCounts.Position R J) (j : Fin J) :
    RegisteredScanLayer.frame c p b hb
      (frameBank c p p (Nat.le_refl p) x
        (fun k => slotBit p (RegisteredScanSourceBank.leafIndex hcap pos) k.val)) raw y
      (slotBit p (RegisteredScanSourceBank.leafIndex hcap pos) p)
      (rankWire c p b hb hcap j)=GrandDAGScan.bits J pos.2.val j := by
  unfold rankWire
  rw [frame_leaf_label,leafIndex_testBit]
  exact if_pos j.isLt

theorem frame_source_seed (c p b : ℕ) (hb : 0 < b) {R J : ℕ} (hcap : R+J=p+1)
    (x : Reg (bankWidth c p)) (raw : Reg (2*massWidth c p)) (y : Reg b)
    (pos : GrandDAGCounts.Position R J) (r : Fin R) :
    RegisteredScanLayer.frame c p b hb
      (frameBank c p p (Nat.le_refl p) x
        (fun k => slotBit p (RegisteredScanSourceBank.leafIndex hcap pos) k.val)) raw y
      (slotBit p (RegisteredScanSourceBank.leafIndex hcap pos) p)
      (seedWire c p b hb hcap r)=GrandDAGScan.bits R pos.1.val r := by
  unfold seedWire
  rw [frame_leaf_label,leafIndex_testBit]
  have hi : ¬J+r.val < J := by omega
  rw [if_neg hi]
  change pos.1.val.testBit (J+r.val-J)=pos.1.val.testBit r.val
  congr 1
  omega

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanSourceBits
