import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanPrefix
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanAmplitude
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath

/-! The final ordered scan selects exactly one leaf. The stored prefix is
MSB first and the remaining target is the LSB. Empty stored prefixes (p=0)
and zero-mass leaves are included; no physical label decoder is assumed. -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanLeaf

set_option autoImplicit false
set_option maxHeartbeats 500000
open RegisteredScanMass
open scoped BigOperators Classical

/-- The last-stage prefix and branch bit form a singleton mask, including p=0. -/
theorem full_mask (c p : ℕ) (r : Fin (slots p)) (x : Reg (bankWidth c p)) (q : Bool)
    (hpref : ∀ k : Fin p, x (prefixSlot c p k)=slotBit p r k.val)
    (hq : q=slotBit p r p) (z : Fin (slots p)) :
    (prefixHit c p (Fin.last p) x z && (slotBit p z p==q))=decide (z=r) := by
  apply Bool.eq_iff_iff.mpr
  rw [Bool.and_eq_true,RegisteredScanPrefix.hit_iff]
  simp only [beq_iff_eq,decide_eq_true_eq]
  constructor
  · rintro ⟨hh,hzq⟩
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : j=0
    · subst j
      have hz0 : z.val.testBit 0=q := by
        simpa only [slotBit,Nat.sub_self] using hzq
      have hr0 : q=r.val.testBit 0 := by
        simpa only [slotBit,Nat.sub_self] using hq
      exact hz0.trans hr0
    · by_cases hjp : j≤p
      · have hk : p-j<p := by omega
        let k : Fin p := ⟨p-j,hk⟩
        have hkj : p-k.val=j := by dsimp [k]; omega
        have he : slotBit p z k.val=slotBit p r k.val :=
          (hh k k.isLt).symm.trans (hpref k)
        change z.val.testBit (p-k.val)=r.val.testBit (p-k.val) at he
        simpa only [hkj] using he
      · have hjp' : p+1≤j := by omega
        have hpow : 2^(p+1)≤2^j := Nat.pow_le_pow_right (by decide) hjp'
        have hz : z.val<2^(p+1) := z.isLt
        have hr : r.val<2^(p+1) := r.isLt
        exact (Nat.testBit_lt_two_pow (hz.trans_le hpow)).trans
          (Nat.testBit_lt_two_pow (hr.trans_le hpow)).symm
  · intro hz
    subst z
    exact ⟨fun k _ => hpref k,hq.symm⟩

/-- The last selected child mass is the mass of the specified leaf, without
requiring either its parent or the leaf to have positive mass. -/
theorem selected_mass (c p : ℕ) (r : Fin (slots p)) (x : Reg (bankWidth c p)) (q : Bool)
    (hpref : ∀ k : Fin p, x (prefixSlot c p k)=slotBit p r k.val)
    (hq : q=slotBit p r p) :
    (if q then rightMass c p (Fin.last p) x
      else parentMass c p (Fin.last p) x-rightMass c p (Fin.last p) x)=leafMass c p x r := by
  have hm : (∑ z : Fin (slots p),
      if prefixHit c p (Fin.last p) x z && (slotBit p z p==q)
      then leafMass c p x z else 0)=leafMass c p x r := by
    simp_rw [full_mask c p r x q hpref hq]
    simp
  cases q
  · have hl : RegisteredScanPrefix.leftMass c p (Fin.last p) x=leafMass c p x r := by
      simpa [RegisteredScanPrefix.leftMass,RegisteredScanPrefix.leftTerm] using hm
    change parentMass c p (Fin.last p) x-rightMass c p (Fin.last p) x=leafMass c p x r
    have hp := RegisteredScanPrefix.partition c p (Fin.last p) x
    omega
  · simpa [rightMass,rightTerm] using hm

/-- The actual guarded parameter's final ideal branch has the leaf's square
root amplitude. Only the external normalization total must be positive. -/
theorem rotation_final_split (c p : ℕ) (r : Fin (slots p)) (x : Reg (bankWidth c p))
    (q : Bool) (hpref : ∀ k : Fin p, x (prefixSlot c p k)=slotBit p r k.val)
    (hq : q=slotBit p r p) (total : ℕ) (ht : 0<total) :
    (Real.sqrt ((parentMass c p (Fin.last p) x : ℝ)/total) : ℂ)*
      RegisteredFrame.idealRotation (massWidth c p)
        (RegisteredScanChooser.returnedRaw c p (Fin.last p) x) q false=
      (Real.sqrt ((leafMass c p x r : ℝ)/total) : ℂ) := by
  rw [RegisteredScanAmplitude.rotation_mass_split c p (Fin.last p) x total q ht,
    selected_mass c p r x q hpref hq]

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanLeaf
