import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanFrontier
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanLeaf
import Mathlib.Data.Fintype.EquivFin
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath

/-! The positive-total normalized column of the existing ordered scan ideal.
The initial bank explicitly retains the leaf area and sets its prefix area to
zero. This coordinate description does not assert a free physical reset or
cover the separate zero-total convention. -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanPreparation

set_option autoImplicit false
set_option maxHeartbeats 500000
open Matrix RegisteredScanMass RegisteredScanFrontierBank
open scoped BigOperators Classical
attribute [local irreducible] RegisteredScanChooser.choose RegisteredScanLayer.width
  RegisteredScanLayer.word RegisteredArithmetic.arithmetic RegisteredFrame.width RegisteredFrame.full

/-- A leaf's remaining target bit and its stored MSB-first prefix. -/
def leafPath (p : ℕ) (r : Fin (slots p)) : Bool × Reg p :=
  (slotBit p r p,fun k => slotBit p r k.val)

theorem leafPath_injective (p : ℕ) : Function.Injective (leafPath p) := by
  intro r s he
  have hlast : slotBit p r p=slotBit p s p := congrArg Prod.fst he
  have hprefix : (fun k : Fin p => slotBit p r k.val)=
      (fun k : Fin p => slotBit p s k.val) := congrArg Prod.snd he
  let x : Reg (bankWidth 0 p) :=
    frameBank 0 p p (Nat.le_refl p) (fun _ => false) (fun k => slotBit p r k.val)
  have hx (k : Fin p) : x (prefixSlot 0 p k)=slotBit p r k.val := by
    dsimp only [x]
    simp only [frameBank_prefix,dif_pos k.isLt]
  have hhit : prefixHit 0 p (Fin.last p) x s=true := by
    apply (RegisteredScanPrefix.hit_iff 0 p (Fin.last p) x s).mpr
    intro k _
    exact (hx k).trans (congrFun hprefix k)
  have hm := RegisteredScanLeaf.full_mask 0 p r x (slotBit p r p) hx rfl s
  have hs : s=r := by
    simpa [hhit,hlast] using hm.symm
  exact hs.symm

/-- The split coordinates enumerate every leaf once, even when p=0. -/
theorem leafPath_bijective (p : ℕ) : Function.Bijective (leafPath p) := by
  apply (Fintype.bijective_iff_injective_and_card (leafPath p)).mpr
  refine ⟨leafPath_injective p,?_⟩
  have hc : Fintype.card (Fin (slots p))=slots p := Fintype.card_fin (slots p)
  rw [hc,Fintype.card_prod,Fintype.card_bool,card_reg]
  change 2^(p+1)=2*2^p
  rw [pow_succ,Nat.mul_comm]

private noncomputable def branchTerm (c p : ℕ) (x : Reg (bankWidth c p))
    (total : ℕ) (v : Bool × Reg p) : Qatlib.Foundations.PureStateMath.QState (Bool × Reg (bankWidth c p)) :=
  ((Real.sqrt ((parentMass c p (Fin.last p)
      (frameBank c p p (Nat.le_refl p) x v.2) : ℝ)/total) : ℂ)*
    RegisteredFrame.idealRotation (massWidth c p)
      (RegisteredScanChooser.returnedRaw c p (Fin.last p)
        (frameBank c p p (Nat.le_refl p) x v.2)) v.1 false) •
    Qatlib.Foundations.PureStateMath.Ket (v.1,frameBank c p p (Nat.le_refl p) x v.2)

private theorem final_frontier (c p : ℕ) (x : Reg (bankWidth c p)) (total : ℕ) :
    RegisteredScanIdeal.rotation c p (Fin.last p) *ᵥ
      RegisteredScanFrontier.frontier c p p (Nat.le_refl p) x total=
      ∑ v : Bool × Reg p, branchTerm c p x total v := by
  rw [RegisteredScanFrontier.frontier,Matrix.mulVec_sum]
  simp only [Matrix.mulVec_smul,RegisteredScanIdeal.rotation_ket,smul_add,smul_smul]
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  simp only [Fintype.sum_bool,branchTerm,RegisteredScanFrontier.stage,Fin.last,add_comm]

private theorem branchTerm_leaf (c p : ℕ) (x : Reg (bankWidth c p)) (total : ℕ)
    (hT : 0<total) (r : Fin (slots p)) :
    branchTerm c p x total (leafPath p r)=
      (Real.sqrt ((leafMass c p x r : ℝ)/total) : ℂ) •
        Qatlib.Foundations.PureStateMath.Ket (slotBit p r p,frameBank c p p (Nat.le_refl p) x (fun k => slotBit p r k.val)) := by
  have hpref (k : Fin p) :
      frameBank c p p (Nat.le_refl p) x (fun k => slotBit p r k.val)
        (prefixSlot c p k)=slotBit p r k.val := by
    simp only [frameBank_prefix,dif_pos k.isLt]
  have ha := RegisteredScanLeaf.rotation_final_split c p r
    (frameBank c p p (Nat.le_refl p) x (fun k => slotBit p r k.val))
    (slotBit p r p) hpref rfl total hT
  unfold branchTerm leafPath
  rw [ha,frameBank_leafMass]

/-- The existing ordered ideal prepares the full normalized square-root leaf
column from the explicit zero-prefix bank. All zero-mass summands remain. -/
theorem prepared_column (c p : ℕ) (x : Reg (bankWidth c p))
    (hT : 0<leafTotal c p x) :
    RegisteredScanDepth.treeIdeal c p *ᵥ
      Qatlib.Foundations.PureStateMath.Ket (false,frameBank c p 0 (Nat.zero_le p) x (fun _ => false))=
      ∑ r : Fin (slots p),
        (Real.sqrt ((leafMass c p x r : ℝ)/leafTotal c p x) : ℂ) •
          Qatlib.Foundations.PureStateMath.Ket (slotBit p r p,
            frameBank c p p (Nat.le_refl p) x (fun k => slotBit p r k.val)) := by
  rw [RegisteredScanFrontier.tree_frontier c p x hT,final_frontier]
  symm
  exact Fintype.sum_bijective (leafPath p) (leafPath_bijective p) _ _
    (fun r => (branchTerm_leaf c p x (leafTotal c p x) hT r).symm)

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanPreparation
