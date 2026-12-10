import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanBranch
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanFrontierBank
import QuantumAlgorithmResearch.CouplingCPCharacterization.RegisteredScanDepth
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath

/-! The actual ordered scan's canonical prefix frontier. Coordinates append
one stored MSB, leaving every future prefix and the intermediate target zero.
This is a proof-side state description, not an extra circuit allocation. -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanFrontier
set_option autoImplicit false
set_option maxHeartbeats 500000
open Matrix RegisteredScanMass RegisteredScanFrontierBank
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open scoped BigOperators Classical
attribute [local irreducible] RegisteredScanChooser.choose RegisteredScanLayer.width
  RegisteredScanLayer.word RegisteredArithmetic.arithmetic RegisteredFrame.width RegisteredFrame.full

def stage (p s : ℕ) (hs : s≤p) : Fin (p+1) := ⟨s,by omega⟩

noncomputable def frontier (c p s : ℕ) (hs : s≤p) (x : Reg (bankWidth c p)) (T : ℕ) :
    Qatlib.Foundations.PureStateMath.QState (Bool × Reg (bankWidth c p)) :=
  ∑ u : Reg s,
    (Real.sqrt ((parentMass c p (stage p s hs) (frameBank c p s hs x u) : ℝ)/(T : ℝ)) : ℂ) •
      Qatlib.Foundations.PureStateMath.Ket (false,frameBank c p s hs x u)

private theorem sum_snoc {A : Type} [AddCommMonoid A] (s : ℕ) (f : Reg (s+1) → A) :
    (∑ v, f v)=∑ u : Reg s, (f (Fin.snoc u false)+f (Fin.snoc u true)) := by
  calc
    _ = ∑ v : Bool × Reg s, f ((Fin.snocEquiv (fun _ : Fin (s+1) => Bool)) v) :=
      (Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (s+1) => Bool)) f).symm
    _ = ∑ q : Bool, ∑ u : Reg s, f (Fin.snoc u q) := by
      rw [Fintype.sum_prod_type]
      rfl
    _ = ∑ u : Reg s, ∑ q : Bool, f (Fin.snoc u q) := Finset.sum_comm
    _ = _ := by simp only [Fintype.sum_bool,add_comm]

theorem frontier_zero (c p : ℕ) (x : Reg (bankWidth c p)) (hT : 0<leafTotal c p x) :
    frontier c p 0 (Nat.zero_le p) x (leafTotal c p x)=
      Qatlib.Foundations.PureStateMath.Ket (false,frameBank c p 0 (Nat.zero_le p) x (fun _ => false)) := by
  rw [frontier,Fintype.sum_subsingleton _ (fun _ : Fin 0 => false)]
  change (Real.sqrt ((parentMass c p (⟨0,by omega⟩ : Fin (p+1))
    (frameBank c p 0 (Nat.zero_le p) x (fun _ => false)) : ℝ)/(leafTotal c p x : ℝ)) : ℂ) • _ = _
  rw [RegisteredScanPrefix.parent_zero,frameBank_leafTotal]
  have ht : (leafTotal c p x : ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt hT)
  rw [div_self ht,Real.sqrt_one,Complex.ofReal_one,one_smul]

theorem frontier_zero_original (c p : ℕ) (x : Reg (bankWidth c p))
    (hx : ∀ k : Fin p, x (prefixSlot c p k)=false) (hT : 0<leafTotal c p x) :
    frontier c p 0 (Nat.zero_le p) x (leafTotal c p x)=Qatlib.Foundations.PureStateMath.Ket (false,x) := by
  rw [frontier_zero c p x hT,frameBank_zero c p x _ hx]

theorem frontier_step (c p s : ℕ) (hs : s<p) (x : Reg (bankWidth c p))
    (T : ℕ) (hT : 0<T) :
    RegisteredScanBranch.stepIdeal c p ⟨s,hs⟩ *ᵥ
      frontier c p s (Nat.le_of_lt hs) x T=
      frontier c p (s+1) (Nat.succ_le_of_lt hs) x T := by
  have hclean (u : Reg s) : frameBank c p s (Nat.le_of_lt hs) x u (prefixSlot c p ⟨s,hs⟩)=false := by
    exact frameBank_current_false c p s hs x u
  have h := RegisteredScanBranch.step_family c p ⟨s,hs⟩
    (fun u : Reg s => frameBank c p s (Nat.le_of_lt hs) x u) hclean (fun _ => 1) T hT
  simp only [one_smul] at h
  calc
    _ = _ := h
    _ = frontier c p (s+1) (Nat.succ_le_of_lt hs) x T := by
      rw [frontier,sum_snoc]
      apply Finset.sum_congr rfl
      intro u _
      simp only [RegisteredScanBranch.childBank,frameBank_snoc c p s hs x u false,
        frameBank_snoc c p s hs x u true]
      rfl

def indices (p s : ℕ) (hs : s≤p) : List (Fin p) :=
  (List.finRange s).map (fun i => ⟨i.val,lt_of_lt_of_le i.isLt hs⟩)

theorem indices_succ (p s : ℕ) (hs : s<p) :
    indices p (s+1) (Nat.succ_le_of_lt hs)=
      indices p s (Nat.le_of_lt hs)++[⟨s,hs⟩] := by
  simp only [indices,List.finRange_succ_last,List.map_append,List.map_map,List.map_singleton]
  rfl

theorem idealFrom_append (c p : ℕ)
    (V : Matrix (Bool × Reg (bankWidth c p)) (Bool × Reg (bankWidth c p)) ℂ)
    (as bs : List (Fin p)) :
    RegisteredScanDepth.idealFrom c p V (as++bs)=
      RegisteredScanDepth.idealFrom c p (RegisteredScanDepth.idealFrom c p V as) bs := by
  induction as generalizing V with
  | nil => rfl
  | cons i as ih => exact ih _

noncomputable def prefixIdeal (c p s : ℕ) (hs : s≤p) :=
  RegisteredScanDepth.idealFrom c p (RegisteredScanIdeal.rotation c p 0) (indices p s hs)

theorem prefixIdeal_succ (c p s : ℕ) (hs : s<p) :
    prefixIdeal c p (s+1) (Nat.succ_le_of_lt hs)=
      RegisteredScanDepth.localIdeal c p ⟨s,hs⟩*prefixIdeal c p s (Nat.le_of_lt hs) := by
  simp only [prefixIdeal,indices_succ p s hs,idealFrom_append,RegisteredScanDepth.idealFrom]

/-- The accumulator is precisely the prefix of the existing treeIdeal, with
the next rotation still at its left. No alternate ideal word is substituted. -/
theorem prefix_column (c p s : ℕ) (hs : s≤p) (x : Reg (bankWidth c p))
    (hT : 0<leafTotal c p x) :
    prefixIdeal c p s hs *ᵥ Qatlib.Foundations.PureStateMath.Ket (false,frameBank c p 0 (Nat.zero_le p) x (fun _ => false))=
      RegisteredScanIdeal.rotation c p (stage p s hs) *ᵥ frontier c p s hs x (leafTotal c p x) := by
  induction s with
  | zero =>
    rw [frontier_zero c p x hT]
    rfl
  | succ s ih =>
    have hsp : s<p := by omega
    rw [prefixIdeal_succ c p s hsp,← Matrix.mulVec_mulVec,ih (Nat.le_of_lt hsp)]
    change (RegisteredScanIdeal.rotation c p (stage p (s+1) hs)*
      RegisteredScanTransfer.actionMatrix c p ⟨s,hsp⟩) *ᵥ
        (RegisteredScanIdeal.rotation c p (stage p s (Nat.le_of_lt hsp)) *ᵥ
          frontier c p s (Nat.le_of_lt hsp) x (leafTotal c p x))=_
    rw [← Matrix.mulVec_mulVec]
    have hf := frontier_step c p s hsp x (leafTotal c p x) hT
    rw [RegisteredScanBranch.stepIdeal,← Matrix.mulVec_mulVec] at hf
    have he : (⟨s,hsp⟩ : Fin p).castSucc=stage p s (Nat.le_of_lt hsp) := rfl
    rw [he] at hf
    rw [hf]

theorem tree_frontier (c p : ℕ) (x : Reg (bankWidth c p)) (hT : 0<leafTotal c p x) :
    RegisteredScanDepth.treeIdeal c p *ᵥ
      Qatlib.Foundations.PureStateMath.Ket (false,frameBank c p 0 (Nat.zero_le p) x (fun _ => false))=
      RegisteredScanIdeal.rotation c p (Fin.last p) *ᵥ
        frontier c p p (Nat.le_refl p) x (leafTotal c p x) := by
  have hi : indices p p (Nat.le_refl p)=List.finRange p := by
    simp only [indices]
    conv_rhs => rw [← List.map_id (List.finRange p)]
    apply List.map_congr_left
    intro i _
    exact Fin.ext rfl
  have h := prefix_column c p p (Nat.le_refl p) x hT
  simpa only [prefixIdeal,hi,RegisteredScanDepth.treeIdeal,stage,Fin.last] using h

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.RegisteredScanFrontier
