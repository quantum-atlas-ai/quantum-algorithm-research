import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ShiftedSchurEnergyEmbedding
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ShiftedSchurEnergyContraction
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ShiftedSchurIdealIsometry
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.MatrixAccess.RitzPipeline.WireContext
open Qatlib.Concepts.MatrixAccess.RitzPipeline
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.SpectralFilter.PhaseReadout
open QuantumAlgorithmResearch.RitzAccess.CircuitPipeline
open Qatlib.Concepts.WalkFind.SearchAlgorithm

/-! bounded joint-fibre consumer. The material is the
literal aligned two-value cell bit. Only the positive MATERIAL is passed to
the Schur inverse theorem; the possibly zero mask is handled by subtraction.
The target remains the independently defined CellColumn.idealState. -/
namespace QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurOriginalEnergy
open Matrix
open ShiftedSchurCoherentMagnitude (ValidLabel)
open scoped Classical BigOperators
set_option autoImplicit false
attribute [local irreducible] ShiftedSchurWeightSearch.program ShiftedSchurWeightPair.program
  ShiftedSchurBracketStep.program q1CosWordProgram booleanSignedExprProgram
  ShiftedSchurSearchPrep.steps ShiftedSchurSearchPrep.searchSteps ShiftedSchurSearchPrep.prepSteps
  ShiftedSchurSignedPrep.steps ShiftedSchurCellFourier.steps ShiftedSchurCellFourier.cellSteps

abbrev Transverse (n : ℕ) := {v : Fin (2^n) × Fin 2 // q1AliasIndex (2^n) v.2 v.1 ≠ 0}
abbrev W (n t : ℕ) := ShiftedSchurCellColumn.width n t
def labels (n : ℕ) : (Transverse n × Fin (2^n)) ≃ ValidLabel n where
  toFun z := ⟨(z.2,z.1.val.1,z.1.val.2),z.1.property⟩
  invFun z := (⟨z.val.2,z.property⟩,z.val.1)
  left_inv := by rintro ⟨⟨⟨l,e⟩,h⟩,k⟩; rfl
  right_inv := by rintro ⟨⟨k,l,e⟩,h⟩; rfl
def slice (n : ℕ) (alpha : Qatlib.Foundations.PureStateMath.QState (ValidLabel n)) (v : Transverse n) : Qatlib.Foundations.PureStateMath.QState (Fin (2^n)) :=
  fun k => alpha (labels n (v,k))
noncomputable def addr (n t : ℕ) (v : Transverse n) :=
  ShiftedSchurEnergyEmbedding.address n (2*t+2*n+12) (2*t+8) (2*t+8) ((2*t+8)-1) v.val.1 v.val.2
noncomputable def P (n t : ℕ) (v : Transverse n) := finiteBasisPadding (addr n t v)
noncomputable def B (n : ℕ) (v : Transverse n) := ShiftedSchurEnergyEmbedding.normalizedFibre n v.val.1 v.val.2
noncomputable def E (n t : ℕ) (v : Transverse n) := P n t v*B n v
def cellMaterial (n J : ℕ) (a b : ℚ) (c : Fin (2^n)) : ℚ :=
  if h : n-J < n then if ShiftedSchurPhaseContext.lowK n c ⟨n-J,h⟩ then b else a else a
noncomputable def mask (n t J : ℕ) (a b sigma : ℚ) : Matrix (Reg (W n t)) (Reg (W n t)) ℂ :=
  diagonal (fun x => (ShiftedSchurEnergyContraction.exactMaskValue n t J a b sigma x : ℂ))
noncomputable def G (n J : ℕ) (a b : ℚ) (v : Transverse n) : Matrix (Fin (2^n)) (Fin (2^n)) ℂ :=
  let D := ShiftedSchurFourierFactor.normalizer (2^n)
    (ShiftedSchurEnergyEmbedding.endpointWeight n v.val.1 v.val.2)
    (ShiftedSchurEnergyEmbedding.edgeWeight n v.val.1 v.val.2)
  Dᴴ*(QFTMatrix (2^n))ᴴ*q1PairedCellSchur (2^n) (fun c => (cellMaterial n J a b c : ℂ))
    (ShiftedSchurEnergyEmbedding.transverseTau n v.val.1 v.val.2 : ℂ)*QFTMatrix (2^n)*D

theorem joint_address_injective (n t : ℕ) : Function.Injective
    (fun z : Transverse n × (Fin (2^n) × Fin 3) => addr n t z.1 z.2) := by
  rintro ⟨v,c,r⟩ ⟨v',c',r'⟩ h
  let A := ShiftedSchurPhaseContext.actualSourceWidth n (2*t+2*n+12) (2*t+8) (2*t+8) ((2*t+8)-1)
  have hOld := (wire_context_extend (A+2) (A+2+n)
    (ShiftedSchurPhaseContext.oldPrefix A n) (fun _ => false)).2.2
  have he : ShiftedSchurCoherentMagnitude.labelAddress n (2*t+2*n+12) (2*t+8) (2*t+8)
      ((2*t+8)-1) (labels n (v,c),r) =
    ShiftedSchurCoherentMagnitude.labelAddress n (2*t+2*n+12) (2*t+8) (2*t+8)
      ((2*t+8)-1) (labels n (v',c'),r') := by apply hOld; exact h
  have hp := ShiftedSchurCoherentMagnitude.labelAddress_injective n (2*t+2*n+12)
    (2*t+8) (2*t+8) ((2*t+8)-1) he
  have hv := (labels n).injective (congrArg Prod.fst hp)
  have hr := congrArg (fun z : ValidLabel n × Fin 3 => z.2) hp
  cases hv; cases hr; rfl

private theorem selected_address (n t : ℕ) (v : Transverse n) (cr : Fin (2^n) × Fin 3) :
    ShiftedSchurMaterialFrame.selected (ShiftedSchurMaterialFrame.actualInputs n
      (2*t+2*n+12) (2*t+8) (2*t+8) ((2*t+8)-1)) (addr n t v cr) =
    ShiftedSchurMaterialThreshold.input n (ShiftedSchurPhaseContext.lowK n cr.1)
      (decide (cr.2=1)) (decide (cr.2=2)) := by
  rw [ShiftedSchurMaterialFrame.actual_selected_input]
  congr 1
  · funext i
    exact ShiftedSchurCellFourier.extendedInput_read n (2*t+2*n+12) (2*t+8)
      (2*t+8) ((2*t+8)-1) cr.1 v.val.1 v.val.2 _ _ i
  · let i : Fin (q1NodalNewNodePhaseWidth n) := ⟨2*n,by unfold q1NodalNewNodePhaseWidth; omega⟩
    have h0 : ¬ 2*n<n := by omega
    have h1 : ¬ 2*n<2*n := by omega
    have hw : ShiftedSchurPhaseContext.actualPhaseWires n (2*t+2*n+12)
        (2*t+8) (2*t+8) ((2*t+8)-1) i =
        ⟨ShiftedSchurPhaseContext.actualSourceWidth n (2*t+2*n+12)
          (2*t+8) (2*t+8) ((2*t+8)-1),by omega⟩ := by
      apply Fin.ext
      simp only [ShiftedSchurPhaseContext.actualPhaseWires,ShiftedSchurPhaseContext.phaseWires,
        Function.Embedding.coeFn_mk,i,dif_neg h0,dif_neg h1,ite_true]
    have h := congrFun (ShiftedSchurPhaseContext.actual_phase_readback n (2*t+2*n+12)
      (2*t+8) (2*t+8) ((2*t+8)-1) cr.1 v.val.1 v.val.2
      (decide (cr.2=1)) (decide (cr.2=2))) i
    rw [hw] at h
    simpa only [addr,ShiftedSchurEnergyEmbedding.address,i,q1ShiftedSchurPhaseInput,
      dif_neg h0,if_neg h1,if_pos rfl,ite_true,Matrix.cons_val_zero] using h
  · let i : Fin (q1NodalNewNodePhaseWidth n) := ⟨2*n+1,by unfold q1NodalNewNodePhaseWidth; omega⟩
    have h0 : ¬ 2*n+1<n := by omega
    have h1 : ¬ 2*n+1<2*n := by omega
    have h2 : ¬ 2*n+1=2*n := by omega
    have hw : ShiftedSchurPhaseContext.actualPhaseWires n (2*t+2*n+12)
        (2*t+8) (2*t+8) ((2*t+8)-1) i =
        ⟨ShiftedSchurPhaseContext.actualSourceWidth n (2*t+2*n+12)
          (2*t+8) (2*t+8) ((2*t+8)-1)+1,by omega⟩ := by
      apply Fin.ext
      simp only [ShiftedSchurPhaseContext.actualPhaseWires,ShiftedSchurPhaseContext.phaseWires,
        Function.Embedding.coeFn_mk,i,dif_neg h0,dif_neg h1,if_neg h2]
    have h := congrFun (ShiftedSchurPhaseContext.actual_phase_readback n (2*t+2*n+12)
      (2*t+8) (2*t+8) ((2*t+8)-1) cr.1 v.val.1 v.val.2
      (decide (cr.2=1)) (decide (cr.2=2))) i
    rw [hw] at h
    simpa only [addr,ShiftedSchurEnergyEmbedding.address,i,q1ShiftedSchurPhaseInput,
      dif_neg h0,if_neg h1,if_neg h2,Matrix.cons_val_one,Matrix.cons_val_zero] using h

theorem mask_address (n t J : ℕ) (hJ : 1 ≤ J) (hJn : J ≤ n) (a b sigma : ℚ)
    (v : Transverse n) (cr : Fin (2^n) × Fin 3) :
    (ShiftedSchurEnergyContraction.exactMaskValue n t J a b sigma (addr n t v cr) : ℂ) =
      1-(cellMaterial n J a b cr.1 : ℂ)/(sigma : ℂ) := by
  unfold ShiftedSchurEnergyContraction.exactMaskValue
  rw [selected_address]
  unfold ShiftedSchurEnergyContraction.exactValue
  have hr := ShiftedSchurMaterialThreshold.input_read n J hJ hJn
    (ShiftedSchurPhaseContext.lowK n cr.1) (decide (cr.2=1)) (decide (cr.2=2))
  rw [hr.1,hr.2.1,hr.2.2]
  have hj : n-J < n := by omega
  rcases cr with ⟨c,r⟩
  fin_cases r <;> simp [cellMaterial,hj]

section PaddingReadback
attribute [local irreducible] addr

private theorem mixed_padding (n t J : ℕ) (hJ : 1 ≤ J) (hJn : J ≤ n)
    (a b sigma : ℚ) (v v' : Transverse n) :
    (P n t v)ᴴ*mask n t J a b sigma*P n t v' =
      if v=v' then ShiftedSchurFourierFactor.material (2^n)
        (fun c => 1-(cellMaterial n J a b c : ℂ)/(sigma : ℂ)) else 0 := by
  have hm (x : Reg (W n t)) (cr : Fin (2^n) × Fin 3) :
      (mask n t J a b sigma*P n t v') x cr =
        (ShiftedSchurEnergyContraction.exactMaskValue n t J a b sigma x : ℂ)*P n t v' x cr :=
    Matrix.diagonal_mul _ _ _ _
  ext cr cr'
  rw [Matrix.mul_assoc,Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply,hm]
  simp only [P,finiteBasisPadding]
  rw [Finset.sum_eq_single (addr n t v cr)]
  · by_cases hv : v=v'
    · subst v'
      have heq : addr n t v cr=addr n t v cr' ↔ cr=cr' := by
        constructor
        · intro h
          exact congrArg Prod.snd (@joint_address_injective n t (v,cr) (v,cr') h)
        · intro h; cases h; rfl
      simp [mask_address n t J hJ hJn,ShiftedSchurFourierFactor.material,
        Matrix.diagonal_apply]
      by_cases hcr : cr = cr'
      · subst cr'
        simp only [ite_true]
      · have haddr : addr n t v cr ≠ addr n t v cr' := fun h => hcr (heq.mp h)
        simp only [if_neg hcr]
        split_ifs with hh
        · exact False.elim (haddr hh)
        · rfl
    · have hne : addr n t v cr ≠ addr n t v' cr' := by
        intro h
        exact hv (congrArg Prod.fst (@joint_address_injective n t (v,cr) (v',cr') h))
      simp [hv]
      intro hEq; exact False.elim (hne hEq)
  · intro x _ hx
    change star (if x=addr n t v cr then (1:ℂ) else 0) *
      ((ShiftedSchurEnergyContraction.exactMaskValue n t J a b sigma x:ℂ)*
        (if x=addr n t v' cr' then 1 else 0))=0
    rw [if_neg hx,star_zero,zero_mul]
  · intro hnot; exact False.elim (hnot (Finset.mem_univ _))

end PaddingReadback

private theorem mixed_energy (n t J : ℕ) (hJ : 1 ≤ J) (hJn : J ≤ n)
    (ell a b sigma : ℚ) (hell : 0 < ell) (ha : ell ≤ a ∧ a ≤ sigma)
    (hb : ell ≤ b ∧ b ≤ sigma) (v v' : Transverse n) :
    (E n t v)ᴴ*mask n t J a b sigma*E n t v' =
      if v=v' then 1-(sigma : ℂ)⁻¹ • G n J a b v else 0 := by
  have hm : ∀ c, (cellMaterial n J a b c : ℂ) ≠ 0 := by
    intro c
    have hp : 0 < cellMaterial n J a b c := by
      unfold cellMaterial; split_ifs <;> first | exact hell.trans_le ha.1 | exact hell.trans_le hb.1
    exact_mod_cast hp.ne'
  have ht := ShiftedSchurEnergyEmbedding.transverseTau_pos n v.val.1 v.val.2 v.property
  have hi : (B n v)ᴴ*B n v=1 := ShiftedSchurFourierFactor.normalized_isometry
    (2^n) _ _ (by dsimp [ShiftedSchurEnergyEmbedding.endpointWeight]; positivity)
      (by dsimp [ShiftedSchurEnergyEmbedding.edgeWeight]; positivity)
  have hg : (B n v)ᴴ*ShiftedSchurFourierFactor.material (2^n)
      (fun c => (cellMaterial n J a b c : ℂ))*B n v=G n J a b v :=
    ShiftedSchurFourierFactor.original_schur_normalized_gram (2^n) _ hm _ ht
  have hd : ShiftedSchurFourierFactor.material (2^n)
      (fun c => 1-(cellMaterial n J a b c : ℂ)/(sigma : ℂ)) =
      1-(sigma : ℂ)⁻¹ • ShiftedSchurFourierFactor.material (2^n)
        (fun c => (cellMaterial n J a b c : ℂ)) := by
    ext i j; by_cases h : i=j <;> simp [ShiftedSchurFourierFactor.material,h,div_eq_mul_inv,mul_comm]
  have he : (E n t v)ᴴ*mask n t J a b sigma*E n t v' =
      (B n v)ᴴ*((P n t v)ᴴ*mask n t J a b sigma*P n t v')*B n v' := by
    simp only [E,Matrix.conjTranspose_mul,Matrix.mul_assoc]
  rw [he,mixed_padding n t J hJ hJn]
  by_cases hv : v=v'
  · subst v'; rw [if_pos rfl,hd,Matrix.mul_sub,Matrix.sub_mul,
      Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,hi,hg]
    simp only [ite_true]
  · simp [hv]

theorem idealState_slices (n t : ℕ) (alpha : Qatlib.Foundations.PureStateMath.QState (ValidLabel n)) :
    ShiftedSchurCellColumn.idealState n t alpha = ∑ v : Transverse n, E n t v *ᵥ slice n alpha v := by
  rw [ShiftedSchurEnergyEmbedding.idealState_fibres,← Equiv.sum_comp (labels n),Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro v _
  change (∑ k, slice n alpha v k • finiteBasisPadState (addr n t v) (B n v *ᵥ Qatlib.Foundations.PureStateMath.Ket k)) = _
  calc
    _ = finiteBasisPadState (addr n t v) (B n v *ᵥ ∑ k, slice n alpha v k • Qatlib.Foundations.PureStateMath.Ket k) := by
      rw [Matrix.mulVec_sum,finiteBasisPadState_sum]
      simp only [Matrix.mulVec_smul,finiteBasisPadState_smul]
    _ = _ := by
      rw [← state_ket_expansion]
      exact Matrix.mulVec_mulVec _ _ _

private theorem inner_transport {I K : Type} [Fintype I] [Fintype K]
    (A B : Matrix I K ℂ) (D : Matrix I I ℂ) (x y : Qatlib.Foundations.PureStateMath.QState K) :
    Qatlib.Foundations.PureStateMath.Inner (A *ᵥ x) (D *ᵥ (B *ᵥ y))=Qatlib.Foundations.PureStateMath.Inner x ((Aᴴ*D*B) *ᵥ y) := by
  simp only [Qatlib.Foundations.PureStateMath.Inner,Matrix.star_mulVec,Matrix.dotProduct_mulVec,Matrix.vecMul_vecMul]

private theorem inner_sum_sum {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    (x : I → Qatlib.Foundations.PureStateMath.QState K) (y : J → Qatlib.Foundations.PureStateMath.QState K) :
    Qatlib.Foundations.PureStateMath.Inner (∑ i, x i) (∑ j, y j)=∑ i, ∑ j, Qatlib.Foundations.PureStateMath.Inner (x i) (y j) := by
  simp only [Qatlib.Foundations.PureStateMath.Inner,star_sum,sum_dotProduct,dotProduct_sum]
  exact Finset.sum_comm

attribute [local irreducible] addr P B E mask G slice

/-- The SAME independent idealState and exact physical mask, on all valid
labels. Every longitudinal k, including zero, remains in its original Schur
block; only the transverse alias zero is excluded by Transverse. -/
theorem original_energy_inner (n t J : ℕ) (hJ : 1 ≤ J) (hJn : J ≤ n)
    (ell a b sigma : ℚ) (hell : 0 < ell) (ha : ell ≤ a ∧ a ≤ sigma)
    (hb : ell ≤ b ∧ b ≤ sigma) (alpha beta : Qatlib.Foundations.PureStateMath.QState (ValidLabel n)) :
    Qatlib.Foundations.PureStateMath.Inner (ShiftedSchurCellColumn.idealState n t alpha)
      (mask n t J a b sigma *ᵥ ShiftedSchurCellColumn.idealState n t beta) =
    ∑ v : Transverse n, Qatlib.Foundations.PureStateMath.Inner (slice n alpha v)
      ((1-(sigma : ℂ)⁻¹ • G n J a b v) *ᵥ slice n beta v) := by
  rw [idealState_slices,idealState_slices,Matrix.mulVec_sum,inner_sum_sum]
  simp_rw [inner_transport,mixed_energy n t J hJ hJn ell a b sigma hell ha hb]
  apply Finset.sum_congr rfl
  intro v _
  rw [Finset.sum_eq_single v]
  · rw [if_pos rfl]
  · intro v' _ h; simp [Ne.symm h,Qatlib.Foundations.PureStateMath.Inner]
  · simp

end QuantumAlgorithmResearch.RitzQuantumAccess.ShiftedSchurOriginalEnergy
