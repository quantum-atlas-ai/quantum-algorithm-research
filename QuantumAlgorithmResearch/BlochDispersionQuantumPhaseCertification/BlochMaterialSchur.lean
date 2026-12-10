module

public import QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification.BlochSliceFourier
public import QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification.BlochSchurRayleigh
public import QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification.BlochSeparation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

# The form-coordinate hypotheses of the physical Schur construction
-/

set_option autoImplicit false
set_option warningAsError true

open scoped InnerProductSpace

namespace QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification

section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Energy-normalized Hilbert coordinates for the actual gauged cell.
The trial comparison binds both variational infima on
every small signed angle. The separated source identification is an
equality with the canonical modal variational sum. -/
public structure PhysicalSchurCoordinates {M : ℕ} (label : Option (Fin M)) where
  K : H →L[ℝ] H
  L : H →L[ℝ] H
  mass : H →L[ℝ] H
  source : H
  Ksymm : ∀ x y, ⟪K x,y⟫_ℝ = ⟪K y,x⟫_ℝ
  Lsymm : ∀ x y, ⟪L x,y⟫_ℝ = ⟪L y,x⟫_ℝ
  massSymm : ∀ x y, ⟪mass x,y⟫_ℝ = ⟪mass y,x⟫_ℝ
  massNonneg : ∀ x, 0 ≤ ⟪mass x,x⟫_ℝ
  Knorm : ‖K‖ ≤ 4/3
  Lnorm : ‖L‖ ≤ 8/36
  massNorm : ‖mass‖ ≤ 1/36
  sourceNorm : ‖source‖^2 ≤ 2
  sourceEnergy : ⟪source,source⟫_ℝ = materialModalEnergy label
  formWitness : ∀ t : ℝ, |t| ≤ 1/4 → ∀ u : PeriodicBlochTrial,
    ∃ p : SchurTrial mass, gaugedBlochForm label t u =
      schurForm blochSpeed t (1+(t • K+t^2 • L)) source p.val.1 p.val.2
  lowestLe : ∀ t : ℝ, |t| ≤ 1/4 → ∀ p : SchurTrial mass,
    materialLowest label t ≤
      schurForm blochSpeed t (1+(t • K+t^2 • L)) source p.val.1 p.val.2

private theorem small_shift {M : ℕ} {label : Option (Fin M)}
    (C : PhysicalSchurCoordinates (H := H) label) (t e : ℝ) (ht : |t| ≤ 1/4)
    (he : 0 ≤ e) (he' : e ≤ 3*t^2) :
    ‖t • C.K + (t^2 • C.L-e • C.mass)‖ ≤ 3/8 := by
  have hK := mul_le_mul_of_nonneg_left C.Knorm (abs_nonneg t)
  have hL := mul_le_mul_of_nonneg_left C.Lnorm (sq_nonneg t)
  have hA := mul_le_mul_of_nonneg_left C.massNorm he
  have ht' : t^2 ≤ 1/16 := by
    have ha := pow_le_pow_left₀ (abs_nonneg _) ht 2
    rw [sq_abs] at ha
    norm_num at ha
    exact ha
  calc
    _ ≤ ‖t • C.K‖ + ‖t^2 • C.L-e • C.mass‖ := norm_add_le _ _
    _ ≤ ‖t • C.K‖ + (‖t^2 • C.L‖+‖e • C.mass‖) := add_le_add_right (norm_sub_le _ _) _
    _ ≤ _ := by
      rw [norm_smul,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,
        abs_of_nonneg (sq_nonneg t),abs_of_nonneg he]
      linarith only [hK,hL,hA,ht,ht',he']

private theorem shift_symm {M : ℕ} {label : Option (Fin M)}
    (C : PhysicalSchurCoordinates (H := H) label) (t e : ℝ) (x y : H) :
    ⟪(1+(t • C.K+t^2 • C.L)-e • C.mass) x,y⟫_ℝ =
      ⟪(1+(t • C.K+t^2 • C.L)-e • C.mass) y,x⟫_ℝ := by
  simp only [sub_apply,add_apply,smul_apply,one_apply_eq_self,inner_sub_left,
    inner_add_left,real_inner_smul_left]
  rw [C.Ksymm x y,C.Lsymm x y,C.massSymm x y,real_inner_comm y x]

private theorem shift_coercive (S : H →L[ℝ] H) (hS : ‖S‖ ≤ 3/8) (v : H) :
    ‖v‖^2/2 ≤ ⟪(1+S) v,v⟫_ℝ := by
  have h := calc
    |⟪S v,v⟫_ℝ| ≤ ‖S v‖*‖v‖ := abs_real_inner_le_norm _ _
    _ ≤ (‖S‖*‖v‖)*‖v‖ := mul_le_mul_of_nonneg_right (S.le_opNorm v) (norm_nonneg _)
    _ ≤ (3/8)*‖v‖*‖v‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hS (norm_nonneg _)) (norm_nonneg _)
  rw [add_apply,one_apply_eq_self, inner_add_left,real_inner_self_eq_norm_sq]
  nlinarith only [(abs_le.mp h).1,sq_nonneg ‖v‖]

variable [CompleteSpace H]

/-- A concrete coordinate representation supplies the right inverse and
scalar elimination at either signed angle. The actual variational infimum
enters through both sides of the trial comparison. -/
private theorem signed_elimination {M : ℕ} {label : Option (Fin M)}
    (C : PhysicalSchurCoordinates (H := H) label) (t : ℝ) (ht : |t| ≤ 1/4) :
    ∃ V : H →L[ℝ] H,
      (1+(t • C.K+(t^2 • C.L-materialLowest label t • C.mass)))*V = 1 ∧
        materialLowest label t = blochSpeed^2*t^2-t^4*⟪V C.source,C.source⟫_ℝ := by
  let e := materialLowest label t
  let D : H →L[ℝ] H := 1+(t • C.K+t^2 • C.L)
  let S : H →L[ℝ] H := t • C.K+(t^2 • C.L-e • C.mass)
  have hS := small_shift C t e ht (materialLowest_nonneg label t) (materialLowest_upper label t)
  have hS' : ‖-S‖ < 1 := by rw [norm_neg]; linarith only [hS]
  let U := Units.oneSub (-S) hS'
  let V := (↑U⁻¹ : H →L[ℝ] H)
  have hU : (U : H →L[ℝ] H) = 1+S := by
    rw [show (U : H →L[ℝ] H) = 1-(-S) from Units.val_oneSub _ _,sub_neg_eq_add]
  have hInv : (1+S)*V = 1 := by rw [← hU]; exact U.mul_inv
  have hDS : D-e • C.mass = 1+S := by unfold D S; abel
  have hb : BddBelow (Set.range (fun p : SchurTrial C.mass =>
      schurForm blochSpeed t D C.source p.val.1 p.val.2)) :=
    ⟨e,fun _ ⟨p,hp⟩ => hp ▸ C.lowestLe t ht p⟩
  have hEq : e = schurInfimum blochSpeed t D C.mass C.source := by
    let p₀ : SchurTrial C.mass := ⟨(1,0),by simp [schurMass]⟩
    have : Nonempty (SchurTrial C.mass) := ⟨p₀⟩
    have : Nonempty PeriodicBlochTrial := ⟨constantBlochTrial⟩
    apply le_antisymm
    · exact le_ciInf (C.lowestLe t ht)
    · change schurInfimum blochSpeed t D C.mass C.source ≤ materialLowest label t
      rw [materialLowest_eq_gauged]
      apply le_ciInf
      intro u
      obtain ⟨p,hp⟩ := C.formWitness t ht u
      exact (ciInf_le hb p).trans hp.symm.le
  refine ⟨V,hInv,?_⟩
  change e = _
  rw [hEq]
  apply schurInfimum_eliminated blochSpeed t D C.mass V C.source hb C.massNonneg
  · rw [← hEq]
    exact shift_symm C t e
  · rw [← hEq]
    change ∀ v : H, ‖v‖^2/2 ≤ ⟪(D-e • C.mass) v,v⟫_ℝ
    rw [hDS]
    exact shift_coercive S hS
  · rw [← hEq,hDS]
    exact hInv

/-- The coordinate hypotheses construct the complete Schur certificate.
Evenness is obtained from physical conjugation and the two scalar
elimination equations. The lower spectral bound is the independently
proved magnetic bound on the actual periodic slices. -/
public noncomputable def PhysicalSchurCoordinates.toLowestSchur {M : ℕ} {label : Option (Fin M)}
    (C : PhysicalSchurCoordinates (H := H) label) (θ : ℝ) (hθ : 0 ≤ θ) (ht : θ ≤ 1/4) :
    LowestSchur (H := H) blochSpeed θ (materialLowest label θ) (materialModalEnergy label) := by
  let e := materialLowest label θ
  have habs : |θ| ≤ 1/4 := by rwa [abs_of_nonneg hθ]
  let vp := Classical.choose (signed_elimination C θ habs)
  have hvp : (1+(θ • C.K+(θ^2 • C.L-e • C.mass)))*vp = 1 :=
    (Classical.choose_spec (signed_elimination C θ habs)).1
  have hep : e = blochSpeed^2*θ^2-θ^4*⟪vp C.source,C.source⟫_ℝ :=
    (Classical.choose_spec (signed_elimination C θ habs)).2
  by_cases hz : θ = 0
  · subst θ
    refine ⟨C.K,C.L,C.mass,vp,vp,C.source,?_,materialLowest_upper label 0,
      C.Knorm,C.Lnorm,C.massNorm,C.sourceNorm,hvp,?_,rfl,C.sourceEnergy,hep⟩
    · simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0)] using materialLowest_nonneg label 0
    · simpa only [zero_smul,neg_zero] using hvp
  · have habsn : |-θ| ≤ 1/4 := by rwa [abs_neg]
    let vm := Classical.choose (signed_elimination C (-θ) habsn)
    have hvm : (1+((-θ) • C.K+((-θ)^2 • C.L-materialLowest label (-θ) • C.mass)))*vm = 1 :=
      (Classical.choose_spec (signed_elimination C (-θ) habsn)).1
    have hem : materialLowest label (-θ) = blochSpeed^2*(-θ)^2-(-θ)^4*⟪vm C.source,C.source⟫_ℝ :=
      (Classical.choose_spec (signed_elimination C (-θ) habsn)).2
    have hvm' : (1+(-(θ • C.K)+(θ^2 • C.L-e • C.mass)))*vm = 1 := by
      simpa only [e,neg_smul,neg_sq,materialLowest_even] using hvm
    have heven : ⟪vp C.source,C.source⟫_ℝ = ⟪vm C.source,C.source⟫_ℝ := by
      have hm : e = blochSpeed^2*θ^2-θ^4*⟪vm C.source,C.source⟫_ℝ := by
        simpa only [e,materialLowest_even,neg_sq,show (-θ)^4 = θ^4 by ring] using hem
      have h : θ^4*⟪vp C.source,C.source⟫_ℝ = θ^4*⟪vm C.source,C.source⟫_ℝ := by
        linarith only [hep,hm]
      exact mul_left_cancel₀ (pow_ne_zero _ hz) h
    exact ⟨C.K,C.L,C.mass,vp,vm,C.source,materialLowest_magneticLower label θ hθ ht,materialLowest_upper label θ,
      C.Knorm,C.Lnorm,C.massNorm,C.sourceNorm,hvp,hvm',heven,C.sourceEnergy,hep⟩

end

end QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification
