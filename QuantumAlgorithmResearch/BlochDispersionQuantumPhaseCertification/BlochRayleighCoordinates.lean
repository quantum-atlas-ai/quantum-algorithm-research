module

public import QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification.BlochEnergyOperators
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

# The Rayleigh form in concrete energy coordinates
-/

set_option autoImplicit false
set_option warningAsError true

open MeasureTheory Set Filter
open scoped InnerProductSpace ENNReal

namespace QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification

private instance : IsProbabilityMeasure cellMeasure := by
  constructor
  unfold cellMeasure
  rw [Measure.restrict_apply_univ,Real.volume_Ioc]
  norm_num

/-- The real Hilbert pairing on complex L² is the integral of the
pointwise real pairing. -/
public theorem cellL2_real_inner (f g : CellL2) :
    ⟪f,g⟫_ℝ = ∫ p, ⟪f p,g p⟫_ℝ ∂cellProduct :=
  L2.inner_def f g

private theorem physicalMass_orth_one {M : ℕ} (label : Option (Fin M)) :
    ∀ h : PhysicalEnergy label, ⟪cellL2One,physicalMassMap label h⟫_ℝ = 0 := by
  intro h
  refine (physicalEnergyEmbed_dense label).induction_on h (isClosed_eq (by fun_prop) continuous_const) ?_
  intro u
  rw [physicalMassMap_embed,cellL2_real_inner]
  have he : (fun p => ⟪cellL2One p,cellValueLp u.val p⟫_ℝ) =ᵐ[cellProduct]
      fun p => ⟪(1 : ℂ),u.val.val.1 p⟫_ℝ := by
    filter_upwards [cellL2One_ae,cellValueLp_ae u.val] with p h₁ h₂
    rw [h₁,h₂]
  rw [integral_congr_ae he,integral_inner (𝕜 := ℝ) (u.val.data.valueL2.integrable (by norm_num))]
  have h : (∫ p, u.val.val.1 p ∂cellProduct) = 0 := u.property
  rw [h,inner_zero_right]

private theorem positive_corrected_gradient (x : ℝ) : 0 ≤ 1+correctedGradient x := by
  unfold correctedGradient
  rw [add_sub_cancel]
  have h : 0 < tangentialProfile x := by unfold tangentialProfile; split <;> norm_num
  positivity

/-- The magnetic coefficient is the conductivity weight times the corrected gradient. -/
public theorem shift_sqrt_identity {M : ℕ} (label : Option (Fin M)) (p : ℝ × ℝ) :
    Real.sqrt (materialGaugePotential label p.1 p.2) =
      Real.sqrt (cellConductivity label p)*(1+correctedGradient p.2) := by
  have hp : 0 < tangentialProfile p.2 := by unfold tangentialProfile; split <;> norm_num
  have he : materialGaugePotential label p.1 p.2 =
      cellConductivity label p*(1+correctedGradient p.2)^2 := by
    unfold materialGaugePotential cellConductivity correctedGradient
    rw [add_sub_cancel]
    field_simp
  rw [he,Real.sqrt_mul ((by norm_num : (0 : ℝ) ≤ 1).trans (cellConductivity_bounds label p).1),
    Real.sqrt_sq (positive_corrected_gradient p.2)]

public theorem physicalTangentMap_embed {M : ℕ} (label : Option (Fin M)) (u : MeanZeroCellField) :
    physicalTangentMap label (physicalEnergyEmbed label u) = cellSqrtConductivity label (cellTangentLp u.val) :=
  rfl

public theorem physicalNormalMap_embed {M : ℕ} (label : Option (Fin M)) (u : MeanZeroCellField) :
    physicalNormalMap label (physicalEnergyEmbed label u) = cellSqrtConductivity label (cellNormalLp u.val) :=
  rfl

private theorem physicalTangent_orth_constant {M : ℕ} (label : Option (Fin M)) :
    ∀ h : PhysicalEnergy label, ⟪physicalTangentMap label h,physicalGaugeConstant label⟫_ℝ = 0 := by
  intro h
  refine (physicalEnergyEmbed_dense label).induction_on h (isClosed_eq (by fun_prop) continuous_const) ?_
  intro u
  rw [physicalTangentMap_embed,cellL2_real_inner]
  have he : (fun p => ⟪cellSqrtConductivity label (cellTangentLp u.val) p,physicalGaugeConstant label p⟫_ℝ)
      =ᵐ[cellProduct] fun p => (8194/8193 : ℝ)*normalProfile label p.1*⟪u.val.val.2.1 p,Complex.I⟫_ℝ := by
    filter_upwards [cellSqrtConductivity_ae label (cellTangentLp u.val),cellTangentLp_ae u.val,
      physicalShiftMultiplier_ae label cellL2One,cellL2One_ae] with p ht hT hV ho
    change ⟪cellSqrtConductivity label (cellTangentLp u.val) p,
      physicalShiftMultiplier label cellL2One p⟫_ℝ = _
    rw [ht,hT,hV,ho,mul_one,shift_sqrt_identity]
    simp only [Complex.ofReal_mul]
    rw [show Complex.I*((Real.sqrt (cellConductivity label p) : ℂ)*((1+correctedGradient p.2 : ℝ) : ℂ)) =
      (Real.sqrt (cellConductivity label p)*(1+correctedGradient p.2)) • Complex.I by
        rw [Complex.real_smul]; push_cast; ring]
    rw [← Complex.real_smul,real_inner_smul_left,real_inner_smul_right]
    have h := corrected_tangential_flux p.2
    have hr := Real.sq_sqrt ((by norm_num : (0 : ℝ) ≤ 1).trans (cellConductivity_bounds label p).1)
    have hc : Real.sqrt (cellConductivity label p)*(Real.sqrt (cellConductivity label p)*(1+correctedGradient p.2)) =
        (8194/8193 : ℝ)*normalProfile label p.1 := by
      rw [← mul_assoc,← pow_two,hr,cellConductivity,mul_assoc,mul_comm (normalProfile label p.1),
        ← mul_assoc,h]
    rw [← mul_assoc,hc]
  rw [integral_congr_ae he]
  simpa only [mul_one] using u.val.constant_firstOrder_zero label 1

/-- The ordinary mass of a constant and an energy coordinate. -/
@[expose] public noncomputable def physicalMassVector {M : ℕ} (label : Option (Fin M)) (c : ℝ)
    (u : PhysicalEnergy label) : CellL2 :=
  c • cellL2One+physicalMassMap label u

/-- The two actual magnetic gradient coordinates. -/
@[expose] public noncomputable def physicalMagneticVector {M : ℕ} (label : Option (Fin M)) (θ c : ℝ)
    (u : PhysicalEnergy label) : CellGradientL2 :=
  WithLp.toLp 2 (physicalTangentMap label u+θ • (physicalGaugeMap label u+c • physicalGaugeConstant label),
    physicalNormalMap label u)

/-- The physical mass agrees with the continuous coordinate mass. -/
public theorem physicalMassVector_sq {M : ℕ} (label : Option (Fin M)) (c : ℝ)
    (u : PhysicalEnergy label) : ‖physicalMassVector label c u‖^2 = schurMass (physicalMassOperator label) c u := by
  calc
    _ = c^2+‖physicalMassMap label u‖^2 := by
      unfold physicalMassVector
      rw [norm_add_sq_real,real_inner_smul_left,physicalMass_orth_one,norm_smul,mul_pow,
        Real.norm_eq_abs,sq_abs,cellL2One_norm_sq]
      ring
    _ = _ := congrArg (fun a : ℝ => c^2+a)
      ((physicalMass_inner label u u).trans (real_inner_self_eq_norm_sq _)).symm

private theorem magnetic_norm_expansion {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X Y J V : E) (θ c : ℝ) (hXV : ⟪X,V⟫_ℝ = 0) :
    ‖X+θ • (J+c • V)‖^2+‖Y‖^2 =
      ‖V‖^2*θ^2*c^2+2*θ^2*c*⟪V,J⟫_ℝ+
        (‖X‖^2+‖Y‖^2+(θ*(⟪J,X⟫_ℝ+⟪X,J⟫_ℝ)+θ^2*‖J‖^2)) := by
  rw [norm_add_sq_real,real_inner_smul_right,inner_add_right,real_inner_smul_right,hXV,
    norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,norm_add_sq_real,real_inner_smul_right,
    norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,real_inner_comm J V,real_inner_comm J X]
  ring

private theorem schurForm_expansion {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (s θ c : ℝ) (K L : H →L[ℝ] H) (w u : H) :
    schurForm s θ (1+(θ • K+θ^2 • L)) w c u =
      s^2*θ^2*c^2+2*θ^2*c*⟪w,u⟫_ℝ+
        (‖u‖^2+(θ*⟪K u,u⟫_ℝ+θ^2*⟪L u,u⟫_ℝ)) := by
  simp only [schurForm,add_apply,smul_apply,one_apply_eq_self,inner_add_left,
    real_inner_smul_left,real_inner_self_eq_norm_sq]

/-- The real-coordinate Schur form is exactly the squared norm of the
physical magnetic gradient map with the true constant gauge direction. -/
public theorem physicalMagneticVector_sq {M : ℕ} (label : Option (Fin M)) (θ c : ℝ)
    (u : PhysicalEnergy label) :
    ‖physicalMagneticVector label θ c u‖^2 =
      schurForm blochSpeed θ (1+(θ • physicalLinearOperator label+θ^2 • physicalQuadraticOperator label))
        (physicalSchurSource label) c u := by
  let X := physicalTangentMap label u
  let Y := physicalNormalMap label u
  let J := physicalGaugeMap label u
  let V := physicalGaugeConstant label
  have hU : ‖X‖^2+‖Y‖^2 = ‖u‖^2 := (WithLp.prod_norm_sq_eq_of_L2 u.val).symm
  have hC : blochSpeed^2 = ‖V‖^2 :=
    (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 4097/2731)).trans (physicalGaugeConstant_norm_sq label).symm
  have hK := physicalLinear_inner label u u
  have hL := (physicalQuadratic_inner label u u).trans (real_inner_self_eq_norm_sq J)
  have hW := physicalSchurSource_inner label u
  have hD := schurForm_expansion blochSpeed θ c
    (physicalLinearOperator label) (physicalQuadraticOperator label) (physicalSchurSource label) u
  calc
    _ = ‖X+θ • (J+c • V)‖^2+‖Y‖^2 := WithLp.prod_norm_sq_eq_of_L2 _
    _ = ‖V‖^2*θ^2*c^2+2*θ^2*c*⟪V,J⟫_ℝ+
        (‖X‖^2+‖Y‖^2+(θ*(⟪J,X⟫_ℝ+⟪X,J⟫_ℝ)+θ^2*‖J‖^2)) :=
      magnetic_norm_expansion X Y J V θ c (physicalTangent_orth_constant label u)
    _ = _ := by
      have h := congrArg (fun e : ℝ × ℝ × ℝ × ℝ × ℝ =>
        e.1*θ^2*c^2+2*θ^2*c*e.2.1+(e.2.2.1+(θ*e.2.2.2.1+θ^2*e.2.2.2.2)))
        (show (‖V‖^2,⟪V,J⟫_ℝ,‖X‖^2+‖Y‖^2,⟪J,X⟫_ℝ+⟪X,J⟫_ℝ,‖J‖^2) =
          (blochSpeed^2,⟪physicalSchurSource label,u⟫_ℝ,‖u‖^2,
            ⟪physicalLinearOperator label u,u⟫_ℝ,⟪physicalQuadraticOperator label u,u⟫_ℝ) from
          Prod.ext hC.symm (Prod.ext hW.symm (Prod.ext hU (Prod.ext hK.symm hL.symm))))
      exact h.trans hD.symm

/-- The Riesz vector pairs with the genuine centered gauge source on
every original mean-zero periodic field. -/
public theorem physicalSchurSource_embed_pairing {M : ℕ} (label : Option (Fin M)) (u : MeanZeroCellField) :
    ⟪physicalSchurSource label,physicalEnergyEmbed label u⟫_ℝ =
      ∫ p, materialGaugeSource label p*(u.val.val.1 p).re ∂cellProduct := by
  rw [physicalSchurSource_inner]
  have h : physicalGaugeMap label (physicalEnergyEmbed label u) =
      physicalShiftMultiplier label (cellValueLp u.val) := by
    unfold physicalGaugeMap
    rw [ContinuousLinearMap.comp_apply,physicalMassMap_embed]
  rw [h,cellL2_real_inner]
  have he : (fun p => ⟪physicalGaugeConstant label p,physicalShiftMultiplier label (cellValueLp u.val) p⟫_ℝ)
      =ᵐ[cellProduct] fun p => materialGaugePotential label p.1 p.2*⟪(1 : ℂ),u.val.val.1 p⟫_ℝ := by
    filter_upwards [physicalShiftMultiplier_ae label cellL2One,
      physicalShiftMultiplier_ae label (cellValueLp u.val),cellValueLp_ae u.val,cellL2One_ae]
      with p hG hV hu hOne
    change ⟪physicalShiftMultiplier label cellL2One p,physicalShiftMultiplier label (cellValueLp u.val) p⟫_ℝ = _
    rw [hG,hV,hu,hOne,mul_one]
    let V := materialGaugePotential label p.1 p.2
    let s := Real.sqrt V
    change ⟪Complex.I*(s : ℂ),Complex.I*(s : ℂ)*u.val.val.1 p⟫_ℝ = V*⟪(1 : ℂ),u.val.val.1 p⟫_ℝ
    have hsq : s^2 = V := Real.sq_sqrt (sqrtPotential_nonneg label p.1 p.2)
    simp only [Complex.inner,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.conj_re,Complex.conj_im,Complex.one_re,Complex.one_im,
      zero_mul,mul_zero,one_mul,mul_one,zero_add,sub_zero,zero_sub,neg_zero]
    linear_combination (u.val.val.1 p).re*hsq
  rw [integral_congr_ae he,materialGauge_zero_mean_coupling label 1 _
    (u.val.data.valueL2.integrable (by norm_num))]
  · apply integral_congr_ae
    exact ae_of_all _ fun p => by simp [Complex.inner]
  · exact u.property

private theorem cellL2_real_eq_re (f g : CellL2) :
    ⟪f,g⟫_ℝ = (⟪f,g⟫_ℂ).re := by
  rw [cellL2_real_inner,L2.inner_def]
  exact integral_re (L2.integrable_inner (𝕜 := ℂ) f g)

/-- The inner product of two embedded gradients is the physical real
Dirichlet form of the original weak derivatives. -/
public theorem physicalEnergyEmbed_inner {M : ℕ} (label : Option (Fin M)) (u v : MeanZeroCellField) :
    ⟪physicalEnergyEmbed label u,physicalEnergyEmbed label v⟫_ℝ =
      ∫ p, cellConductivity label p *
        (⟪u.val.val.2.1 p,v.val.val.2.1 p⟫_ℝ+⟪u.val.val.2.2 p,v.val.val.2.2 p⟫_ℝ) ∂cellProduct := by
  let Xu := cellSqrtConductivity label (cellTangentLp u.val)
  let Xv := cellSqrtConductivity label (cellTangentLp v.val)
  let Yu := cellSqrtConductivity label (cellNormalLp u.val)
  let Yv := cellSqrtConductivity label (cellNormalLp v.val)
  have hId : ⟪physicalEnergyEmbed label u,physicalEnergyEmbed label v⟫_ℝ =
      ⟪Xu,Xv⟫_ℝ+⟪Yu,Yv⟫_ℝ := by
    change Complex.re (⟪(cellEnergyGradient label u),(cellEnergyGradient label v)⟫_ℂ) = _
    rw [WithLp.prod_inner_apply,Complex.add_re,← cellL2_real_eq_re,← cellL2_real_eq_re]
    rfl
  rw [hId,cellL2_real_inner,cellL2_real_inner,
    ← integral_add (L2.integrable_inner (𝕜 := ℝ) Xu Xv) (L2.integrable_inner (𝕜 := ℝ) Yu Yv)]
  apply integral_congr_ae
  filter_upwards [
    cellSqrtConductivity_ae label (cellTangentLp u.val),cellSqrtConductivity_ae label (cellTangentLp v.val),
    cellSqrtConductivity_ae label (cellNormalLp u.val),cellSqrtConductivity_ae label (cellNormalLp v.val),
    cellTangentLp_ae u.val,cellTangentLp_ae v.val,cellNormalLp_ae u.val,cellNormalLp_ae v.val]
    with p h₁ h₂ h₃ h₄ hu hv hu' hv'
  change ⟪Xu p,Xv p⟫_ℝ+⟪Yu p,Yv p⟫_ℝ = _
  unfold Xu Xv Yu Yv
  rw [h₁,h₂,h₃,h₄,hu,hv,hu',hv']
  simp only [← Complex.real_smul,real_inner_smul_left,real_inner_smul_right]
  have hp : 0 ≤ cellConductivity label p :=
    (by norm_num : (0 : ℝ) ≤ 1).trans (cellConductivity_bounds label p).1
  linear_combination (⟪u.val.val.2.1 p,v.val.val.2.1 p⟫_ℝ + ⟪u.val.val.2.2 p,v.val.val.2.2 p⟫_ℝ) *
    Real.sq_sqrt hp

end QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification
