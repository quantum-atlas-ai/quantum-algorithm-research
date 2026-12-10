module

public import QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification.BlochRayleighCoordinates
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

# Comparison with the actual physical trial infimum
-/

set_option autoImplicit false
set_option warningAsError true

open MeasureTheory Set Filter
open scoped InnerProductSpace ENNReal

namespace QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification

private noncomputable def physicalAssemble (c : ℝ) (u : MeanZeroCellField) : PeriodicCellField :=
  constantCellField (c : ℂ)+u.val

private theorem reconstruct_center (p : PeriodicCellField) (c : ℝ) (hc : cellFieldMean p = (c : ℂ)) :
    physicalAssemble c (centerCellField p) = p := by
  change constantCellField (c : ℂ)+(p-constantCellField (cellFieldMean p)) = p
  rw [hc]
  abel

private theorem cellValueLp_constant (c : ℝ) : cellValueLp (constantCellField (c : ℂ)) = c • cellL2One := by
  apply Lp.ext
  filter_upwards [cellValueLp_ae (constantCellField (c : ℂ)),Lp.coeFn_smul c cellL2One,cellL2One_ae]
    with p h₁ h₂ h₃
  rw [h₁,h₂,Pi.smul_apply,h₃]
  change (c : ℂ) = c • (1 : ℂ)
  rw [Complex.real_smul,mul_one]

private theorem assembleMass {M : ℕ} (label : Option (Fin M)) (c : ℝ) (u : MeanZeroCellField) :
    ‖physicalMassVector label c (physicalEnergyEmbed label u)‖^2 =
      ∫ p, ‖(physicalAssemble c u).val.1 p‖^2 ∂cellProduct := by
  unfold physicalMassVector
  rw [physicalMassMap_embed,← cellValueLp_constant,← map_add,cellL2_norm_sq]
  apply integral_congr_ae
  filter_upwards [cellValueLp_ae (physicalAssemble c u)] with p hp
  exact congrArg (fun z : ℂ => ‖z‖^2) hp

private noncomputable def rawGauged {M : ℕ} (label : Option (Fin M)) (θ : ℝ) (u : PeriodicCellField) : ℝ :=
  ∫ p, cellConductivity label p*
    (‖u.val.2.1 p+(θ : ℂ)*Complex.I*((1+correctedGradient p.2 : ℝ) : ℂ)*u.val.1 p‖^2+
      ‖u.val.2.2 p‖^2) ∂cellProduct

private theorem rawGauged_nonneg {M : ℕ} (label : Option (Fin M)) (θ : ℝ) (u : PeriodicCellField) :
    0 ≤ rawGauged label θ u :=
  integral_nonneg fun p => mul_nonneg ((by norm_num : (0 : ℝ) ≤ 1).trans (cellConductivity_bounds label p).1)
    (add_nonneg (sq_nonneg _) (sq_nonneg _))

private theorem rawGauged_scale {M : ℕ} (label : Option (Fin M)) (θ : ℝ) (r : ℂ) (u : PeriodicCellField) :
    rawGauged label θ (r • u) = ‖r‖^2*rawGauged label θ u := by
  unfold rawGauged
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun p => ?_
  change cellConductivity label p*
    (‖r*u.val.2.1 p+(θ : ℂ)*Complex.I*((1+correctedGradient p.2 : ℝ) : ℂ)*(r*u.val.1 p)‖^2+
      ‖r*u.val.2.2 p‖^2) = _
  rw [show r*u.val.2.1 p+(θ : ℂ)*Complex.I*((1+correctedGradient p.2 : ℝ) : ℂ)*(r*u.val.1 p) =
      r*(u.val.2.1 p+(θ : ℂ)*Complex.I*((1+correctedGradient p.2 : ℝ) : ℂ)*u.val.1 p) by ring]
  simp only [norm_mul,mul_pow]
  ring

private theorem assembleGauged {M : ℕ} (label : Option (Fin M)) (θ c : ℝ) (u : MeanZeroCellField) :
    ‖physicalMagneticVector label θ c (physicalEnergyEmbed label u)‖^2 =
      rawGauged label θ (physicalAssemble c u) := by
  let X := cellSqrtConductivity label (cellTangentLp u.val)
  let Y := cellSqrtConductivity label (cellNormalLp u.val)
  let J := physicalShiftMultiplier label (cellValueLp u.val)
  let V := physicalGaugeConstant label
  let W := X+θ • (J+c • V)
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖physicalTangentMap label (physicalEnergyEmbed label u)+θ •
      (physicalGaugeMap label (physicalEnergyEmbed label u)+c • V)‖^2+
    ‖physicalNormalMap label (physicalEnergyEmbed label u)‖^2 = _
  rw [physicalTangentMap_embed,physicalNormalMap_embed,
    show physicalGaugeMap label (physicalEnergyEmbed label u) = J by
      unfold physicalGaugeMap; rw [ContinuousLinearMap.comp_apply,physicalMassMap_embed]]
  change ‖W‖^2+‖Y‖^2 = _
  rw [cellL2_norm_sq,cellL2_norm_sq,← integral_add ((Lp.memLp W).integrable_norm_pow (by decide))
    ((Lp.memLp Y).integrable_norm_pow (by decide))]
  apply integral_congr_ae
  filter_upwards [cellSqrtConductivity_ae label (cellTangentLp u.val),
    cellSqrtConductivity_ae label (cellNormalLp u.val),cellValueLp_ae u.val,cellTangentLp_ae u.val,
    cellNormalLp_ae u.val,physicalShiftMultiplier_ae label (cellValueLp u.val),
    physicalShiftMultiplier_ae label cellL2One,cellL2One_ae,Lp.coeFn_add X (θ • (J+c • V)),
    Lp.coeFn_smul θ (J+c • V),Lp.coeFn_add J (c • V),Lp.coeFn_smul c V]
    with p hX hY hu ht hn hj hv hOne hW hr hJV hc
  change ‖W p‖^2+‖Y p‖^2 = _
  rw [show W p = _ from hW,Pi.add_apply,hr,Pi.smul_apply,hJV,Pi.add_apply,hc,Pi.smul_apply]
  simp only [Complex.real_smul]
  unfold X Y J V
  rw [hX,hY,ht,hn,physicalGaugeConstant,hj,hv,hu,hOne,shift_sqrt_identity]
  simp only [Complex.ofReal_mul]
  let s := (Real.sqrt (cellConductivity label p) : ℂ)
  let G := ((1+correctedGradient p.2 : ℝ) : ℂ)
  have he :
      s*u.val.val.2.1 p+(θ : ℂ)*(Complex.I*(s*G)*u.val.val.1 p+(c : ℂ)*(Complex.I*(s*G)*1)) =
      s*(u.val.val.2.1 p+(θ : ℂ)*Complex.I*G*((c : ℂ)+u.val.val.1 p)) := by ring
  rw [he,norm_mul,norm_mul,mul_pow,mul_pow]
  have hsq : ‖s‖^2 = cellConductivity label p := by
    unfold s
    rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,
      Real.sq_sqrt ((by norm_num : (0 : ℝ) ≤ 1).trans (cellConductivity_bounds label p).1)]
  rw [hsq,← mul_add]
  change cellConductivity label p*
      (‖u.val.val.2.1 p+(θ : ℂ)*Complex.I*G*((c : ℂ)+u.val.val.1 p)‖^2+‖u.val.val.2.2 p‖^2) =
    cellConductivity label p*
      (‖(0+u.val.val.2.1 p)+(θ : ℂ)*Complex.I*G*((c : ℂ)+u.val.val.1 p)‖^2+‖0+u.val.val.2.2 p‖^2)
  simp only [zero_add]

private theorem mass_scale (r : ℂ) (u : PeriodicCellField) :
    (∫ p, ‖(r • u).val.1 p‖^2 ∂cellProduct) = ‖r‖^2*∫ p, ‖u.val.1 p‖^2 ∂cellProduct := by
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun p => ?_
  change ‖r*u.val.1 p‖^2 = _
  rw [norm_mul,mul_pow]

private theorem rotate_mean (u : PeriodicCellField) :
    ∃ r : ℂ, ‖r‖ = 1 ∧ cellFieldMean (r • u) = (‖cellFieldMean u‖ : ℂ) := by
  let c := cellFieldMean u
  by_cases h : c = 0
  · refine ⟨1,norm_one,?_⟩
    rw [one_smul]
    change c = (‖c‖ : ℂ)
    simp only [h,norm_zero,Complex.ofReal_zero]
  · refine ⟨(star c)/(‖c‖ : ℂ),?_,?_⟩
    · rw [norm_div,norm_star,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
      exact div_self (norm_ne_zero_iff.mpr h)
    · rw [map_smul]
      change ((star c)/(‖c‖ : ℂ))*c = (‖c‖ : ℂ)
      have hn : (‖c‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h)
      rw [div_mul_eq_mul_div,div_eq_iff hn,← pow_two,← Complex.ofReal_pow]
      change (star c)*c = ((‖c‖^2 : ℝ) : ℂ)
      rw [Complex.sq_norm]
      exact Complex.normSq_eq_conj_mul_self.symm

/-- Each actual physical trial is represented by the concrete Schur
quadratic form, after a constant phase rotation of the trial. -/
public theorem physical_form_witness {M : ℕ} (label : Option (Fin M)) (θ : ℝ) (u : PeriodicBlochTrial) :
    ∃ p : SchurTrial (physicalMassOperator label), gaugedBlochForm label θ u =
      schurForm blochSpeed θ
        (1+(θ • physicalLinearOperator label+θ^2 • physicalQuadraticOperator label))
        (physicalSchurSource label) p.val.1 p.val.2 := by
  let U := u.toCellField
  obtain ⟨r,hr,h⟩ := rotate_mean U
  let c := ‖cellFieldMean U‖
  let w := centerCellField (r • U)
  let hW := physicalEnergyEmbed label w
  have hBack : physicalAssemble c w = r • U := reconstruct_center _ _ h
  have hMass : schurMass (physicalMassOperator label) c hW = 1 := by
    rw [← physicalMassVector_sq label c hW,assembleMass,hBack,mass_scale,hr,one_pow,one_mul]
    exact u.unitMass
  refine ⟨⟨(c,hW),hMass⟩,?_⟩
  change rawGauged label θ U = _
  rw [← physicalMagneticVector_sq,assembleGauged,hBack,rawGauged_scale,hr,one_pow,one_mul]

/-- Conversely, the physical infimum is a lower bound on the completed
coordinate Rayleigh form, by density of the actual weighted gradients. -/
public theorem physical_form_lower {M : ℕ} (label : Option (Fin M)) (θ : ℝ)
    (p : SchurTrial (physicalMassOperator label)) :
    materialLowest label θ ≤ schurForm blochSpeed θ
      (1+(θ • physicalLinearOperator label+θ^2 • physicalQuadraticOperator label))
      (physicalSchurSource label) p.val.1 p.val.2 := by
  let lowest := materialLowest label θ
  let c := p.val.1
  let F := fun u : PhysicalEnergy label => ‖physicalMagneticVector label θ c u‖^2
  let m := fun u : PhysicalEnergy label => ‖physicalMassVector label c u‖^2
  have hF : Continuous F := by
    unfold F physicalMagneticVector
    rw [show (fun u : PhysicalEnergy label => ‖WithLp.toLp 2
      (physicalTangentMap label u+θ • (physicalGaugeMap label u+c • physicalGaugeConstant label),
        physicalNormalMap label u)‖^2) = fun u => ‖physicalTangentMap label u+
        θ • (physicalGaugeMap label u+c • physicalGaugeConstant label)‖^2+‖physicalNormalMap label u‖^2 by
      funext u
      exact WithLp.prod_norm_sq_eq_of_L2 _]
    fun_prop
  have hm : Continuous m := by unfold m physicalMassVector; fun_prop
  have ha : ∀ u : PhysicalEnergy label, lowest*m u ≤ F u := by
    intro w
    refine (physicalEnergyEmbed_dense label).induction_on w (isClosed_le (continuous_const.mul hm) hF) ?_
    intro u
    unfold m F
    rw [assembleMass,assembleGauged]
    let A := physicalAssemble c u
    let M := ∫ p, ‖A.val.1 p‖^2 ∂cellProduct
    have hMn : 0 ≤ M := integral_nonneg fun _ => sq_nonneg _
    change lowest*M ≤ rawGauged label θ A
    by_cases hz : M = 0
    · rw [hz,mul_zero]
      exact rawGauged_nonneg label θ A
    · have hp : 0 < M := lt_of_le_of_ne hMn (Ne.symm hz)
      let r : ℂ := ((Real.sqrt M)⁻¹ : ℝ)
      have hs : ‖r‖^2*M = 1 := by
        unfold r
        rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,inv_pow,Real.sq_sqrt hp.le,inv_mul_cancel₀ hz]
      let U := (r • A).trial (by rw [mass_scale]; exact hs)
      have hb : BddBelow (Set.range (gaugedBlochForm label θ)) :=
        ⟨0,fun _ ⟨v,he⟩ => he ▸ rawGauged_nonneg label θ v.toCellField⟩
      have h := ciInf_le hb U
      rw [← materialLowest_eq_gauged] at h
      change lowest ≤ rawGauged label θ (r • A) at h
      rw [rawGauged_scale] at h
      have hh := mul_le_mul_of_nonneg_right h hp.le
      rw [mul_assoc,mul_comm (rawGauged label θ A) M,← mul_assoc,hs,one_mul] at hh
      exact hh
  have hp := ha p.val.2
  unfold m F at hp
  rw [physicalMassVector_sq,p.property,mul_one,physicalMagneticVector_sq] at hp
  exact hp

end QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification
