module

public import QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification.BlochEnergySpace
public import QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification.BlochCellQuadratic
public import QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification.BlochMaterialSchur
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

# Operators of the completed physical energy form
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

/-- The constant one mass class on the actual product period. -/
public noncomputable def cellL2One : CellL2 := (memLp_const (1 : ℂ)).toLp (fun _ => 1)

public theorem cellL2One_ae : cellL2One =ᵐ[cellProduct] (fun _ => (1 : ℂ)) :=
  (memLp_const (1 : ℂ)).coeFn_toLp

public theorem cellL2One_norm_sq : ‖cellL2One‖^2 = 1 := by
  rw [cellL2_norm_sq]
  have he : (fun p => ‖cellL2One p‖^2) =ᵐ[cellProduct] fun _ => (1 : ℝ) := by
    filter_upwards [cellL2One_ae] with p hp
    rw [hp,norm_one,one_pow]
  rw [integral_congr_ae he]
  simp

/-- The tangential projection from the Hilbert gradient into mass space. -/
@[expose] public noncomputable def physicalTangentMap {M : ℕ} (label : Option (Fin M)) :
    PhysicalEnergy label →L[ℂ] CellL2 :=
  (WithLp.fstL 2 ℂ CellL2 CellL2).comp (physicalEnergySpace label).subtypeL

@[expose] public noncomputable def physicalNormalMap {M : ℕ} (label : Option (Fin M)) :
    PhysicalEnergy label →L[ℂ] CellL2 :=
  (WithLp.sndL 2 ℂ CellL2 CellL2).comp (physicalEnergySpace label).subtypeL

public theorem physicalTangentMap_norm {M : ℕ} (label : Option (Fin M)) :
    ‖physicalTangentMap label‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun v => by
    change ‖(WithLp.fstL 2 ℂ CellL2 CellL2) v.val‖ ≤ 1*‖v.val‖
    rw [WithLp.fstL_apply,one_mul]
    exact WithLp.norm_fst_le (p := 2) (α := CellL2) (β := CellL2) v.val)

/-- The gauge potential is pointwise nonnegative. -/
public theorem sqrtPotential_nonneg {M : ℕ} (label : Option (Fin M)) (y x : ℝ) :
    0 ≤ materialGaugePotential label y x := by
  have hx : 0 ≤ (tangentialProfile x)⁻¹ := by
    unfold tangentialProfile
    split <;> norm_num
  exact mul_nonneg (mul_nonneg (sq_nonneg _) hx) (normalProfile_nonnegative label y)

private theorem shiftWeight_bound {M : ℕ} (label : Option (Fin M)) (p : ℝ × ℝ) :
    ‖Complex.I * (Real.sqrt (materialGaugePotential label p.1 p.2) : ℂ)‖ ≤ 2 := by
  rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  apply Real.sqrt_le_sqrt
  have h := (abs_le.mp (materialGaugeSource_bound label p.1 p.2)).2
  norm_num
  linarith only [h]

/-- Multiplication by the actual imaginary gauge shift coefficient. -/
public noncomputable def physicalShiftMultiplier {M : ℕ} (label : Option (Fin M)) : CellL2 →L[ℂ] CellL2 :=
  cellL2Multiply (fun p => Complex.I*(Real.sqrt (materialGaugePotential label p.1 p.2) : ℂ)) 2
    (by
      have hQ : Measurable (normalProfile label) := by
        have strip_meas (l r : ℝ) : Measurable (strip l r) :=
          measurable_const.indicator measurableSet_Ioc
        cases label with
        | none => unfold normalProfile; fun_prop
        | some i => unfold normalProfile; fun_prop
      have hP : Measurable tangentialProfile := measurable_const.ite measurableSet_Ioc measurable_const
      have hV : Measurable (fun p : ℝ × ℝ => materialGaugePotential label p.1 p.2) :=
        (measurable_const.mul (hP.comp measurable_snd).inv).mul (hQ.comp measurable_fst)
      exact measurable_const.mul (Complex.continuous_ofReal.measurable.comp (Real.continuous_sqrt.measurable.comp hV)))
    (shiftWeight_bound label)

public theorem physicalShiftMultiplier_ae {M : ℕ} (label : Option (Fin M)) (u : CellL2) :
    physicalShiftMultiplier label u =ᵐ[cellProduct] fun p =>
      Complex.I*(Real.sqrt (materialGaugePotential label p.1 p.2) : ℂ)*u p :=
  cellL2Multiply_ae _ _ _ _ u

/-- Applying the gauge multiplier to the extended physical mass map. -/
@[expose] public noncomputable def physicalGaugeMap {M : ℕ} (label : Option (Fin M)) :
    PhysicalEnergy label →L[ℂ] CellL2 :=
  (physicalShiftMultiplier label).comp (physicalMassMap label)

public theorem physicalGaugeMap_norm {M : ℕ} (label : Option (Fin M)) :
    ‖physicalGaugeMap label‖ ≤ 1/3 := calc
  _ ≤ ‖physicalShiftMultiplier label‖*‖physicalMassMap label‖ := ContinuousLinearMap.opNorm_comp_le _ _
  _ ≤ 2*(1/6) := mul_le_mul (cellL2Multiply_norm _ _ _ _ (by norm_num))
    (physicalMassMap_norm label) (norm_nonneg (physicalMassMap label)) (by norm_num)
  _ = _ := by norm_num

/-- The actual constant gauge direction. -/
@[expose] public noncomputable def physicalGaugeConstant {M : ℕ} (label : Option (Fin M)) : CellL2 :=
  physicalShiftMultiplier label cellL2One

public theorem physicalGaugeConstant_norm_sq {M : ℕ} (label : Option (Fin M)) :
    ‖physicalGaugeConstant label‖^2 = 4097/2731 := by
  rw [cellL2_norm_sq,← materialGaugePotential_mean label]
  apply integral_congr_ae
  filter_upwards [physicalShiftMultiplier_ae label cellL2One,cellL2One_ae] with p h hOne
  change ‖physicalShiftMultiplier label cellL2One p‖^2 = _
  rw [h,hOne,mul_one,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    Real.sq_sqrt (sqrtPotential_nonneg label p.1 p.2)]

private noncomputable def tangentReal {M : ℕ} (label : Option (Fin M)) :
    PhysicalEnergy label →L[ℝ] CellL2 := (physicalTangentMap label).restrictScalars ℝ

/-- The physical mass map with real scalar multiplication. -/
@[expose] public noncomputable def physicalMassMapReal {M : ℕ} (label : Option (Fin M)) :
    PhysicalEnergy label →L[ℝ] CellL2 := (physicalMassMap label).restrictScalars ℝ

private noncomputable def gaugeReal {M : ℕ} (label : Option (Fin M)) :
    PhysicalEnergy label →L[ℝ] CellL2 := (physicalGaugeMap label).restrictScalars ℝ

/-- The physical mass operator in energy coordinates. -/
public noncomputable def physicalMassOperator {M : ℕ} (label : Option (Fin M)) :
    PhysicalEnergy label →L[ℝ] PhysicalEnergy label :=
  (physicalMassMapReal label).adjoint.comp (physicalMassMapReal label)

/-- The actual first-order magnetic operator on the mean-zero block. -/
public noncomputable def physicalLinearOperator {M : ℕ} (label : Option (Fin M)) :
    PhysicalEnergy label →L[ℝ] PhysicalEnergy label :=
  (tangentReal label).adjoint.comp (gaugeReal label) + (gaugeReal label).adjoint.comp (tangentReal label)

/-- The actual quadratic gauge-potential operator on the mean-zero block. -/
public noncomputable def physicalQuadraticOperator {M : ℕ} (label : Option (Fin M)) :
    PhysicalEnergy label →L[ℝ] PhysicalEnergy label :=
  (gaugeReal label).adjoint.comp (gaugeReal label)

/-- The Riesz vector of the coupling to the physical constant mode. -/
public noncomputable def physicalSchurSource {M : ℕ} (label : Option (Fin M)) : PhysicalEnergy label :=
  (gaugeReal label).adjoint (physicalGaugeConstant label)

public theorem physicalMass_inner {M : ℕ} (label : Option (Fin M)) (u v : PhysicalEnergy label) :
    ⟪physicalMassOperator label u,v⟫_ℝ = ⟪physicalMassMap label u,physicalMassMap label v⟫_ℝ :=
  ContinuousLinearMap.adjoint_inner_left (physicalMassMapReal label) v ((physicalMassMapReal label) u)

public theorem physicalLinear_inner {M : ℕ} (label : Option (Fin M)) (u v : PhysicalEnergy label) :
    ⟪physicalLinearOperator label u,v⟫_ℝ =
      ⟪physicalGaugeMap label u,physicalTangentMap label v⟫_ℝ +
        ⟪physicalTangentMap label u,physicalGaugeMap label v⟫_ℝ := by
  change ⟪(tangentReal label).adjoint ((gaugeReal label) u)+
    (gaugeReal label).adjoint ((tangentReal label) u),v⟫_ℝ = _
  rw [inner_add_left]
  exact congrArg₂ (·+·)
    (ContinuousLinearMap.adjoint_inner_left (tangentReal label) v ((gaugeReal label) u))
    (ContinuousLinearMap.adjoint_inner_left (gaugeReal label) v ((tangentReal label) u))

public theorem physicalQuadratic_inner {M : ℕ} (label : Option (Fin M)) (u v : PhysicalEnergy label) :
    ⟪physicalQuadraticOperator label u,v⟫_ℝ = ⟪physicalGaugeMap label u,physicalGaugeMap label v⟫_ℝ :=
  ContinuousLinearMap.adjoint_inner_left (gaugeReal label) v ((gaugeReal label) u)

public theorem physicalSchurSource_inner {M : ℕ} (label : Option (Fin M)) (u : PhysicalEnergy label) :
    ⟪physicalSchurSource label,u⟫_ℝ = ⟪physicalGaugeConstant label,physicalGaugeMap label u⟫_ℝ :=
  ContinuousLinearMap.adjoint_inner_left (gaugeReal label) u (physicalGaugeConstant label)

private theorem adjointSquare_bound {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ E] [InnerProductSpace ℝ F] [CompleteSpace E] [CompleteSpace F]
    (A : E →L[ℝ] F) (C : ℝ) (hC : 0 ≤ C) (h : ‖A‖ ≤ C) : ‖A.adjoint.comp A‖ ≤ C^2 := by
  rw [ContinuousLinearMap.norm_adjoint_comp_self,pow_two]
  exact mul_le_mul h h (norm_nonneg _) hC

public theorem physicalMassOperator_norm {M : ℕ} (label : Option (Fin M)) :
    ‖physicalMassOperator label‖ ≤ 1/36 :=
  (adjointSquare_bound (physicalMassMapReal label) (1/6) (by norm_num)
    (physicalMassMap_norm label)).trans_eq (by norm_num)

public theorem physicalQuadraticOperator_norm {M : ℕ} (label : Option (Fin M)) :
    ‖physicalQuadraticOperator label‖ ≤ 8/36 :=
  (adjointSquare_bound (gaugeReal label) (1/3) (by norm_num)
    (physicalGaugeMap_norm label)).trans (by norm_num)

private theorem adjointPair_bound {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ E] [InnerProductSpace ℝ F] [CompleteSpace E] [CompleteSpace F]
    (X J : E →L[ℝ] F) (hx : ‖X‖ ≤ 1) (hj : ‖J‖ ≤ 1/3) :
    ‖X.adjoint.comp J + J.adjoint.comp X‖ ≤ 4/3 := calc
  _ ≤ ‖X.adjoint.comp J‖ + ‖J.adjoint.comp X‖ := norm_add_le _ _
  _ ≤ ‖X.adjoint‖*‖J‖+‖J.adjoint‖*‖X‖ :=
    add_le_add (ContinuousLinearMap.opNorm_comp_le _ _) (ContinuousLinearMap.opNorm_comp_le _ _)
  _ = ‖X‖*‖J‖+‖J‖*‖X‖ := by rw [ContinuousLinearMap.adjoint.norm_map,ContinuousLinearMap.adjoint.norm_map]
  _ ≤ 1*(1/3)+(1/3)*1 := add_le_add
    (mul_le_mul hx hj (norm_nonneg _) (by norm_num))
    (mul_le_mul hj hx (norm_nonneg _) (by norm_num))
  _ ≤ _ := by norm_num

public theorem physicalLinearOperator_norm {M : ℕ} (label : Option (Fin M)) :
    ‖physicalLinearOperator label‖ ≤ 4/3 :=
  adjointPair_bound (tangentReal label) (gaugeReal label)
    (physicalTangentMap_norm label) (physicalGaugeMap_norm label)

private theorem adjoint_norm_apply {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ E] [InnerProductSpace ℝ F] [CompleteSpace E] [CompleteSpace F]
    (A : E →L[ℝ] F) (v : F) : ‖A.adjoint v‖ ≤ ‖A‖*‖v‖ := by
  simpa only [LinearIsometryEquiv.norm_map] using A.adjoint.le_opNorm v

public theorem physicalSchurSource_norm {M : ℕ} (label : Option (Fin M)) :
    ‖physicalSchurSource label‖^2 ≤ 2 := by
  have h : ‖physicalSchurSource label‖ ≤ ‖gaugeReal label‖*‖physicalGaugeConstant label‖ :=
    adjoint_norm_apply (gaugeReal label) (physicalGaugeConstant label)
  have hg : ‖gaugeReal label‖ ≤ 1/3 := physicalGaugeMap_norm label
  have hs := pow_le_pow_left₀ (norm_nonneg _) (h.trans
    (mul_le_mul_of_nonneg_right hg (norm_nonneg _))) 2
  rw [mul_pow,physicalGaugeConstant_norm_sq] at hs
  exact hs.trans (by norm_num)

end QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification
