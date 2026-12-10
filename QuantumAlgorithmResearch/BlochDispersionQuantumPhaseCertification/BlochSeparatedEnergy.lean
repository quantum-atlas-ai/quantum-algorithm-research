module

public import QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification.BlochTensorWeak
public import QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification.BlochActualModes
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

# Orthogonal separated gradients of the actual cell source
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

public theorem tangentialProfile_memLp_top : MemLp tangentialProfile ∞ cellMeasure := by
  have hp : Measurable tangentialProfile := measurable_const.ite measurableSet_Ioc measurable_const
  apply memLp_top_of_bound hp.aestronglyMeasurable 2
  exact ae_of_all _ fun x => by unfold tangentialProfile; split <;> norm_num [Real.norm_eq_abs]

public theorem normalMismatch_memLp {M : ℕ} (label : Option (Fin M)) :
    MemLp (normalMismatchSource label) 2 cellMeasure := by
  have hQ : Measurable (normalProfile label) := by
    have hs (a b : ℝ) : Measurable (strip a b) := measurable_const.indicator measurableSet_Ioc
    cases label with
    | none => unfold normalProfile; fun_prop
    | some i => unfold normalProfile; fun_prop
  have hmeas : Measurable (normalMismatchSource label) :=
    measurable_const.mul ((measurable_const.mul hQ).sub_const _)
  apply MemLp.of_bound hmeas.aestronglyMeasurable 16
  exact ae_of_all _ fun y => by
    rcases normalProfile_binary label y with h | h <;> norm_num [normalMismatchSource,h,Real.norm_eq_abs]

private noncomputable def constantTangentialField : PeriodicLineField ℝ where
  value := fun _ => tangentialConstantMode
  derivative := fun _ => 0
  valueL2 := memLp_const _
  derivativeL2 := memLp_const _
  primitive := by intro x hx; simp
  seam := rfl

private theorem constant_weighted_norm :
    (∫ x, tangentialProfile x*tangentialConstantMode*tangentialConstantMode ∂cellMeasure) = 1 := by
  have h : (fun x => tangentialProfile x*tangentialConstantMode*tangentialConstantMode) =
      fun x => tangentialConstantMode^2*tangentialProfile x := by
    funext x
    ring
  rw [h,integral_const_mul,tangentialProfile_integral,tangentialConstantMode,inv_pow,
    Real.sq_sqrt (by norm_num)]
  norm_num

/-- The individually projected physical source loads, the constant mode
followed by the positive odd tangential modes. -/
@[expose] public noncomputable def separatedCellLoad {M : ℕ} (label : Option (Fin M)) :
    ℕ → (ℝ × ℝ) → ℝ
  | 0 => fun p => tangentialProfile p.2*tangentialConstantMode*normalZeroSource label p.1
  | n+1 => fun p => tangentialProfile p.2*(tangentialOddField n).value p.2*
      (normalMismatchSource label p.1*tangentialMismatchCoeff n)

private noncomputable def tensorTangent : ℕ → PeriodicLineField ℝ
  | 0 => constantTangentialField
  | n+1 => tangentialOddField n

private noncomputable def tensorNormal {M : ℕ} (label : Option (Fin M)) : ℕ → PeriodicLineField ℝ
  | 0 => normalZeroField label
  | n+1 => actualNormalField label (2*n+1) (by omega)

private noncomputable def tensorLoad {M : ℕ} (label : Option (Fin M)) : ℕ → ℝ → ℝ
  | 0 => normalZeroSource label
  | n+1 => fun y => normalMismatchSource label y*tangentialMismatchCoeff n

private theorem tensorLoad_memLp {M : ℕ} (label : Option (Fin M)) (j : ℕ) :
    MemLp (tensorLoad label j) 2 cellMeasure := by
  cases j with
  | zero => exact normalZeroSource_memLp label
  | succ n => exact (normalMismatch_memLp label).mul_const _

/-- The projected physical gradient, with the zero mode at index zero and
the actual mode (2n+1) at index (n+1). -/
public noncomputable def separatedCellGradient {M : ℕ} (label : Option (Fin M)) (j : ℕ) :
    PhysicalEnergy label :=
  physicalTensor label (tensorNormal label j) (tensorTangent j)

public theorem separatedCellLoad_memLp {M : ℕ} (label : Option (Fin M)) (j : ℕ) :
    MemLp (separatedCellLoad label j) 2 cellProduct := by
  have h : MemLp (fun p : ℝ × ℝ => tensorLoad label j p.1 *
      (tangentialProfile p.2*(tensorTangent j).value p.2)) 2 cellProduct :=
    product_memLp (tensorLoad_memLp label j) (tangentialProfile_memLp_top.mul (tensorTangent j).valueL2)
  refine MemLp.ae_eq (ae_of_all _ fun p => ?_) h
  cases j <;> simp only [separatedCellLoad,tensorLoad,tensorTangent,constantTangentialField] <;> ring

public theorem separatedCellGradient_pairing {M : ℕ} (label : Option (Fin M)) (j : ℕ)
    (w : MeanZeroCellField) :
    ⟪separatedCellGradient label j,physicalEnergyEmbed label w⟫_ℝ =
      ∫ p, separatedCellLoad label j p*(w.val.val.1 p).re ∂cellProduct := by
  cases j with
  | zero =>
    apply physicalTensor_weak label (normalZeroField label) constantTangentialField 0 (normalZeroSource label)
      (normalZeroSource_memLp label)
    · intro t; simp [constantTangentialField]
    · intro t; simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0),zero_mul,add_zero,mul_assoc]
        using normalZero_weak label t
  | succ n =>
    apply physicalTensor_weak label _ (tangentialOddField n) (quarterFrequency n)
      (tensorLoad label (n+1)) (tensorLoad_memLp label (n+1))
    · exact tangentialOdd_weak n
    · intro t
      have h := actualNormalField_weak label (2*n+1) (by omega) t
      simp_rw [modeEnergy,modeCross] at h
      simp_rw [tensorLoad,normalMismatch_mode,quarterFrequency]
      refine Eq.trans ?_ h.symm
      apply integral_congr_ae
      exact ae_of_all _ fun x => by simp only [tensorNormal]; ring

private theorem tangentialGram (j k : ℕ) :
    (∫ x, tangentialProfile x*(tensorTangent j).value x*(tensorTangent k).value x ∂cellMeasure) =
      if j = k then 1 else 0 := by
  cases j <;> cases k
  · simpa only [tensorTangent,constantTangentialField,ite_true] using constant_weighted_norm
  · simp only [tensorTangent,constantTangentialField,Nat.zero_ne_add_one,ite_false]
    simp_rw [mul_right_comm (tangentialProfile _) tangentialConstantMode,
      mul_comm (_ * _) tangentialConstantMode]
    rw [integral_const_mul,tangentialOdd_weightedMean,mul_zero]
  · simp only [tensorTangent,constantTangentialField,Nat.succ_ne_zero,ite_false]
    simp_rw [mul_comm (_ * _) tangentialConstantMode]
    rw [integral_const_mul,tangentialOdd_weightedMean,mul_zero]
  · simpa only [tensorTangent,Nat.succ.injEq] using tangentialOdd_weightedGram _ _

private theorem tensorLoad_mean {M : ℕ} (label : Option (Fin M)) (j : ℕ) :
    (∫ p, separatedCellLoad label j p ∂cellProduct) = 0 := by
  have he : separatedCellLoad label j = fun p => tensorLoad label j p.1 *
      (tangentialProfile p.2*(tensorTangent j).value p.2) := by
    funext p
    cases j <;> simp only [separatedCellLoad,tensorLoad,tensorTangent,constantTangentialField] <;> ring
  rw [he]
  change (∫ p, tensorLoad label j p.1*(tangentialProfile p.2*(tensorTangent j).value p.2)
    ∂(cellMeasure.prod cellMeasure)) = 0
  rw [integral_prod_mul (tensorLoad label j) (fun x => tangentialProfile x*(tensorTangent j).value x)]
  cases j with
  | zero => rw [tensorLoad,normalZeroSource_integral,zero_mul]
  | succ n => rw [tensorTangent,tangentialOdd_weightedMean,mul_zero]

private theorem separatedCellGradient_inner {M : ℕ} (label : Option (Fin M)) (j k : ℕ) :
    ⟪separatedCellGradient label j,separatedCellGradient label k⟫_ℝ =
      (∫ y, tensorLoad label j y*(tensorNormal label k).value y ∂cellMeasure) *
        (if j = k then 1 else 0) := by
  let U := tensorCellField (tensorNormal label k) (tensorTangent k)
  let c := (cellFieldMean U).re
  have h := separatedCellGradient_pairing label j (centerCellField U)
  change ⟪separatedCellGradient label j,separatedCellGradient label k⟫_ℝ = _ at h
  rw [h]
  let f := fun y => tensorLoad label j y*(tensorNormal label k).value y
  let g := fun x => tangentialProfile x*(tensorTangent j).value x*(tensorTangent k).value x
  have hf : Integrable f cellMeasure := (tensorLoad_memLp label j).integrable_mul (tensorNormal label k).valueL2
  have hg : Integrable g cellMeasure :=
    (tangentialProfile_memLp_top.mul (r := 2) (tensorTangent j).valueL2).integrable_mul (tensorTangent k).valueL2
  have he : (fun p => separatedCellLoad label j p*((centerCellField U).val.val.1 p).re) =
      fun p => f p.1*g p.2 - c*separatedCellLoad label j p := by
    funext p
    have hv : ((centerCellField U).val.val.1 p).re =
        (tensorNormal label k).value p.1*(tensorTangent k).value p.2-c := by
      change ((((tensorNormal label k).value p.1*(tensorTangent k).value p.2 : ℝ) : ℂ)-
        cellFieldMean U).re = _
      rw [Complex.sub_re,Complex.ofReal_re]
    rw [hv]
    cases j <;> simp only [f,g,c,tensorLoad,tensorTangent,constantTangentialField,separatedCellLoad] <;> ring
  rw [he,integral_sub (hf.mul_prod hg) ((separatedCellLoad_memLp label j).integrable (by norm_num) |>.const_mul c),
    integral_const_mul,tensorLoad_mean,mul_zero,sub_zero]
  change (∫ p, f p.1*g p.2 ∂(cellMeasure.prod cellMeasure)) = _
  rw [integral_prod_mul f g]
  rw [tangentialGram]

public theorem separatedCellGradient_orthogonal {M : ℕ} (label : Option (Fin M)) {j k : ℕ}
    (h : j ≠ k) : ⟪separatedCellGradient label j,separatedCellGradient label k⟫_ℝ = 0 := by
  rw [separatedCellGradient_inner,ite_eq_right h,mul_zero]

/-- Each squared gradient norm is exactly the corresponding public
normal energy, including the explicit zero mode. -/
public theorem separatedCellGradient_energy {M : ℕ} (label : Option (Fin M)) (j : ℕ) :
    ‖separatedCellGradient label j‖^2 =
      match j with
      | 0 => zeroModeEnergy label
      | n+1 => normalModeVariational label (2*n+1) := by
  rw [← real_inner_self_eq_norm_sq,separatedCellGradient_inner,ite_eq_left rfl,mul_one]
  cases j with
  | zero =>
    change (∫ y, normalZeroSource label y*(normalZeroField label).value y ∂cellMeasure) = zeroModeEnergy label
    have h := normalZero_weak label (normalZeroField label)
    rw [← h]
    simpa only [pow_two,mul_assoc] using normalZero_energy label
  | succ n =>
    change (∫ y, tensorLoad label (n+1) y*(tensorNormal label (n+1)).value y ∂cellMeasure) =
      normalModeVariational label (2*n+1)
    rw [normalModeVariational_eq_weak label (2*n+1) _ (actualNormalField_weak label (2*n+1) (by omega))]
    simp only [tensorLoad,tensorNormal,normalMismatch_mode,normalModeRhs,modeEnergy]

end QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification
