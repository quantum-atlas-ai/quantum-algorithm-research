module

public import QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification.BlochRayleighCoordinates
public import QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification.BlochTensorFields
public import QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification.BlochSourceStep
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

# Tensor weak solutions on the actual two-dimensional cell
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

private theorem integrable_cell_weighted {M : ℕ} (label : Option (Fin M)) {f : ℝ × ℝ → ℝ}
    (hf : Integrable f cellProduct) : Integrable (fun p => cellConductivity label p*f p) cellProduct := by
  apply (hf.norm.const_mul 4).mono' ((cellConductivity_measurable label).aestronglyMeasurable.mul
    hf.aestronglyMeasurable)
  refine ae_of_all _ fun p => ?_
  have hp := cellConductivity_bounds label p
  change ‖cellConductivity label p*f p‖ ≤ 4*‖f p‖
  rw [norm_mul,Real.norm_of_nonneg (by linarith only [hp.1])]
  exact mul_le_mul_of_nonneg_right hp.2 (norm_nonneg _)

private theorem integrable_weighted_p {f : ℝ × ℝ → ℝ} (hf : Integrable f cellProduct) :
    Integrable (fun p => tangentialProfile p.2*f p) cellProduct := by
  have hm : Measurable tangentialProfile := measurable_const.ite measurableSet_Ioc measurable_const
  apply (hf.norm.const_mul 2).mono' ((hm.comp measurable_snd).aestronglyMeasurable.mul hf.aestronglyMeasurable)
  refine ae_of_all _ fun p => ?_
  change ‖tangentialProfile p.2*f p‖ ≤ 2*‖f p‖
  rw [norm_mul]
  have h (x : ℝ) : ‖tangentialProfile x‖ ≤ 2 := by
    unfold tangentialProfile
    split <;> norm_num [Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (h _) (norm_nonneg _)

/-- Center a separated periodic tensor and view its gradient in the
physical Hilbert space. -/
@[expose] public noncomputable def physicalTensor {M : ℕ} (label : Option (Fin M))
    (v u : PeriodicLineField ℝ) : PhysicalEnergy label :=
  physicalEnergyEmbed label (centerCellField (tensorCellField v u))

private theorem tensorEnergy_rhs {M : ℕ} (label : Option (Fin M)) (v u : PeriodicLineField ℝ)
    (w : MeanZeroCellField) :
    ⟪physicalTensor label v u,physicalEnergyEmbed label w⟫_ℝ =
      ∫ p, cellConductivity label p *
        (v.value p.1*u.derivative p.2*(w.val.val.2.1 p).re+
          v.derivative p.1*u.value p.2*(w.val.val.2.2 p).re) ∂cellProduct := by
  unfold physicalTensor
  rw [physicalEnergyEmbed_inner]
  apply integral_congr_ae
  refine ae_of_all _ fun p => ?_
  simp only [centerCellField,tensorCellField,constantCellField,Submodule.coe_sub,Prod.fst_sub,
    Prod.snd_sub,Pi.sub_apply]
  congr 2 <;> simp [Complex.inner,Complex.mul_re,mul_comm]

/-- Independent real weak equations on the actual tangential and normal
slices imply the two-dimensional weak equation for their tensor. -/
public theorem physicalTensor_weak {M : ℕ} (label : Option (Fin M))
    (v u : PeriodicLineField ℝ) (K : ℝ) (force : ℝ → ℝ) (hForce : MemLp force 2 cellMeasure)
    (hX : ∀ t : PeriodicLineField ℝ,
      (∫ x, tangentialProfile x*u.derivative x*t.derivative x ∂cellMeasure) =
        K^2*(∫ x, tangentialProfile x*u.value x*t.value x ∂cellMeasure))
    (hY : ∀ t : PeriodicLineField ℝ,
      (∫ y, normalProfile label y*(v.derivative y*t.derivative y+K^2*v.value y*t.value y) ∂cellMeasure) =
        ∫ y, force y*t.value y ∂cellMeasure)
    (w : MeanZeroCellField) :
    ⟪physicalTensor label v u,physicalEnergyEmbed label w⟫_ℝ =
      ∫ p, tangentialProfile p.2*u.value p.2*force p.1*(w.val.val.1 p).re ∂cellProduct := by
  let X := fun p : ℝ × ℝ => cellConductivity label p*(v.value p.1*u.derivative p.2*(w.val.val.2.1 p).re)
  let Y := fun p : ℝ × ℝ => cellConductivity label p*(v.derivative p.1*u.value p.2*(w.val.val.2.2 p).re)
  let Z := fun p : ℝ × ℝ => cellConductivity label p*(K^2*(v.value p.1*u.value p.2*(w.val.val.1 p).re))
  let R := fun p : ℝ × ℝ => tangentialProfile p.2*(force p.1*u.value p.2*(w.val.val.1 p).re)
  have hxI : Integrable X cellProduct := integrable_cell_weighted label
    ((product_memLp v.valueL2 u.derivativeL2).integrable_mul
      (w.val.data.tangentL2.continuousLinearMap_comp Complex.reCLM))
  have hyI : Integrable Y cellProduct := integrable_cell_weighted label
    ((product_memLp v.derivativeL2 u.valueL2).integrable_mul
      (w.val.data.normalL2.continuousLinearMap_comp Complex.reCLM))
  have hzI : Integrable Z cellProduct := integrable_cell_weighted label
    (((product_memLp v.valueL2 u.valueL2).integrable_mul
      (w.val.data.valueL2.continuousLinearMap_comp Complex.reCLM)).const_mul _)
  have hrI : Integrable R cellProduct := integrable_weighted_p
    ((product_memLp hForce u.valueL2).integrable_mul
      (w.val.data.valueL2.continuousLinearMap_comp Complex.reCLM))
  have hx_eq : (∫ p, X p ∂cellProduct) = ∫ p, Z p ∂cellProduct := by
    rw [integral_prod _ hxI,integral_prod _ hzI]
    apply integral_congr_ae
    filter_upwards [w.val.data.tangentSlice] with y hy
    obtain ⟨t,ht,hd⟩ := hy
    let s := t.mapContinuous Complex.reCLM
    change (∫ x, X (y,x) ∂cellMeasure) = ∫ x, Z (y,x) ∂cellMeasure
    have eq₁ : (∫ x, X (y,x) ∂cellMeasure) =
        ∫ x, normalProfile label y*v.value y*(tangentialProfile x*u.derivative x*s.derivative x) ∂cellMeasure := by
      apply integral_congr_ae
      refine ae_of_all _ fun x => ?_
      unfold X cellConductivity s
      simp only [PeriodicLineField.mapContinuous,Complex.reCLM_apply,hd]
      ring
    have eq₂ : (∫ x, Z (y,x) ∂cellMeasure) =
        ∫ x, (normalProfile label y*v.value y)*K^2*(tangentialProfile x*u.value x*s.value x) ∂cellMeasure := by
      apply integral_congr_ae
      refine ae_of_all _ fun x => ?_
      unfold Z cellConductivity s
      simp only [PeriodicLineField.mapContinuous,Complex.reCLM_apply,ht]
      ring
    rw [eq₁,eq₂,integral_const_mul,integral_const_mul,hX s]
    ring
  have hy_eq : (∫ p, Z p+Y p ∂cellProduct) = ∫ p, R p ∂cellProduct := by
    change (∫ p, (Z+Y) p ∂cellProduct) = _
    rw [integral_prod_symm _ (hzI.add hyI),integral_prod_symm _ hrI]
    apply integral_congr_ae
    filter_upwards [w.val.data.normalSlice] with x hx
    obtain ⟨t,ht,hd⟩ := hx
    let s := t.mapContinuous Complex.reCLM
    have h := congrArg (fun c => (tangentialProfile x*u.value x)*c) (hY s)
    rw [← integral_const_mul,← integral_const_mul] at h
    have eq₁ : (∫ y, Z (y,x)+Y (y,x) ∂cellMeasure) =
        ∫ y, tangentialProfile x*u.value x*
          (normalProfile label y*(v.derivative y*s.derivative y+K^2*v.value y*s.value y)) ∂cellMeasure := by
      apply integral_congr_ae
      refine ae_of_all _ fun y => ?_
      unfold Z Y cellConductivity s
      simp only [PeriodicLineField.mapContinuous,Complex.reCLM_apply,ht,hd]
      ring
    have eq₂ : (∫ y, R (y,x) ∂cellMeasure) =
        ∫ y, tangentialProfile x*u.value x*(force y*s.value y) ∂cellMeasure := by
      apply integral_congr_ae
      refine ae_of_all _ fun y => ?_
      unfold R s
      simp only [PeriodicLineField.mapContinuous,Complex.reCLM_apply,ht]
      ring
    exact eq₁.trans (h.trans eq₂.symm)
  rw [tensorEnergy_rhs]
  have he : (∫ p, cellConductivity label p*
        (v.value p.1*u.derivative p.2*(w.val.val.2.1 p).re+
          v.derivative p.1*u.value p.2*(w.val.val.2.2 p).re) ∂cellProduct) =
      ∫ p, X p+Y p ∂cellProduct := by
    apply integral_congr_ae
    exact ae_of_all _ fun p => by unfold X Y; ring
  rw [he,integral_add hxI hyI,hx_eq,← integral_add hzI hyI,hy_eq]
  apply integral_congr_ae
  exact ae_of_all _ fun p => by unfold R; ring

end QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification
