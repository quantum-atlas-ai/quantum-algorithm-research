module

public import QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification.BlochCellPoincare
public import QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification.BlochTangentialFold
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!

# Quadratic and first-order terms on the physical slice domain
-/

set_option autoImplicit false
set_option warningAsError true

open MeasureTheory Set Filter
open scoped InnerProductSpace

namespace QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification

private theorem ends : (-(1/2 : ℝ)) ≤ 1/2 := by norm_num

/-- The prescribed derivative has zero period average. -/
public theorem PeriodicLineField.complex_derivative_mean (u : PeriodicLineField ℂ) :
    (∫ x, u.derivative x ∂cellMeasure) = 0 := by
  have h := u.primitive (1/2) ⟨ends,le_refl _⟩
  rw [u.seam,intervalIntegral.integral_of_le ends,← cellMeasure] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

private theorem tangential_measure : IsFiniteMeasure cellMeasure := by
  constructor
  unfold cellMeasure
  rw [Measure.restrict_apply_univ,Real.volume_Ioc]
  exact ENNReal.ofReal_lt_top

private theorem profile_measurable {M : ℕ} (label : Option (Fin M)) :
    Measurable (normalProfile label) := by
  have strip_meas (l r : ℝ) : Measurable (strip l r) := measurable_const.indicator measurableSet_Ioc
  cases label with
  | none => unfold normalProfile; fun_prop
  | some i => unfold normalProfile; fun_prop

/-- The first-order term of the gauged form has zero pairing with every
constant field, by the periodic primitive identity on tangential slices. -/
public theorem PeriodicCellField.constant_firstOrder_zero {M : ℕ} (u : PeriodicCellField)
    (label : Option (Fin M)) (c : ℂ) :
    (∫ p : ℝ × ℝ, (8194/8193 : ℝ)*normalProfile label p.1*⟪u.val.2.1 p,Complex.I*c⟫_ℝ
      ∂cellProduct) = 0 := by
  have : IsFiniteMeasure cellMeasure := tangential_measure
  let t := fun p : ℝ × ℝ => u.val.2.1 p
  let a := fun p : ℝ × ℝ => (8194/8193 : ℝ)*normalProfile label p.1
  let g := fun p : ℝ × ℝ => a p*⟪Complex.I*c,t p⟫_ℝ
  have ht : Integrable t cellProduct := u.data.tangentL2.integrable (by norm_num)
  have hc := ht.const_inner (𝕜 := ℝ) (Complex.I*c)
  have ha : Measurable a := measurable_const.mul ((profile_measurable label).comp measurable_fst)
  have hg : Integrable g cellProduct := by
    apply (hc.norm.const_mul 3).mono'
    · exact ha.aestronglyMeasurable.mul hc.aestronglyMeasurable
    · refine ae_of_all _ fun p => ?_
      have hbound : 0 ≤ a p ∧ a p ≤ 3 := by
        rcases normalProfile_binary label p.1 with h | h <;> norm_num [a,h]
      change ‖a p*⟪Complex.I*c,t p⟫_ℝ‖ ≤ 3*‖⟪Complex.I*c,t p⟫_ℝ‖
      rw [norm_mul,Real.norm_of_nonneg hbound.1]
      exact mul_le_mul_of_nonneg_right hbound.2 (norm_nonneg _)
  have hzero : (∫ p, g p ∂cellProduct) = 0 := by
    rw [integral_prod _ hg]
    have he : (fun y => ∫ x, g (y,x) ∂cellMeasure) =ᵐ[cellMeasure] fun _ => 0 := by
      filter_upwards [u.data.tangentSlice] with y hy
      obtain ⟨v,hv,hd⟩ := hy
      have hi := v.derivativeL2.integrable (by norm_num)
      change (∫ x, ((8194/8193 : ℝ)*normalProfile label y)*⟪Complex.I*c,u.val.2.1 (y,x)⟫_ℝ ∂cellMeasure) = _
      have h : (∫ x, ((8194/8193 : ℝ)*normalProfile label y)*⟪Complex.I*c,v.derivative x⟫_ℝ ∂cellMeasure) = 0 := by
        rw [integral_const_mul,integral_inner (𝕜 := ℝ) hi,v.complex_derivative_mean,inner_zero_right,mul_zero]
      simpa only [hd] using h
    rw [integral_congr_ae he,integral_zero]
  simpa only [g,a,t,real_inner_comm (Complex.I*c)] using hzero

/-- The physical centered gauge potential. -/
@[expose] public noncomputable def materialGaugeSource {M : ℕ} (label : Option (Fin M))
    (p : ℝ × ℝ) : ℝ := materialGaugePotential label p.1 p.2-4097/2731

private theorem gaugePotential_measurable {M : ℕ} (label : Option (Fin M)) :
    Measurable (fun p : ℝ × ℝ => materialGaugePotential label p.1 p.2) := by
  have ht : Measurable tangentialProfile := measurable_const.ite measurableSet_Ioc measurable_const
  exact (measurable_const.mul (ht.comp measurable_snd).inv).mul
    ((profile_measurable label).comp measurable_fst)

private theorem gaugePotential_bound {M : ℕ} (label : Option (Fin M)) (p : ℝ × ℝ) :
    ‖materialGaugePotential label p.1 p.2‖ ≤ 3 := by
  have h := materialGaugeSource_bound label p.1 p.2
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp h).1],by linarith only [(abs_le.mp h).2]⟩

private theorem cellInt_mul_potential {M : ℕ} (label : Option (Fin M)) {f : (ℝ × ℝ) → ℝ}
    (hf : Integrable f cellProduct) :
    Integrable (fun p : ℝ × ℝ => materialGaugePotential label p.1 p.2*f p) cellProduct := by
  apply (hf.norm.const_mul 3).mono'
  · exact (gaugePotential_measurable label).aestronglyMeasurable.mul hf.aestronglyMeasurable
  · refine ae_of_all _ fun p => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (gaugePotential_bound label p) (norm_nonneg _)

/-- The potential couples a constant only to the genuine centered
gauge source on the mean-zero perturbation. -/
public theorem materialGauge_zero_mean_coupling {M : ℕ} (label : Option (Fin M)) (c : ℂ)
    (u : ℝ × ℝ → ℂ) (hu : Integrable u cellProduct) (hm : (∫ p, u p ∂cellProduct) = 0) :
    (∫ p, materialGaugePotential label p.1 p.2*⟪c,u p⟫_ℝ ∂cellProduct) =
      ∫ p, materialGaugeSource label p*⟪c,u p⟫_ℝ ∂cellProduct := by
  have hi := hu.const_inner (𝕜 := ℝ) c
  unfold materialGaugeSource
  simp only [sub_mul]
  rw [integral_sub (cellInt_mul_potential label hi) (hi.const_mul _),
    integral_const_mul,integral_inner (𝕜 := ℝ) hu,hm,inner_zero_right,mul_zero,sub_zero]

end QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification
