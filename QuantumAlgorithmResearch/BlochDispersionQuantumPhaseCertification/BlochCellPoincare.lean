module

public import QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification.BlochSliceFourier
public import QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification.BlochCellFields
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

# Tensorization of the periodic slice gap
-/

set_option autoImplicit false
set_option warningAsError true

open MeasureTheory Set Filter
open scoped InnerProductSpace

namespace QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification

private instance : IsProbabilityMeasure cellMeasure := by
  constructor
  unfold cellMeasure
  rw [Measure.restrict_apply_univ,Real.volume_Ioc]
  norm_num

private theorem cell_mean_variance (f : ℝ → ℂ) (hf : MemLp f 2 cellMeasure) :
    (∫ x, ‖f x-(∫ t, f t ∂cellMeasure)‖^2 ∂cellMeasure) =
      (∫ x, ‖f x‖^2 ∂cellMeasure)-‖∫ x, f x ∂cellMeasure‖^2 := by
  let c := ∫ x, f x ∂cellMeasure
  have hfi := hf.integrable (by norm_num)
  have hfn := hf.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  have hi : Integrable (fun x => ⟪c,f x⟫_ℝ) cellMeasure := hfi.const_inner (𝕜 := ℝ) c
  have he : (∫ x, ⟪c,f x⟫_ℝ ∂cellMeasure) = ‖c‖^2 := by
    rw [integral_inner (𝕜 := ℝ) hfi,show (∫ x, f x ∂cellMeasure) = c from rfl,real_inner_self_eq_norm_sq]
  change (∫ x, ‖f x-c‖^2 ∂cellMeasure) = _
  simp_rw [norm_sub_sq_real,real_inner_comm c (f _)]
  change (∫ x, ((fun x => ‖f x‖^2)-(fun x => 2*⟪c,f x⟫_ℝ)) x+‖c‖^2 ∂cellMeasure) = _
  rw [integral_add (hfn.sub (hi.const_mul 2)) (integrable_const _)]
  simp only [Pi.sub_apply]
  rw [integral_sub hfn (hi.const_mul 2),integral_const_mul,he,integral_const]
  simp only [probReal_univ,one_smul]
  change _ = (∫ x, ‖f x‖^2 ∂cellMeasure)-‖c‖^2
  ring

private theorem cell_mean_sq_le (f : ℝ → ℂ) (hf : MemLp f 2 cellMeasure) :
    ‖∫ x, f x ∂cellMeasure‖^2 ≤ ∫ x, ‖f x‖^2 ∂cellMeasure := by
  have h : 0 ≤ ∫ x, ‖f x-(∫ t, f t ∂cellMeasure)‖^2 ∂cellMeasure :=
    integral_nonneg (fun _ => sq_nonneg _)
  rw [cell_mean_variance f hf] at h
  exact sub_nonneg.mp h

private theorem cell_mean_right_memLp (f : ℝ × ℝ → ℂ) (hf : MemLp f 2 cellProduct) :
    MemLp (fun x => ∫ y, f (x,y) ∂cellMeasure) 2 cellMeasure := by
  have hfI := hf.integrable (by norm_num)
  have hSq : Integrable (fun x => ∫ y, ‖f (x,y)‖^2 ∂cellMeasure) cellMeasure :=
    (hf.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).integral_prod_left
  have hm := hfI.integral_prod_left.aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq_norm hm).2
  refine hSq.mono' (hm.norm.pow 2) ?_
  filter_upwards [hfI.prod_right_ae,
    (hf.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).prod_right_ae] with x hxi hxs
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact cell_mean_sq_le _ ((memLp_two_iff_integrable_sq_norm hxi.aestronglyMeasurable).2 hxs)

private theorem cell_mean_left_memLp (f : ℝ × ℝ → ℂ) (hf : MemLp f 2 cellProduct) :
    MemLp (fun y => ∫ x, f (x,y) ∂cellMeasure) 2 cellMeasure :=
  cell_mean_right_memLp (fun p => f p.swap) (hf.comp_measurePreserving Measure.measurePreserving_swap)

private theorem cell_variance_tensor (f : ℝ × ℝ → ℂ) (hf : MemLp f 2 cellProduct)
    (hmean : (∫ p, f p ∂cellProduct) = 0) :
    (∫ p, ‖f p‖^2 ∂cellProduct) ≤
      (∫ y, ∫ x, ‖f (y,x)-(∫ t, f (y,t) ∂cellMeasure)‖^2 ∂cellMeasure ∂cellMeasure) +
      (∫ x, ∫ y, ‖f (y,x)-(∫ t, f (t,x) ∂cellMeasure)‖^2 ∂cellMeasure ∂cellMeasure) := by
  let b := fun y => ∫ t, f (y,t) ∂cellMeasure
  let c := fun x => ∫ t, f (t,x) ∂cellMeasure
  let h := fun p : ℝ × ℝ => f p-b p.1
  have hfI := hf.integrable (by norm_num)
  have hfs : Integrable (fun p => ‖f p‖^2) cellProduct := hf.integrable_norm_pow (by decide)
  have hb := cell_mean_right_memLp f hf
  have hc := cell_mean_left_memLp f hf
  have hhb : MemLp h 2 cellProduct := hf.sub (hb.comp_fst cellMeasure)
  have hba : (∫ y, b y ∂cellMeasure) = 0 := (integral_prod _ hfI).symm.trans hmean
  have hmeanH : (fun x => ∫ y, h (y,x) ∂cellMeasure) =ᵐ[cellMeasure] c := by
    filter_upwards [hfI.prod_left_ae] with x hx
    change (∫ y, f (y,x)-b y ∂cellMeasure) = c x
    rw [integral_sub hx (hb.integrable (by norm_num)),hba,sub_zero]
  have hcBound : (∫ x, ‖c x‖^2 ∂cellMeasure) ≤ ∫ p, ‖h p‖^2 ∂cellProduct := by
    have hhs : Integrable (fun p => ‖h p‖^2) cellProduct := hhb.integrable_norm_pow (by decide)
    rw [integral_prod_symm _ hhs]
    apply integral_mono_ae (hc.integrable_norm_pow (by decide)) hhs.integral_prod_right
    filter_upwards [hmeanH,(hhb.integrable (by norm_num)).prod_left_ae,hhs.prod_left_ae] with x ha hi hs
    change ‖c x‖^2 ≤ ∫ y, ‖h (y,x)‖^2 ∂cellMeasure
    rw [← ha]
    exact cell_mean_sq_le _ ((memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable).2 hs)
  have hvar : (∫ x, ∫ y, ‖f (y,x)-c x‖^2 ∂cellMeasure ∂cellMeasure) =
      (∫ p, ‖f p‖^2 ∂cellProduct)-(∫ x, ‖c x‖^2 ∂cellMeasure) := by
    rw [integral_prod_symm _ hfs,← integral_sub hfs.integral_prod_right (hc.integrable_norm_pow (by decide))]
    apply integral_congr_ae
    filter_upwards [hfI.prod_left_ae,hfs.prod_left_ae] with x hi hs
    exact cell_mean_variance _ ((memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable).2 hs)
  change _ ≤ (∫ y, ∫ x, ‖h (y,x)‖^2 ∂cellMeasure ∂cellMeasure) +
    ∫ x, ∫ y, ‖f (y,x)-c x‖^2 ∂cellMeasure ∂cellMeasure
  rw [hvar,← integral_prod _ (hhb.integrable_norm_pow (by decide))]
  linarith only [hcBound]

/-- The actual two-dimensional mean-zero trials satisfy the spectral
gap needed for the energy-normalized Schur mass bound. -/
public theorem PeriodicCellField.meanZero_poincare36 (u : PeriodicCellField)
    (hm : (∫ p : ℝ × ℝ, u.val.1 p ∂cellProduct) = 0) :
    36 * (∫ p : ℝ × ℝ, ‖u.val.1 p‖^2 ∂cellProduct) ≤
      ∫ p : ℝ × ℝ, (‖u.val.2.1 p‖^2+‖u.val.2.2 p‖^2) ∂cellProduct := by
  let f := fun p : ℝ × ℝ => u.val.1 p
  let b := fun y => ∫ t, f (y,t) ∂cellMeasure
  let c := fun x => ∫ t, f (t,x) ∂cellMeasure
  let g := fun p : ℝ × ℝ => ‖u.val.2.1 p‖^2
  let h := fun p : ℝ × ℝ => ‖u.val.2.2 p‖^2
  have hb := cell_mean_right_memLp f u.data.valueL2
  have hc := cell_mean_left_memLp f u.data.valueL2
  have hb' : Integrable (fun p : ℝ × ℝ => ‖f p-b p.1‖^2) cellProduct :=
    (u.data.valueL2.sub (hb.comp_fst cellMeasure)).integrable_norm_pow (by decide)
  have hc' : Integrable (fun p : ℝ × ℝ => ‖f p-c p.2‖^2) cellProduct :=
    (u.data.valueL2.sub (hc.comp_snd cellMeasure)).integrable_norm_pow (by decide)
  have hg : Integrable g cellProduct := u.data.tangentL2.integrable_norm_pow (by decide)
  have hh : Integrable h cellProduct := u.data.normalL2.integrable_norm_pow (by decide)
  have hB : 36*(∫ y, ∫ x, ‖f (y,x)-b y‖^2 ∂cellMeasure ∂cellMeasure) ≤ ∫ p, g p ∂cellProduct := by
    rw [integral_prod _ hg,← integral_const_mul]
    apply integral_mono_ae (hb'.integral_prod_left.const_mul _) hg.integral_prod_left
    filter_upwards [u.data.tangentSlice] with y hy
    obtain ⟨v,hv,hd⟩ := hy
    change 36*(∫ x, ‖u.val.1 (y,x)-(∫ t, u.val.1 (y,t) ∂cellMeasure)‖^2 ∂cellMeasure) ≤
      ∫ x, ‖u.val.2.1 (y,x)‖^2 ∂cellMeasure
    simpa only [hv,hd] using v.variance_poincare36
  have hC : 36*(∫ x, ∫ y, ‖f (y,x)-c x‖^2 ∂cellMeasure ∂cellMeasure) ≤ ∫ p, h p ∂cellProduct := by
    rw [integral_prod_symm _ hh,← integral_const_mul]
    apply integral_mono_ae (hc'.integral_prod_right.const_mul _) hh.integral_prod_right
    filter_upwards [u.data.normalSlice] with x hx
    obtain ⟨v,hv,hd⟩ := hx
    change 36*(∫ y, ‖u.val.1 (y,x)-(∫ t, u.val.1 (t,x) ∂cellMeasure)‖^2 ∂cellMeasure) ≤
      ∫ y, ‖u.val.2.2 (y,x)‖^2 ∂cellMeasure
    simpa only [hv,hd] using v.variance_poincare36
  have hT := cell_variance_tensor f u.data.valueL2 hm
  change (∫ p, ‖f p‖^2 ∂cellProduct) ≤ _ at hT
  change 36*(∫ p, ‖f p‖^2 ∂cellProduct) ≤ ∫ p, g p+h p ∂cellProduct
  rw [integral_add hg hh]
  linarith only [hT,hB,hC]

/-- Specialization of the periodic gap to normalized trials. -/
public theorem PeriodicBlochTrial.meanZero_poincare36 (u : PeriodicBlochTrial)
    (hm : (∫ p : ℝ × ℝ, u.value p.1 p.2 ∂cellProduct) = 0) :
    36 * (∫ p : ℝ × ℝ, ‖u.value p.1 p.2‖^2 ∂cellProduct) ≤
      ∫ p : ℝ × ℝ, (‖u.tangent p.1 p.2‖^2+‖u.normal p.1 p.2‖^2) ∂cellProduct :=
  u.toCellField.meanZero_poincare36 hm

/-- On the unit-mass, mean-zero block the actual zero-angle conductivity
energy is at least 36. This coercivity is uniform in the material label. -/
public theorem materialForm_zero_mean_coercive {M : ℕ} (label : Option (Fin M)) (u : PeriodicBlochTrial)
    (hm : (∫ p : ℝ × ℝ, u.value p.1 p.2 ∂cellProduct) = 0) :
    36 ≤ materialBlochForm label 0 u := by
  let g := fun p : ℝ × ℝ => ‖u.tangent p.1 p.2‖^2+‖u.normal p.1 p.2‖^2
  let a := fun p : ℝ × ℝ => tangentialProfile p.2*normalProfile label p.1
  have h0 := u.meanZero_poincare36 hm
  rw [u.unitMass,mul_one] at h0
  refine h0.trans ?_
  have hG : Integrable g cellProduct :=
    (u.tangentL2.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).add
      (u.normalL2.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0))
  have hg (p : ℝ × ℝ) : 0 ≤ g p := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have ha (p : ℝ × ℝ) : 1 ≤ a p ∧ a p ≤ 4 := by
    unfold a
    have hp : 1 ≤ tangentialProfile p.2 ∧ tangentialProfile p.2 ≤ 2 := by
      unfold tangentialProfile
      split <;> norm_num
    have hq : 1 ≤ normalProfile label p.1 ∧ normalProfile label p.1 ≤ 2 := by
      rcases normalProfile_binary label p.1 with h | h <;> norm_num [h]
    exact ⟨one_le_mul_of_one_le_of_one_le hp.1 hq.1,
      (mul_le_mul hp.2 hq.2 (by linarith only [hq.1]) (by norm_num)).trans_eq (by norm_num)⟩
  have hA : Measurable a := by
    have hP : Measurable tangentialProfile := measurable_const.ite measurableSet_Ioc measurable_const
    have hQ : Measurable (normalProfile label) := by
      have strip_meas (l r : ℝ) : Measurable (strip l r) :=
        measurable_const.indicator measurableSet_Ioc
      cases label with
      | none => unfold normalProfile; fun_prop
      | some i => unfold normalProfile; fun_prop
    exact (hP.comp measurable_snd).mul (hQ.comp measurable_fst)
  simp only [materialBlochForm,Complex.ofReal_zero,zero_mul,add_zero]
  change (∫ p, g p ∂cellProduct) ≤ ∫ p, a p*g p ∂cellProduct
  apply integral_mono_ae hG
  · apply (hG.const_mul 4).mono' (hA.aestronglyMeasurable.mul hG.aestronglyMeasurable)
    exact ae_of_all _ fun p => by
      change ‖a p*g p‖ ≤ 4*g p
      rw [Real.norm_of_nonneg (mul_nonneg (by linarith only [(ha p).1]) (hg p))]
      exact mul_le_mul_of_nonneg_right (ha p).2 (hg p)
  · exact ae_of_all _ fun p => le_mul_of_one_le_left (hg p) (ha p).1

end QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification
