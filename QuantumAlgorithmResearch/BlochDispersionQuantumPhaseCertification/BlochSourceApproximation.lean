module

public import QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification.BlochSourceStep
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

# The weighted source projection converges in mass norm
-/

set_option autoImplicit false
set_option warningAsError true

open MeasureTheory Set Filter
open scoped InnerProductSpace ENNReal BigOperators Topology

namespace QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification

private instance : IsProbabilityMeasure cellMeasure := by
  constructor
  unfold cellMeasure
  rw [Measure.restrict_apply_univ,Real.volume_Ioc]
  norm_num

private theorem p_bounds (x : ℝ) : 1 ≤ tangentialProfile x ∧ tangentialProfile x ≤ 2 := by
  unfold tangentialProfile
  split <;> norm_num

private theorem sqrt_p_memLp : MemLp (fun x => Real.sqrt (tangentialProfile x)) ∞ cellMeasure := by
  have hp : Measurable tangentialProfile := measurable_const.ite measurableSet_Ioc measurable_const
  refine memLp_top_of_bound (Real.continuous_sqrt.measurable.comp hp).aestronglyMeasurable 2
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  exact Real.sqrt_le_sqrt ((p_bounds x).2.trans (by norm_num))

private noncomputable def weightedLine (f : ℝ → ℝ) (hf : MemLp f 2 cellMeasure) : Lp ℝ 2 cellMeasure :=
  (sqrt_p_memLp.mul hf).toLp (fun x => Real.sqrt (tangentialProfile x)*f x)

private theorem weightedLine_ae (f : ℝ → ℝ) (hf : MemLp f 2 cellMeasure) :
    weightedLine f hf =ᵐ[cellMeasure] fun x => Real.sqrt (tangentialProfile x)*f x :=
  (sqrt_p_memLp.mul hf).coeFn_toLp

private theorem weightedLine_inner {f g : ℝ → ℝ} (hf : MemLp f 2 cellMeasure) (hg : MemLp g 2 cellMeasure) :
    ⟪weightedLine f hf,weightedLine g hg⟫_ℝ = ∫ x, tangentialProfile x*f x*g x ∂cellMeasure := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [weightedLine_ae f hf,weightedLine_ae g hg] with x h₁ h₂
  rw [h₁,h₂,Real.inner_apply]
  have hs := Real.sq_sqrt ((by norm_num : (0 : ℝ) ≤ 1).trans (p_bounds x).1)
  linear_combination f x*g x*hs

public theorem tangentialSourceStep_memLp : MemLp tangentialSourceStep 2 cellMeasure := by
  have hp : Measurable tangentialProfile := measurable_const.ite measurableSet_Ioc measurable_const
  unfold tangentialSourceStep
  refine MemLp.of_bound (measurable_const.ite (measurableSet_eq_fun hp measurable_const)
    measurable_const).aestronglyMeasurable 1 (ae_of_all _ fun x => ?_)
  split <;> norm_num

private noncomputable def mismatchVector := weightedLine tangentialSourceStep tangentialSourceStep_memLp
private noncomputable def modeVector (n : ℕ) :=
  weightedLine (tangentialOddField n).value (tangentialOddField n).valueL2

private theorem mismatchVector_norm_sq : ‖mismatchVector‖^2 = 8193/8194 := by
  rw [← real_inner_self_eq_norm_sq,mismatchVector,weightedLine_inner]
  let f := fun x => tangentialProfile x*tangentialSourceStep x*tangentialSourceStep x
  have h₁ : EqOn f (fun _ => 1) (uIoc 0 (1/4)) := by
    intro x hx
    rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1/4)] at hx
    have hp : tangentialProfile x = 1 := by
      unfold tangentialProfile
      rw [ite_eq_left (show x ∈ Ioc (-(1/4 : ℝ)) (1/4) from ⟨by linarith only [hx.1],hx.2⟩)]
    simp [f,tangentialSourceStep,hp]
  have h₂ : EqOn f (fun _ => 4096/4097) (uIoc (1/4) (1/2)) := by
    intro x hx
    rw [uIoc_of_le (by norm_num : (1/4 : ℝ) ≤ 1/2)] at hx
    have hp : tangentialProfile x = 4097/4096 := by
      unfold tangentialProfile
      rw [ite_eq_right (show x ∉ Ioc (-(1/4 : ℝ)) (1/4) from fun h => (not_le_of_gt hx.1) h.2)]
    simp [f,tangentialSourceStep,hp]
    norm_num
  obtain ⟨hi,he⟩ := halfIntegral_fold f (fun _ => 1) (fun _ => 4096/4097)
    intervalIntegrable_const intervalIntegrable_const h₁ h₂
  have h : ∀ᵐ x ∂(volume : Measure ℝ), f (-x) = f x := by
    filter_upwards [tangentialProfile_reflect_ae] with x hx
    unfold f tangentialSourceStep
    rw [hx]
  change (∫ x, f x ∂cellMeasure) = _
  rw [cellIntegral_even f h hi,he,intervalIntegral.integral_const,intervalIntegral.integral_const]
  norm_num

private theorem modeVector_orthonormal : Orthonormal ℝ modeVector := by
  rw [orthonormal_iff_ite]
  intro n m
  unfold modeVector
  rw [weightedLine_inner,tangentialOdd_weightedGram]

private theorem modeVector_inner_mismatch (n : ℕ) :
    ⟪modeVector n,mismatchVector⟫_ℝ = tangentialMismatchCoeff n := by
  unfold modeVector mismatchVector
  rw [weightedLine_inner]
  let f := fun x => tangentialProfile x*(tangentialOddField n).value x*tangentialSourceStep x
  let A := 2*Real.sqrt (4097/8193)
  let g := fun x => A*Real.cos (quarterFrequency n*x)
  let h := fun x => (4096/4097 : ℝ)*A*Real.cos (quarterFrequency n*x)
  have gh : Continuous g := by unfold g; fun_prop
  have hh : Continuous (fun x : ℝ => h (1/2-x)) := by unfold h; fun_prop
  have h₁ : EqOn f g (uIoc 0 (1/4)) := by
    intro x hx
    rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1/4)] at hx
    have hp : tangentialProfile x = 1 := by
      unfold tangentialProfile
      rw [ite_eq_left (show x ∈ Ioc (-(1/4 : ℝ)) (1/4) from ⟨by linarith only [hx.1],hx.2⟩)]
    unfold f g tangentialSourceStep
    rw [hp,ite_eq_left rfl,tangentialOddField_value_pos n x hx.1.le,
      oddTangentialMode,ite_eq_left hx.2]
    simp [A,quarterFrequency]
  have h₂ : EqOn f (fun x => h (1/2-x)) (uIoc (1/4) (1/2)) := by
    intro x hx
    rw [uIoc_of_le (by norm_num : (1/4 : ℝ) ≤ 1/2)] at hx
    have hp : tangentialProfile x = 4097/4096 := by
      unfold tangentialProfile
      rw [ite_eq_right (show x ∉ Ioc (-(1/4 : ℝ)) (1/4) from fun h => (not_le_of_gt hx.1) h.2)]
    unfold f tangentialSourceStep h
    rw [hp,ite_eq_right (by norm_num),
      tangentialOddField_value_pos n x (by linarith only [hx.1]),oddTangentialMode,ite_eq_right (not_le_of_gt hx.1)]
    unfold A quarterFrequency
    ring
  obtain ⟨hi,he⟩ := halfIntegral_fold f g h (gh.intervalIntegrable _ _) (hh.intervalIntegrable _ _) h₁ h₂
  have heven : ∀ᵐ x ∂(volume : Measure ℝ), f (-x) = f x := by
    filter_upwards [tangentialProfile_reflect_ae] with x hx
    unfold f tangentialSourceStep
    rw [hx,tangentialOddField_even]
  change (∫ x, f x ∂cellMeasure) = _
  rw [cellIntegral_even f heven hi,he]
  unfold g h
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,quarter_cos_mean]
  unfold tangentialMismatchCoeff A
  ring

private theorem projection_residual_sq (N : ℕ) :
    ‖mismatchVector - ∑ n ∈ Finset.range N, tangentialMismatchCoeff n • modeVector n‖^2 =
      8193/8194 - ∑ n ∈ Finset.range N, tangentialMismatchCoeff n^2 := by
  let s := Finset.range N
  let c := tangentialMismatchCoeff
  let P := ∑ n ∈ s, c n • modeVector n
  let Q := ∑ n ∈ s, c n^2
  have hPair : ⟪mismatchVector,P⟫_ℝ = Q := by
    rw [real_inner_comm]
    change ⟪∑ n ∈ s, c n • modeVector n,mismatchVector⟫_ℝ = _
    rw [sum_inner]
    apply Finset.sum_congr rfl
    intro n hn
    rw [real_inner_smul_left,modeVector_inner_mismatch,pow_two]
  have hSelf : ‖P‖^2 = Q := by
    rw [← real_inner_self_eq_norm_sq]
    change ⟪∑ n ∈ s, c n • modeVector n,P⟫_ℝ = _
    rw [sum_inner]
    apply Finset.sum_congr rfl
    intro n hn
    rw [real_inner_smul_left,modeVector_orthonormal.inner_right_sum c hn,pow_two]
  change ‖mismatchVector-P‖^2 = 8193/8194-Q
  rw [norm_sub_sq_real,hPair,hSelf,mismatchVector_norm_sq]
  ring

/-- The actual coefficient of the odd step expansion, at truncation N. -/
@[expose] public noncomputable def tangentialMismatchApprox (N : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.range N, tangentialMismatchCoeff n*(tangentialOddField n).value x

/-- The squared weighted source residual tends to zero, by orthogonality
and the exact odd reciprocal-square sum. -/
public theorem tangentialMismatchApprox_converges :
    Tendsto (fun N : ℕ => ∫ x, tangentialProfile x*(tangentialSourceStep x-tangentialMismatchApprox N x)^2 ∂cellMeasure)
      atTop (𝓝 0) := by
  have hLim := tendsto_const_nhds (x := (8193/8194 : ℝ)) |>.sub
    tangentialMismatchCoeff_hasSum.tendsto_sum_nat
  rw [sub_self] at hLim
  convert hLim using 1
  funext N
  rw [← projection_residual_sq]
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  symm
  apply integral_congr_ae
  have hM : mismatchVector =ᵐ[cellMeasure] fun x =>
      Real.sqrt (tangentialProfile x)*tangentialSourceStep x :=
    weightedLine_ae _ tangentialSourceStep_memLp
  have hV : ∀ n ∈ Finset.range N, modeVector n =ᵐ[cellMeasure] fun x =>
      Real.sqrt (tangentialProfile x)*(tangentialOddField n).value x :=
    fun n _ => weightedLine_ae _ (tangentialOddField n).valueL2
  let w := ∑ n ∈ Finset.range N, tangentialMismatchCoeff n • modeVector n
  have hw : w =ᵐ[cellMeasure] fun x => Real.sqrt (tangentialProfile x)*tangentialMismatchApprox N x := by
    unfold w
    filter_upwards [Lp.coeFn_fun_finsetSum (Finset.range N) (fun n => tangentialMismatchCoeff n • modeVector n),
      (Finset.range N).eventually_all.mpr (fun n hn => hV n hn),
      (Finset.range N).eventually_all.mpr (fun n _ => Lp.coeFn_smul (tangentialMismatchCoeff n) (modeVector n))]
      with x hx h₁ h₂
    rw [hx]
    simp only [tangentialMismatchApprox,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    rw [h₂ n hn,Pi.smul_apply,h₁ n hn,smul_eq_mul]
    ring
  filter_upwards [hM,hw,Lp.coeFn_sub mismatchVector w] with x h₁ h₂ h₃
  rw [show (mismatchVector-w) x = _ from h₃,Pi.sub_apply,h₁,h₂,Real.inner_apply]
  rw [← mul_sub,← pow_two,mul_pow,Real.sq_sqrt ((by norm_num : (0 : ℝ) ≤ 1).trans (p_bounds x).1)]

end QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification
