module

public import QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification.BlochSeparatedEnergy
public import QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification.BlochSourceApproximation
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

# The physical source norm is the canonical modal energy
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

private theorem tangent_bounds (x : ℝ) : 1 ≤ tangentialProfile x ∧ tangentialProfile x ≤ 2 := by
  unfold tangentialProfile
  split <;> norm_num

private noncomputable def mismatchResidual (N : ℕ) (x : ℝ) : ℝ :=
  tangentialSourceStep x-tangentialMismatchApprox N x

private theorem mismatchResidual_memLp (N : ℕ) : MemLp (mismatchResidual N) 2 cellMeasure :=
  tangentialSourceStep_memLp.sub
    (memLp_finsetSum _ fun n _ => (tangentialOddField n).valueL2.const_mul _)

private noncomputable def residualLoad {M : ℕ} (label : Option (Fin M)) (N : ℕ) (p : ℝ × ℝ) : ℝ :=
  normalMismatchSource label p.1*(tangentialProfile p.2*mismatchResidual N p.2)

private theorem residualLoad_memLp {M : ℕ} (label : Option (Fin M)) (N : ℕ) :
    MemLp (residualLoad label N) 2 cellProduct :=
  product_memLp (normalMismatch_memLp label) (tangentialProfile_memLp_top.mul (r := 2) (mismatchResidual_memLp N))

private noncomputable def residualLoadLp {M : ℕ} (label : Option (Fin M)) (N : ℕ) : CellL2 :=
  ((residualLoad_memLp label N).continuousLinearMap_comp Complex.ofRealCLM).toLp
    (fun p => (residualLoad label N p : ℂ))

private theorem residualLoadLp_ae {M : ℕ} (label : Option (Fin M)) (N : ℕ) :
    residualLoadLp label N =ᵐ[cellProduct] fun p => (residualLoad label N p : ℂ) :=
  ((residualLoad_memLp label N).continuousLinearMap_comp Complex.ofRealCLM).coeFn_toLp

private theorem weightedResidual_integrable (N : ℕ) :
    Integrable (fun x => tangentialProfile x*(mismatchResidual N x)^2) cellMeasure := by
  have h := (tangentialProfile_memLp_top.mul (r := 2) (mismatchResidual_memLp N)).integrable_mul
    (mismatchResidual_memLp N)
  change Integrable (fun x => (tangentialProfile x*mismatchResidual N x)*mismatchResidual N x) cellMeasure at h
  simpa only [pow_two,mul_assoc] using h

private theorem residualLoadLp_sq_tendsto {M : ℕ} (label : Option (Fin M)) :
    Tendsto (fun N => ‖residualLoadLp label N‖^2) atTop (𝓝 0) := by
  let C := ∫ y, normalMismatchSource label y^2 ∂cellMeasure
  have hC : 0 ≤ C := integral_nonneg fun _ => sq_nonneg _
  have h (N : ℕ) : ‖residualLoadLp label N‖^2 ≤ 2*C*
      ∫ x, tangentialProfile x*(mismatchResidual N x)^2 ∂cellMeasure := by
    have he : (fun p => ‖residualLoadLp label N p‖^2) =ᵐ[cellProduct]
        fun p => ‖(residualLoad label N p : ℂ)‖^2 := by
      filter_upwards [residualLoadLp_ae label N] with p hp
      rw [hp]
    rw [cellL2_norm_sq,integral_congr_ae he]
    simp_rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,residualLoad,mul_pow]
    change (∫ p, normalMismatchSource label p.1^2*(tangentialProfile p.2^2*mismatchResidual N p.2^2)
      ∂(cellMeasure.prod cellMeasure)) ≤ _
    rw [integral_prod_mul (fun y => normalMismatchSource label y^2)
      (fun x => tangentialProfile x^2*mismatchResidual N x^2),mul_comm (2 : ℝ) C,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hC
    rw [← integral_const_mul]
    have hInt :
        Integrable (fun x => tangentialProfile x^2*mismatchResidual N x^2) cellMeasure := by
      simpa only [Pi.mul_apply,mul_pow,Real.norm_eq_abs,sq_abs] using
        (tangentialProfile_memLp_top.mul (r := 2) (mismatchResidual_memLp N)).integrable_norm_pow
          (by decide : (2 : ℕ) ≠ 0)
    apply integral_mono hInt ((weightedResidual_integrable N).const_mul 2)
    intro x
    have hp := tangent_bounds x
    have he := mul_le_mul_of_nonneg_left hp.2 (by linarith only [hp.1])
    nlinarith only [mul_le_mul_of_nonneg_right he (sq_nonneg (mismatchResidual N x))]
  have hlim := tendsto_const_nhds (x := 2*C) |>.mul tangentialMismatchApprox_converges
  rw [mul_zero] at hlim
  exact squeeze_zero (fun _ => sq_nonneg _) h hlim

private theorem residualLoadLp_tendsto {M : ℕ} (label : Option (Fin M)) :
    Tendsto (residualLoadLp label) atTop (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
  have h := Real.continuous_sqrt.continuousAt.tendsto.comp (residualLoadLp_sq_tendsto label)
  have he : Real.sqrt ∘ (fun N => ‖residualLoadLp label N‖^2) =
      fun N => ‖residualLoadLp label N‖ := funext fun N => Real.sqrt_sq (norm_nonneg (residualLoadLp label N))
  rwa [he,Real.sqrt_zero] at h

private noncomputable def gradientPartial {M : ℕ} (label : Option (Fin M)) (N : ℕ) :
    PhysicalEnergy label :=
  separatedCellGradient label 0 + ∑ n ∈ Finset.range N, separatedCellGradient label (n+1)

private theorem physicalSource_residual_eq {M : ℕ} (label : Option (Fin M)) (N : ℕ) (p : ℝ × ℝ) :
    materialGaugeSource label p -
      (separatedCellLoad label 0 p + ∑ n ∈ Finset.range N, separatedCellLoad label (n+1) p) =
      residualLoad label N p := by
  have hd : tangentialProfile p.2 ≠ 0 := by have h := (tangent_bounds p.2).1; linarith
  have he := (div_eq_iff hd).1 (gaugedSource_split label p.1 p.2)
  change materialGaugeSource label p =
      (tangentialConstantMode*normalZeroSource label p.1+
        normalMismatchSource label p.1*tangentialSourceStep p.2)*tangentialProfile p.2 at he
  rw [he]
  simp only [residualLoad,mismatchResidual,tangentialMismatchApprox,separatedCellLoad,mul_sub]
  have hsum :
      (∑ n ∈ Finset.range N, tangentialProfile p.2*(tangentialOddField n).value p.2*
        (normalMismatchSource label p.1*tangentialMismatchCoeff n)) =
        normalMismatchSource label p.1*(tangentialProfile p.2*
          ∑ n ∈ Finset.range N, tangentialMismatchCoeff n*(tangentialOddField n).value p.2) := by
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    ring
  rw [hsum]
  ring

private theorem gradientResidual_eq {M : ℕ} (label : Option (Fin M)) (N : ℕ) :
    physicalSchurSource label-gradientPartial label N =
      (physicalMassMapReal label).adjoint (residualLoadLp label N) := by
  apply (physicalEnergyEmbed_dense label).eq_of_inner_left ℝ
  intro w
  have ha : ⟪(physicalMassMapReal label).adjoint (residualLoadLp label N),physicalEnergyEmbed label w⟫_ℝ =
      ⟪residualLoadLp label N,physicalMassMap label (physicalEnergyEmbed label w)⟫_ℝ :=
    ContinuousLinearMap.adjoint_inner_left (physicalMassMapReal label)
      (physicalEnergyEmbed label w) (residualLoadLp label N)
  rw [ha,physicalMassMap_embed,cellL2_real_inner]
  have hR :
      (∫ p, ⟪residualLoadLp label N p,cellValueLp w.val p⟫_ℝ ∂cellProduct) =
        ∫ p, residualLoad label N p*(w.val.val.1 p).re ∂cellProduct := by
    apply integral_congr_ae
    filter_upwards [residualLoadLp_ae label N,cellValueLp_ae w.val] with p h₁ h₂
    rw [h₁,h₂]
    simp [Complex.inner,Complex.mul_re,mul_comm]
  rw [hR,gradientPartial,inner_sub_left,physicalSchurSource_embed_pairing,inner_add_left,sum_inner]
  simp_rw [separatedCellGradient_pairing]
  let W := fun p => (w.val.val.1 p).re
  have hW : MemLp W 2 cellProduct := w.val.data.valueL2.continuousLinearMap_comp Complex.reCLM
  let f := fun j p => separatedCellLoad label j p*W p
  have hf (j : ℕ) : Integrable (f j) cellProduct := (separatedCellLoad_memLp label j).integrable_mul hW
  have hSum := integrable_finsetSum (Finset.range N) (fun n _ => hf (n+1))
  have hFin : Integrable (fun p => f 0 p+∑ n ∈ Finset.range N, f (n+1) p) cellProduct :=
    (hf 0).add hSum
  have hInt :
      Integrable (fun p => materialGaugeSource label p*W p) cellProduct := by
    have h := ((residualLoad_memLp label N).integrable_mul hW).add hFin
    refine h.congr (ae_of_all _ fun p => ?_)
    have he := physicalSource_residual_eq label N p
    change residualLoad label N p*W p+(f 0 p+∑ n ∈ Finset.range N, f (n+1) p) = _
    rw [← he]
    simp only [f,← Finset.sum_mul]
    ring
  rw [← integral_finsetSum _ (fun n _ => hf (n+1)),← integral_add (hf 0) hSum,← integral_sub hInt hFin]
  apply integral_congr_ae
  exact ae_of_all _ fun p => by
    change materialGaugeSource label p*W p-(f 0 p+∑ n ∈ Finset.range N, f (n+1) p) =
      residualLoad label N p*W p
    rw [← physicalSource_residual_eq label N p]
    simp only [f,← Finset.sum_mul]
    ring

private theorem gradientPartial_tendsto {M : ℕ} (label : Option (Fin M)) :
    Tendsto (gradientPartial label) atTop (𝓝 (physicalSchurSource label)) := by
  have h := (physicalMassMapReal label).adjoint.continuous.continuousAt.tendsto.comp
    (residualLoadLp_tendsto label)
  have hAdj : Tendsto (fun N => (physicalMassMapReal label).adjoint (residualLoadLp label N)) atTop
      (𝓝 ((physicalMassMapReal label).adjoint 0)) := h
  rw [map_zero] at hAdj
  have hr : Tendsto (fun N => physicalSchurSource label-gradientPartial label N) atTop (𝓝 0) := by
    convert hAdj using 1
    funext N
    exact gradientResidual_eq label N
  simpa only [sub_zero,sub_sub_cancel] using
    (tendsto_const_nhds (x := physicalSchurSource label)).sub hr

private theorem gradientPartial_energy {M : ℕ} (label : Option (Fin M)) (N : ℕ) :
    ‖gradientPartial label N‖^2 =
      zeroModeEnergy label + ∑ n ∈ Finset.range N, normalModeVariational label (2*n+1) := by
  induction N with
  | zero => simpa only [gradientPartial,Finset.range_zero,Finset.sum_empty,add_zero] using
      separatedCellGradient_energy label 0
  | succ N ih =>
    have he : gradientPartial label (N+1) =
        gradientPartial label N + separatedCellGradient label (N+1) := by
      simp only [gradientPartial,Finset.sum_range_succ,add_assoc]
    have hz : ⟪gradientPartial label N,separatedCellGradient label (N+1)⟫_ℝ = 0 := by
      rw [gradientPartial,inner_add_left,sum_inner,separatedCellGradient_orthogonal label (by omega : 0 ≠ N+1),zero_add]
      apply Finset.sum_eq_zero
      intro n hn
      exact separatedCellGradient_orthogonal label (by have hh := Finset.mem_range.mp hn; omega)
    rw [he,norm_add_sq_real,ih,separatedCellGradient_energy label (N+1),hz,mul_zero,add_zero,
      Finset.sum_range_succ,add_assoc]

private theorem evenMode_zero {M : ℕ} (label : Option (Fin M)) (n : ℕ) (hn : 0 < 2*n) :
    normalModeVariational label (2*n) = 0 := by
  rw [normalModeVariational_eq_weak label _ _ (actualNormalField_weak label _ hn)]
  have he : modeKappa (2*n)/4 = (n : ℝ)*Real.pi := by
    unfold modeKappa
    push_cast
    ring
  simp [normalModeRhs,modeEnergy,modeSource,modeAlpha,modeBeta,modeFactor,he,Real.sin_nat_mul_pi]

/-- The source of the physical Hilbert Schur block has the full actual
separated energy. Odd modes contribute their variational suprema and
the even positive modes vanish by their exact tangential coefficient. -/
public theorem physicalSchurSource_energy {M : ℕ} (label : Option (Fin M)) :
    ⟪physicalSchurSource label,physicalSchurSource label⟫_ℝ = materialModalEnergy label := by
  let f := fun j : ℕ => if 0 < j then normalModeVariational label j else 0
  have hs : Summable f := (actualPhysicalModeFamily M).positiveEnergy_summable label |>.congr
    (fun j => (actualPhysicalModeFamily M).positiveEnergy_eq_variational label j)
  have he (n : ℕ) : f (2*n) = 0 := by
    unfold f
    split
    · exact evenMode_zero label n ‹_›
    · rfl
  have ho (n : ℕ) : f (2*n+1) = normalModeVariational label (2*n+1) := by
    unfold f
    rw [ite_eq_left (by omega)]
  have hEven : Summable (fun n : ℕ => f (2*n)) := hs.comp_injective (fun a b hh => by
    change 2*a = 2*b at hh
    omega)
  have hOdd : Summable (fun n : ℕ => f (2*n+1)) := hs.comp_injective (fun a b hh => by
    change 2*a+1 = 2*b+1 at hh
    omega)
  have hSplit := tsum_even_add_odd hEven hOdd
  simp_rw [he,ho,tsum_zero,zero_add] at hSplit
  have hLim := tendsto_const_nhds (x := zeroModeEnergy label) |>.add hOdd.hasSum.tendsto_sum_nat
  have hEnergy : zeroModeEnergy label+(∑' j, f j) = materialModalEnergy label := rfl
  simp_rw [ho,hSplit,hEnergy] at hLim
  have hNorm := (gradientPartial_tendsto label).norm.pow 2
  simp_rw [gradientPartial_energy] at hNorm
  exact (real_inner_self_eq_norm_sq _).trans (tendsto_nhds_unique hNorm hLim)

end QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification
