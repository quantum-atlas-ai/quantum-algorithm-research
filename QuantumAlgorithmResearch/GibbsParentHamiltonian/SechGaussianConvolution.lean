module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.SechConvolutionBounds
public import QuantumAlgorithmResearch.GibbsParentHamiltonian.GeneralDllDampedKernel

@[expose] public section

/-!
# Actual sech--Gaussian convolution and exact comparison constants

The original half-mass sech density is convolved with the actual CKG Gaussian
probability measure of variance beta^2/8. Exact Gaussian moments, reflection,
and the paired-density inequalities give an upper factor exp(pi^2/4) and a
positive lower factor alpha >= exp(-pi^2/4). No density comparison or moment
is assumed. The reciprocal-moment bound follows by integrating one elementary
nonnegative square, without an external Holder inequality premise.
-/

open MeasureTheory ProbabilityTheory
namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

theorem ckgPhaseMeasure_map_neg (β : ℝ) :
    (ckgPhaseMeasure β).map (fun s => -s) = ckgPhaseMeasure β := by
  unfold ckgPhaseMeasure
  rw [gaussianReal_map_neg, neg_zero]

theorem integral_comp_neg_ckgPhaseMeasure (β : ℝ) (f : ℝ → ℝ) :
    ∫ s, f (-s) ∂ckgPhaseMeasure β = ∫ s, f s ∂ckgPhaseMeasure β := by
  have h := integral_map_equiv (MeasurableEquiv.neg ℝ) f (μ := ckgPhaseMeasure β)
  change (∫ y : ℝ, f y ∂(ckgPhaseMeasure β).map (fun s => -s)) =
    ∫ x, f (-x) ∂ckgPhaseMeasure β at h
  rw [ckgPhaseMeasure_map_neg] at h
  exact h.symm

theorem integrable_exp_mul_ckgPhaseMeasure (β c : ℝ) :
    Integrable (fun s => Real.exp (c*s)) (ckgPhaseMeasure β) :=
  integrable_exp_mul_gaussianReal c

theorem integral_exp_mul_ckgPhaseMeasure (β c : ℝ) :
    ∫ s, Real.exp (c*s) ∂ckgPhaseMeasure β = Real.exp (c^2*β^2/16) := by
  have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := NNReal.mk (β^2/8) (by positivity))) c
  change (∫ s, Real.exp (c*s) ∂ckgPhaseMeasure β) = _ at h
  calc
    _ = Real.exp (0*c+(β^2/8)*c^2/2) := h
    _ = _ := by congr 1; ring

theorem integrable_cosh_ckgPhaseMeasure (β : ℝ) :
    Integrable (fun s => Real.cosh (2*Real.pi*s/β)) (ckgPhaseMeasure β) := by
  have h1 := integrable_exp_mul_ckgPhaseMeasure β (2*Real.pi/β)
  have h2 := integrable_exp_mul_ckgPhaseMeasure β (-(2*Real.pi/β))
  convert (h1.add h2).div_const 2 using 1
  funext s
  rw [Real.cosh_eq]
  congr 2 <;> congr 1 <;> ring

theorem integral_cosh_ckgPhaseMeasure {β : ℝ} (hβ : 0 < β) :
    ∫ s, Real.cosh (2*Real.pi*s/β) ∂ckgPhaseMeasure β =
      Real.exp (Real.pi^2/4) := by
  have heq : (fun s : ℝ => Real.cosh (2*Real.pi*s/β)) =
      fun s => (Real.exp ((2*Real.pi/β)*s) + Real.exp ((-(2*Real.pi/β))*s))/2 := by
    funext s; rw [Real.cosh_eq]; congr 2 <;> congr 1 <;> ring
  rw [heq, integral_div, integral_add (integrable_exp_mul_ckgPhaseMeasure β _)
    (integrable_exp_mul_ckgPhaseMeasure β _), integral_exp_mul_ckgPhaseMeasure,
    integral_exp_mul_ckgPhaseMeasure]
  have he1 : (2*Real.pi/β)^2*β^2/16 = Real.pi^2/4 := by field_simp; ring
  have he2 : (-(2*Real.pi/β))^2*β^2/16 = Real.pi^2/4 := by rw [neg_sq]; exact he1
  rw [he1,he2]; ring

noncomputable def sechConvAlpha (β : ℝ) : ℝ :=
  ∫ s, 1/Real.cosh (2*Real.pi*s/β) ∂ckgPhaseMeasure β

theorem integrable_sech_ckgPhaseMeasure (β : ℝ) :
    Integrable (fun s => 1/Real.cosh (2*Real.pi*s/β)) (ckgPhaseMeasure β) := by
  apply Integrable.of_bound (C := 1)
  · have hc : Continuous (fun s : ℝ => 1/Real.cosh (2*Real.pi*s/β)) :=
      continuous_const.div (by fun_prop) (fun s => ne_of_gt (Real.cosh_pos _))
    exact hc.aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun s => by
      rw [Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr (Real.cosh_pos _))]
      exact (div_le_one (Real.cosh_pos _)).mpr (Real.one_le_cosh _)

theorem sechConvAlpha_ge_exp_neg {β : ℝ} (hβ : 0 < β) :
    Real.exp (-(Real.pi^2/4)) ≤ sechConvAlpha β := by
  let M := Real.exp (Real.pi^2/4)
  have hM : 0 < M := Real.exp_pos _
  have hp (s : ℝ) : 2*M ≤ Real.cosh (2*Real.pi*s/β) +
      M^2*(1/Real.cosh (2*Real.pi*s/β)) := by
    have hc := Real.cosh_pos (2*Real.pi*s/β)
    apply (le_of_mul_le_mul_right ?_ hc)
    field_simp
    nlinarith [sq_nonneg (Real.cosh (2*Real.pi*s/β)-M)]
  have hi := integral_mono (integrable_const (2*M) : Integrable (fun _ : ℝ => 2*M) (ckgPhaseMeasure β))
    ((integrable_cosh_ckgPhaseMeasure β).add ((integrable_sech_ckgPhaseMeasure β).const_mul (M^2))) hp
  simp only [Pi.add_apply] at hi
  rw [integral_add (integrable_cosh_ckgPhaseMeasure β)
    ((integrable_sech_ckgPhaseMeasure β).const_mul (M^2)), integral_const_mul (M^2),
    integral_cosh_ckgPhaseMeasure hβ] at hi
  simp only [integral_const] at hi
  simp at hi
  have hi' : 2*M ≤ M+M^2*sechConvAlpha β := by
    simpa only [sechConvAlpha, one_div, M] using hi
  have hprod : 1 ≤ M*sechConvAlpha β := by nlinarith [hi']
  rw [Real.exp_neg]
  change M⁻¹ ≤ sechConvAlpha β
  simpa only [one_div] using (div_le_iff₀ hM).mpr (show 1 ≤ sechConvAlpha β*M by simpa only [mul_comm] using hprod)

theorem sechConvAlpha_pos {β : ℝ} (hβ : 0 < β) : 0 < sechConvAlpha β :=
  lt_of_lt_of_le (Real.exp_pos _) (sechConvAlpha_ge_exp_neg hβ)

noncomputable def sechGaussianConvolution (β t : ℝ) : ℝ :=
  ∫ s, sechTimeDensity β (t-s) ∂ckgPhaseMeasure β

theorem integrable_sechTimeDensity_sub {β : ℝ} (hβ : 0 < β) (t : ℝ) :
    Integrable (fun s => sechTimeDensity β (t-s)) (ckgPhaseMeasure β) := by
  apply Integrable.of_bound (C := 1/β)
  · exact ((sechTimeDensity_continuous hβ).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun s => by
      rw [Real.norm_eq_abs, abs_of_pos (sechTimeDensity_pos hβ _)]
      unfold sechTimeDensity
      apply one_div_le_one_div_of_le hβ
      nlinarith [Real.one_le_cosh (2*Real.pi*(t-s)/β)]

theorem integral_sechTimeDensity_sub_eq_pair {β : ℝ} (hβ : 0 < β) (t : ℝ) :
    sechGaussianConvolution β t = ∫ s,
      (sechTimeDensity β (t-s)+sechTimeDensity β (t+s))/2 ∂ckgPhaseMeasure β := by
  have hplus : Integrable (fun s => sechTimeDensity β (t+s)) (ckgPhaseMeasure β) := by
    apply Integrable.of_bound (C := 1/β)
    · exact ((sechTimeDensity_continuous hβ).comp (continuous_const.add continuous_id)).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun s => by
        rw [Real.norm_eq_abs, abs_of_pos (sechTimeDensity_pos hβ _)]
        unfold sechTimeDensity
        apply one_div_le_one_div_of_le hβ
        nlinarith [Real.one_le_cosh (2*Real.pi*(t+s)/β)]
  have hs := integral_comp_neg_ckgPhaseMeasure β (fun s => sechTimeDensity β (t-s))
  simp only [sub_neg_eq_add] at hs
  rw [integral_div, integral_add (integrable_sechTimeDensity_sub hβ t) hplus, hs]
  unfold sechGaussianConvolution; ring

theorem integrable_pairedSech_ckgPhaseMeasure {β : ℝ} (hβ : 0 < β) (t : ℝ) :
    Integrable (fun s => (sechTimeDensity β (t-s)+sechTimeDensity β (t+s))/2)
      (ckgPhaseMeasure β) := by
  apply Integrable.of_bound (C := 1/β)
  · have hc : Continuous (fun s : ℝ => (sechTimeDensity β (t-s)+sechTimeDensity β (t+s))/2) := by
      exact (((sechTimeDensity_continuous hβ).comp (continuous_const.sub continuous_id)).add
        ((sechTimeDensity_continuous hβ).comp (continuous_const.add continuous_id))).div_const 2
    exact hc.aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun s => by
      rw [Real.norm_eq_abs, abs_of_pos (sechTimeDensity_pair_pos hβ t s)]
      have h1 := Real.one_le_cosh (2*Real.pi*(t-s)/β)
      have h2 := Real.one_le_cosh (2*Real.pi*(t+s)/β)
      have hb1 : sechTimeDensity β (t-s) ≤ 1/β := by unfold sechTimeDensity; apply one_div_le_one_div_of_le hβ; nlinarith
      have hb2 : sechTimeDensity β (t+s) ≤ 1/β := by unfold sechTimeDensity; apply one_div_le_one_div_of_le hβ; nlinarith
      linarith

theorem sechGaussianConvolution_le {β : ℝ} (hβ : 0 < β) (t : ℝ) :
    sechGaussianConvolution β t ≤ Real.exp (Real.pi^2/4)*sechTimeDensity β t := by
  rw [integral_sechTimeDensity_sub_eq_pair hβ]
  have hp := integrable_pairedSech_ckgPhaseMeasure hβ t
  have hi := integral_mono hp ((integrable_cosh_ckgPhaseMeasure β).const_mul (sechTimeDensity β t))
    (fun s => sechTimeDensity_pair_le hβ t s)
  rw [integral_const_mul, integral_cosh_ckgPhaseMeasure hβ] at hi
  simpa only [mul_comm] using hi

theorem sechConvAlpha_mul_le_sechGaussianConvolution {β : ℝ} (hβ : 0 < β) (t : ℝ) :
    sechConvAlpha β * sechTimeDensity β t ≤ sechGaussianConvolution β t := by
  rw [integral_sechTimeDensity_sub_eq_pair hβ]
  have hi := integral_mono
    ((integrable_sech_ckgPhaseMeasure β).const_mul (sechTimeDensity β t))
    (integrable_pairedSech_ckgPhaseMeasure hβ t)
    (fun s => sech_le_sechTimeDensity_pair hβ t s)
  rw [integral_const_mul] at hi
  simpa only [sechConvAlpha, mul_comm] using hi

theorem exp_neg_mul_sechTimeDensity_le_convolution {β : ℝ} (hβ : 0 < β) (t : ℝ) :
    Real.exp (-(Real.pi^2/4))*sechTimeDensity β t ≤ sechGaussianConvolution β t := by
  exact (mul_le_mul_of_nonneg_right (sechConvAlpha_ge_exp_neg hβ)
    (sechTimeDensity_pos hβ t).le).trans (sechConvAlpha_mul_le_sechGaussianConvolution hβ t)

end QuantumAlgorithmResearch.GibbsParentHamiltonian
