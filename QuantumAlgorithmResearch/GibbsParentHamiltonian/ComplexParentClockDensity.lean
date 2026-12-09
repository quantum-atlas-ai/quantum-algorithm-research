import QuantumAlgorithmResearch.GibbsParentHamiltonian.PhysicalCentroidMomentBudget
import QuantumAlgorithmResearch.GibbsParentHamiltonian.EntirePhysicalClockEnergy
import QuantumAlgorithmResearch.GibbsParentHamiltonian.UniversalClockCutoff
import QuantumAlgorithmResearch.GibbsParentHamiltonian.VarianceClockMomentBudget
import QuantumAlgorithmResearch.GibbsParentHamiltonian.OneAtomGaussianComparison
import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli

open MeasureTheory ProbabilityTheory Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open scoped BigOperators ENNReal
namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

noncomputable def unitComplexGaussian (z : ℂ) : ℂ :=
  (phasePDF 1 0:ℂ)*Complex.exp (-4*z^2)

/-- Extension by convolution with the entire Gaussian; sech itself is
only ever evaluated at real arguments. -/
noncomputable def complexParentClockDensity (z : ℂ) : ℂ :=
  ∫ s : ℝ, unitComplexGaussian (z-(s:ℂ)) ∂normalizedPhysicalSechLaw 1

private theorem phasePDF_unit (u : ℝ) :
    phasePDF 1 u = phasePDF 1 0 * Real.exp (-4*u^2) := by
  unfold phasePDF gaussianPDFReal
  simp only [sub_zero,zero_pow (by decide : 2≠0),neg_zero,zero_div,Real.exp_zero,mul_one]
  congr 2
  change -(u^2)/(2*((1:ℝ)^2/8)) = -4*u^2
  ring

private theorem unitComplexGaussian_norm (u y : ℝ) :
    ‖unitComplexGaussian ((u:ℂ)+(y:ℂ)*Complex.I)‖ = Real.exp (4*y^2)*phasePDF 1 u := by
  simp only [unitComplexGaussian,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (phasePDF_pos (by norm_num : (0:ℝ)<1) 0),Complex.norm_exp]
  rw [phasePDF_unit u]
  have he : (-4*((u:ℂ)+(y:ℂ)*Complex.I)^2).re = 4*y^2-4*u^2 := by
    simp [pow_two,Complex.mul_re,Complex.mul_im]; ring
  rw [he,sub_eq_add_neg,Real.exp_add]
  ring

private theorem unit_density_reverse_convolution (u : ℝ) :
    (∫ s : ℝ, phasePDF 1 (u-s) ∂normalizedPhysicalSechLaw 1) = unitParentClockDensity u := by
  rw [integral_normalizedPhysicalSechLaw (by norm_num)]
  unfold unitParentClockDensity sechGaussianConvolution
  change _ = 2*(∫ s, sechTimeDensity 1 (u-s) ∂gaussianReal 0 (NNReal.mk ((1:ℝ)^2/8) (by norm_num)))
  have hv : (NNReal.mk ((1:ℝ)^2/8) (by norm_num)) ≠ 0 := by
    intro h
    have hh := congrArg NNReal.toReal h
    change (1:ℝ)^2/8 = 0 at hh
    norm_num at hh
  rw [integral_gaussianReal_eq_integral_smul hv,←integral_const_mul]
  have h := integral_sub_left_eq_self (fun s : ℝ => 2*sechTimeDensity 1 s*phasePDF 1 (u-s)) volume u
  rw [←h]
  apply integral_congr_ae
  exact ae_of_all _ fun s => by simp only [sub_sub_cancel,smul_eq_mul,phasePDF]; ring

/-- Literal real normalization, including the normalized sech mass. -/
theorem complexParentClockDensity_real (u : ℝ) :
    complexParentClockDensity (u:ℂ) = (unitParentClockDensity u : ℂ) := by
  rw [←unit_density_reverse_convolution,←integral_complex_ofReal]
  unfold complexParentClockDensity
  apply integral_congr_ae
  apply ae_of_all
  intro s
  change unitComplexGaussian ((u:ℂ)-s) = (phasePDF 1 (u-s):ℂ)
  rw [phasePDF_unit,unitComplexGaussian]; push_cast; rfl

theorem complexParentClockDensity_norm_le (u y : ℝ) :
    ‖complexParentClockDensity ((u:ℂ)+(y:ℂ)*Complex.I)‖ ≤ Real.exp (4*y^2)*unitParentClockDensity u := by
  unfold complexParentClockDensity
  apply (norm_integral_le_integral_norm _).trans_eq
  simp_rw [show ∀ s : ℝ, (u:ℂ)+(y:ℂ)*Complex.I-s = ((u-s:ℝ):ℂ)+(y:ℂ)*Complex.I by
    intro s; push_cast; ring,unitComplexGaussian_norm]
  rw [integral_const_mul,unit_density_reverse_convolution]

theorem complexParentClockDensity_measurable : StronglyMeasurable complexParentClockDensity := by
  letI := normalizedPhysicalSechLaw_probability (by norm_num : (0:ℝ)<1)
  have hc : Continuous (fun p : ℂ × ℝ => unitComplexGaussian (p.1-(p.2:ℂ))) := by
    unfold unitComplexGaussian; fun_prop
  exact hc.stronglyMeasurable.integral_prod_right'

#print axioms complexParentClockDensity_norm_le
private theorem density_integrable_mul {f : ℝ → ℝ} (h : Integrable f (physicalConvolvedTimeLaw 1)) :
    Integrable (fun t => unitParentClockDensity t*f t) := by
  rw [physicalConvolvedTimeLaw_one_eq_withDensity] at h
  change Integrable f (volume.withDensity (fun t => ENNReal.ofReal (unitParentClockDensity t))) at h
  rw [integrable_withDensity_iff_integrable_smul' unitParentClockDensity_continuous.measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at h
  simpa only [ENNReal.toReal_ofReal (unitParentClockDensity_nonnegative _), smul_eq_mul] using h

/-- Pure integral closure for the true shifted clock density. The actual
physical input bounds plug in without any contour shift or summability assumption. -/
theorem unitClock_compensated_edge {f : ℝ → ℝ} {V : ℂ → ℂ}
    (hV : Continuous V) (hf : Integrable f (physicalConvolvedTimeLaw 1))
    (y b F₀ c : ℝ) (hF₀ : 0≤F₀)
    (hline : ∀ t : ℝ, ‖V ((t:ℂ)+(y:ℂ)*Complex.I)‖ ≤ b*Real.exp (4*y^2)*f t)
    (href : F₀≤c*∫ t,f t ∂physicalConvolvedTimeLaw 1) :
    let H := fun t : ℝ => complexParentClockDensity ((t:ℂ)+(y:ℂ)*Complex.I) *
      (V ((t:ℂ)+(y:ℂ)*Complex.I)-(F₀:ℂ))
    Integrable H ∧ (∫ t : ℝ, ‖H t‖) ≤
      Real.exp (8*y^2)*(b+c)*(∫ t,f t ∂physicalConvolvedTimeLaw 1) := by
  letI := physicalConvolvedTimeLaw_probability (by norm_num : (0:ℝ)<1)
  let w := unitParentClockDensity
  let H := fun t : ℝ => complexParentClockDensity ((t:ℂ)+(y:ℂ)*Complex.I) *
      (V ((t:ℂ)+(y:ℂ)*Complex.I)-(F₀:ℂ))
  let e := Real.exp (4*y^2)
  have he : 1≤e := Real.one_le_exp (by positivity)
  have he0 : 0≤e := zero_le_one.trans he
  have he2 : e*e=Real.exp (8*y^2) := by dsimp only [e]; rw [←Real.exp_add]; congr 1; ring
  have hw : Integrable w := by simpa [w] using density_integrable_mul (integrable_const (μ:=physicalConvolvedTimeLaw 1) (1:ℝ))
  have hw1 : (∫t, w t)=1 := by simpa [w] using (integral_unitParentClock (fun _ => (1:ℝ))).symm
  have hi : Integrable (fun t => w t*f t) := density_integrable_mul hf
  let D := fun t => (e*e)*(b*(w t*f t)+w t*F₀)
  have hD : Integrable D := ((hi.const_mul b).add (hw.mul_const F₀)).const_mul (e*e)
  have hdom (t : ℝ) : ‖H t‖ ≤ D t := by
    have hw0 : 0≤w t := unitParentClockDensity_nonnegative _
    have hh := norm_sub_le (V ((t:ℂ)+(y:ℂ)*Complex.I)) (F₀:ℂ)
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hF₀] at hh
    have h₀ : F₀≤e*F₀ := le_mul_of_one_le_left hF₀ he
    change ‖_ * _‖ ≤ _
    rw [norm_mul]
    apply (mul_le_mul (complexParentClockDensity_norm_le _ _) (hh.trans (add_le_add (hline t) h₀))
      (norm_nonneg _) (mul_nonneg he0 hw0)).trans_eq
    dsimp only [D,w,e]; ring
  have hc : Continuous (fun t : ℝ => (t:ℂ)+(y:ℂ)*Complex.I) := by fun_prop
  have hm : StronglyMeasurable H :=
    (complexParentClockDensity_measurable.comp_measurable hc.measurable).mul
      ((hV.comp hc).stronglyMeasurable.sub stronglyMeasurable_const)
  have hI : Integrable H := hD.mono' hm.aestronglyMeasurable (ae_of_all _ hdom)
  refine ⟨hI,(integral_mono hI.norm hD hdom).trans ?_⟩
  change (∫t, (e*e)*(b*(w t*f t)+w t*F₀)) ≤ _
  rw [integral_const_mul,integral_add (hi.const_mul b) (hw.mul_const F₀),
    integral_const_mul,integral_mul_const,hw1,one_mul]
  have hrep : (∫t, w t*f t) = ∫t,f t ∂physicalConvolvedTimeLaw 1 := (integral_unitParentClock f).symm
  rw [hrep,he2]
  calc
    _ ≤ Real.exp (8*y^2)*(b*(∫t,f t ∂physicalConvolvedTimeLaw 1)+c*(∫t,f t ∂physicalConvolvedTimeLaw 1)) := by gcongr
    _ = _ := by ring

#print axioms unitClock_compensated_edge

/-- L¹ estimate for the compensated actual CKG integrand on either horizontal
edge. The weight, the extension, the real-axis coercive comparison and the
integrability of the unshifted physical energy are all derived internally. -/
theorem physicalClock_compensated_edge_oneTenth {n : ℕ} {ι : Type*} [Fintype ι]
    (hn : 0<n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ) (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0<β) (K : ℝ) (hK0 : 0≤K) (k : ℕ) (hk1 : 0<k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K) (hs : |β| * (k:ℝ)*K ≤ 1/10)
    (y : ℝ) (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    let H := pauliProductHamiltonian w J
    let F := fun u : ℝ => physicalDllTimePlainEnergy H hH β (β*u) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X
    let F₀ := physicalDllPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X
    let edge := fun u : ℝ => complexParentClockDensity ((u:ℂ)+(y:ℂ)*Complex.I) *
      (entirePauliClockEnergy H hH β X ((u:ℂ)+(y:ℂ)*Complex.I)-(F₀:ℂ))
    Integrable edge ∧ (∫ u : ℝ, ‖edge u‖) ≤ Real.exp (8*y^2)*((21/10:ℝ)^2+320/259)*
      (∫ u,F u ∂physicalConvolvedTimeLaw 1) := by
  let H := pauliProductHamiltonian w J
  let F := fun u : ℝ => physicalDllTimePlainEnergy H hH β (β*u) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X
  let F₀ := physicalDllPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X
  have hF₀ : 0≤F₀ := physicalDllPlainEnergy_nonneg _ _ _ _ _
  have hF (t : ℝ) : 0≤F t := by dsimp only [F]; rw [physicalDllTimePlainEnergy_eq_filteredClockJet_sq hn]; positivity
  have hi : Integrable F (physicalConvolvedTimeLaw 1) := by
    have h := (varianceClock_exp_abs_moment 0 (c:=3/5) (by linarith [Real.pi_gt_d2])).1
    simp only [pow_zero,one_mul] at h
    apply ((h.const_mul ((409/382:ℝ)^2)).mul_const F₀).mono_nonneg
    · exact (contDiff_physicalDllTimePlainEnergy_scaled 0 H hH β _ X).continuous.aestronglyMeasurable
    · exact ae_of_all _ hF
    · exact ae_of_all _ fun t => physicalDllTimePlainEnergy_centroid_budget_growth hn w J hH β K hK0 k hk1
        hk hK hs t |t| le_rfl X
  have hlow := (physicalPauliProductCkgDamped_singleDllAtom_sandwich hn w J hH hβ K hK0 k hk1 hk hK hs X).1
  rw [physicalCkgDampedEnergy_eq_convolvedTimeLaw _ _ hβ,physicalConvolvedTimeLaw_eq_unit hβ] at hlow
  change (259/320:ℝ)*(Qatlib.Concepts.GibbsSource.CkgBounds.ckgC*F₀) ≤ Qatlib.Concepts.GibbsSource.CkgBounds.ckgC*(∫t, F t ∂physicalConvolvedTimeLaw 1) at hlow
  have hl : F₀ ≤ (320/259:ℝ)*(∫t, F t ∂physicalConvolvedTimeLaw 1) := by
    have hh : Qatlib.Concepts.GibbsSource.CkgBounds.ckgC*((259/320:ℝ)*F₀) ≤ Qatlib.Concepts.GibbsSource.CkgBounds.ckgC*(∫t, F t ∂physicalConvolvedTimeLaw 1) := by
      linarith only [hlow]
    have h' := (mul_le_mul_iff_right₀ Qatlib.Concepts.GibbsSource.CkgBounds.ckgC_pos).mp hh
    linarith only [h']
  exact unitClock_compensated_edge (differentiable_entirePauliClockEnergy H hH β X).continuous hi
    y ((21/10:ℝ)^2) F₀ (320/259) hF₀
    (fun t => entirePauliClockEnergy_strip_oneTenth hn w J hH hβ K hK0 k hk1 hk hK hs t y X) hl

#print axioms physicalClock_compensated_edge_oneTenth

end QuantumAlgorithmResearch.GibbsParentHamiltonian
