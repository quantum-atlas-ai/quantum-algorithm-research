import QuantumAlgorithmResearch.GibbsParentHamiltonian.DampedCrossFamilyComparison
import QuantumAlgorithmResearch.GibbsParentHamiltonian.WeightedCommutatorLipschitz
import Mathlib.MeasureTheory.Integral.Prod
import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
import Qatlib.Concepts.GibbsSource.CkgBounds.ParentPairedForm
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentWeightedForm
import Qatlib.Concepts.GibbsSource.SourceForms.PhaseAlgebra


/-!
# The exact Gaussian–sech time law of the complete damped CKG source

The outer phase Gaussian and the inner normalized time density shift the
same finite Bohr family. Their times add. No comparison, quadrature error or
interchange of conditionally convergent integrals is assumed. The coefficient
`ckgC` remains outside; the original factor two normalizes the half-mass sech.
-/
open MeasureTheory
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open scoped BigOperators MatrixOrder ComplexOrder

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

variable {D : ℕ} {ι P : Type*} [Fintype ι] [Fintype P]

/-- A finite family with common frequencies: first average in the proposal
phase, then write the damped source as its true sech average. -/
theorem sum_ckgDamped_re_eq_gaussianSech_timeAverage {β : ℝ} (hβ : 0 < β)
    (ρ : Operator D) (ν : ι → ℝ) (A : P → ι → Operator D) (X : Operator D) :
    ∑ p, (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceDampedForm β ρ ν (A p) X).re =
      Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * ∫ s : ℝ, (∫ t : ℝ, (2 * sechTimeDensity β t) *
        ∑ p, (dllGaussianPlainForm β ρ ν (bohrPhasedFamily ν (t+s) (A p)) X).re)
          ∂ckgPhaseMeasure β := by
  classical
  let F := fun p (s : ℝ) => (dllGaussianDampedForm β ρ ν (bohrPhasedFamily ν s (A p)) X).re
  have hi (p) : Integrable (F p) (ckgPhaseMeasure β) :=
    (dllGaussianDampedForm_bohrPhased_integrable β ρ ν (A p) X).re
  have hs (s : ℝ) : (∑ p, F p s) = ∫ t : ℝ, (2*sechTimeDensity β t) *
      ∑ p, (dllGaussianPlainForm β ρ ν (bohrPhasedFamily ν (t+s) (A p)) X).re := by
    have hit (p) : Integrable (fun t : ℝ => (2*sechTimeDensity β t) *
        (dllGaussianPlainForm β ρ ν (bohrPhasedFamily ν (t+s) (A p)) X).re) := by
      simpa only [bohrPhasedFamily_add_time] using
        dllPlainTime_sech_integrable hβ ρ ν (bohrPhasedFamily ν s (A p)) X
    simp only [F, dllGaussianDampedForm_re_eq_sechAverage hβ, bohrPhasedFamily_add_time,
      Finset.mul_sum]
    exact (integral_finsetSum Finset.univ (fun p _ => hit p)).symm
  calc
    _ = ∑ p, Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * ∫ s, F p s ∂ckgPhaseMeasure β :=
      Finset.sum_congr rfl fun p _ => ckgDamped_re_eq_gaussianAverage β ρ ν (A p) X
    _ = Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * ∫ s, ∑ p, F p s ∂ckgPhaseMeasure β := by
      rw [integral_finsetSum Finset.univ (fun p _ => hi p), Finset.mul_sum]
    _ = _ := by simp_rw [hs]

/-- Exact two-time quadrature target of the complete physical CKG parent for
any finite Hermitian Hamiltonian, finite proposals and complex input. -/
theorem physicalCkgDampedEnergy_eq_gaussianSech_timeAverage
    (H : Operator D) (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β)
    (A : P → Operator D) (X : Operator D) :
    physicalCkgDampedEnergy H hH β A X =
      Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * ∫ s : ℝ, (∫ t : ℝ, (2 * sechTimeDensity β t) *
        physicalDllTimePlainEnergy H hH β (t+s) A X) ∂ckgPhaseMeasure β :=
  sum_ckgDamped_re_eq_gaussianSech_timeAverage hβ (hermGibbs H hH β)
    (hermPhysicalBohrFrequencies H hH) (fun p => hermPhysicalBohrFamily H hH (A p)) X

/-- The probability law with density twice the original half-mass sech density. -/
noncomputable def normalizedPhysicalSechLaw (β : ℝ) : Measure ℝ :=
  volume.withDensity (fun t => ENNReal.ofReal (2 * sechTimeDensity β t))

theorem normalizedPhysicalSechLaw_probability {β : ℝ} (hβ : 0 < β) :
    IsProbabilityMeasure (normalizedPhysicalSechLaw β) := by
  constructor
  rw [normalizedPhysicalSechLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rw [← ofReal_integral_eq_lintegral_ofReal ((sechTimeDensity_integrable hβ).const_mul 2)
    (ae_of_all _ fun t => mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (sechTimeDensity_pos hβ t).le),
    integral_two_mul_sechTimeDensity hβ, ENNReal.ofReal_one]

theorem integral_normalizedPhysicalSechLaw {β : ℝ} (hβ : 0 < β) (f : ℝ → ℝ) :
    ∫ t, f t ∂normalizedPhysicalSechLaw β = ∫ t, (2*sechTimeDensity β t)*f t := by
  have hm : Measurable (fun t : ℝ => ENNReal.ofReal ((2:ℝ)*sechTimeDensity β t)) :=
    ((continuous_const.mul (sechTimeDensity_continuous hβ) :
      Continuous (fun t => (2:ℝ)*sechTimeDensity β t)).measurable).ennreal_ofReal
  unfold normalizedPhysicalSechLaw
  rw [integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) f]
  simp only [ENNReal.toReal_ofReal (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
    (sechTimeDensity_pos hβ _).le), smul_eq_mul]

/-- The dimensionless time is the pushforward of (Gaussian, normalized sech)
by `(s,t) ↦ (t+s)/β`. -/
noncomputable def physicalConvolvedTimeLaw (β : ℝ) : Measure ℝ :=
  ((ckgPhaseMeasure β).prod (normalizedPhysicalSechLaw β)).map
    (fun st : ℝ × ℝ => (st.2 + st.1)/β)

theorem physicalConvolvedTimeLaw_probability {β : ℝ} (hβ : 0 < β) :
    IsProbabilityMeasure (physicalConvolvedTimeLaw β) := by
  letI := normalizedPhysicalSechLaw_probability hβ
  unfold physicalConvolvedTimeLaw
  infer_instance

/-- Every full finite DLL energy is integrable along a measurable clock under
a finite measure: after expanding the finite Gram form all phases have norm one. -/
private theorem physicalTimeEnergy_integrable_comp {S : Type*} [MeasurableSpace S]
    (μ : Measure S) [IsFiniteMeasure μ] (T : S → ℝ) (hT : Measurable T)
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ) (A : P → Operator D) (X : Operator D) :
    Integrable (fun s => physicalDllTimePlainEnergy H hH β (T s) A X) μ := by
  classical
  have ht (ω : ℝ) : Integrable (fun s => Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase ω (T s)) μ := by
    apply Integrable.of_bound (C := 1)
    · have hc : Continuous (Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase ω) := by unfold Qatlib.Concepts.GibbsSource.SourceForms.bohrPhase; fun_prop
      exact (hc.measurable.comp hT).aestronglyMeasurable
    · exact ae_of_all _ fun s => (norm_bohrPhase ω (T s)).le
  unfold physicalDllTimePlainEnergy
  apply integrable_finsetSum
  intro p _
  apply Integrable.re (𝕜 := ℂ)
  simp only [dllGaussianPlainForm, Qatlib.Concepts.GibbsSource.FormAlgebra.wplainForm, bohrPhasedFamily]
  simp_rw [Qatlib.Concepts.GibbsSource.CkgBounds.parentFactor_smul, hsInner_bohrPhase]
  exact integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
    ((ht _).mul_const _).const_mul _

/-- The physical target is exactly one integral of the full time-DLL source
against the dimensionless convolution law. No Fubini hypotheses are exposed. -/
theorem physicalCkgDampedEnergy_eq_convolvedTimeLaw
    (H : Operator D) (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β)
    (A : P → Operator D) (X : Operator D) :
    physicalCkgDampedEnergy H hH β A X = Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * ∫ u : ℝ,
      physicalDllTimePlainEnergy H hH β (β*u) A X ∂physicalConvolvedTimeLaw β := by
  let μ := ckgPhaseMeasure β
  let ν := normalizedPhysicalSechLaw β
  letI : IsProbabilityMeasure ν := normalizedPhysicalSechLaw_probability hβ
  letI : IsProbabilityMeasure (physicalConvolvedTimeLaw β) := physicalConvolvedTimeLaw_probability hβ
  let T := fun st : ℝ × ℝ => (st.2+st.1)/β
  have hT : Measurable T := by dsimp [T]; fun_prop
  let f := fun t : ℝ => physicalDllTimePlainEnergy H hH β t A X
  have hf : Integrable (fun u => f (β*u)) (physicalConvolvedTimeLaw β) :=
    physicalTimeEnergy_integrable_comp _ _ (by fun_prop) H hH β A X
  have hp : Integrable (fun st : ℝ × ℝ => f (st.2+st.1)) (μ.prod ν) :=
    physicalTimeEnergy_integrable_comp _ _ (by fun_prop) H hH β A X
  have hmap : (∫ u, f (β*u) ∂physicalConvolvedTimeLaw β) =
      ∫ st : ℝ × ℝ, f (st.2+st.1) ∂μ.prod ν := by
    change (∫ u, f (β*u) ∂(μ.prod ν).map T) = _
    rw [integral_map hT.aemeasurable hf.aestronglyMeasurable]
    apply integral_congr_ae
    exact ae_of_all _ fun st => congrArg f (show β*T st = st.2+st.1 by
      dsimp only [T]; field_simp [hβ.ne'])
  rw [physicalCkgDampedEnergy_eq_gaussianSech_timeAverage H hH hβ]
  change Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * (∫ s, (∫ t : ℝ, (2*sechTimeDensity β t)*f (t+s)) ∂μ) =
    Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * ∫ u, f (β*u) ∂physicalConvolvedTimeLaw β
  rw [hmap, integral_prod _ hp]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun s => (integral_normalizedPhysicalSechLaw hβ (fun t => f (t+s))).symm

end QuantumAlgorithmResearch.GibbsParentHamiltonian
