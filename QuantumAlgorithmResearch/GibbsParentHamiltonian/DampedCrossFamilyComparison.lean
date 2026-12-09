import QuantumAlgorithmResearch.GibbsParentHamiltonian.SechGaussianConvolution
import QuantumAlgorithmResearch.GibbsParentHamiltonian.ShiftedDampedSourceBounds
import QuantumAlgorithmResearch.GibbsParentHamiltonian.GeneralDllDampedSpectrum
import QuantumAlgorithmResearch.GibbsParentHamiltonian.PhysicalCkgGapComparison
import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentGap
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli


/-!
# Unrestricted full-source damped DLL/CKG comparison

The actual Gaussian bridge is integrated against paired, shifted complete
DLL sources. Exact Gaussian moments and the proved source-shift bounds yield
both quantitative directions for every finite source, every beta > 0, and
every complex operator input. The physical coefficient ckgC and the original
half-mass time convention remain intact. No locality, commutation, assumed
comparison, kernel, or gap hypothesis is introduced.
-/

open MeasureTheory
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open scoped BigOperators MatrixOrder ComplexOrder
namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

variable {D : ℕ} {ι : Type*} [Fintype ι]

/-- Reflection preserves integrability for the actual phase Gaussian. -/
theorem integrable_comp_neg_ckgPhaseMeasure (β : ℝ) (f : ℝ → ℝ)
    (hf : Integrable f (ckgPhaseMeasure β)) :
    Integrable (fun s => f (-s)) (ckgPhaseMeasure β) := by
  have h := integrable_map_equiv (MeasurableEquiv.neg ℝ) f (μ := ckgPhaseMeasure β)
  change (Integrable f ((ckgPhaseMeasure β).map (fun s => -s))) ↔
    Integrable (fun s => f (-s)) (ckgPhaseMeasure β) at h
  rw [ckgPhaseMeasure_map_neg] at h
  exact h.mp hf

/-- Even averaging leaves every integrable real source observable unchanged. -/
theorem integral_pair_ckgPhaseMeasure (β : ℝ) (f : ℝ → ℝ)
    (hf : Integrable f (ckgPhaseMeasure β)) :
    (∫ s, (f s+f (-s))/2 ∂ckgPhaseMeasure β) = ∫ s, f s ∂ckgPhaseMeasure β := by
  rw [integral_div, integral_add hf (integrable_comp_neg_ckgPhaseMeasure β f hf),
    integral_comp_neg_ckgPhaseMeasure]
  ring

/-- The Gaussian source bridge at the real-energy level, with ckgC retained. -/
theorem ckgDamped_re_eq_gaussianAverage (β : ℝ) (ρ : Operator D)
    (ν : ι → ℝ) (A : ι → Operator D) (X : Operator D) :
    (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceDampedForm β ρ ν A X).re = Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * ∫ s,
      (dllGaussianDampedForm β ρ ν (bohrPhasedFamily ν s A) X).re ∂ckgPhaseMeasure β := by
  rw [ckgSourceDampedForm_eq_gaussianAverage]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  congr 1
  exact (integral_re (dllGaussianDampedForm_bohrPhased_integrable β ρ ν A X)).symm

/-- Upper cross-family comparison of the complete finite damped source. -/
theorem ckgDamped_re_le_dllDamped_re {β : ℝ} (hβ : 0 < β) (ρ : Operator D)
    (ν : ι → ℝ) (A : ι → Operator D) (X : Operator D) :
    (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceDampedForm β ρ ν A X).re ≤
      (Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * Real.exp (Real.pi^2/4)) * (dllGaussianDampedForm β ρ ν A X).re := by
  let f : ℝ → ℝ := fun s => (dllGaussianDampedForm β ρ ν (bohrPhasedFamily ν s A) X).re
  have hf : Integrable f (ckgPhaseMeasure β) :=
    (dllGaussianDampedForm_bohrPhased_integrable β ρ ν A X).re
  have hi := integral_mono
    ((hf.add (integrable_comp_neg_ckgPhaseMeasure β f hf)).div_const 2)
    ((integrable_cosh_ckgPhaseMeasure β).mul_const (dllGaussianDampedForm β ρ ν A X).re)
    (fun s => dllDamped_phased_pair_le_cosh hβ ρ ν A X s)
  simp only [Pi.add_apply] at hi
  rw [integral_pair_ckgPhaseMeasure β f hf, integral_mul_const,
    integral_cosh_ckgPhaseMeasure hβ] at hi
  rw [ckgDamped_re_eq_gaussianAverage]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hi Qatlib.Concepts.GibbsSource.CkgBounds.ckgC_pos.le

/-- Lower cross-family comparison uses the actual positive Gaussian sech mean. -/
theorem alpha_mul_dllDamped_re_le_ckgDamped_re {β : ℝ} (hβ : 0 < β) (ρ : Operator D)
    (ν : ι → ℝ) (A : ι → Operator D) (X : Operator D) :
    (Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * sechConvAlpha β) * (dllGaussianDampedForm β ρ ν A X).re ≤
      (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceDampedForm β ρ ν A X).re := by
  let f : ℝ → ℝ := fun s => (dllGaussianDampedForm β ρ ν (bohrPhasedFamily ν s A) X).re
  have hf : Integrable f (ckgPhaseMeasure β) :=
    (dllGaussianDampedForm_bohrPhased_integrable β ρ ν A X).re
  have hi := integral_mono
    ((integrable_sech_ckgPhaseMeasure β).mul_const (dllGaussianDampedForm β ρ ν A X).re)
    ((hf.add (integrable_comp_neg_ckgPhaseMeasure β f hf)).div_const 2)
    (fun s => sech_mul_dllDamped_le_phased_pair hβ ρ ν A X s)
  simp only [Pi.add_apply] at hi
  rw [integral_pair_ckgPhaseMeasure β f hf, integral_mul_const] at hi
  change sechConvAlpha β * (dllGaussianDampedForm β ρ ν A X).re ≤ ∫ s, f s ∂ckgPhaseMeasure β at hi
  rw [ckgDamped_re_eq_gaussianAverage]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hi Qatlib.Concepts.GibbsSource.CkgBounds.ckgC_pos.le

/-- The fully explicit lower factor is exp(-pi^2/4), not an assumed constant. -/
theorem exp_neg_mul_dllDamped_re_le_ckgDamped_re {β : ℝ} (hβ : 0 < β) (ρ : Operator D)
    (ν : ι → ℝ) (A : ι → Operator D) (X : Operator D) :
    (Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * Real.exp (-(Real.pi^2/4))) * (dllGaussianDampedForm β ρ ν A X).re ≤
      (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceDampedForm β ρ ν A X).re := by
  apply le_trans _ (alpha_mul_dllDamped_re_le_ckgDamped_re hβ ρ ν A X)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sechConvAlpha_ge_exp_neg hβ) Qatlib.Concepts.GibbsSource.CkgBounds.ckgC_pos.le)
    (dllGaussianDampedForm_re_nonneg hβ ρ ν A X)

section PhysicalFamilies
variable {P : Type*} [Fintype P]

/-- Full physical upper bound for any finite proposal family and actual Gibbs state. -/
theorem physicalCkgDampedEnergy_le_dllDampedEnergy
    (H : Operator D) (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β)
    (A : P → Operator D) (X : Operator D) :
    physicalCkgDampedEnergy H hH β A X ≤
      (Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * Real.exp (Real.pi^2/4)) * physicalDllDampedEnergy H hH β A X := by
  unfold physicalCkgDampedEnergy physicalDllDampedEnergy
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun p _ => ckgDamped_re_le_dllDamped_re hβ _ _ _ X

/-- The sharper full physical lower bound retains the actual Gaussian alpha. -/
theorem alpha_mul_physicalDllDampedEnergy_le_ckgDampedEnergy
    (H : Operator D) (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β)
    (A : P → Operator D) (X : Operator D) :
    (Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * sechConvAlpha β) * physicalDllDampedEnergy H hH β A X ≤
      physicalCkgDampedEnergy H hH β A X := by
  unfold physicalCkgDampedEnergy physicalDllDampedEnergy
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun p _ => alpha_mul_dllDamped_re_le_ckgDamped_re hβ _ _ _ X

/-- Explicit lower bound for the full physical parents, with no source omissions. -/
theorem exp_neg_mul_physicalDllDampedEnergy_le_ckgDampedEnergy
    (H : Operator D) (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β)
    (A : P → Operator D) (X : Operator D) :
    (Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * Real.exp (-(Real.pi^2/4))) * physicalDllDampedEnergy H hH β A X ≤
      physicalCkgDampedEnergy H hH β A X := by
  unfold physicalCkgDampedEnergy physicalDllDampedEnergy
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun p _ => exp_neg_mul_dllDamped_re_le_ckgDamped_re hβ _ _ _ X
end PhysicalFamilies
section ActualGaps

/-- The actual minimum positive damped CKG spectrum dominates alpha times DLL. -/
theorem physicalLocalPauliDampedCrossFamilyGap_lower {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) :
    (Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * sechConvAlpha β) * physicalLocalPauliDllDampedPositiveGap n H hH β ≤
      physicalLocalPauliCkgDampedPositiveGap n H hH β := by
  apply physicalLocalPauliCkgDampedPositiveGap_ge_formGap hn H hH hβ
  intro X
  calc
    _ = (Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * sechConvAlpha β) *
        (physicalLocalPauliDllDampedPositiveGap n H hH β *
          Qatlib.Concepts.GibbsSource.FormAlgebra.hsVar (CFC.sqrt (hermGibbs H hH β)) X) := by ring
    _ ≤ (Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * sechConvAlpha β) * physicalDllDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X :=
      mul_le_mul_of_nonneg_left (physicalLocalPauliDllDampedPositiveGap_formGap hn H hH hβ X)
        (mul_nonneg Qatlib.Concepts.GibbsSource.CkgBounds.ckgC_pos.le (sechConvAlpha_pos hβ).le)
    _ ≤ _ := alpha_mul_physicalDllDampedEnergy_le_ckgDampedEnergy H hH hβ _ X

/-- Upper bound for actual attained gaps; no external form-gap/comparison premise. -/
theorem physicalLocalPauliDampedCrossFamilyGap_upper {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) :
    physicalLocalPauliCkgDampedPositiveGap n H hH β ≤
      (Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * Real.exp (Real.pi^2/4)) * physicalLocalPauliDllDampedPositiveGap n H hH β := by
  let c := Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * Real.exp (Real.pi^2/4)
  have hc : 0 < c := mul_pos Qatlib.Concepts.GibbsSource.CkgBounds.ckgC_pos (Real.exp_pos _)
  have hfg : Qatlib.Concepts.GibbsSource.FormAlgebra.FormGapAtLeast (physicalDllDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n))
      (CFC.sqrt (hermGibbs H hH β)) (physicalLocalPauliCkgDampedPositiveGap n H hH β / c) := by
    intro X
    calc
      _ = (physicalLocalPauliCkgDampedPositiveGap n H hH β *
          Qatlib.Concepts.GibbsSource.FormAlgebra.hsVar (CFC.sqrt (hermGibbs H hH β)) X) / c := by ring
      _ ≤ _ := (div_le_iff₀ hc).mpr (by
        calc
          _ ≤ physicalCkgDampedEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X :=
            physicalLocalPauliCkgDampedPositiveGap_formGap hn H hH hβ X
          _ ≤ _ := by simpa only [mul_comm, c] using physicalCkgDampedEnergy_le_dllDampedEnergy H hH hβ (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X)
  have hg := physicalLocalPauliDllDampedPositiveGap_ge_formGap hn H hH hβ
    (physicalLocalPauliCkgDampedPositiveGap n H hH β / c) hfg
  simpa only [mul_comm] using (div_le_iff₀ hc).mp hg

/-- Fully explicit two-sided comparison of the original complete physical gaps. -/
theorem physicalLocalPauliDampedCrossFamilyGap_bounds {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) :
    (Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * Real.exp (-(Real.pi^2/4))) * physicalLocalPauliDllDampedPositiveGap n H hH β ≤
      physicalLocalPauliCkgDampedPositiveGap n H hH β ∧
    physicalLocalPauliCkgDampedPositiveGap n H hH β ≤
      (Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * Real.exp (Real.pi^2/4)) * physicalLocalPauliDllDampedPositiveGap n H hH β := by
  constructor
  · exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sechConvAlpha_ge_exp_neg hβ) Qatlib.Concepts.GibbsSource.CkgBounds.ckgC_pos.le)
      (physicalLocalPauliDllDampedPositiveGap_pos hn H hH hβ).le).trans
      (physicalLocalPauliDampedCrossFamilyGap_lower hn H hH hβ)
  · exact physicalLocalPauliDampedCrossFamilyGap_upper hn H hH hβ
end ActualGaps

end QuantumAlgorithmResearch.GibbsParentHamiltonian
