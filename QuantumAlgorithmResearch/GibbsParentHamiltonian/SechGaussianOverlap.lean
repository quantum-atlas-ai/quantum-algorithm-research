import QuantumAlgorithmResearch.GibbsParentHamiltonian.DampedCrossFamilyComparison
import QuantumAlgorithmResearch.GibbsParentHamiltonian.NoncommutingTenthComparison
import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli


/-!
# A uniform rational lower bound on the physical Gaussian–sech overlap

For the phase Gaussian of variance `β² / 8`, use the pointwise majorant
`cosh x ≤ exp (x² / 2)`. The product of the phase density and the inverse
cosh dominates `2/5` times a normalized Gaussian of variance `β² / 50`.
Integrating yields a temperature-independent cross-family lower factor; the
physical coefficient `ckgC` and the original proposals are unchanged.
-/

open MeasureTheory ProbabilityTheory
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open scoped BigOperators MatrixOrder ComplexOrder

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

private theorem overlap_gaussian_exponent {β : ℝ} (hβ : 0 < β) (s : ℝ) :
    -(s ^ 2) / (2 * (β ^ 2 / 50)) ≤
      -(s ^ 2) / (2 * (β ^ 2 / 8)) - (2 * Real.pi * s / β) ^ 2 / 2 := by
  have hπ : Real.pi ≤ (16 / 5 : ℝ) := by linarith [Real.pi_lt_d2]
  have hπ2 := pow_le_pow_left₀ Real.pi_pos.le hπ 2
  have hc : 4 + 2 * Real.pi ^ 2 ≤ 25 := by linarith only [hπ2]
  have hm := mul_le_mul_of_nonneg_right hc (sq_nonneg (s / β))
  calc
    _ = -25 * (s / β) ^ 2 := by field_simp [ne_of_gt hβ]; ring
    _ ≤ -4 * (s / β) ^ 2 - 2 * Real.pi ^ 2 * (s / β) ^ 2 := by
      nlinarith only [hm]
    _ = _ := by field_simp [ne_of_gt hβ]; ring

/-- A narrower normalized Gaussian gives a uniform lower overlap of two fifths. -/
theorem sechConvAlpha_ge_two_fifths {β : ℝ} (hβ : 0 < β) :
    (2 / 5 : ℝ) ≤ sechConvAlpha β := by
  let v : NNReal := NNReal.mk (β ^ 2 / 8) (by positivity)
  let w : NNReal := NNReal.mk (β ^ 2 / 50) (by positivity)
  have hvpos : 0 < (v : ℝ) := by change 0 < β ^ 2 / 8; positivity
  have hwpos : 0 < (w : ℝ) := by change 0 < β ^ 2 / 50; positivity
  have hv : v ≠ 0 := by intro he; rw [he] at hvpos; exact lt_irrefl _ hvpos
  have hw : w ≠ 0 := by intro he; rw [he] at hwpos; exact lt_irrefl _ hwpos
  have hscale : 2 * Real.pi * (w : ℝ) =
      (2 / 5 : ℝ) ^ 2 * (2 * Real.pi * (v : ℝ)) := by
    change 2 * Real.pi * (β ^ 2 / 50) = (2 / 5 : ℝ) ^ 2 * (2 * Real.pi * (β ^ 2 / 8))
    ring
  have hsqrt : Real.sqrt (2 * Real.pi * (w : ℝ)) =
      (2 / 5 : ℝ) * Real.sqrt (2 * Real.pi * (v : ℝ)) := by
    rw [hscale, Real.sqrt_mul (sq_nonneg (2 / 5 : ℝ)), Real.sqrt_sq (by norm_num)]
  have hpre : (2 / 5 : ℝ) * (Real.sqrt (2 * Real.pi * (w : ℝ)))⁻¹ =
      (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ := by
    rw [hsqrt, mul_inv_rev]
    ring
  have hpoint (s : ℝ) :
      (2 / 5 : ℝ) * gaussianPDFReal 0 w s ≤
        gaussianPDFReal 0 v s * (1 / Real.cosh (2 * Real.pi * s / β)) := by
    let x := 2 * Real.pi * s / β
    have hx : Real.cosh x ≤ Real.exp (x ^ 2 / 2) := by
      exact Real.cosh_le_exp_half_sq x
    have hq : -(s ^ 2) / (2 * (w : ℝ)) ≤
        -(s ^ 2) / (2 * (v : ℝ)) - x ^ 2 / 2 :=
      overlap_gaussian_exponent hβ s
    calc
      _ = (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ *
          Real.exp (-(s ^ 2) / (2 * (w : ℝ))) := by
            simp only [gaussianPDFReal, sub_zero, ← mul_assoc, hpre]
      _ ≤ (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ *
          Real.exp (-(s ^ 2) / (2 * (v : ℝ)) - x ^ 2 / 2) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hq)
              (inv_nonneg.mpr (Real.sqrt_nonneg _))
      _ = gaussianPDFReal 0 v s * (1 / Real.exp (x ^ 2 / 2)) := by
            rw [gaussianPDFReal, sub_zero, Real.exp_sub]
            ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (one_div_le_one_div_of_le (Real.cosh_pos x) hx) (gaussianPDFReal_nonneg 0 v s)
  have hright : Integrable (fun s : ℝ =>
      gaussianPDFReal 0 v s * (1 / Real.cosh (2 * Real.pi * s / β))) := by
    apply (integrable_gaussianPDFReal 0 v).mono'
    · have hm : Measurable (fun s : ℝ => 1 / Real.cosh (2 * Real.pi * s / β)) := by fun_prop
      exact ((measurable_gaussianPDFReal 0 v).mul hm).aestronglyMeasurable
    · exact ae_of_all _ fun s => by
        have hn := gaussianPDFReal_nonneg 0 v s
        rw [Real.norm_eq_abs, abs_of_nonneg
          (mul_nonneg hn (one_div_nonneg.mpr (Real.cosh_pos _).le))]
        exact mul_le_of_le_one_right hn ((div_le_one (Real.cosh_pos _)).mpr (Real.one_le_cosh _))
  change (2 / 5 : ℝ) ≤ ∫ s, 1 / Real.cosh (2 * Real.pi * s / β) ∂gaussianReal 0 v
  rw [integral_gaussianReal_eq_integral_smul hv]
  simp only [smul_eq_mul]
  calc
    _ = ∫ s, (2 / 5 : ℝ) * gaussianPDFReal 0 w s := by
      rw [integral_const_mul, integral_gaussianPDFReal_eq_one 0 hw, mul_one]
    _ ≤ _ := integral_mono ((integrable_gaussianPDFReal 0 w).const_mul _) hright hpoint

/-- The Gaussian–sech density lower envelope is attained at the origin. -/
theorem sechGaussianConvolution_zero_eq_alpha (β : ℝ) :
    sechGaussianConvolution β 0 = sechConvAlpha β * sechTimeDensity β 0 := by
  have hf : (fun s => sechTimeDensity β (0-s)) =
      fun s => (1 / Real.cosh (2 * Real.pi * s / β)) * sechTimeDensity β 0 := by
    funext s
    simp only [sechTimeDensity, zero_sub, mul_neg, neg_div, Real.cosh_neg,
      mul_zero, zero_div, Real.cosh_zero, mul_one, one_div, mul_inv_rev]
  rw [sechGaussianConvolution, hf, integral_mul_const]
  rfl

/-- Exact best lower coefficient for the density comparison. This is not
a claim of sharpness of the resulting physical energy or spectral constant. -/
theorem sechGaussianConvolution_lower_iff_le_alpha {β : ℝ} (hβ : 0 < β) (c : ℝ) :
    (∀ t, c * sechTimeDensity β t ≤ sechGaussianConvolution β t) ↔ c ≤ sechConvAlpha β := by
  constructor
  · intro h
    have hz := h 0
    rw [sechGaussianConvolution_zero_eq_alpha] at hz
    exact le_of_mul_le_mul_right hz (sechTimeDensity_pos hβ 0)
  · intro hc t
    exact (mul_le_mul_of_nonneg_right hc (sechTimeDensity_pos hβ t).le).trans
      (sechConvAlpha_mul_le_sechGaussianConvolution hβ t)

/-- Full damped physical energies for every finite proposal family at every positive β. -/
theorem two_fifths_mul_physicalDllDampedEnergy_le_ckgDampedEnergy
    {D : ℕ} {P : Type*} [Fintype P]
    (H : Operator D) (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β)
    (A : P → Operator D) (X : Operator D) :
    (Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * (2 / 5 : ℝ)) * physicalDllDampedEnergy H hH β A X ≤
      physicalCkgDampedEnergy H hH β A X :=
  (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sechConvAlpha_ge_two_fifths hβ) Qatlib.Concepts.GibbsSource.CkgBounds.ckgC_pos.le)
    (physicalDllDampedEnergy_nonneg H hH hβ A X)).trans
      (alpha_mul_physicalDllDampedEnergy_le_ckgDampedEnergy H hH hβ A X)

/-- The same rational lower factor controls the actual full-family damped gaps. -/
theorem physicalLocalPauliDampedCrossFamilyGap_lower_two_fifths
    {n : ℕ} (hn : 0 < n)
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β) :
    (Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * (2 / 5 : ℝ)) * physicalLocalPauliDllDampedPositiveGap n H hH β ≤
      physicalLocalPauliCkgDampedPositiveGap n H hH β :=
  (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sechConvAlpha_ge_two_fifths hβ) Qatlib.Concepts.GibbsSource.CkgBounds.ckgC_pos.le)
    (physicalLocalPauliDllDampedPositiveGap_pos hn H hH hβ).le).trans
      (physicalLocalPauliDampedCrossFamilyGap_lower hn H hH hβ)

/-- At one tenth, the plain DLL energy is controlled by the damped CKG energy
of the same Pauli Hamiltonian, with its original coefficient and proposals. -/
theorem physicalPauliProductCkgDampedEnergy_ge_ckgC_plainDll_oneTenth
    {n : ℕ} {ι : Type*} [Fintype ι]
    (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K ≤ (1 / 10 : ℝ))
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    (37 / 100 : ℝ) * (Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * physicalDllPlainEnergy (pauliProductHamiltonian w J)
        hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X) ≤
      physicalCkgDampedEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  have he := (physicalPauliProductDllDampedEnergy_two_sided_noncommuting_even_oneTenth
    hn w J hH hβ K hK0 k hk1 hk hK hsmall X).1
  have hc : 0 ≤ Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * (2 / 5 : ℝ) := mul_nonneg Qatlib.Concepts.GibbsSource.CkgBounds.ckgC_pos.le (by norm_num)
  calc
    _ = (Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * (2 / 5 : ℝ)) * ((37 / 40 : ℝ) * physicalDllPlainEnergy
        (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left he hc).trans
      (two_fifths_mul_physicalDllDampedEnergy_le_ckgDampedEnergy
        (pauliProductHamiltonian w J) hH hβ (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X)

end QuantumAlgorithmResearch.GibbsParentHamiltonian
