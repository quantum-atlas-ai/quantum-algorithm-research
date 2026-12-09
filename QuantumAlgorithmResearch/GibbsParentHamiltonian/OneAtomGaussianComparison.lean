import QuantumAlgorithmResearch.GibbsParentHamiltonian.GaussianFrameMomentScalars
import QuantumAlgorithmResearch.GibbsParentHamiltonian.GaussianFrameTimeAverage
import QuantumAlgorithmResearch.GibbsParentHamiltonian.ConvolvedDllNodeComparison
import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli


/-!
# One zero-time DLL atom for the complete damped CKG parent

Both original parent-time averages are removed on the one-tenth window.
The atom still uses the genuine Gaussian DLL proposal and the physical
factor ckgC. No numerical integration certificate or form-gap premise is
assumed in any of the model endpoints.
-/
open MeasureTheory
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open scoped BigOperators MatrixOrder ComplexOrder

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian
variable {n : ℕ} {ι : Type*} [Fintype ι]

/-- Complete physical even-time error integrated against the phase Gaussian.
This model estimate keeps its rate-dependent moment before any uniform cap. -/
theorem physicalPauliProductCkgPlain_gaussianFrame_moment_bound
    (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K ≤ (1/10 : ℝ))
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    |physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X - (Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X)| ≤
      (∫ t, gaussianFrameEnvelope (noncommutingPauliSharpRate β K k) t ∂ckgPhaseMeasure β) *
        (Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X) := by
  let κ := noncommutingPauliSharpRate β K k
  have hκ : 0 ≤ κ := noncommutingPauliSharpRate_nonneg β K k
  have ha := noncommutingPauliSharpRate_scaled_le_three_tenths β K hK0 k hsmall
  obtain ⟨hrad, heta, _⟩ := noncommutingEven_oneFifth_sideConditions hβ K hK0 k
    (hsmall.trans (by norm_num))
  have hB0 := (noncommutingEvenGaussianRatio_pos β κ heta).le
  have hB := noncommutingEvenGaussianRatio_le_oneTenth_budget β κ hκ ha
  apply physicalCkgPlainEnergy_gaussianFrame_deviation_of_even
    (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) (gaussianFrameEnvelope κ)
    (gaussianFrameEnvelope_integrable β κ) X
  intro t
  have he := physicalDllTimePlainEnergy_evenTime_deviation_le_noncommuting
    hn w J hH β K hK0 k hk1 hk hK hrad heta t X
  rw [evenTimeCoerciveBound_eq_noncommutingEvenGaussianRatio] at he
  have hm := gaussianFrame_even_le_coshMajorant (noncommutingEvenGaussianRatio β κ) (κ*t) hB0 hB
  have hpoint : noncommutingEvenGaussianRatio β κ ^ 2 * (Real.exp (κ*|t|)-1)^2 +
      2*Real.sqrt 2*noncommutingEvenGaussianRatio β κ*(Real.exp (κ*|t|)-1-κ*|t|) ≤
      gaussianFrameEnvelope κ t := by
    simpa only [gaussianFrameEnvelope,abs_mul,abs_of_nonneg hκ,mul_assoc] using hm
  exact he.trans (mul_le_mul_of_nonneg_right hpoint
    (physicalDllPlainEnergy_nonneg (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X))

/-- The Gaussian frame changes the complete bare zero-time atom by at most one eighth. -/
theorem physicalPauliProductCkgPlain_gaussianFrame_oneEighth
    (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K ≤ (1/10 : ℝ))
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    |physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X - (Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X)| ≤ (1/8 : ℝ) * (Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X) := by
  have h := physicalPauliProductCkgPlain_gaussianFrame_moment_bound hn w J hH hβ K hK0 k hk1 hk hK hsmall X
  rw [gaussianFrameEnvelope_integral] at h
  have ha := noncommutingPauliSharpRate_scaled_le_three_tenths β K hK0 k hsmall
  have hκ := noncommutingPauliSharpRate_nonneg β K k
  have hsq := pow_le_pow_left₀ (mul_nonneg (abs_nonneg β) hκ) ha 2
  rw [mul_pow, sq_abs] at hsq
  have hz : β^2 * (noncommutingPauliSharpRate β K k)^2 / 16 ≤ (9/1600 : ℝ) := by
    nlinarith only [hsq]
  exact h.trans (mul_le_mul_of_nonneg_right
    (gaussianFrame_mgf_le_eighth _ (by positivity) hz)
    (mul_nonneg Qatlib.Concepts.GibbsSource.CkgBounds.ckgC_pos.le
      (physicalDllPlainEnergy_nonneg (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X)))

/-- Compare the original continuous CKG target directly with the single atom. -/
theorem physicalPauliProductCkgDamped_singleDllAtom_sandwich
    (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K ≤ (1/10 : ℝ))
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    (259/320 : ℝ) * (Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X) ≤ physicalCkgDampedEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ∧
      physicalCkgDampedEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤ (387/320 : ℝ) * (Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X) := by
  have hf := energy_two_sided_of_abs_sub
    (physicalPauliProductCkgPlain_gaussianFrame_oneEighth hn w J hH hβ K hK0 k hk1 hk hK hsmall X)
  have hs := physicalPauliProductCkgDampedEnergy_two_sided_noncommuting_even_oneTenth
    hn w J hH hβ K hK0 k hk1 hk hK hsmall X
  constructor
  · linarith only [hf.1,hs.1]
  · linarith only [hf.2,hs.2]

/-- Reverse the reference correctly: a single actual DLL atom gives a quarter-relative
full-energy approximation to damped CKG. No positivity of the input energy is required. -/
theorem physicalPauliProduct_singleDllAtom_relative_quarter
    (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K ≤ (1/10 : ℝ))
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    |(Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X) - physicalCkgDampedEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X| ≤ (1/4 : ℝ) * physicalCkgDampedEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  have h := physicalPauliProductCkgDamped_singleDllAtom_sandwich hn w J hH hβ K hK0 k hk1 hk hK hsmall X
  have h0 := physicalCkgDampedEnergy_nonneg (pauliProductHamiltonian w J) hH hβ
    (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X
  apply abs_le.mpr
  constructor <;> linarith only [h.1,h.2,h0]

/-- The one entry has physical weight ckgC and time zero, not unit weight inside CKG. -/
theorem physicalDllNodeEnergy_oneAtom_zero {D : ℕ} [NeZero D] {P : Type*} [Fintype P]
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ) (A : P → Operator D) (X : Operator D) :
    physicalDllNodeEnergy H hH β A (fun _ : Unit => Qatlib.Concepts.GibbsSource.CkgBounds.ckgC) (fun _ => 0) X =
      Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * physicalDllPlainEnergy H hH β A X := by
  simp only [physicalDllNodeEnergy, Fintype.sum_unique, physicalDllTimePlainEnergy_eq_evolved,
    neg_zero, physicalRealTimeEvolution_zero]

/-- True attained finite-node gap versus true continuous CKG gap on the one-tenth window. -/
theorem physicalPauliProduct_singleDllAtom_gap_quarter
    (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K ≤ (1/10 : ℝ)) :
    (3/4:ℝ)*physicalLocalPauliCkgDampedPositiveGap n (pauliProductHamiltonian w J) hH β ≤
      physicalLocalPauliDllNodePositiveGap n (pauliProductHamiltonian w J) hH β
        (fun _ : Unit => Qatlib.Concepts.GibbsSource.CkgBounds.ckgC) (fun _ => 0) ∧
    physicalLocalPauliDllNodePositiveGap n (pauliProductHamiltonian w J) hH β
        (fun _ : Unit => Qatlib.Concepts.GibbsSource.CkgBounds.ckgC) (fun _ => 0) ≤
      (5/4:ℝ)*physicalLocalPauliCkgDampedPositiveGap n (pauliProductHamiltonian w J) hH β := by
  have he (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
      |physicalDllNodeEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
        (fun _ : Unit => Qatlib.Concepts.GibbsSource.CkgBounds.ckgC) (fun _ => 0) X - physicalCkgDampedEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X| ≤ (1/4:ℝ)*physicalCkgDampedEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
    rw [physicalDllNodeEnergy_oneAtom_zero]
    exact physicalPauliProduct_singleDllAtom_relative_quarter hn w J hH hβ K hK0 k hk1 hk hK hsmall X
  have hp := physicalLocalPauliDllNodePositiveGap_compare_ckgDamped_of_relativeError hn
    (pauliProductHamiltonian w J) hH hβ (fun _ : Unit => Qatlib.Concepts.GibbsSource.CkgBounds.ckgC) (fun _ => 0)
    (fun _ => Qatlib.Concepts.GibbsSource.CkgBounds.ckgC_pos.le) (η := 1/4) (by norm_num) (by norm_num) he
  norm_num only [show (1:ℝ)-1/4=3/4 by norm_num, show (1:ℝ)+1/4=5/4 by norm_num] at hp
  exact hp

end QuantumAlgorithmResearch.GibbsParentHamiltonian
