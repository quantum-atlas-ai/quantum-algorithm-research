import QuantumAlgorithmResearch.GibbsParentHamiltonian.OneAtomGaussianComparison
import QuantumAlgorithmResearch.GibbsParentHamiltonian.SingleNodeQuadraticScalars
import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli


/-!
# Temperature-dependent accuracy of one complete DLL time atom

The quadratic estimate retains x=|β|kK. Decreasing the requested error by
decreasing x is different from arbitrarily fine accuracy at fixed x.
There is no cost claim for preparing the Gaussian proposal or thermal factors.
-/
open MeasureTheory
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open scoped BigOperators MatrixOrder ComplexOrder

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian
variable {n : ℕ} {ι : Type*} [Fintype ι]

/-- Preserve the direction of the error when changing its reference. -/
theorem singleAtom_quadratic_compose {q p g y : ℝ}
    (hy0 : 0 ≤ y) (hy : y ≤ 1/100) (hq : 0 ≤ q) (hg : 0 ≤ g)
    (hf : |p-q| ≤ ((25/2:ℝ)*y)*q)
    (hs : |g-p| ≤ ((15/2:ℝ)*y)*p) : |q-g| ≤ (25*y)*g := by
  have hp := energy_two_sided_of_abs_sub hf
  have ht := energy_two_sided_of_abs_sub hs
  have hl : (1 - 20*y)*q ≤ g := by
    have hw := mul_le_mul_of_nonneg_left hp.1 (show 0 ≤ 1-(15/2:ℝ)*y by linarith)
    nlinarith only [hw,ht.1,mul_nonneg (sq_nonneg y) hq]
  have hu : g ≤ (1+21*y)*q := by
    have hw := mul_le_mul_of_nonneg_left hp.2 (show 0 ≤ 1+(15/2:ℝ)*y by linarith)
    have hsq := mul_nonneg (mul_nonneg hy0 (sub_nonneg.mpr hy)) hq
    nlinarith only [hw,ht.2,hsq,mul_nonneg hy0 hq]
  have hqg : q ≤ (5/4:ℝ)*g := by
    have hh := mul_le_mul_of_nonneg_right hy hq
    nlinarith only [hl,hh]
  apply abs_le.mpr
  constructor
  · by_cases hle : q ≤ g
    · have hm := mul_le_mul_of_nonneg_left hle (show 0 ≤ 21*y by positivity)
      nlinarith only [hu,hm,mul_nonneg hy0 hg]
    · nlinarith only [le_of_not_ge hle,mul_nonneg hy0 hg]
  · have hm := mul_le_mul_of_nonneg_left hqg (show 0 ≤ 20*y by positivity)
    nlinarith only [hl,hm]

/-- At every complex input, with no independent quadrature or form-gap assumption. -/
theorem physicalPauliProduct_singleDllAtom_relative_xsq
    (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K ≤ (1/10 : ℝ))
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    |(Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X) - physicalCkgDampedEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X| ≤ (25*(|β| * (k : ℝ) * K)^2) * physicalCkgDampedEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  let κ := noncommutingPauliSharpRate β K k
  let x := (|β| * (k : ℝ) * K)
  have hx0 : 0 ≤ x := by dsimp [x]; positivity
  have hx : x ≤ 1/10 := hsmall
  have hκ : 0 ≤ κ := noncommutingPauliSharpRate_nonneg β K k
  have ha : |β| * κ ≤ 3*x := singleNode_scaled_rate_le_three_x β K hK0 k hsmall
  have ha2 := pow_le_pow_left₀ (mul_nonneg (abs_nonneg β) hκ) ha 2
  rw [mul_pow,sq_abs] at ha2
  have hz : β^2*κ^2/16 ≤ 9*x^2/16 := by nlinarith only [ha2]
  have hmoment := singleNode_gaussianMoment_le_xsq x (β^2*κ^2/16) hx0 hx (by positivity) hz
  have hQ0 : 0 ≤ (Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X) := mul_nonneg Qatlib.Concepts.GibbsSource.CkgBounds.ckgC_pos.le
    (physicalDllPlainEnergy_nonneg (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X)
  have hf := physicalPauliProductCkgPlain_gaussianFrame_moment_bound hn w J hH hβ K hK0 k hk1 hk hK hsmall X
  rw [gaussianFrameEnvelope_integral] at hf
  have hf' : |physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X - (Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X)| ≤ ((25/2:ℝ)*x^2)*(Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X) :=
    hf.trans (mul_le_mul_of_nonneg_right hmoment hQ0)
  obtain ⟨hrad,heta,hstrip⟩ := noncommutingEven_oneFifth_sideConditions hβ K hK0 k
    (hsmall.trans (by norm_num))
  have hs := physicalPauliProductCkgDampedEnergy_abs_sub_le_noncommuting_evenTime
    hn w J hH hβ K hK0 k hk1 hk hK hrad heta hstrip X
  have hs' : |physicalCkgDampedEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X - physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X| ≤ ((15/2:ℝ)*x^2)*physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X :=
    hs.trans (mul_le_mul_of_nonneg_right (singleNode_sechError_le_xsq β K hK0 k hsmall)
      (physicalCkgPlainEnergy_nonneg (pauliProductHamiltonian w J) hH hβ (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X))
  have hx2 := pow_le_pow_left₀ hx0 hx 2
  apply singleAtom_quadratic_compose (sq_nonneg x) (by norm_num at hx2 ⊢; exact hx2) hQ0
    (physicalCkgDampedEnergy_nonneg (pauliProductHamiltonian w J) hH hβ (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X)
    hf' hs'

/-- The same explicit x² accuracy controls the actual minimum positive spectrum. -/
theorem physicalPauliProduct_singleDllAtom_gap_xsq
    (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K ≤ (1/10 : ℝ)) :
    (1-25*(|β| * (k : ℝ) * K)^2)*physicalLocalPauliCkgDampedPositiveGap n (pauliProductHamiltonian w J) hH β ≤ physicalLocalPauliDllNodePositiveGap n (pauliProductHamiltonian w J) hH β (fun _ : Unit => Qatlib.Concepts.GibbsSource.CkgBounds.ckgC) (fun _ => 0) ∧
      physicalLocalPauliDllNodePositiveGap n (pauliProductHamiltonian w J) hH β (fun _ : Unit => Qatlib.Concepts.GibbsSource.CkgBounds.ckgC) (fun _ => 0) ≤ (1+25*(|β| * (k : ℝ) * K)^2)*physicalLocalPauliCkgDampedPositiveGap n (pauliProductHamiltonian w J) hH β := by
  have hx : 0 ≤ (|β| * (k : ℝ) * K) := by positivity
  have hx2 := pow_le_pow_left₀ hx hsmall 2
  apply physicalLocalPauliDllNodePositiveGap_compare_ckgDamped_of_relativeError
    hn (pauliProductHamiltonian w J) hH hβ (fun _ : Unit => Qatlib.Concepts.GibbsSource.CkgBounds.ckgC) (fun _ => 0)
    (fun _ => Qatlib.Concepts.GibbsSource.CkgBounds.ckgC_pos.le) (by positivity) (by nlinarith only [hx2])
  intro X
  rw [physicalDllNodeEnergy_oneAtom_zero]
  exact physicalPauliProduct_singleDllAtom_relative_xsq hn w J hH hβ K hK0 k hk1 hk hK hsmall X

end QuantumAlgorithmResearch.GibbsParentHamiltonian
