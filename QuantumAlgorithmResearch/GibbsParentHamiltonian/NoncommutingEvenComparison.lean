import QuantumAlgorithmResearch.GibbsParentHamiltonian.NoncommutingEvenEnergy
import QuantumAlgorithmResearch.GibbsParentHamiltonian.NoncommutingEvenIntegration
import QuantumAlgorithmResearch.GibbsParentHamiltonian.PhysicalTimeAverageGapLower
import QuantumAlgorithmResearch.GibbsParentHamiltonian.PhysicalCkgGapComparison
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli


/-!
# Complete original-model DLL/CKG even-time endpoints at x = β k K ≤ 1 / 5

This module closes the recovered even-time chain into the complete ORIGINAL
physical model endpoints, not only generic premises. The genuine even-time
deviation `physicalDllTimePlainEnergy_evenTime_deviation_le_noncommuting`
(the original word Hamiltonian `w`, `J`, the original Gibbs state, the
original `normalizedLocalPauli` proposals with the exact `1 / (6 * n)`
factor, every complex input `X`, arbitrary word repeats and only the support
cardinality bound `k`) is the actual `htime` input of the generic sech
integration `physicalDllDampedEnergy_abs_sub_le_of_evenTimeError`, with
`evenTimeCoerciveBound` definitionally equal to
`noncommutingEvenGaussianRatio`. The result is the absolute energy deviation
with the ACTUAL integrated source error
`noncommutingEvenSourceError β (noncommutingPauliSharpRate β K k)`, hence the
two-sided energy sandwiches for both families (DLL and CKG), and — through
the internally proved kernels, coercivity and gap transport — the exact
physical minimum-positive-gap upper/lower/absolute deviation for both
families. Only total Hamiltonian Hermiticity is assumed: no `hpair`, no
`Nodup`, no termwise Hermiticity, no external `hM`, `hinc`, `hcmp` or
form-gap input.

The general statements carry the original radius `|β| * k * K < 2`, the
proved centered window `etaCentered β (noncommutingPauliSharpRate β K k) < 1`
and the rate strip `β * noncommutingPauliSharpRate β K k < Real.pi`. The
closed wrappers at `|β| * k * K ≤ 1 / 5` discharge all three from the local
model through the rational scalar budget
`noncommutingEvenSourceError_lt_half_oneFifth`, giving 1/2–3/2 energies and
the actual chain `delta_plain <= delta_damped <= 3 / 2 * delta_plain` (the
lower spectral fact is separate from any Loewner order of the parents). At
zero local strength `K = 0` the same chain degenerates to exact energy and
gap equality. All physical endpoints keep `β > 0`. No recovered theorem is
changed here, and the stronger old `x <= 1 / 8` endpoint is never used to
assume the `1 / 5` window.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open MeasureTheory Matrix
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.Elementwise

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

variable {n : ℕ} {ι : Type*} [Fintype ι]

/-! ## Generic scalar assembly for two-sided sandwiches -/

/-- An absolute relative deviation `|a - b| <= delta * b` is exactly the
two-sided sandwich `(1 - delta) * b <= a <= (1 + delta) * b`. -/
theorem energy_two_sided_of_abs_sub {a b δ : ℝ} (hab : |a - b| ≤ δ * b) :
    (1 - δ) * b ≤ a ∧ a ≤ (1 + δ) * b := by
  have h := abs_le.mp hab
  constructor
  · have h1 : (1 - δ) * b = b - δ * b := by ring
    rw [h1]
    linarith
  · have h2 : (1 + δ) * b = b + δ * b := by ring
    rw [h2]
    linarith

/-- Reciproric assembly: a two-sided sandwich gives back the absolute
relative deviation. -/
theorem energy_abs_sub_of_two_sided {a b δ : ℝ}
    (hlo : (1 - δ) * b ≤ a) (hup : a ≤ (1 + δ) * b) : |a - b| ≤ δ * b := by
  rw [abs_le]
  constructor
  · have h1 : (1 - δ) * b = b - δ * b := by ring
    rw [h1] at hlo
    linarith
  · have h2 : (1 + δ) * b = b + δ * b := by ring
    rw [h2] at hup
    linarith

/-- If `g <= d <= (1 + delta) * g` then the absolute gap deviation is at most
`delta * g`, since `g <= d` fixes the sign. -/
theorem gap_abs_deviation_of_le {g d δ : ℝ} (hle : g ≤ d)
    (hup : d ≤ (1 + δ) * g) : |d - g| ≤ δ * g := by
  rw [abs_of_nonneg (sub_nonneg.mpr hle)]
  have h2 : (1 + δ) * g = g + δ * g := by ring
  rw [h2] at hup
  linarith

/-! ## The general even-time DLL endpoint with the actual source error -/

/-- Absolute energy deviation of the complete ORIGINAL physical DLL family
with the actual integrated source error: for the original word Hamiltonian,
the original Gibbs state, the original `normalizedLocalPauli` proposals and
every complex input `X`,

`|E_damped - E_plain| <= noncommutingEvenSourceError beta kappa * E_plain`,
`kappa = noncommutingPauliSharpRate beta K k`,

where the error is the genuinely quadratic even-time budget integrated
against the actual normalized physical sech density. No external time-error,
comparison or gap premise is supplied. -/
theorem physicalPauliProductDllDampedEnergy_abs_sub_le_noncommuting_evenTime
    (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hrad : |β| * (k : ℝ) * K < 2)
    (heta : etaCentered β (noncommutingPauliSharpRate β K k) < 1)
    (hstrip : β * noncommutingPauliSharpRate β K k < Real.pi)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    |physicalDllDampedEnergy (pauliProductHamiltonian w J) hH β
          (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X -
        physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β
          (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X| ≤
      noncommutingEvenSourceError β (noncommutingPauliSharpRate β K k) *
        physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β
          (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X :=
  physicalDllDampedEnergy_abs_sub_le_of_evenTimeError hβ
    (noncommutingPauliSharpRate_nonneg β K k) heta hstrip
    (pauliProductHamiltonian w J) hH (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n)
    (fun t Z => physicalDllTimePlainEnergy_evenTime_deviation_le_noncommuting
      hn w J hH β K hK0 k hk1 hk hK hrad heta t Z) X

/-- Two-sided complete DLL energies with the actual source error:
`(1 - delta) * E_plain <= E_damped <= (1 + delta) * E_plain` for every
complex input. -/
theorem physicalPauliProductDllDampedEnergy_two_sided_noncommuting_evenTime
    (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hrad : |β| * (k : ℝ) * K < 2)
    (heta : etaCentered β (noncommutingPauliSharpRate β K k) < 1)
    (hstrip : β * noncommutingPauliSharpRate β K k < Real.pi)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    (1 - noncommutingEvenSourceError β (noncommutingPauliSharpRate β K k)) *
          physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β
            (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
        physicalDllDampedEnergy (pauliProductHamiltonian w J) hH β
          (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ∧
      physicalDllDampedEnergy (pauliProductHamiltonian w J) hH β
          (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
        (1 + noncommutingEvenSourceError β (noncommutingPauliSharpRate β K k)) *
          physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β
            (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X :=
  energy_two_sided_of_abs_sub
    (physicalPauliProductDllDampedEnergy_abs_sub_le_noncommuting_evenTime
      hn w J hH hβ K hK0 k hk1 hk hK hrad heta hstrip X)

/-! ## The general even-time CKG endpoints for the same original model -/

/-- Two-sided complete CKG energies with the actual source error; the lower
factor is transported by the positive Gaussian frame and the upper factor by
the exact complete-proposal source bridge. -/
theorem physicalPauliProductCkgDampedEnergy_two_sided_noncommuting_evenTime
    (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hrad : |β| * (k : ℝ) * K < 2)
    (heta : etaCentered β (noncommutingPauliSharpRate β K k) < 1)
    (hstrip : β * noncommutingPauliSharpRate β K k < Real.pi)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    (1 - noncommutingEvenSourceError β (noncommutingPauliSharpRate β K k)) *
          physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β
            (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
        physicalCkgDampedEnergy (pauliProductHamiltonian w J) hH β
          (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ∧
      physicalCkgDampedEnergy (pauliProductHamiltonian w J) hH β
          (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
        (1 + noncommutingEvenSourceError β (noncommutingPauliSharpRate β K k)) *
          physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β
            (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  haveI : NeZero (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) :=
    NeZero.of_pos (lt_trans (by norm_num : (0:ℕ) < 1) (one_lt_localPauliDimension hn))
  have htwo := physicalPauliProductDllDampedEnergy_two_sided_noncommuting_evenTime
    hn w J hH hβ K hK0 k hk1 hk hK hrad heta hstrip
  refine ⟨?_, ?_⟩
  · exact physicalCkg_lower_comparison_of_physicalDll_lower_comparison
      (pauliProductHamiltonian w J) hH β
      (1 - noncommutingEvenSourceError β (noncommutingPauliSharpRate β K k))
      (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) (fun Y => (htwo Y).1) X
  · exact localPauliCkg_comparison_of_dll n (pauliProductHamiltonian w J) hH β
      (1 + noncommutingEvenSourceError β (noncommutingPauliSharpRate β K k))
      (fun Y => (htwo Y).2) X

/-- Absolute energy deviation of the complete ORIGINAL physical CKG family
with the same actual source error, transported through the exact positive
Gaussian frame. -/
theorem physicalPauliProductCkgDampedEnergy_abs_sub_le_noncommuting_evenTime
    (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hrad : |β| * (k : ℝ) * K < 2)
    (heta : etaCentered β (noncommutingPauliSharpRate β K k) < 1)
    (hstrip : β * noncommutingPauliSharpRate β K k < Real.pi)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    |physicalCkgDampedEnergy (pauliProductHamiltonian w J) hH β
          (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X -
        physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β
          (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X| ≤
      noncommutingEvenSourceError β (noncommutingPauliSharpRate β K k) *
        physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β
          (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  have htwo := physicalPauliProductCkgDampedEnergy_two_sided_noncommuting_evenTime
    hn w J hH hβ K hK0 k hk1 hk hK hrad heta hstrip X
  exact energy_abs_sub_of_two_sided htwo.1 htwo.2

/-! ## Plain DLL kernel line and actual minimum positive gaps -/

/-- The complete comparison identifies the plain DLL kernel with the Gibbs
square-root line in this even-time regime. -/
theorem physicalPauliProductDllPlainEnergy_eq_zero_iff_noncommuting_evenTime
    (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hrad : |β| * (k : ℝ) * K < 2)
    (heta : etaCentered β (noncommutingPauliSharpRate β K k) < 1)
    (hstrip : β * noncommutingPauliSharpRate β K k < Real.pi)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β
        (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X = 0 ↔
      ∃ c : ℂ, X = c • CFC.sqrt (hermGibbs (pauliProductHamiltonian w J) hH β) := by
  have htwo := physicalPauliProductDllDampedEnergy_two_sided_noncommuting_evenTime
    hn w J hH hβ K hK0 k hk1 hk hK hrad heta hstrip
  have hupper : ∀ Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n),
      physicalDllDampedEnergy (pauliProductHamiltonian w J) hH β
          (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) Y ≤
        (1 + noncommutingEvenSourceError β (noncommutingPauliSharpRate β K k)) *
          physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β
            (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) Y := fun Y => (htwo Y).2
  constructor
  · intro hzero
    have hle := hupper X
    rw [hzero, mul_zero] at hle
    have hd := le_antisymm hle
      (physicalDllDampedEnergy_nonneg (pauliProductHamiltonian w J) hH hβ
        (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X)
    exact (physicalLocalPauliDllDampedEnergy_eq_zero_iff
      hn (pauliProductHamiltonian w J) hH hβ X).mp hd
  · rintro ⟨c, rfl⟩
    rw [physicalDllPlainEnergy_eq_parentOp, physicalDllPlainParentOp_smul_gibbsRoot]
    simp only [Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re]

/-- Actual minimum-positive DLL gaps of the original complete normalized
family: strict plain positivity, the lower spectral fact
`delta_plain <= delta_damped` (from the normalized positive time average, not
from any Loewner order), the upper transport
`delta_damped <= (1 + delta) * delta_plain`, and the absolute deviation
`|delta_damped - delta_plain| <= delta * delta_plain`, all with the actual
source error `delta = noncommutingEvenSourceError beta kappa`. -/
theorem physicalPauliProductDllPositiveGap_comparison_noncommuting_evenTime
    (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hrad : |β| * (k : ℝ) * K < 2)
    (heta : etaCentered β (noncommutingPauliSharpRate β K k) < 1)
    (hstrip : β * noncommutingPauliSharpRate β K k < Real.pi) :
    0 < physicalLocalPauliDllPlainPositiveGap n (pauliProductHamiltonian w J) hH β ∧
      physicalLocalPauliDllPlainPositiveGap n (pauliProductHamiltonian w J) hH β ≤
        physicalLocalPauliDllDampedPositiveGap n (pauliProductHamiltonian w J) hH β ∧
      physicalLocalPauliDllDampedPositiveGap n (pauliProductHamiltonian w J) hH β ≤
        (1 + noncommutingEvenSourceError β (noncommutingPauliSharpRate β K k)) *
          physicalLocalPauliDllPlainPositiveGap n (pauliProductHamiltonian w J) hH β ∧
      |physicalLocalPauliDllDampedPositiveGap n (pauliProductHamiltonian w J) hH β -
          physicalLocalPauliDllPlainPositiveGap n (pauliProductHamiltonian w J) hH β| ≤
        noncommutingEvenSourceError β (noncommutingPauliSharpRate β K k) *
          physicalLocalPauliDllPlainPositiveGap n (pauliProductHamiltonian w J) hH β := by
  have hcmp : ∀ X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n),
      physicalDllDampedEnergy (pauliProductHamiltonian w J) hH β
          (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
        (1 + noncommutingEvenSourceError β (noncommutingPauliSharpRate β K k)) *
          physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β
            (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := fun X =>
    (physicalPauliProductDllDampedEnergy_two_sided_noncommuting_evenTime
      hn w J hH hβ K hK0 k hk1 hk hK hrad heta hstrip X).2
  have hpos := physicalLocalPauliDllPlainPositiveGap_pos_of_comparison
    hn (pauliProductHamiltonian w J) hH hβ hcmp
  have hlow := physicalLocalPauliDllPlainPositiveGap_le_dampedPositiveGap_of_comparison
    hn (pauliProductHamiltonian w J) hH hβ hcmp
  have hup := physicalLocalPauliDllPositiveGap_comparison_general
    hn (pauliProductHamiltonian w J) hH hβ hcmp
  refine ⟨hpos, hlow, hup, ?_⟩
  exact gap_abs_deviation_of_le hlow hup

/-- Actual minimum-positive CKG gaps of the same original complete model:
`0 < delta_plain`, `delta_plain <= delta_damped`,
`delta_damped <= (1 + delta) * delta_plain` and the absolute deviation, all
derived through the internally proved kernels and coercivity. -/
theorem physicalPauliProductCkgPositiveGap_comparison_noncommuting_evenTime
    (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hrad : |β| * (k : ℝ) * K < 2)
    (heta : etaCentered β (noncommutingPauliSharpRate β K k) < 1)
    (hstrip : β * noncommutingPauliSharpRate β K k < Real.pi) :
    0 < physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β ∧
      physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β ≤
        physicalLocalPauliCkgDampedPositiveGap n (pauliProductHamiltonian w J) hH β ∧
      physicalLocalPauliCkgDampedPositiveGap n (pauliProductHamiltonian w J) hH β ≤
        (1 + noncommutingEvenSourceError β (noncommutingPauliSharpRate β K k)) *
          physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β ∧
      |physicalLocalPauliCkgDampedPositiveGap n (pauliProductHamiltonian w J) hH β -
          physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β| ≤
        noncommutingEvenSourceError β (noncommutingPauliSharpRate β K k) *
          physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β := by
  have htwo := physicalPauliProductCkgDampedEnergy_two_sided_noncommuting_evenTime
    hn w J hH hβ K hK0 k hk1 hk hK hrad heta hstrip
  have hcmp : ∀ X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n),
      physicalCkgDampedEnergy (pauliProductHamiltonian w J) hH β
          (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
        (1 + noncommutingEvenSourceError β (noncommutingPauliSharpRate β K k)) *
          physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β
            (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := fun X => (htwo X).2
  have hδ : 0 ≤ noncommutingEvenSourceError β (noncommutingPauliSharpRate β K k) :=
    noncommutingEvenSourceError_nonneg β (noncommutingPauliSharpRate β K k) heta
      (by rwa [abs_of_pos hβ])
  have hc : 0 < 1 + noncommutingEvenSourceError β (noncommutingPauliSharpRate β K k) := by
    linarith
  have hpos := physicalLocalPauliCkgPlainPositiveGap_pos
    hn (pauliProductHamiltonian w J) hH hβ
  have hlow := physicalLocalPauliCkgPlainPositiveGap_le_dampedPositiveGap
    hn (pauliProductHamiltonian w J) hH hβ
  have hup0 := physicalLocalPauliCkgPositiveGap_comparison
    hn (pauliProductHamiltonian w J) hH hβ
    (1 + noncommutingEvenSourceError β (noncommutingPauliSharpRate β K k)) hc hcmp
  have hup : physicalLocalPauliCkgDampedPositiveGap n (pauliProductHamiltonian w J) hH β ≤
      (1 + noncommutingEvenSourceError β (noncommutingPauliSharpRate β K k)) *
        physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β :=
    ((div_le_iff₀ hc).mp hup0).trans_eq (mul_comm _ _)
  refine ⟨hpos, hlow, hup, ?_⟩
  exact gap_abs_deviation_of_le hlow hup

/-! ## Closed window x = |beta| k K <= 1 / 5 -/

/-- All three general side conditions are discharged from the local model on
the closed window `|beta| * k * K <= 1 / 5`: the original radius, the proved
centered window `etaCentered beta kappa < 1` and the rate strip
`beta * kappa < Real.pi`, with `kappa = noncommutingPauliSharpRate beta K k`.
No stronger old `x <= 1 / 8` endpoint is used. -/
theorem noncommutingEven_oneFifth_sideConditions
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ)
    (hsmall : |β| * (k : ℝ) * K ≤ (1 / 5 : ℝ)) :
    |β| * (k : ℝ) * K < 2 ∧
      etaCentered β (noncommutingPauliSharpRate β K k) < 1 ∧
      β * noncommutingPauliSharpRate β K k < Real.pi := by
  have ha : |β| * noncommutingPauliSharpRate β K k ≤ (22 / 35 : ℝ) :=
    noncommutingPauliSharpRate_scaled_le_twenty_two_thirty_fifths β K hK0 k hsmall
  have heta : etaCentered β (noncommutingPauliSharpRate β K k) < 1 :=
    lt_of_le_of_lt (etaCentered_le_oneFifth_budget β (noncommutingPauliSharpRate β K k)
      (noncommutingPauliSharpRate_nonneg β K k) ha) (by norm_num)
  have hstrip : β * noncommutingPauliSharpRate β K k < Real.pi := by
    have habs := ha
    rw [abs_of_pos hβ] at habs
    have hpi : (25 / 8 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_d2]
    have hcmp : (22 / 35 : ℝ) < (25 / 8 : ℝ) := by norm_num
    linarith
  exact ⟨by linarith, heta, hstrip⟩

/-- Closed-window two-sided DLL energies: on `|beta| * k * K <= 1 / 5` the
actual source error is below `1 / 2`, so the complete original DLL family has
`1 / 2 <= E_damped / E_plain <= 3 / 2` on every complex input. -/
theorem physicalPauliProductDllDampedEnergy_two_sided_noncommuting_even_oneFifth
    (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K ≤ (1 / 5 : ℝ))
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    (1 / 2 : ℝ) * physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β
          (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
        physicalDllDampedEnergy (pauliProductHamiltonian w J) hH β
          (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ∧
      physicalDllDampedEnergy (pauliProductHamiltonian w J) hH β
          (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
        (3 / 2 : ℝ) * physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β
          (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  obtain ⟨hrad, heta, hstrip⟩ := noncommutingEven_oneFifth_sideConditions hβ K hK0 k hsmall
  have hδ : noncommutingEvenSourceError β (noncommutingPauliSharpRate β K k) < 1 / 2 :=
    noncommutingEvenSourceError_lt_half_oneFifth β K hK0 k hsmall
  have hδ0 : 0 ≤ noncommutingEvenSourceError β (noncommutingPauliSharpRate β K k) :=
    noncommutingEvenSourceError_nonneg β (noncommutingPauliSharpRate β K k) heta
      (by rwa [abs_of_pos hβ])
  have hE0 : 0 ≤ physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β
      (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X :=
    physicalDllPlainEnergy_nonneg (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X
  have htwo := physicalPauliProductDllDampedEnergy_two_sided_noncommuting_evenTime
    hn w J hH hβ K hK0 k hk1 hk hK hrad heta hstrip X
  have hmul := mul_le_mul_of_nonneg_right (le_of_lt hδ) hE0
  constructor
  · have h1 : (1 - noncommutingEvenSourceError β (noncommutingPauliSharpRate β K k)) *
        physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X =
        physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X -
        noncommutingEvenSourceError β (noncommutingPauliSharpRate β K k) *
          physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β
            (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by ring
    rw [h1] at htwo
    nlinarith
  · have h2 : (1 + noncommutingEvenSourceError β (noncommutingPauliSharpRate β K k)) *
        physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X =
        physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X +
        noncommutingEvenSourceError β (noncommutingPauliSharpRate β K k) *
          physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β
            (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by ring
    rw [h2] at htwo
    nlinarith

/-- Closed-window two-sided CKG energies: `1 / 2 <= E_damped / E_plain <= 3 / 2`
for the complete original CKG family on the same window. -/
theorem physicalPauliProductCkgDampedEnergy_two_sided_noncommuting_even_oneFifth
    (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K ≤ (1 / 5 : ℝ))
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    (1 / 2 : ℝ) * physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β
          (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
        physicalCkgDampedEnergy (pauliProductHamiltonian w J) hH β
          (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ∧
      physicalCkgDampedEnergy (pauliProductHamiltonian w J) hH β
          (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
        (3 / 2 : ℝ) * physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β
          (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  obtain ⟨hrad, heta, hstrip⟩ := noncommutingEven_oneFifth_sideConditions hβ K hK0 k hsmall
  have hδ : noncommutingEvenSourceError β (noncommutingPauliSharpRate β K k) < 1 / 2 :=
    noncommutingEvenSourceError_lt_half_oneFifth β K hK0 k hsmall
  have hδ0 : 0 ≤ noncommutingEvenSourceError β (noncommutingPauliSharpRate β K k) :=
    noncommutingEvenSourceError_nonneg β (noncommutingPauliSharpRate β K k) heta
      (by rwa [abs_of_pos hβ])
  have hE0 : 0 ≤ physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β
      (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X :=
    physicalCkgPlainEnergy_nonneg (pauliProductHamiltonian w J) hH hβ
      (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X
  have htwo := physicalPauliProductCkgDampedEnergy_two_sided_noncommuting_evenTime
    hn w J hH hβ K hK0 k hk1 hk hK hrad heta hstrip X
  have hmul := mul_le_mul_of_nonneg_right (le_of_lt hδ) hE0
  constructor
  · have h1 : (1 - noncommutingEvenSourceError β (noncommutingPauliSharpRate β K k)) *
        physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X =
        physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X -
        noncommutingEvenSourceError β (noncommutingPauliSharpRate β K k) *
          physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β
            (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by ring
    rw [h1] at htwo
    nlinarith
  · have h2 : (1 + noncommutingEvenSourceError β (noncommutingPauliSharpRate β K k)) *
        physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X =
        physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X +
        noncommutingEvenSourceError β (noncommutingPauliSharpRate β K k) *
          physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β
            (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by ring
    rw [h2] at htwo
    nlinarith

/-- Closed-window DLL absolute deviation: `|E_damped - E_plain| <= 1/2 E_plain`. -/
theorem physicalPauliProductDllDampedEnergy_abs_sub_le_noncommuting_even_oneFifth
    (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K ≤ (1 / 5 : ℝ))
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    |physicalDllDampedEnergy (pauliProductHamiltonian w J) hH β
          (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X -
        physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β
          (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X| ≤
      (1 / 2 : ℝ) * physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β
        (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  obtain ⟨hrad, heta, hstrip⟩ := noncommutingEven_oneFifth_sideConditions hβ K hK0 k hsmall
  have hδ : noncommutingEvenSourceError β (noncommutingPauliSharpRate β K k) < 1 / 2 :=
    noncommutingEvenSourceError_lt_half_oneFifth β K hK0 k hsmall
  have hδ0 : 0 ≤ noncommutingEvenSourceError β (noncommutingPauliSharpRate β K k) :=
    noncommutingEvenSourceError_nonneg β (noncommutingPauliSharpRate β K k) heta
      (by rwa [abs_of_pos hβ])
  have hE0 : 0 ≤ physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β
      (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X :=
    physicalDllPlainEnergy_nonneg (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X
  exact (physicalPauliProductDllDampedEnergy_abs_sub_le_noncommuting_evenTime
      hn w J hH hβ K hK0 k hk1 hk hK hrad heta hstrip X).trans
    (mul_le_mul_of_nonneg_right (le_of_lt hδ) hE0)

/-- Closed-window CKG absolute deviation: `|E_damped - E_plain| <= 1/2 E_plain`. -/
theorem physicalPauliProductCkgDampedEnergy_abs_sub_le_noncommuting_even_oneFifth
    (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K ≤ (1 / 5 : ℝ))
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    |physicalCkgDampedEnergy (pauliProductHamiltonian w J) hH β
          (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X -
        physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β
          (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X| ≤
      (1 / 2 : ℝ) * physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β
        (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  obtain ⟨hrad, heta, hstrip⟩ := noncommutingEven_oneFifth_sideConditions hβ K hK0 k hsmall
  have hδ : noncommutingEvenSourceError β (noncommutingPauliSharpRate β K k) < 1 / 2 :=
    noncommutingEvenSourceError_lt_half_oneFifth β K hK0 k hsmall
  have hδ0 : 0 ≤ noncommutingEvenSourceError β (noncommutingPauliSharpRate β K k) :=
    noncommutingEvenSourceError_nonneg β (noncommutingPauliSharpRate β K k) heta
      (by rwa [abs_of_pos hβ])
  have hE0 : 0 ≤ physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β
      (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X :=
    physicalCkgPlainEnergy_nonneg (pauliProductHamiltonian w J) hH hβ
      (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X
  exact (physicalPauliProductCkgDampedEnergy_abs_sub_le_noncommuting_evenTime
      hn w J hH hβ K hK0 k hk1 hk hK hrad heta hstrip X).trans
    (mul_le_mul_of_nonneg_right (le_of_lt hδ) hE0)

/-- Closed-window plain DLL kernel line at `x <= 1 / 5`. -/
theorem physicalPauliProductDllPlainEnergy_eq_zero_iff_noncommuting_even_oneFifth
    (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K ≤ (1 / 5 : ℝ))
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β
        (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X = 0 ↔
      ∃ c : ℂ, X = c • CFC.sqrt (hermGibbs (pauliProductHamiltonian w J) hH β) := by
  obtain ⟨hrad, heta, hstrip⟩ := noncommutingEven_oneFifth_sideConditions hβ K hK0 k hsmall
  exact physicalPauliProductDllPlainEnergy_eq_zero_iff_noncommuting_evenTime
    hn w J hH hβ K hK0 k hk1 hk hK hrad heta hstrip X

/-- Closed-window actual DLL minimum positive gaps at `x <= 1 / 5`:
`0 < delta_plain <= delta_damped <= 3/2 delta_plain` and the absolute
deviation `|delta_damped - delta_plain| <= 1/2 delta_plain`. The lower fact
`delta_plain <= delta_damped` is the spectral consequence of the normalized
positive time average, separate from any Loewner order. -/
theorem physicalPauliProductDllPositiveGap_comparison_noncommuting_even_oneFifth
    (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K ≤ (1 / 5 : ℝ)) :
    0 < physicalLocalPauliDllPlainPositiveGap n (pauliProductHamiltonian w J) hH β ∧
      physicalLocalPauliDllPlainPositiveGap n (pauliProductHamiltonian w J) hH β ≤
        physicalLocalPauliDllDampedPositiveGap n (pauliProductHamiltonian w J) hH β ∧
      physicalLocalPauliDllDampedPositiveGap n (pauliProductHamiltonian w J) hH β ≤
        (3 / 2 : ℝ) * physicalLocalPauliDllPlainPositiveGap n (pauliProductHamiltonian w J) hH β ∧
      |physicalLocalPauliDllDampedPositiveGap n (pauliProductHamiltonian w J) hH β -
          physicalLocalPauliDllPlainPositiveGap n (pauliProductHamiltonian w J) hH β| ≤
        (1 / 2 : ℝ) * physicalLocalPauliDllPlainPositiveGap n (pauliProductHamiltonian w J) hH β := by
  obtain ⟨hrad, heta, hstrip⟩ := noncommutingEven_oneFifth_sideConditions hβ K hK0 k hsmall
  have hδ : noncommutingEvenSourceError β (noncommutingPauliSharpRate β K k) < 1 / 2 :=
    noncommutingEvenSourceError_lt_half_oneFifth β K hK0 k hsmall
  have hchain := physicalPauliProductDllPositiveGap_comparison_noncommuting_evenTime
    hn w J hH hβ K hK0 k hk1 hk hK hrad heta hstrip
  obtain ⟨hpos, hlow, hup, hab⟩ := hchain
  have hpos0 := hpos.le
  have hmul := mul_le_mul_of_nonneg_right (le_of_lt hδ) hpos0
  refine ⟨hpos, hlow, ?_, ?_⟩
  · nlinarith
  · exact hab.trans hmul

/-- Closed-window actual CKG minimum positive gaps at `x <= 1 / 5`:
`0 < delta_plain <= delta_damped <= 3/2 delta_plain` with the same absolute
deviation. -/
theorem physicalPauliProductCkgPositiveGap_comparison_noncommuting_even_oneFifth
    (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K ≤ (1 / 5 : ℝ)) :
    0 < physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β ∧
      physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β ≤
        physicalLocalPauliCkgDampedPositiveGap n (pauliProductHamiltonian w J) hH β ∧
      physicalLocalPauliCkgDampedPositiveGap n (pauliProductHamiltonian w J) hH β ≤
        (3 / 2 : ℝ) * physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β ∧
      |physicalLocalPauliCkgDampedPositiveGap n (pauliProductHamiltonian w J) hH β -
          physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β| ≤
        (1 / 2 : ℝ) * physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β := by
  obtain ⟨hrad, heta, hstrip⟩ := noncommutingEven_oneFifth_sideConditions hβ K hK0 k hsmall
  have hδ : noncommutingEvenSourceError β (noncommutingPauliSharpRate β K k) < 1 / 2 :=
    noncommutingEvenSourceError_lt_half_oneFifth β K hK0 k hsmall
  have hchain := physicalPauliProductCkgPositiveGap_comparison_noncommuting_evenTime
    hn w J hH hβ K hK0 k hk1 hk hK hrad heta hstrip
  obtain ⟨hpos, hlow, hup, hab⟩ := hchain
  have hpos0 := hpos.le
  have hmul := mul_le_mul_of_nonneg_right (le_of_lt hδ) hpos0
  refine ⟨hpos, hlow, ?_, ?_⟩
  · nlinarith
  · exact hab.trans hmul

/-! ## Zero local strength K = 0: exact energy and gap equality -/

/-- At zero local strength the sharp rate vanishes. -/
theorem noncommutingPauliSharpRate_zero_strength (β : ℝ) (k : ℕ) :
    noncommutingPauliSharpRate β 0 k = 0 := by
  simp [noncommutingPauliSharpRate]

/-- At zero local strength the even-time source error vanishes and the
complete original DLL damped energy equals the plain energy exactly. -/
theorem physicalPauliProductDllDampedEnergy_eq_plain_noncommuting_zero_strength
    (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ (0 : ℝ))
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalDllDampedEnergy (pauliProductHamiltonian w J) hH β
        (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X =
      physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β
        (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  have heta : etaCentered β (noncommutingPauliSharpRate β 0 k) < 1 := by
    rw [noncommutingPauliSharpRate_zero_strength]
    have h0 : etaCentered β 0 = 0 := by
      unfold etaCentered
      simp
    rw [h0]
    norm_num
  have hstrip : β * noncommutingPauliSharpRate β 0 k < Real.pi := by
    rw [noncommutingPauliSharpRate_zero_strength, mul_zero]
    exact Real.pi_pos
  have h := physicalPauliProductDllDampedEnergy_abs_sub_le_noncommuting_evenTime
    hn w J hH hβ (0 : ℝ) (by norm_num) k hk1 hk hK (by norm_num) heta hstrip X
  rw [noncommutingPauliSharpRate_zero_strength, noncommutingEvenSourceError_zero_rate,
    zero_mul] at h
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h (abs_nonneg _)))

/-- At zero local strength the complete original CKG damped energy equals the
plain energy exactly. -/
theorem physicalPauliProductCkgDampedEnergy_eq_plain_noncommuting_zero_strength
    (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ (0 : ℝ))
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalCkgDampedEnergy (pauliProductHamiltonian w J) hH β
        (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X =
      physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β
        (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  have heta : etaCentered β (noncommutingPauliSharpRate β 0 k) < 1 := by
    rw [noncommutingPauliSharpRate_zero_strength]
    have h0 : etaCentered β 0 = 0 := by
      unfold etaCentered
      simp
    rw [h0]
    norm_num
  have hstrip : β * noncommutingPauliSharpRate β 0 k < Real.pi := by
    rw [noncommutingPauliSharpRate_zero_strength, mul_zero]
    exact Real.pi_pos
  have h := physicalPauliProductCkgDampedEnergy_abs_sub_le_noncommuting_evenTime
    hn w J hH hβ (0 : ℝ) (by norm_num) k hk1 hk hK (by norm_num) heta hstrip X
  rw [noncommutingPauliSharpRate_zero_strength, noncommutingEvenSourceError_zero_rate,
    zero_mul] at h
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h (abs_nonneg _)))

/-- At zero local strength the actual DLL minimum positive gaps coincide,
while the plain gap stays strictly positive. -/
theorem physicalPauliProductDllPositiveGap_eq_noncommuting_zero_strength
    (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ (0 : ℝ)) :
    0 < physicalLocalPauliDllPlainPositiveGap n (pauliProductHamiltonian w J) hH β ∧
      physicalLocalPauliDllDampedPositiveGap n (pauliProductHamiltonian w J) hH β =
        physicalLocalPauliDllPlainPositiveGap n (pauliProductHamiltonian w J) hH β := by
  have heta : etaCentered β (noncommutingPauliSharpRate β 0 k) < 1 := by
    rw [noncommutingPauliSharpRate_zero_strength]
    have h0 : etaCentered β 0 = 0 := by
      unfold etaCentered
      simp
    rw [h0]
    norm_num
  have hstrip : β * noncommutingPauliSharpRate β 0 k < Real.pi := by
    rw [noncommutingPauliSharpRate_zero_strength, mul_zero]
    exact Real.pi_pos
  have hchain := physicalPauliProductDllPositiveGap_comparison_noncommuting_evenTime
    hn w J hH hβ (0 : ℝ) (by norm_num) k hk1 hk hK (by norm_num) heta hstrip
  rw [noncommutingPauliSharpRate_zero_strength, noncommutingEvenSourceError_zero_rate] at hchain
  simp only [add_zero, one_mul, zero_mul] at hchain
  obtain ⟨hpos, hlow, hup, _⟩ := hchain
  exact ⟨hpos, le_antisymm hup hlow⟩

/-- At zero local strength the actual CKG minimum positive gaps coincide,
while the plain gap stays strictly positive. -/
theorem physicalPauliProductCkgPositiveGap_eq_noncommuting_zero_strength
    (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ (0 : ℝ)) :
    0 < physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β ∧
      physicalLocalPauliCkgDampedPositiveGap n (pauliProductHamiltonian w J) hH β =
        physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β := by
  have heta : etaCentered β (noncommutingPauliSharpRate β 0 k) < 1 := by
    rw [noncommutingPauliSharpRate_zero_strength]
    have h0 : etaCentered β 0 = 0 := by
      unfold etaCentered
      simp
    rw [h0]
    norm_num
  have hstrip : β * noncommutingPauliSharpRate β 0 k < Real.pi := by
    rw [noncommutingPauliSharpRate_zero_strength, mul_zero]
    exact Real.pi_pos
  have hchain := physicalPauliProductCkgPositiveGap_comparison_noncommuting_evenTime
    hn w J hH hβ (0 : ℝ) (by norm_num) k hk1 hk hK (by norm_num) heta hstrip
  rw [noncommutingPauliSharpRate_zero_strength, noncommutingEvenSourceError_zero_rate] at hchain
  simp only [add_zero, one_mul, zero_mul] at hchain
  obtain ⟨hpos, hlow, hup, _⟩ := hchain
  exact ⟨hpos, le_antisymm hup hlow⟩

end QuantumAlgorithmResearch.GibbsParentHamiltonian
