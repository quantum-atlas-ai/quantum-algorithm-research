import QuantumAlgorithmResearch.GibbsParentHamiltonian.NoncommutingEvenComparison
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli


/-! Strict literal consumers for the complete original-model DLL/CKG
even-time comparison chain (file
`NoncommutingEvenComparison.lean`).

Section 1 restates every general endpoint with its full literal type under
the original premises only: total Hermiticity of the original word
Hamiltonian `w`, `J`, `k > 0` input support-cardinality bound (arbitrary word
repeats), incident strength bound `K`, the original radius
`|beta| * k * K < 2`, the proved centered window
`etaCentered beta (noncommutingPauliSharpRate beta K k) < 1` and the rate
strip `beta * noncommutingPauliSharpRate beta K k < Real.pi`. The absolute
energy deviation carries the ACTUAL integrated source error
`noncommutingEvenSourceError beta (noncommutingPauliSharpRate beta K k)`.
No pairwise commutation, no `Nodup`, no termwise Hermiticity, no supplied
multiplier `M`, no external `hM`, `hinc`, `hcmp` or form-gap premise appears
anywhere.

Section 2 does the same for the closed window `|beta| * k * K <= 1 / 5`,
where the scalar `noncommutingEvenSourceError_lt_half_oneFifth` gives the
1/2–3/2 energy sandwiches for both families and the actual gap chain
`delta_plain <= delta_damped <= 3/2 delta_plain` (the lower spectral fact is
separate from any Loewner order), with absolute gap deviation at most
`1/2 delta_plain`.

Section 3 instantiates the exact closed boundary `|beta| * k * K = 1 / 5`
with the genuinely noncommuting one-qubit Hamiltonian `H = X + Z`, words
`[(0, 0)]` and `[(0, 2)]`, `J = 1`, `k = 1`, `K = 2`, `beta = 1/10`, and
consumes both families' energy sandwiches, kernel line and actual positive
gap chains on arbitrary complex inputs.

Section 4 consumes the `K = 0` degeneration: exact damped/plain energy
equality and exact positive-gap equality for both families, plus a concrete
all-zero-coefficient instance.

Section 5 prints the axiom closure of every consumed declaration, which must
stay within the whitelist `{propext, Classical.choice, Quot.sound}`. -/

open MeasureTheory Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.Elementwise

namespace QuantumAlgorithmResearchTests.GibbsEvenComparisonGenericRegression

variable {n : ℕ} {ι : Type*} [Fintype ι]

/-! ## 1. The literal general endpoints with the actual source error -/

/-- Check 1a: the complete all-input DLL absolute energy deviation with the
actual integrated source error. -/
example (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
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
  physicalPauliProductDllDampedEnergy_abs_sub_le_noncommuting_evenTime
    hn w J hH hβ K hK0 k hk1 hk hK hrad heta hstrip X

/-- Check 1b: the two-sided complete DLL energies with the same actual
source error. -/
example (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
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
  physicalPauliProductDllDampedEnergy_two_sided_noncommuting_evenTime
    hn w J hH hβ K hK0 k hk1 hk hK hrad heta hstrip X

/-- Check 1c: the two-sided complete CKG energies with the same actual
source error. -/
example (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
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
            (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X :=
  physicalPauliProductCkgDampedEnergy_two_sided_noncommuting_evenTime
    hn w J hH hβ K hK0 k hk1 hk hK hrad heta hstrip X

/-- Check 1d: the complete all-input CKG absolute energy deviation with the
actual integrated source error. -/
example (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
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
          (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X :=
  physicalPauliProductCkgDampedEnergy_abs_sub_le_noncommuting_evenTime
    hn w J hH hβ K hK0 k hk1 hk hK hrad heta hstrip X

/-- Check 1e: the plain DLL kernel line from the general comparison. -/
example (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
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
      ∃ c : ℂ, X = c • CFC.sqrt (hermGibbs (pauliProductHamiltonian w J) hH β) :=
  physicalPauliProductDllPlainEnergy_eq_zero_iff_noncommuting_evenTime
    hn w J hH hβ K hK0 k hk1 hk hK hrad heta hstrip X

/-- Check 1f: the actual DLL minimum positive gap chain with upper, lower and
absolute deviation at the actual source error. -/
example (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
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
          physicalLocalPauliDllPlainPositiveGap n (pauliProductHamiltonian w J) hH β :=
  physicalPauliProductDllPositiveGap_comparison_noncommuting_evenTime
    hn w J hH hβ K hK0 k hk1 hk hK hrad heta hstrip

/-- Check 1g: the actual CKG minimum positive gap chain with upper, lower and
absolute deviation at the actual source error. -/
example (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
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
          physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β :=
  physicalPauliProductCkgPositiveGap_comparison_noncommuting_evenTime
    hn w J hH hβ K hK0 k hk1 hk hK hrad heta hstrip

/-! ## 2. The closed window `|beta| * k * K <= 1 / 5` -/

/-- Check 2a: the scalar window discharge from the local model alone. -/
example {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ)
    (hsmall : |β| * (k : ℝ) * K ≤ (1 / 5 : ℝ)) :
    |β| * (k : ℝ) * K < 2 ∧
      etaCentered β (noncommutingPauliSharpRate β K k) < 1 ∧
      β * noncommutingPauliSharpRate β K k < Real.pi :=
  noncommutingEven_oneFifth_sideConditions hβ K hK0 k hsmall

/-- Check 2b: the actual source error is strictly below one half on the
closed window. -/
example (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ)
    (hsmall : |β| * (k : ℝ) * K ≤ (1 / 5 : ℝ)) :
    noncommutingEvenSourceError β (noncommutingPauliSharpRate β K k) < 1 / 2 :=
  noncommutingEvenSourceError_lt_half_oneFifth β K hK0 k hsmall

/-- Check 2c: the 1/2–3/2 DLL energy sandwich on the closed window. -/
example (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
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
          (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X :=
  physicalPauliProductDllDampedEnergy_two_sided_noncommuting_even_oneFifth
    hn w J hH hβ K hK0 k hk1 hk hK hsmall X

/-- Check 2d: the 1/2–3/2 CKG energy sandwich on the closed window. -/
example (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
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
          (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X :=
  physicalPauliProductCkgDampedEnergy_two_sided_noncommuting_even_oneFifth
    hn w J hH hβ K hK0 k hk1 hk hK hsmall X

/-- Check 2e: the closed-window DLL absolute deviation. -/
example (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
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
        (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X :=
  physicalPauliProductDllDampedEnergy_abs_sub_le_noncommuting_even_oneFifth
    hn w J hH hβ K hK0 k hk1 hk hK hsmall X

/-- Check 2f: the closed-window CKG absolute deviation. -/
example (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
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
        (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X :=
  physicalPauliProductCkgDampedEnergy_abs_sub_le_noncommuting_even_oneFifth
    hn w J hH hβ K hK0 k hk1 hk hK hsmall X

/-- Check 2g: the plain DLL kernel line on the closed window. -/
example (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K ≤ (1 / 5 : ℝ))
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β
        (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X = 0 ↔
      ∃ c : ℂ, X = c • CFC.sqrt (hermGibbs (pauliProductHamiltonian w J) hH β) :=
  physicalPauliProductDllPlainEnergy_eq_zero_iff_noncommuting_even_oneFifth
    hn w J hH hβ K hK0 k hk1 hk hK hsmall X

/-- Check 2h: `0 < delta_plain <= delta_damped <= 3/2 delta_plain` and
`|delta_damped - delta_plain| <= 1/2 delta_plain` for the actual DLL gaps. -/
example (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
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
        (1 / 2 : ℝ) * physicalLocalPauliDllPlainPositiveGap n (pauliProductHamiltonian w J) hH β :=
  physicalPauliProductDllPositiveGap_comparison_noncommuting_even_oneFifth
    hn w J hH hβ K hK0 k hk1 hk hK hsmall

/-- Check 2i: the same actual gap chain for the CKG family. -/
example (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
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
        (1 / 2 : ℝ) * physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β :=
  physicalPauliProductCkgPositiveGap_comparison_noncommuting_even_oneFifth
    hn w J hH hβ K hK0 k hk1 hk hK hsmall

/-! ## 3. The exact closed boundary `|beta| k K = 1 / 5` at `H = X + Z` -/

/-- The two original one-letter words: `X` at site `0` and `Z` at site `0`. -/
private def xzW : Fin 2 → List (Fin 1 × Fin 3) :=
  fun j => if j = 0 then [(0, 0)] else [(0, 2)]

private def xzJ : Fin 2 → ℝ := fun _ => 1

private theorem xz_pauliProduct_singleton (p : Fin 1 × Fin 3) :
    pauliProduct [p] = Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 p := by simp [pauliProduct]

/-- The original total Hamiltonian of the two one-letter words with unit
coefficients is exactly `X + Z`, a genuinely noncommuting total Hermitian. -/
theorem xzPauli_eq :
    pauliProductHamiltonian xzW xzJ =
      Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) + Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) := by
  rw [pauliProductHamiltonian, Fin.sum_univ_two]
  simp [xzW, xzJ, xz_pauliProduct_singleton]

theorem xzPauli_hermitian : (pauliProductHamiltonian xzW xzJ).IsHermitian := by
  rw [xzPauli_eq]
  exact (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily_isHermitian 1 (0, 0)).add (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily_isHermitian 1 (0, 2))

private theorem xzW_support_card (j : Fin 2) :
    (pauliProductSupport (xzW j)).card = 1 := by
  fin_cases j <;> simp [xzW, pauliProductSupport]

private theorem xz_strength :
    pauliProductLocalStrength xzW xzJ 0 = 2 := by
  have hf : (Finset.univ.filter fun j => 0 ∈ pauliProductSupport (xzW j)) =
      Finset.univ := by
    ext j
    fin_cases j <;> simp [xzW, pauliProductSupport]
  rw [pauliProductLocalStrength, pauliProductIncidentTerms, hf]
  simp [xzJ]

private theorem xz_strength_le (i : Fin 1) :
    pauliProductLocalStrength xzW xzJ i ≤ 2 := by
  fin_cases i
  show pauliProductLocalStrength xzW xzJ 0 ≤ 2
  rw [xz_strength]

/-- The exact `1 / 5` closed boundary: `|1/10| * 1 * 2 = 1/5`. -/
theorem xz_even_oneFifth_boundary :
    |(1 / 10 : ℝ)| * (1 : ℝ) * 2 = 1 / 5 := by norm_num

/-- Check 3a: the 1/2–3/2 DLL energy sandwich consumed exactly at the closed
boundary for the genuinely noncommuting `H = X + Z`, every complex input. -/
example (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1)) :
    (1 / 2 : ℝ) * physicalDllPlainEnergy (pauliProductHamiltonian xzW xzJ)
          xzPauli_hermitian (1 / 10) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 1) X ≤
        physicalDllDampedEnergy (pauliProductHamiltonian xzW xzJ)
          xzPauli_hermitian (1 / 10) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 1) X ∧
      physicalDllDampedEnergy (pauliProductHamiltonian xzW xzJ)
          xzPauli_hermitian (1 / 10) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 1) X ≤
        (3 / 2 : ℝ) * physicalDllPlainEnergy (pauliProductHamiltonian xzW xzJ)
          xzPauli_hermitian (1 / 10) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 1) X :=
  physicalPauliProductDllDampedEnergy_two_sided_noncommuting_even_oneFifth
    (by norm_num) xzW xzJ xzPauli_hermitian
    (by norm_num : (0:ℝ) < 1 / 10) 2 (by norm_num) 1 (by norm_num)
    (fun j => by rw [xzW_support_card j])
    xz_strength_le (by norm_num) X

/-- Check 3b: the 1/2–3/2 CKG energy sandwich at the same exact boundary. -/
example (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1)) :
    (1 / 2 : ℝ) * physicalCkgPlainEnergy (pauliProductHamiltonian xzW xzJ)
          xzPauli_hermitian (1 / 10) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 1) X ≤
        physicalCkgDampedEnergy (pauliProductHamiltonian xzW xzJ)
          xzPauli_hermitian (1 / 10) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 1) X ∧
      physicalCkgDampedEnergy (pauliProductHamiltonian xzW xzJ)
          xzPauli_hermitian (1 / 10) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 1) X ≤
        (3 / 2 : ℝ) * physicalCkgPlainEnergy (pauliProductHamiltonian xzW xzJ)
          xzPauli_hermitian (1 / 10) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 1) X :=
  physicalPauliProductCkgDampedEnergy_two_sided_noncommuting_even_oneFifth
    (by norm_num) xzW xzJ xzPauli_hermitian
    (by norm_num : (0:ℝ) < 1 / 10) 2 (by norm_num) 1 (by norm_num)
    (fun j => by rw [xzW_support_card j])
    xz_strength_le (by norm_num) X

/-- Check 3c: the plain DLL kernel line at the exact boundary. -/
example (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1)) :
    physicalDllPlainEnergy (pauliProductHamiltonian xzW xzJ) xzPauli_hermitian
        (1 / 10) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 1) X = 0 ↔
      ∃ c : ℂ, X = c • CFC.sqrt (hermGibbs (pauliProductHamiltonian xzW xzJ)
        xzPauli_hermitian (1 / 10)) :=
  physicalPauliProductDllPlainEnergy_eq_zero_iff_noncommuting_even_oneFifth
    (by norm_num) xzW xzJ xzPauli_hermitian
    (by norm_num : (0:ℝ) < 1 / 10) 2 (by norm_num) 1 (by norm_num)
    (fun j => by rw [xzW_support_card j])
    xz_strength_le (by norm_num) X

/-- Check 3d: the actual DLL positive gap chain at the exact boundary. -/
example :
    0 < physicalLocalPauliDllPlainPositiveGap 1
        (pauliProductHamiltonian xzW xzJ) xzPauli_hermitian (1 / 10) ∧
      physicalLocalPauliDllPlainPositiveGap 1
          (pauliProductHamiltonian xzW xzJ) xzPauli_hermitian (1 / 10) ≤
        physicalLocalPauliDllDampedPositiveGap 1
          (pauliProductHamiltonian xzW xzJ) xzPauli_hermitian (1 / 10) ∧
      physicalLocalPauliDllDampedPositiveGap 1
          (pauliProductHamiltonian xzW xzJ) xzPauli_hermitian (1 / 10) ≤
        (3 / 2 : ℝ) * physicalLocalPauliDllPlainPositiveGap 1
          (pauliProductHamiltonian xzW xzJ) xzPauli_hermitian (1 / 10) ∧
      |physicalLocalPauliDllDampedPositiveGap 1
            (pauliProductHamiltonian xzW xzJ) xzPauli_hermitian (1 / 10) -
          physicalLocalPauliDllPlainPositiveGap 1
            (pauliProductHamiltonian xzW xzJ) xzPauli_hermitian (1 / 10)| ≤
        (1 / 2 : ℝ) * physicalLocalPauliDllPlainPositiveGap 1
          (pauliProductHamiltonian xzW xzJ) xzPauli_hermitian (1 / 10) :=
  physicalPauliProductDllPositiveGap_comparison_noncommuting_even_oneFifth
    (by norm_num) xzW xzJ xzPauli_hermitian
    (by norm_num : (0:ℝ) < 1 / 10) 2 (by norm_num) 1 (by norm_num)
    (fun j => by rw [xzW_support_card j])
    xz_strength_le (by norm_num)

/-- Check 3e: the actual CKG positive gap chain at the exact boundary. -/
example :
    0 < physicalLocalPauliCkgPlainPositiveGap 1
        (pauliProductHamiltonian xzW xzJ) xzPauli_hermitian (1 / 10) ∧
      physicalLocalPauliCkgPlainPositiveGap 1
          (pauliProductHamiltonian xzW xzJ) xzPauli_hermitian (1 / 10) ≤
        physicalLocalPauliCkgDampedPositiveGap 1
          (pauliProductHamiltonian xzW xzJ) xzPauli_hermitian (1 / 10) ∧
      physicalLocalPauliCkgDampedPositiveGap 1
          (pauliProductHamiltonian xzW xzJ) xzPauli_hermitian (1 / 10) ≤
        (3 / 2 : ℝ) * physicalLocalPauliCkgPlainPositiveGap 1
          (pauliProductHamiltonian xzW xzJ) xzPauli_hermitian (1 / 10) ∧
      |physicalLocalPauliCkgDampedPositiveGap 1
            (pauliProductHamiltonian xzW xzJ) xzPauli_hermitian (1 / 10) -
          physicalLocalPauliCkgPlainPositiveGap 1
            (pauliProductHamiltonian xzW xzJ) xzPauli_hermitian (1 / 10)| ≤
        (1 / 2 : ℝ) * physicalLocalPauliCkgPlainPositiveGap 1
          (pauliProductHamiltonian xzW xzJ) xzPauli_hermitian (1 / 10) :=
  physicalPauliProductCkgPositiveGap_comparison_noncommuting_even_oneFifth
    (by norm_num) xzW xzJ xzPauli_hermitian
    (by norm_num : (0:ℝ) < 1 / 10) 2 (by norm_num) 1 (by norm_num)
    (fun j => by rw [xzW_support_card j])
    xz_strength_le (by norm_num)

/-! ## 4. Zero local strength `K = 0`: exact energy and gap equality -/

/-- Check 4a: exact DLL damped/plain energy equality at zero strength. -/
example (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ (0 : ℝ))
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalDllDampedEnergy (pauliProductHamiltonian w J) hH β
        (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X =
      physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β
        (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X :=
  physicalPauliProductDllDampedEnergy_eq_plain_noncommuting_zero_strength
    hn w J hH hβ k hk1 hk hK X

/-- Check 4b: exact CKG damped/plain energy equality at zero strength. -/
example (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ (0 : ℝ))
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalCkgDampedEnergy (pauliProductHamiltonian w J) hH β
        (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X =
      physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β
        (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X :=
  physicalPauliProductCkgDampedEnergy_eq_plain_noncommuting_zero_strength
    hn w J hH hβ k hk1 hk hK X

/-- Check 4c: exact DLL gap equality with strict plain positivity. -/
example (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ (0 : ℝ)) :
    0 < physicalLocalPauliDllPlainPositiveGap n (pauliProductHamiltonian w J) hH β ∧
      physicalLocalPauliDllDampedPositiveGap n (pauliProductHamiltonian w J) hH β =
        physicalLocalPauliDllPlainPositiveGap n (pauliProductHamiltonian w J) hH β :=
  physicalPauliProductDllPositiveGap_eq_noncommuting_zero_strength
    hn w J hH hβ k hk1 hk hK

/-- Check 4d: exact CKG gap equality with strict plain positivity. -/
example (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ (0 : ℝ)) :
    0 < physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β ∧
      physicalLocalPauliCkgDampedPositiveGap n (pauliProductHamiltonian w J) hH β =
        physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β :=
  physicalPauliProductCkgPositiveGap_eq_noncommuting_zero_strength
    hn w J hH hβ k hk1 hk hK

/-- Check 4e: the sharp rate scalar vanishes exactly at `K = 0`. -/
example (β : ℝ) (k : ℕ) : noncommutingPauliSharpRate β 0 k = 0 :=
  noncommutingPauliSharpRate_zero_strength β k

/-- Check 4f: a concrete all-zero-coefficient instance of exact energy
equality on the one-site word family. -/
private theorem zeroJ_strength_eq :
    pauliProductLocalStrength xzW (fun _ => (0 : ℝ)) 0 = 0 := by
  unfold pauliProductLocalStrength pauliProductIncidentTerms
  exact Finset.sum_eq_zero fun j _ => abs_zero

private theorem zeroJ_strength (i : Fin 1) :
    pauliProductLocalStrength xzW (fun _ => (0 : ℝ)) i ≤ (0 : ℝ) := by
  fin_cases i
  exact le_of_eq zeroJ_strength_eq

private theorem zeroJ_hermitian :
    (pauliProductHamiltonian xzW (fun _ => (0 : ℝ))).IsHermitian := by
  have h0 : pauliProductHamiltonian xzW (fun _ => (0 : ℝ)) = 0 := by
    unfold pauliProductHamiltonian
    exact Finset.sum_eq_zero fun j _ => zero_smul ℂ _
  rw [h0]
  exact Matrix.isHermitian_zero

example {β : ℝ} (hβ : 0 < β) (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1)) :
    physicalDllDampedEnergy (pauliProductHamiltonian xzW (fun _ => (0 : ℝ)))
        zeroJ_hermitian β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 1) X =
      physicalDllPlainEnergy (pauliProductHamiltonian xzW (fun _ => (0 : ℝ)))
        zeroJ_hermitian β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 1) X :=
  physicalPauliProductDllDampedEnergy_eq_plain_noncommuting_zero_strength
    (by norm_num) xzW (fun _ => (0 : ℝ)) zeroJ_hermitian hβ 1 (by norm_num)
    (fun j => by rw [xzW_support_card j]) zeroJ_strength X

/-! ## 5. Axiom closure -/

#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.physicalPauliProductDllDampedEnergy_abs_sub_le_noncommuting_evenTime
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.physicalPauliProductDllDampedEnergy_two_sided_noncommuting_evenTime
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.physicalPauliProductCkgDampedEnergy_two_sided_noncommuting_evenTime
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.physicalPauliProductCkgDampedEnergy_abs_sub_le_noncommuting_evenTime
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.physicalPauliProductDllPlainEnergy_eq_zero_iff_noncommuting_evenTime
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.physicalPauliProductDllPositiveGap_comparison_noncommuting_evenTime
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.physicalPauliProductCkgPositiveGap_comparison_noncommuting_evenTime
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.noncommutingEven_oneFifth_sideConditions
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.physicalPauliProductDllDampedEnergy_two_sided_noncommuting_even_oneFifth
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.physicalPauliProductCkgDampedEnergy_two_sided_noncommuting_even_oneFifth
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.physicalPauliProductDllDampedEnergy_abs_sub_le_noncommuting_even_oneFifth
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.physicalPauliProductCkgDampedEnergy_abs_sub_le_noncommuting_even_oneFifth
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.physicalPauliProductDllPlainEnergy_eq_zero_iff_noncommuting_even_oneFifth
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.physicalPauliProductDllPositiveGap_comparison_noncommuting_even_oneFifth
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.physicalPauliProductCkgPositiveGap_comparison_noncommuting_even_oneFifth
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.noncommutingPauliSharpRate_zero_strength
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.physicalPauliProductDllDampedEnergy_eq_plain_noncommuting_zero_strength
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.physicalPauliProductCkgDampedEnergy_eq_plain_noncommuting_zero_strength
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.physicalPauliProductDllPositiveGap_eq_noncommuting_zero_strength
#print axioms QuantumAlgorithmResearch.GibbsParentHamiltonian.physicalPauliProductCkgPositiveGap_eq_noncommuting_zero_strength

end QuantumAlgorithmResearchTests.GibbsEvenComparisonGenericRegression
