import QuantumAlgorithmResearch.GibbsParentHamiltonian.NoncommutingCenteredComparison
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.LocalPauliNormalization
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli


/-! Strict literal consumers for the centered-Gaussian complete noncommuting
DLL/CKG source/gap chain (files
`NoncommutingCenteredGaussian.lean`, `NoncommutingCenteredWindowScalars.lean`,
`GaussianCenteredRemainder.lean`, `NoncommutingCenteredComparison.lean`).

Section 1 restates every consumed endpoint with its full literal type under
the original premises only: total Hermiticity of the original word
Hamiltonian, `k > 0` input support bound, incident strength bound `K`, and
the centered window `|beta| * k * K <= 1/8` giving the proved factor
`3 / 2`. No pairwise commutation `hpair`, no supplied multiplier `M`, no
`hcmp`, no `hgap` and no filtered-commutant premise appears anywhere.

Section 2 does the same for the wide window `|beta| * k * K <= 2/5` with the
proved coarse factor `525`.

Section 3 instantiates both closed boundaries exactly with the genuinely
noncommuting one-qubit Hamiltonian `H = X + Z`, words `[(0, 0)]` and
`[(0, 2)]`, `J = 1`, `k = 1`, `K = 2`: `beta = 1/16` gives
`|beta| * k * K = 1/8` exactly (and the previous `1/100` window premise is
proved false there), and `beta = 1/5` gives `2/5` exactly. All comparisons,
kernel equivalences and actual positive gap chains are consumed for that
same total Hermitian Hamiltonian on arbitrary complex inputs.

Section 4 records the scalar degenerations of the centered error
(`etaCentered 0 kappa = 0`, `etaCentered beta 0 = 0`), a degenerate all-zero
coefficient instance at `K = 0`, and the empty `n = 0` core. A genuinely
interacting two-site model `H = X0 * X1 + Z0` (words `[(0, 0), (1, 0)]` and
`[(0, 2)]`, `J = 1`, `k = 2`, `K = 2`, `beta = 1/32`, window value `1/8`)
consumes the centered DLL comparison and its actual positive gap chain. -/

open MeasureTheory Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.Elementwise

namespace QuantumAlgorithmResearchTests.GibbsCenteredHighTemperatureRegression

variable {D n : ℕ} {ι : Type*} [Fintype ι]

/-! ## 1. The literal model-only centered chain endpoints on `x <= 1/8` -/

/-- Check 1a: the complete final all-input DLL energy comparison, stated
literally with the original premises only. -/
example (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K ≤ (1 / 8 : ℝ))
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalDllDampedEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
      (3 / 2 : ℝ) * physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β
        (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X :=
  physicalPauliProductDll_comparison_noncommuting_centered_highTemperature
    hn w J hH hβ K hK0 k hk1 hk hK hsmall X

/-- Check 1b: the complete final all-input CKG energy comparison, same
original premises. -/
example (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K ≤ (1 / 8 : ℝ))
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalCkgDampedEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
      (3 / 2 : ℝ) * physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β
        (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X :=
  physicalPauliProductCkg_comparison_noncommuting_centered_highTemperature
    hn w J hH hβ K hK0 k hk1 hk hK hsmall X

/-- Check 1c: the actual positive DLL minimum gaps `0 < delta_0`,
`delta_0 <= delta_g` and `delta_g <= (3/2) delta_0`, all three literal. -/
example (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K ≤ (1 / 8 : ℝ)) :
    0 < physicalLocalPauliDllPlainPositiveGap n (pauliProductHamiltonian w J) hH β ∧
      physicalLocalPauliDllPlainPositiveGap n (pauliProductHamiltonian w J) hH β ≤
        physicalLocalPauliDllDampedPositiveGap n (pauliProductHamiltonian w J) hH β ∧
      physicalLocalPauliDllDampedPositiveGap n (pauliProductHamiltonian w J) hH β ≤
        (3 / 2 : ℝ) * physicalLocalPauliDllPlainPositiveGap n
          (pauliProductHamiltonian w J) hH β :=
  physicalPauliProductDllPositiveGap_comparison_noncommuting_centered_highTemperature
    hn w J hH hβ K hK0 k hk1 hk hK hsmall

/-- Check 1d: the same three literal gap statements for the complete CKG
family. -/
example (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K ≤ (1 / 8 : ℝ)) :
    0 < physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β ∧
      physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β ≤
        physicalLocalPauliCkgDampedPositiveGap n (pauliProductHamiltonian w J) hH β ∧
      physicalLocalPauliCkgDampedPositiveGap n (pauliProductHamiltonian w J) hH β ≤
        (3 / 2 : ℝ) * physicalLocalPauliCkgPlainPositiveGap n
          (pauliProductHamiltonian w J) hH β :=
  physicalPauliProductCkgPositiveGap_comparison_noncommuting_centered_highTemperature
    hn w J hH hβ K hK0 k hk1 hk hK hsmall

/-- Check 1e: under exactly the same premises the plain DLL energy of the
actual input `X` vanishes exactly on the Gibbs square-root line. -/
example (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K ≤ (1 / 8 : ℝ))
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X = 0 ↔
      ∃ c : ℂ, X = c • CFC.sqrt (hermGibbs (pauliProductHamiltonian w J) hH β) :=
  physicalPauliProductDllPlainEnergy_eq_zero_iff_noncommuting_centered_highTemperature
    hn w J hH hβ K hK0 k hk1 hk hK hsmall X

/-- Check 1f: the explicit two-sided centered relative coercivity of the
actual complete filtered family, with the total Hermitian word Hamiltonian
only and no rate multiplier premise. -/
example (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hrad : |β| * (k : ℝ) * K < 2)
    (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    (1 - etaCentered β (noncommutingPauliSharpRate β K k)) *
        ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
          (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) Y‖ ≤
      ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
        (fun p => physicalFilteredProposal (pauliProductHamiltonian w J) hH β
          (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) Y‖ ∧
    ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
        (fun p => physicalFilteredProposal (pauliProductHamiltonian w J) hH β
          (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) Y‖ ≤
      (1 + etaCentered β (noncommutingPauliSharpRate β K k)) *
        ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
          (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) Y‖ :=
  kmsCommutatorVector_filteredLocalPauli_two_sided_centered
    w J hH β K hK0 k hk1 hk hK hrad Y

/-- Check 1g: the centered filtered-vector transport bound along the actual
bare real-time evolution, with the centered contraction factor made
explicit. -/
example (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hrad : |β| * (k : ℝ) * K < 2)
    (heta : etaCentered β (noncommutingPauliSharpRate β K k) < 1)
    (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (t : ℝ) :
    ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
        (fun p => physicalFilteredProposal (pauliProductHamiltonian w J) hH β
          (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p))
        (physicalRealTimeEvolution (pauliProductHamiltonian w J) hH t Y)‖ ≤
      ((1 + etaCentered β (noncommutingPauliSharpRate β K k)) /
        (1 - etaCentered β (noncommutingPauliSharpRate β K k))) *
        Real.exp (noncommutingPauliSharpRate β K k * |t|) *
        ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
          (fun p => physicalFilteredProposal (pauliProductHamiltonian w J) hH β
            (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) Y‖ :=
  kmsCommutatorVector_filteredLocalPauli_time_le_centered
    w J hH β K hK0 k hk1 hk hK hrad heta Y t

/-- Check 1h: the centered window makes the centered relative error scalar
at most `1/18`, and the scaled sharp rate at most `19/50`. -/
example (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ)
    (hsmall : |β| * (k : ℝ) * K ≤ (1 / 8 : ℝ)) :
    etaCentered β (noncommutingPauliSharpRate β K k) ≤ (1 / 18 : ℝ) :=
  etaCentered_noncommuting_le_one_eighteenth β K hK0 k hsmall

example (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ)
    (hsmall : |β| * (k : ℝ) * K ≤ (1 / 8 : ℝ)) :
    |β| * noncommutingPauliSharpRate β K k ≤ (19 / 50 : ℝ) :=
  noncommutingPauliSharpRate_scaled_le_nineteen_fiftieth β K hK0 k hsmall

/-- Check 1i: the actual normalized source sech exponential moment scalar on
the centered window, and the assembled model constant. -/
example {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ)
    (hsmall : |β| * (k : ℝ) * K ≤ (1 / 8 : ℝ)) :
    (∫ t : ℝ, 2 * sechTimeDensity β t *
        Real.exp (2 * noncommutingPauliSharpRate β K k * |t|)) ≤ (6 / 5 : ℝ) :=
  integral_sechTime_noncommuting_centered_window_le hβ K hK0 k hsmall

example (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ)
    (hsmall : |β| * (k : ℝ) * K ≤ (1 / 8 : ℝ)) :
    noncommutingCenteredParentConstant β K k ≤ (3 / 2 : ℝ) :=
  noncommutingCenteredParentConstant_le_three_halves β K hK0 k hsmall

/-! ## 2. The literal model-only wide centered chain on `x <= 2/5` -/

/-- Check 2a: the complete all-input DLL energy comparison on the wide
centered window with the proved coarse factor `525`. -/
example (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K ≤ (2 / 5 : ℝ))
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalDllDampedEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
      (525 : ℝ) * physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β
        (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X :=
  physicalPauliProductDll_comparison_noncommuting_centered_wideTemperature
    hn w J hH hβ K hK0 k hk1 hk hK hsmall X

/-- Check 2b: the complete all-input CKG energy comparison on the wide
window. -/
example (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K ≤ (2 / 5 : ℝ))
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalCkgDampedEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
      (525 : ℝ) * physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β
        (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X :=
  physicalPauliProductCkg_comparison_noncommuting_centered_wideTemperature
    hn w J hH hβ K hK0 k hk1 hk hK hsmall X

/-- Check 2c: the actual positive DLL minimum gaps on the wide window, with
positivity of the plain gap. -/
example (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K ≤ (2 / 5 : ℝ)) :
    0 < physicalLocalPauliDllPlainPositiveGap n (pauliProductHamiltonian w J) hH β ∧
      physicalLocalPauliDllPlainPositiveGap n (pauliProductHamiltonian w J) hH β ≤
        physicalLocalPauliDllDampedPositiveGap n (pauliProductHamiltonian w J) hH β ∧
      physicalLocalPauliDllDampedPositiveGap n (pauliProductHamiltonian w J) hH β ≤
        (525 : ℝ) * physicalLocalPauliDllPlainPositiveGap n
          (pauliProductHamiltonian w J) hH β :=
  physicalPauliProductDllPositiveGap_comparison_noncommuting_centered_wideTemperature
    hn w J hH hβ K hK0 k hk1 hk hK hsmall

/-- Check 2d: the same three wide-window gap statements for CKG. -/
example (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K ≤ (2 / 5 : ℝ)) :
    0 < physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β ∧
      physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β ≤
        physicalLocalPauliCkgDampedPositiveGap n (pauliProductHamiltonian w J) hH β ∧
      physicalLocalPauliCkgDampedPositiveGap n (pauliProductHamiltonian w J) hH β ≤
        (525 : ℝ) * physicalLocalPauliCkgPlainPositiveGap n
          (pauliProductHamiltonian w J) hH β :=
  physicalPauliProductCkgPositiveGap_comparison_noncommuting_centered_wideTemperature
    hn w J hH hβ K hK0 k hk1 hk hK hsmall

/-- Check 2e: the plain DLL kernel equivalence on the wide window. -/
example (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K ≤ (2 / 5 : ℝ))
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X = 0 ↔
      ∃ c : ℂ, X = c • CFC.sqrt (hermGibbs (pauliProductHamiltonian w J) hH β) :=
  physicalPauliProductDllPlainEnergy_eq_zero_iff_noncommuting_centered_wideTemperature
    hn w J hH hβ K hK0 k hk1 hk hK hsmall X

/-- Check 2f: the wide-window scalar chain: scaled sharp rate, centered
error cap, and the assembled `525` constant. -/
example (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ)
    (hsmall : |β| * (k : ℝ) * K ≤ (2 / 5 : ℝ)) :
    |β| * noncommutingPauliSharpRate β K k ≤ Real.sqrt 2 :=
  noncommutingPauliSharpRate_scaled_le_sqrt_two β K hK0 k hsmall

example (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ)
    (hsmall : |β| * (k : ℝ) * K ≤ (2 / 5 : ℝ)) :
    etaCentered β (noncommutingPauliSharpRate β K k) ≤ (7 / 8 : ℝ) :=
  etaCentered_noncommuting_le_seven_eighths β K hK0 k hsmall

example (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ)
    (hsmall : |β| * (k : ℝ) * K ≤ (2 / 5 : ℝ)) :
    noncommutingCenteredParentConstant β K k ≤ (525 : ℝ) :=
  noncommutingCenteredParentConstant_le_525 β K hK0 k hsmall

/-! ## 3. The closed boundary instance `H = X + Z` at `beta = 1/16` and
`beta = 1/5` -/

/-- The two original one-letter words: `X` at site `0` and `Z` at site `0`. -/
private def xzW : Fin 2 → List (Fin 1 × Fin 3) :=
  fun j => if j = 0 then [(0, 0)] else [(0, 2)]

private def xzJ : Fin 2 → ℝ := fun _ => 1

/-- A square-zero-degenerate involution is impossible on a nonempty matrix
space: `M * M = 1` and `M = 0` force `1 = 0` entrywise. -/
private theorem involution_ne_zero' [Nonempty (Fin D)] {M : Operator D}
    (hM : M * M = 1) (h0 : M = 0) : False := by
  obtain ⟨i⟩ := ‹Nonempty (Fin D)›
  have h1 : (1 : Operator D) = 0 := by rw [← hM, h0, zero_mul]
  have h2 := congrArg (fun N : Operator D => N i i) h1
  simp at h2

private theorem xz_pauliProduct_singleton (p : Fin 1 × Fin 3) :
    pauliProduct [p] = Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 p := by simp [pauliProduct]

/-- The original total Hamiltonian of the two one-letter words with unit
coefficients is exactly `X + Z`. -/
theorem xzPauli_eq :
    pauliProductHamiltonian xzW xzJ =
      Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) + Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) := by
  rw [pauliProductHamiltonian, Fin.sum_univ_two]
  simp [xzW, xzJ, xz_pauliProduct_singleton]

/-- The total Hamiltonian is Hermitian, derived from the public Hermiticity
of the local Pauli matrices. -/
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

/-- The original two words `X` and `Z` genuinely do not commute; only the
public Pauli sign and involution lemmas are used. -/
theorem xzWord_not_commute :
    ¬ Commute (pauliProduct (xzW 0)) (pauliProduct (xzW 1)) := by
  intro hc
  have hx : pauliProduct (xzW 0) = Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) := by
    simp [xzW, xz_pauliProduct_singleton]
  have hz : pauliProduct (xzW 1) = Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) := by
    simp [xzW, xz_pauliProduct_singleton]
  have hX2 : Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) = 1 :=
    Qatlib.Concepts.GibbsSource.SourceForms.localPauliMatrix_self_mul 1 (0, 0)
  have hZ2 : Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) = 1 :=
    Qatlib.Concepts.GibbsSource.SourceForms.localPauliMatrix_self_mul 1 (0, 2)
  have hzx : Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) =
      -(Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2)) := by
    simpa [localPauliMatrix_x, localPauliMatrix_z] using Qatlib.Concepts.GibbsSource.SourceForms.fullPauliZ_mul_X 1 0
  have h := hc.eq
  rw [hx, hz] at h
  rw [hzx] at h
  have h7 := congrArg (fun M => Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) * M) h
  rw [← Matrix.mul_assoc, hX2, Matrix.one_mul, Matrix.mul_neg,
    ← Matrix.mul_assoc, hX2, Matrix.one_mul] at h7
  have h10 : Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) + Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) = 0 :=
    eq_neg_iff_add_eq_zero.mp h7
  have h11 : (2 : ℂ) • Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) = 0 := by
    rw [two_smul]
    exact h10
  exact involution_ne_zero' hZ2
    ((smul_eq_zero.mp h11).resolve_left two_ne_zero)

/-- The centered closed boundary: `|1/16| * 1 * 2 = 1/8` exactly, and the
previous `1/100` formal window premise is genuinely false at this point. -/
theorem xz_centered_boundary :
    |(1 / 16 : ℝ)| * (1 : ℝ) * 2 = 1 / 8 := by norm_num

theorem xz_old_window_premise_false :
    ¬ (|(1 / 16 : ℝ)| * (1 : ℝ) * 2 ≤ (1 / 100 : ℝ)) := by norm_num

/-- The wide closed boundary: `|1/5| * 1 * 2 = 2/5` exactly. -/
theorem xz_wide_boundary :
    |(1 / 5 : ℝ)| * (1 : ℝ) * 2 = 2 / 5 := by norm_num

/-- Check 3a: the complete DLL energy comparison consumed exactly at the
centered closed boundary `beta = 1/16` for the genuinely noncommuting
`H = X + Z`, on every complex input `X`. -/
example (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1)) :
    physicalDllDampedEnergy (pauliProductHamiltonian xzW xzJ) xzPauli_hermitian
        (1 / 16) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 1) X ≤
      (3 / 2 : ℝ) * physicalDllPlainEnergy (pauliProductHamiltonian xzW xzJ)
        xzPauli_hermitian (1 / 16) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 1) X :=
  physicalPauliProductDll_comparison_noncommuting_centered_highTemperature
    (by norm_num) xzW xzJ xzPauli_hermitian (by norm_num) 2 (by norm_num) 1
    (by norm_num) (fun j => by rw [xzW_support_card j])
    xz_strength_le (by norm_num) X

/-- Check 3b: the complete CKG energy comparison for the same genuinely
noncommuting total Hamiltonian at the centered boundary. -/
example (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1)) :
    physicalCkgDampedEnergy (pauliProductHamiltonian xzW xzJ) xzPauli_hermitian
        (1 / 16) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 1) X ≤
      (3 / 2 : ℝ) * physicalCkgPlainEnergy (pauliProductHamiltonian xzW xzJ)
        xzPauli_hermitian (1 / 16) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 1) X :=
  physicalPauliProductCkg_comparison_noncommuting_centered_highTemperature
    (by norm_num) xzW xzJ xzPauli_hermitian (by norm_num) 2 (by norm_num) 1
    (by norm_num) (fun j => by rw [xzW_support_card j])
    xz_strength_le (by norm_num) X

/-- Check 3c: the actual positive DLL gap chain for the genuinely
noncommuting `H = X + Z` at the centered boundary. -/
example :
    0 < physicalLocalPauliDllPlainPositiveGap 1
        (pauliProductHamiltonian xzW xzJ) xzPauli_hermitian (1 / 16) ∧
      physicalLocalPauliDllPlainPositiveGap 1
          (pauliProductHamiltonian xzW xzJ) xzPauli_hermitian (1 / 16) ≤
        physicalLocalPauliDllDampedPositiveGap 1
          (pauliProductHamiltonian xzW xzJ) xzPauli_hermitian (1 / 16) ∧
      physicalLocalPauliDllDampedPositiveGap 1
          (pauliProductHamiltonian xzW xzJ) xzPauli_hermitian (1 / 16) ≤
        (3 / 2 : ℝ) * physicalLocalPauliDllPlainPositiveGap 1
          (pauliProductHamiltonian xzW xzJ) xzPauli_hermitian (1 / 16) :=
  physicalPauliProductDllPositiveGap_comparison_noncommuting_centered_highTemperature
    (by norm_num) xzW xzJ xzPauli_hermitian (by norm_num) 2 (by norm_num) 1
    (by norm_num) (fun j => by rw [xzW_support_card j])
    xz_strength_le (by norm_num)

/-- Check 3d: the actual positive CKG gap chain at the centered boundary. -/
example :
    0 < physicalLocalPauliCkgPlainPositiveGap 1
        (pauliProductHamiltonian xzW xzJ) xzPauli_hermitian (1 / 16) ∧
      physicalLocalPauliCkgPlainPositiveGap 1
          (pauliProductHamiltonian xzW xzJ) xzPauli_hermitian (1 / 16) ≤
        physicalLocalPauliCkgDampedPositiveGap 1
          (pauliProductHamiltonian xzW xzJ) xzPauli_hermitian (1 / 16) ∧
      physicalLocalPauliCkgDampedPositiveGap 1
          (pauliProductHamiltonian xzW xzJ) xzPauli_hermitian (1 / 16) ≤
        (3 / 2 : ℝ) * physicalLocalPauliCkgPlainPositiveGap 1
          (pauliProductHamiltonian xzW xzJ) xzPauli_hermitian (1 / 16) :=
  physicalPauliProductCkgPositiveGap_comparison_noncommuting_centered_highTemperature
    (by norm_num) xzW xzJ xzPauli_hermitian (by norm_num) 2 (by norm_num) 1
    (by norm_num) (fun j => by rw [xzW_support_card j])
    xz_strength_le (by norm_num)

/-- Check 3e: the plain DLL Gibbs kernel equivalence at the centered
boundary. -/
example (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1)) :
    physicalDllPlainEnergy (pauliProductHamiltonian xzW xzJ) xzPauli_hermitian
        (1 / 16) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 1) Y = 0 ↔
      ∃ c : ℂ, Y = c • CFC.sqrt
        (hermGibbs (pauliProductHamiltonian xzW xzJ) xzPauli_hermitian (1 / 16)) :=
  physicalPauliProductDllPlainEnergy_eq_zero_iff_noncommuting_centered_highTemperature
    (by norm_num) xzW xzJ xzPauli_hermitian (by norm_num) 2 (by norm_num) 1
    (by norm_num) (fun j => by rw [xzW_support_card j])
    xz_strength_le (by norm_num) Y

/-- Check 3f: the complete DLL energy comparison at the wide closed boundary
`beta = 1/5` with the full `525` upper bound. -/
example (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1)) :
    physicalDllDampedEnergy (pauliProductHamiltonian xzW xzJ) xzPauli_hermitian
        (1 / 5) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 1) X ≤
      (525 : ℝ) * physicalDllPlainEnergy (pauliProductHamiltonian xzW xzJ)
        xzPauli_hermitian (1 / 5) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 1) X :=
  physicalPauliProductDll_comparison_noncommuting_centered_wideTemperature
    (by norm_num) xzW xzJ xzPauli_hermitian (by norm_num) 2 (by norm_num) 1
    (by norm_num) (fun j => by rw [xzW_support_card j])
    xz_strength_le (by norm_num) X

/-- Check 3g: the complete CKG energy comparison at the wide boundary. -/
example (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1)) :
    physicalCkgDampedEnergy (pauliProductHamiltonian xzW xzJ) xzPauli_hermitian
        (1 / 5) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 1) X ≤
      (525 : ℝ) * physicalCkgPlainEnergy (pauliProductHamiltonian xzW xzJ)
        xzPauli_hermitian (1 / 5) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 1) X :=
  physicalPauliProductCkg_comparison_noncommuting_centered_wideTemperature
    (by norm_num) xzW xzJ xzPauli_hermitian (by norm_num) 2 (by norm_num) 1
    (by norm_num) (fun j => by rw [xzW_support_card j])
    xz_strength_le (by norm_num) X

/-- Check 3h: the actual positive DLL gap chain at the wide boundary, with
strict positivity of the plain gap. -/
example :
    0 < physicalLocalPauliDllPlainPositiveGap 1
        (pauliProductHamiltonian xzW xzJ) xzPauli_hermitian (1 / 5) ∧
      physicalLocalPauliDllPlainPositiveGap 1
          (pauliProductHamiltonian xzW xzJ) xzPauli_hermitian (1 / 5) ≤
        physicalLocalPauliDllDampedPositiveGap 1
          (pauliProductHamiltonian xzW xzJ) xzPauli_hermitian (1 / 5) ∧
      physicalLocalPauliDllDampedPositiveGap 1
          (pauliProductHamiltonian xzW xzJ) xzPauli_hermitian (1 / 5) ≤
        (525 : ℝ) * physicalLocalPauliDllPlainPositiveGap 1
          (pauliProductHamiltonian xzW xzJ) xzPauli_hermitian (1 / 5) :=
  physicalPauliProductDllPositiveGap_comparison_noncommuting_centered_wideTemperature
    (by norm_num) xzW xzJ xzPauli_hermitian (by norm_num) 2 (by norm_num) 1
    (by norm_num) (fun j => by rw [xzW_support_card j])
    xz_strength_le (by norm_num)

/-- Check 3i: the actual positive CKG gap chain at the wide boundary. -/
example :
    0 < physicalLocalPauliCkgPlainPositiveGap 1
        (pauliProductHamiltonian xzW xzJ) xzPauli_hermitian (1 / 5) ∧
      physicalLocalPauliCkgPlainPositiveGap 1
          (pauliProductHamiltonian xzW xzJ) xzPauli_hermitian (1 / 5) ≤
        physicalLocalPauliCkgDampedPositiveGap 1
          (pauliProductHamiltonian xzW xzJ) xzPauli_hermitian (1 / 5) ∧
      physicalLocalPauliCkgDampedPositiveGap 1
          (pauliProductHamiltonian xzW xzJ) xzPauli_hermitian (1 / 5) ≤
        (525 : ℝ) * physicalLocalPauliCkgPlainPositiveGap 1
          (pauliProductHamiltonian xzW xzJ) xzPauli_hermitian (1 / 5) :=
  physicalPauliProductCkgPositiveGap_comparison_noncommuting_centered_wideTemperature
    (by norm_num) xzW xzJ xzPauli_hermitian (by norm_num) 2 (by norm_num) 1
    (by norm_num) (fun j => by rw [xzW_support_card j])
    xz_strength_le (by norm_num)

/-- Check 3j: the two-sided centered coercivity and the centered transport
bound consumed for the same genuinely noncommuting Hamiltonian; the
`heta < 1` side condition follows from the centered window scalar. -/
example (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1)) :
    (1 - etaCentered (1 / 16) (noncommutingPauliSharpRate (1 / 16) 2 1)) *
        ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian xzW xzJ)
          xzPauli_hermitian (1 / 16)) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1) Y‖ ≤
      ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian xzW xzJ)
          xzPauli_hermitian (1 / 16))
        (fun p => physicalFilteredProposal (pauliProductHamiltonian xzW xzJ)
          xzPauli_hermitian (1 / 16) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 p)) Y‖ ∧
    ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian xzW xzJ)
          xzPauli_hermitian (1 / 16))
        (fun p => physicalFilteredProposal (pauliProductHamiltonian xzW xzJ)
          xzPauli_hermitian (1 / 16) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 p)) Y‖ ≤
      (1 + etaCentered (1 / 16) (noncommutingPauliSharpRate (1 / 16) 2 1)) *
        ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian xzW xzJ)
          xzPauli_hermitian (1 / 16)) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1) Y‖ :=
  kmsCommutatorVector_filteredLocalPauli_two_sided_centered
    xzW xzJ xzPauli_hermitian (1 / 16) 2 (by norm_num) 1 (by norm_num)
    (fun j => by rw [xzW_support_card j])
    xz_strength_le (by norm_num) Y

example (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1)) (t : ℝ) :
    ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian xzW xzJ)
          xzPauli_hermitian (1 / 16))
        (fun p => physicalFilteredProposal (pauliProductHamiltonian xzW xzJ)
          xzPauli_hermitian (1 / 16) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 p))
        (physicalRealTimeEvolution (pauliProductHamiltonian xzW xzJ)
          xzPauli_hermitian t Y)‖ ≤
      ((1 + etaCentered (1 / 16) (noncommutingPauliSharpRate (1 / 16) 2 1)) /
        (1 - etaCentered (1 / 16) (noncommutingPauliSharpRate (1 / 16) 2 1))) *
        Real.exp (noncommutingPauliSharpRate (1 / 16) 2 1 * |t|) *
        ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian xzW xzJ)
          xzPauli_hermitian (1 / 16))
        (fun p => physicalFilteredProposal (pauliProductHamiltonian xzW xzJ)
          xzPauli_hermitian (1 / 16) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 p)) Y‖ :=
  kmsCommutatorVector_filteredLocalPauli_time_le_centered
    xzW xzJ xzPauli_hermitian (1 / 16) 2 (by norm_num) 1 (by norm_num)
    (fun j => by rw [xzW_support_card j])
    xz_strength_le (by norm_num) (by
      have h := etaCentered_noncommuting_le_one_eighteenth (1 / 16) 2
        (by norm_num) 1 (by norm_num)
      linarith) Y t

/-! ### The genuinely interacting two-site model `H = X0 * X1 + Z0` -/

/-- The interacting word `X0X1` (two distinct sites) and the one-letter
word `Z0`. -/
private def xz2W : Fin 2 → List (Fin 2 × Fin 3) :=
  fun j => if j = 0 then [(0, 0), (1, 0)] else [(0, 2)]

private def xz2J : Fin 2 → ℝ := fun _ => 1

/-- A product of commuting Hermitian matrices is Hermitian. -/
private theorem herm_mul_of_commute {m : Type*} [Fintype m]
    {A B : Matrix m m ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (h : A * B = B * A) : (A * B).IsHermitian := by
  show (A * B)ᴴ = A * B
  rw [Matrix.conjTranspose_mul, hA, hB, h]

private theorem xz2_product_zero :
    pauliProduct (xz2W 0) =
      Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (1, 0) := by
  have h0 : xz2W 0 = [(0, 0), (1, 0)] := by simp [xz2W]
  rw [h0, pauliProduct_cons]
  simp [pauliProduct]

private theorem xz2_product_one :
    pauliProduct (xz2W 1) = Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (0, 2) := by
  have h1 : xz2W 1 = [(0, 2)] := by simp [xz2W]
  rw [h1]
  simp [pauliProduct]

/-- The original total Hamiltonian of the interacting family is exactly
`X0 * X1 + Z0`. -/
theorem xz2Pauli_eq :
    pauliProductHamiltonian xz2W xz2J =
      Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (1, 0) +
        Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (0, 2) := by
  rw [pauliProductHamiltonian, Fin.sum_univ_two]
  simp [xz2J, xz2_product_zero, xz2_product_one]

/-- Hermiticity of the interacting total Hamiltonian: the two-site word
`s X0 * X1` is a product of commuting Hermitian factors on distinct sites. -/
theorem xz2Pauli_hermitian : (pauliProductHamiltonian xz2W xz2J).IsHermitian := by
  rw [xz2Pauli_eq]
  have hc : Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (1, 0) =
      Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (1, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (0, 0) :=
    (localPauliMatrix_commute_of_ne_site (0, 0) (1, 0) (by norm_num)).eq
  exact (herm_mul_of_commute (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily_isHermitian 2 (0, 0))
    (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily_isHermitian 2 (1, 0)) hc).add
    (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily_isHermitian 2 (0, 2))

/-- The interacting word has input support card exactly 2 (both sites), so
the window is checked with `k = 2`. -/
private theorem xz2W_support_card_le (j : Fin 2) :
    (pauliProductSupport (xz2W j)).card ≤ 2 := by
  fin_cases j <;> simp [xz2W, pauliProductSupport]

private theorem xz2_strength_le (i : Fin 2) :
    pauliProductLocalStrength xz2W xz2J i ≤ 2 := by
  have h1 : pauliProductLocalStrength xz2W xz2J i ≤ ∑ j : Fin 2, |xz2J j| := by
    unfold pauliProductLocalStrength pauliProductIncidentTerms
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun j _ _ => abs_nonneg _)
  rw [Fin.sum_univ_two] at h1
  norm_num [xz2J] at h1
  exact h1

/-- The centered closed boundary for the interacting model:
`|1/32| * 2 * 2 = 1/8` exactly. -/
theorem xz2_centered_boundary :
    |(1 / 32 : ℝ)| * (2 : ℝ) * 2 = 1 / 8 := by norm_num

/-- The two original words `X0X1` and `Z0` genuinely do not commute: `Z0`
anticommutes with the `X0` factor and commutes with the distinct-site `X1`
factor. -/
theorem xz2Word_not_commute :
    ¬ Commute (pauliProduct (xz2W 0)) (pauliProduct (xz2W 1)) := by
  intro hc
  have hW0 : pauliProduct (xz2W 0) =
      Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (1, 0) := xz2_product_zero
  have hW1 : pauliProduct (xz2W 1) = Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (0, 2) := xz2_product_one
  have hCD : Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (1, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (0, 2) =
      Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (0, 2) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (1, 0) :=
    (localPauliMatrix_commute_of_ne_site (1, 0) (0, 2) (by norm_num)).eq
  have hAD : Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (0, 2) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (0, 0) =
      -(Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (0, 2)) := by
    simpa [localPauliMatrix_x, localPauliMatrix_z] using Qatlib.Concepts.GibbsSource.SourceForms.fullPauliZ_mul_X 2 0
  have heq : (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (1, 0)) *
      Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (0, 2) =
      Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (0, 2) *
        (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (1, 0)) := by
    rw [← hW0, ← hW1]
    exact hc.eq
  have h2 : Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (0, 2) *
      (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (1, 0)) =
      -((Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (1, 0)) *
        Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (0, 2)) := by
    rw [← Matrix.mul_assoc, hAD, neg_mul, Matrix.mul_assoc, ← hCD, ← Matrix.mul_assoc]
  have h4 : (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (1, 0)) *
      Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (0, 2) =
      -((Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (1, 0)) *
        Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (0, 2)) := heq.trans h2
  have h3 : (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (1, 0)) *
      Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (0, 2) = 0 := by
    have h10 : (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (1, 0)) *
        Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (0, 2) +
        (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (1, 0)) *
        Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (0, 2) = 0 := eq_neg_iff_add_eq_zero.mp h4
    have h11 : (2 : ℂ) • ((Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (1, 0)) *
        Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (0, 2)) = 0 := by
      rw [two_smul]
      exact h10
    exact (smul_eq_zero.mp h11).resolve_left two_ne_zero
  have hAC : Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (1, 0) = 0 := by
    have he := congrArg (fun M : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2) =>
      M * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (0, 2)) h3
    simpa only [Matrix.mul_assoc, Qatlib.Concepts.GibbsSource.SourceForms.localPauliMatrix_self_mul,
      Matrix.mul_one, Matrix.zero_mul] using he
  have he := congrArg (fun M : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2) =>
    Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (0, 0) * M * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (1, 0)) hAC
  have hleft : Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (0, 0) *
      (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (1, 0)) *
      Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (1, 0) = 1 := by
    calc
      _ = (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (0, 0)) *
          (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (1, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 (1, 0)) := by noncomm_ring
      _ = 1 := by rw [Qatlib.Concepts.GibbsSource.SourceForms.localPauliMatrix_self_mul, Qatlib.Concepts.GibbsSource.SourceForms.localPauliMatrix_self_mul, Matrix.one_mul]
  rw [hleft, Matrix.mul_zero, Matrix.zero_mul] at he
  exact one_ne_zero he

/-- Check 3k: the complete centered DLL energy comparison consumed for the
genuinely interacting two-site `H = X0 * X1 + Z0` at its closed boundary
`beta = 1/32`, `k = 2`, `K = 2` (window value `1/8`), on every complex
input. -/
example (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2)) :
    physicalDllDampedEnergy (pauliProductHamiltonian xz2W xz2J) xz2Pauli_hermitian
        (1 / 32) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2) X ≤
      (3 / 2 : ℝ) * physicalDllPlainEnergy (pauliProductHamiltonian xz2W xz2J)
        xz2Pauli_hermitian (1 / 32) (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 2) X :=
  physicalPauliProductDll_comparison_noncommuting_centered_highTemperature
    (by norm_num) xz2W xz2J xz2Pauli_hermitian (by norm_num) 2 (by norm_num) 2
    (by norm_num) xz2W_support_card_le
    xz2_strength_le (by norm_num) X

/-- Check 3l: the actual positive DLL gap chain for the interacting model,
with strict positivity of the plain gap. -/
example :
    0 < physicalLocalPauliDllPlainPositiveGap 2
        (pauliProductHamiltonian xz2W xz2J) xz2Pauli_hermitian (1 / 32) ∧
      physicalLocalPauliDllPlainPositiveGap 2
          (pauliProductHamiltonian xz2W xz2J) xz2Pauli_hermitian (1 / 32) ≤
        physicalLocalPauliDllDampedPositiveGap 2
          (pauliProductHamiltonian xz2W xz2J) xz2Pauli_hermitian (1 / 32) ∧
      physicalLocalPauliDllDampedPositiveGap 2
          (pauliProductHamiltonian xz2W xz2J) xz2Pauli_hermitian (1 / 32) ≤
        (3 / 2 : ℝ) * physicalLocalPauliDllPlainPositiveGap 2
          (pauliProductHamiltonian xz2W xz2J) xz2Pauli_hermitian (1 / 32) :=
  physicalPauliProductDllPositiveGap_comparison_noncommuting_centered_highTemperature
    (by norm_num) xz2W xz2J xz2Pauli_hermitian (by norm_num) 2 (by norm_num) 2
    (by norm_num) xz2W_support_card_le
    xz2_strength_le (by norm_num)

/-! ## 4. Scalar degenerations and degenerate/empty models -/

/-- Check 4a: the centered error scalar vanishes exactly at `beta = 0` and
at `kappa = 0`, so the centered comparison coefficient degenerates to the
identity there. -/
example (κ : ℝ) : etaCentered 0 κ = 0 := by
  unfold etaCentered
  simp

example (β : ℝ) : etaCentered β 0 = 0 := by
  unfold etaCentered
  simp

/-- With all coefficients zero the incident strength is exactly zero, for
any word family on any site. -/
private theorem zero_strength (w : Fin 2 → List (Fin 1 × Fin 3)) (i : Fin 1) :
    pauliProductLocalStrength w (fun _ => (0 : ℝ)) i = 0 := by
  unfold pauliProductLocalStrength pauliProductIncidentTerms
  exact Finset.sum_eq_zero fun j _ => abs_zero

theorem zeroJ_hermitian (w : Fin 2 → List (Fin 1 × Fin 3)) :
    (pauliProductHamiltonian w (fun _ => (0 : ℝ))).IsHermitian := by
  have h0 : pauliProductHamiltonian w (fun _ => (0 : ℝ)) = 0 := by
    unfold pauliProductHamiltonian
    exact Finset.sum_eq_zero fun j _ => zero_smul ℂ _
  rw [h0]
  exact Matrix.isHermitian_zero

/-- Check 4b: at `K = 0` with all coefficients zero and positive `beta`, the
centered comparison theorem itself is consumed at its degenerate window
value `0`; no claim that the source energy is zero is made or needed. -/
example {β : ℝ} (hβ : 0 < β) (w : Fin 2 → List (Fin 1 × Fin 3))
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ 1)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1)) :
    physicalDllDampedEnergy (pauliProductHamiltonian w (fun _ => (0 : ℝ)))
        (zeroJ_hermitian w) β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 1) X ≤
      (3 / 2 : ℝ) * physicalDllPlainEnergy (pauliProductHamiltonian w (fun _ => (0 : ℝ)))
        (zeroJ_hermitian w) β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 1) X :=
  physicalPauliProductDll_comparison_noncommuting_centered_highTemperature
    (by norm_num) w (fun _ => (0 : ℝ)) (zeroJ_hermitian w) hβ 0 (by norm_num) 1
    (by norm_num) hk
    (fun i => by rw [zero_strength w i]) (by norm_num) X

/-- Check 4c: at `n = 0` the complete local-Pauli family itself is empty, so
the plain DLL energy is identically zero for every `X`; this is why every
positive endpoint above genuinely requires `0 < n`, and no fake positive
statement is asserted at zero sites. -/
example (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 0)) (hH : H.IsHermitian) (β : ℝ)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 0)) :
    physicalDllPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 0) X = 0 := by
  simp [physicalDllPlainEnergy]

#print axioms kmsCommutatorVector_filteredLocalPauli_two_sided_centered
#print axioms kmsCommutatorVector_filteredLocalPauli_time_le_centered
#print axioms physicalPauliProductDll_comparison_noncommuting_centered_highTemperature
#print axioms physicalPauliProductCkg_comparison_noncommuting_centered_highTemperature
#print axioms physicalPauliProductDllPositiveGap_comparison_noncommuting_centered_highTemperature
#print axioms physicalPauliProductCkgPositiveGap_comparison_noncommuting_centered_highTemperature
#print axioms physicalPauliProductDll_comparison_noncommuting_centered_wideTemperature
#print axioms physicalPauliProductCkg_comparison_noncommuting_centered_wideTemperature
#print axioms physicalPauliProductDllPositiveGap_comparison_noncommuting_centered_wideTemperature
#print axioms physicalPauliProductCkgPositiveGap_comparison_noncommuting_centered_wideTemperature
#print axioms physicalPauliProductDllPlainEnergy_eq_zero_iff_noncommuting_centered_highTemperature
#print axioms physicalPauliProductDllPlainEnergy_eq_zero_iff_noncommuting_centered_wideTemperature
#print axioms noncommutingCenteredParentConstant_le_three_halves
#print axioms noncommutingCenteredParentConstant_le_525
#print axioms xzPauli_hermitian
#print axioms xzWord_not_commute
#print axioms xz_old_window_premise_false
#print axioms xz_wide_boundary
#print axioms xz2Pauli_hermitian
#print axioms xz2Word_not_commute
#print axioms xz2_centered_boundary

end QuantumAlgorithmResearchTests.GibbsCenteredHighTemperatureRegression
