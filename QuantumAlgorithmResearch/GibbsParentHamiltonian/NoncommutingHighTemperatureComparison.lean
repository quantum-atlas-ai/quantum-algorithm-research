import QuantumAlgorithmResearch.GibbsParentHamiltonian.NoncommutingGaussianCoercivity
import QuantumAlgorithmResearch.GibbsParentHamiltonian.SechExponentialMoment
import QuantumAlgorithmResearch.GibbsParentHamiltonian.PhysicalTimeAverageGapLower
import Mathlib.Analysis.Real.Pi.Bounds
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
import Qatlib.Concepts.GibbsSource.SourceForms.PhysicalCoordinates


/-!
# Complete noncommuting physical DLL/CKG high-temperature comparison

For the original finite Pauli-product Hamiltonian, total Hermiticity,
input-support locality k >= 1, incident strength K >= 0, n > 0, beta > 0 and
beta*k*K <= 1/100 imply the complete all-input energy comparison
E_g <= (3/2) E_0 for both physical source families. Both actual positive
minimum gaps satisfy 0 < delta_0 <= delta_g <= (3/2) delta_0.

The proof derives local modular control, complete bare propagation,
Gaussian relative coercivity and the normalized sech moment internally.
No pairwise commutation, supplied multiplier M, hinc, hcmp, filtered
commutant or external form-gap is a model premise. Original normalized
3n proposals, all frequency cross terms, the same Gibbs object and every
complex input are retained. The lower gap comes from positive time averaging,
not an invalid Loewner claim E_g >= E_0. No positive absolute gap uniform
in n, general-temperature result or implementation-cost statement is made.

The explicit formal window is conservative. It is distinct from the
stronger centered analytic windows 1/4 and 9/20 preserved in the research
notes; those full quantitative centered chains are not asserted here.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open MeasureTheory Matrix
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.Elementwise
namespace QuantumAlgorithmResearch.GibbsParentHamiltonian
variable {n : ℕ} {ι : Type*} [Fintype ι]

/-- Explicit relative coercivity of the actual complete filtered family on
the formal x <= 1/100 window, with no rate or multiplier premise. -/
theorem kmsCommutatorVector_filteredLocalPauli_formal_window
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K ≤ (1 / 100 : ℝ))
    (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    (29 / 30 : ℝ) *
        ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) Y‖ ≤
      ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
        (fun p => physicalFilteredProposal (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) Y‖ ∧
    ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
        (fun p => physicalFilteredProposal (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) Y‖ ≤
      (31 / 30 : ℝ) *
        ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) Y‖ := by
  have hrad : |β| * (k : ℝ) * K < 2 := by linarith
  obtain ⟨hl, hu⟩ := kmsCommutatorVector_filteredLocalPauli_two_sided w J hH β K hK0 k hk1 hk hK hrad Y
  have he := noncommutingPauliGaussianRelativeError_le_one_thirtieth β K hK0 k hsmall
  have hb : 0 ≤ ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) Y‖ :=
    norm_nonneg _
  have heprod := mul_le_mul_of_nonneg_right he hb
  constructor <;> nlinarith

/-- Complete filtered-gradient propagation is derived from the actual bare
flow and the two proved coercivity factors. -/
theorem kmsCommutatorVector_filteredLocalPauli_time_le_formal_window
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K ≤ (1 / 100 : ℝ))
    (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (t : ℝ) :
    ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
        (fun p => physicalFilteredProposal (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p))
        (physicalRealTimeEvolution (pauliProductHamiltonian w J) hH t Y)‖ ≤
      (31 / 29 : ℝ) * Real.exp (noncommutingPauliSharpRate β K k * |t|) *
        ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
          (fun p => physicalFilteredProposal (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) Y‖ := by
  let ρ := hermGibbs (pauliProductHamiltonian w J) hH β
  let Q := fun p => physicalFilteredProposal (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)
  let Z := physicalRealTimeEvolution (pauliProductHamiltonian w J) hH t Y
  have hu := (kmsCommutatorVector_filteredLocalPauli_formal_window w J hH β K hK0 k hk1 hk hK hsmall Z).2
  have hl := (kmsCommutatorVector_filteredLocalPauli_formal_window w J hH β K hK0 k hk1 hk hK hsmall Y).1
  have hg := kmsCommutatorVector_localPauli_growth_sharp w J hH β K hK0 k hk1 hk hK (by linarith) Y t
  have hb : ‖kmsCommutatorVector ρ (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) Y‖ ≤
      (30 / 29 : ℝ) * ‖kmsCommutatorVector ρ Q Y‖ := by nlinarith
  calc
    _ ≤ (31 / 30 : ℝ) * ‖kmsCommutatorVector ρ (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) Z‖ := hu
    _ ≤ (31 / 30 : ℝ) * (Real.exp (noncommutingPauliSharpRate β K k * |t|) *
        ‖kmsCommutatorVector ρ (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) Y‖) :=
      mul_le_mul_of_nonneg_left hg (by norm_num)
    _ ≤ (31 / 30 : ℝ) * (Real.exp (noncommutingPauliSharpRate β K k * |t|) *
        ((30 / 29 : ℝ) * ‖kmsCommutatorVector ρ Q Y‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (Real.exp_nonneg _)) (by norm_num)
    _ = _ := by ring

/-- The vector norm is exactly the existing physical squared filtered
gradient; no normalization or source term is changed. -/
theorem physicalPauliFilteredGradient_eq_kmsCommutatorVector_norm_sq
    (H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hH : H.IsHermitian) (β : ℝ)
    (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalPauliFilteredGradient n H hH β Y =
      ‖kmsCommutatorVector (hermGibbs H hH β)
        (fun p => physicalFilteredProposal H hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) Y‖ ^ 2 := by
  rw [kmsCommutatorVector_norm_sq]
  unfold physicalPauliFilteredGradient
  simp only [kmsNorm_sq_eq_kmsInner_re_source]

/-- The actual pointwise time-phased physical energy is bounded on every
complex input, with the original complete normalized proposal family. -/
theorem physicalDllTimePlainEnergy_le_noncommuting_formal_window
    (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K ≤ (1 / 100 : ℝ))
    (t : ℝ) (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalDllTimePlainEnergy (pauliProductHamiltonian w J) hH β t (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
      ((31 / 29 : ℝ) ^ 2 * Real.exp (2 * noncommutingPauliSharpRate β K k * |t|)) *
        physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  apply comparison_of_thermalSandwich_comparison
    (Qatlib.Concepts.GibbsSource.SourceForms.hermGibbs_posDef (pauliProductHamiltonian w J) hH β) _ _ _ _ X
  intro Y
  rw [physicalDllTimePlainEnergy_eq_filteredGradient hn, physicalDllPlainEnergy_eq_filteredGradient hn,
    physicalPauliFilteredGradient_eq_kmsCommutatorVector_norm_sq,
    physicalPauliFilteredGradient_eq_kmsCommutatorVector_norm_sq]
  have h := kmsCommutatorVector_filteredLocalPauli_time_le_formal_window w J hH β K hK0 k hk1 hk hK hsmall Y (-t)
  have hs := pow_le_pow_left₀ (norm_nonneg _) h 2
  simp only [mul_pow, abs_neg] at hs
  have hexp (a : ℝ) : Real.exp (a * |t|) ^ 2 = Real.exp (2 * a * |t|) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  rw [hexp] at hs
  have hn0 : 0 ≤ 1 / (6 * (n : ℝ)) := by positivity
  have hm := mul_le_mul_of_nonneg_left hs hn0
  nlinarith only [hm]

/-- The normalized source-time exponential moment is bounded on the
conservative formal window, with the actual positive beta density. -/
theorem integral_sechTime_noncommuting_formal_window_le
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ)
    (hsmall : |β| * (k : ℝ) * K ≤ (1 / 100 : ℝ)) :
    (∫ t : ℝ, 2 * sechTimeDensity β t * Real.exp (2 * noncommutingPauliSharpRate β K k * |t|)) ≤
      (128 / 99 : ℝ) := by
  have ha := noncommutingPauliSharpRate_scaled_le_one_thirtysecond β K hK0 k hsmall
  rw [abs_of_pos hβ] at ha
  have hpi : (25 / 8 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
  have hden : 0 < Real.pi - β * noncommutingPauliSharpRate β K k := by linarith
  apply (integral_sechTime_twoKappa_le hβ (by linarith)).trans
  apply (div_le_iff₀ hden).mpr
  nlinarith


/-- A complete original-source noncommuting DLL comparison, derived from
support and incident strength alone on the explicit formal high-temperature
window. No multiplier, hinc, hcmp, hcomm or form-gap premise is supplied. -/
theorem physicalPauliProductDll_comparison_noncommuting_formal_highTemperature
    (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K ≤ (1 / 100 : ℝ))
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalDllDampedEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
      (3 / 2 : ℝ) * physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  let H := pauliProductHamiltonian w J
  let κ := noncommutingPauliSharpRate β K k
  let E0 := physicalDllPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X
  have hE0 : 0 ≤ E0 := physicalDllPlainEnergy_nonneg H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X
  have ha := noncommutingPauliSharpRate_scaled_le_one_thirtysecond β K hK0 k hsmall
  rw [abs_of_pos hβ] at ha
  have hπ : (25 / 8 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
  have hstrip : β * (2 * κ) < 2 * Real.pi := by dsimp only [κ]; nlinarith
  have hi := sechTime_expMoment_integrable hβ hstrip
  have hdom : Integrable (fun t : ℝ => (2 * sechTimeDensity β t) *
      (((31 / 29 : ℝ) ^ 2 * Real.exp (2 * κ * |t|)) * E0)) := by
    have h := hi.mul_const (((31 / 29 : ℝ) ^ 2) * E0)
    convert h using 1
    funext t
    ring
  rw [physicalDllDampedEnergy_eq_sechAverage hβ]
  calc
    _ ≤ ∫ t : ℝ, (2 * sechTimeDensity β t) *
        (((31 / 29 : ℝ) ^ 2 * Real.exp (2 * κ * |t|)) * E0) := by
      apply integral_mono
        (physicalDllTimePlainEnergy_sech_integrable hβ H hH (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X) hdom
      intro t
      exact mul_le_mul_of_nonneg_left
        (physicalDllTimePlainEnergy_le_noncommuting_formal_window hn w J hH β K hK0 k hk1 hk hK hsmall t X)
        (mul_nonneg (by norm_num) (sechTimeDensity_pos hβ t).le)
    _ = ((∫ t : ℝ, 2 * sechTimeDensity β t * Real.exp (2 * κ * |t|)) * (31 / 29 : ℝ) ^ 2) * E0 := by
      rw [← integral_mul_const, ← integral_mul_const]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun t => by ring
    _ ≤ ((128 / 99 : ℝ) * (31 / 29 : ℝ) ^ 2) * E0 := by
      apply mul_le_mul_of_nonneg_right _ hE0
      exact mul_le_mul_of_nonneg_right
        (integral_sechTime_noncommuting_formal_window_le hβ K hK0 k hsmall) (sq_nonneg _)
    _ ≤ (3 / 2 : ℝ) * E0 := by
      apply mul_le_mul_of_nonneg_right _ hE0
      nlinarith [noncommutingFormalComparison_scalar_bound]

/-- The exact positive Gaussian source bridge preserves the same constant
for the complete physical CKG family, without deleting its Gaussian frame. -/
theorem physicalPauliProductCkg_comparison_noncommuting_formal_highTemperature
    (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K ≤ (1 / 100 : ℝ))
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalCkgDampedEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
      (3 / 2 : ℝ) * physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X :=
  localPauliCkg_comparison_of_dll n (pauliProductHamiltonian w J) hH β (3 / 2)
    (physicalPauliProductDll_comparison_noncommuting_formal_highTemperature
      hn w J hH hβ K hK0 k hk1 hk hK hsmall) X

/-- The general damped kernel plus the proved complete model comparison
recovers the actual plain DLL kernel in this noncommuting high-temperature
regime. No unrestricted plain-DLL irreducibility is asserted. -/
theorem physicalPauliProductDllPlainEnergy_eq_zero_iff_noncommuting_formal_highTemperature
    (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K ≤ (1 / 100 : ℝ))
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X = 0 ↔
      ∃ c : ℂ, X = c • CFC.sqrt (hermGibbs (pauliProductHamiltonian w J) hH β) := by
  constructor
  · intro hzero
    have hcmp := physicalPauliProductDll_comparison_noncommuting_formal_highTemperature
      hn w J hH hβ K hK0 k hk1 hk hK hsmall X
    rw [hzero, mul_zero] at hcmp
    have hd := le_antisymm hcmp
      (physicalDllDampedEnergy_nonneg (pauliProductHamiltonian w J) hH hβ (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X)
    exact (physicalLocalPauliDllDampedEnergy_eq_zero_iff hn (pauliProductHamiltonian w J) hH hβ X).mp hd
  · rintro ⟨c, rfl⟩
    rw [physicalDllPlainEnergy_eq_parentOp, physicalDllPlainParentOp_smul_gibbsRoot]
    simp only [Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re]

/-- Actual minimum-positive DLL gaps, with both directions and strict
finite-system positivity derived internally from this same physical model. -/
theorem physicalPauliProductDllPositiveGap_comparison_noncommuting_formal_highTemperature
    (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K ≤ (1 / 100 : ℝ)) :
    0 < physicalLocalPauliDllPlainPositiveGap n (pauliProductHamiltonian w J) hH β ∧
      physicalLocalPauliDllPlainPositiveGap n (pauliProductHamiltonian w J) hH β ≤
        physicalLocalPauliDllDampedPositiveGap n (pauliProductHamiltonian w J) hH β ∧
      physicalLocalPauliDllDampedPositiveGap n (pauliProductHamiltonian w J) hH β ≤
        (3 / 2 : ℝ) * physicalLocalPauliDllPlainPositiveGap n (pauliProductHamiltonian w J) hH β := by
  have hcmp := physicalPauliProductDll_comparison_noncommuting_formal_highTemperature
    hn w J hH hβ K hK0 k hk1 hk hK hsmall
  exact ⟨physicalLocalPauliDllPlainPositiveGap_pos_of_comparison hn _ hH hβ hcmp,
    physicalLocalPauliDllPlainPositiveGap_le_dampedPositiveGap_of_comparison hn _ hH hβ hcmp,
    physicalLocalPauliDllPositiveGap_comparison_general hn _ hH hβ hcmp⟩

/-- Actual complete CKG minimum gaps in the same noncommuting model. -/
theorem physicalPauliProductCkgPositiveGap_comparison_noncommuting_formal_highTemperature
    (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K ≤ (1 / 100 : ℝ)) :
    0 < physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β ∧
      physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β ≤
        physicalLocalPauliCkgDampedPositiveGap n (pauliProductHamiltonian w J) hH β ∧
      physicalLocalPauliCkgDampedPositiveGap n (pauliProductHamiltonian w J) hH β ≤
        (3 / 2 : ℝ) * physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β := by
  have hcmp := physicalPauliProductCkg_comparison_noncommuting_formal_highTemperature
    hn w J hH hβ K hK0 k hk1 hk hK hsmall
  have hup := physicalLocalPauliCkgPositiveGap_comparison hn (pauliProductHamiltonian w J) hH hβ
    (3 / 2) (by norm_num) hcmp
  refine ⟨physicalLocalPauliCkgPlainPositiveGap_pos hn _ hH hβ,
    physicalLocalPauliCkgPlainPositiveGap_le_dampedPositiveGap hn _ hH hβ, ?_⟩
  have h := (div_le_iff₀ (show (0 : ℝ) < 3 / 2 by norm_num)).mp hup
  nlinarith

end QuantumAlgorithmResearch.GibbsParentHamiltonian
