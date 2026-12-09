import QuantumAlgorithmResearch.GibbsParentHamiltonian.NoncommutingCenteredGaussian
import QuantumAlgorithmResearch.GibbsParentHamiltonian.NoncommutingCenteredWindowScalars
import QuantumAlgorithmResearch.GibbsParentHamiltonian.NoncommutingHighTemperatureComparison
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
import Qatlib.Concepts.GibbsSource.SourceForms.PhysicalCoordinates


/-!
# Complete noncommuting parents from centered Gaussian recovery

The original complete physical sources and actual positive gaps are retained.
Centering the collective Gaussian displacement supplies the relative norm
error etaCentered; neither a pointwise absolute proposal error nor an assumed
comparison is used. The two explicit final domains are x<=1/8 with factor
3/2, and x<=2/5 with the coarse factor525. Stronger analytic constants remain
separate. These are relative comparisons, not uniform absolute mixing gaps.
-/
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open MeasureTheory Matrix
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.Elementwise
namespace QuantumAlgorithmResearch.GibbsParentHamiltonian
variable {n : ℕ} {ι : Type*} [Fintype ι]

theorem kmsCommutatorVector_filteredLocalPauli_time_le_centered
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hrad : |β| * (k : ℝ) * K < 2)
    (heta : etaCentered β (noncommutingPauliSharpRate β K k) < 1)
    (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (t : ℝ) :
    ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
        (fun p => physicalFilteredProposal (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p))
        (physicalRealTimeEvolution (pauliProductHamiltonian w J) hH t Y)‖ ≤
      ((1 + etaCentered β (noncommutingPauliSharpRate β K k)) /
        (1 - etaCentered β (noncommutingPauliSharpRate β K k))) *
        Real.exp (noncommutingPauliSharpRate β K k * |t|) *
        ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
          (fun p => physicalFilteredProposal (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) Y‖ := by
  let ρ := hermGibbs (pauliProductHamiltonian w J) hH β
  let Q := fun p => physicalFilteredProposal (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)
  let Z := physicalRealTimeEvolution (pauliProductHamiltonian w J) hH t Y
  let η := etaCentered β (noncommutingPauliSharpRate β K k)
  have hη0 : 0 ≤ η := etaCentered_nonneg _ _
  have hd : 0 < 1-η := sub_pos.mpr heta
  have hu := (kmsCommutatorVector_filteredLocalPauli_two_sided_centered w J hH β K hK0 k hk1 hk hK hrad Z).2
  have hl := (kmsCommutatorVector_filteredLocalPauli_two_sided_centered w J hH β K hK0 k hk1 hk hK hrad Y).1
  have hg := kmsCommutatorVector_localPauli_growth_sharp w J hH β K hK0 k hk1 hk hK hrad Y t
  have hb : ‖kmsCommutatorVector ρ (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) Y‖ ≤ ‖kmsCommutatorVector ρ Q Y‖/(1-η) := by
    apply (le_div_iff₀ hd).mpr
    nlinarith only [hl]
  calc
    _ ≤ (1+η) * ‖kmsCommutatorVector ρ (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) Z‖ := hu
    _ ≤ (1+η) * (Real.exp (noncommutingPauliSharpRate β K k * |t|) *
        ‖kmsCommutatorVector ρ (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) Y‖) :=
      mul_le_mul_of_nonneg_left hg (by linarith)
    _ ≤ (1+η) * (Real.exp (noncommutingPauliSharpRate β K k * |t|) *
        (‖kmsCommutatorVector ρ Q Y‖/(1-η))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (Real.exp_nonneg _)) (by linarith)
    _ = _ := by rw [div_eq_mul_inv, div_eq_mul_inv]; ring

theorem physicalDllTimePlainEnergy_le_noncommuting_centered
    (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hrad : |β| * (k : ℝ) * K < 2)
    (heta : etaCentered β (noncommutingPauliSharpRate β K k) < 1)
    (t : ℝ) (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalDllTimePlainEnergy (pauliProductHamiltonian w J) hH β t (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
      (((1 + etaCentered β (noncommutingPauliSharpRate β K k)) /
        (1 - etaCentered β (noncommutingPauliSharpRate β K k))) ^ 2 *
          Real.exp (2 * noncommutingPauliSharpRate β K k * |t|)) *
        physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  apply comparison_of_thermalSandwich_comparison
    (Qatlib.Concepts.GibbsSource.SourceForms.hermGibbs_posDef (pauliProductHamiltonian w J) hH β) _ _ _ _ X
  intro Y
  rw [physicalDllTimePlainEnergy_eq_filteredGradient hn, physicalDllPlainEnergy_eq_filteredGradient hn,
    physicalPauliFilteredGradient_eq_kmsCommutatorVector_norm_sq,
    physicalPauliFilteredGradient_eq_kmsCommutatorVector_norm_sq]
  have h := kmsCommutatorVector_filteredLocalPauli_time_le_centered w J hH β K hK0 k hk1 hk hK hrad heta Y (-t)
  have hs := pow_le_pow_left₀ (norm_nonneg _) h 2
  simp only [mul_pow, abs_neg] at hs
  have hexp (a : ℝ) : Real.exp (a * |t|) ^ 2 = Real.exp (2 * a * |t|) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  rw [hexp] at hs
  have hm := mul_le_mul_of_nonneg_left hs (show 0 ≤ 1 / (6 * (n : ℝ)) by positivity)
  nlinarith only [hm]

/-- All scalar restrictions are explicit functions of the original local
parameters; the source comparison itself is derived, never supplied. -/
theorem physicalPauliProductDll_comparison_noncommuting_centered_parameters
    (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hrad : |β| * (k : ℝ) * K < 2)
    (heta : etaCentered β (noncommutingPauliSharpRate β K k) < 1)
    (hstrip : β * noncommutingPauliSharpRate β K k < Real.pi)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalDllDampedEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
      noncommutingCenteredParentConstant β K k *
        physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  let H := pauliProductHamiltonian w J
  let κ := noncommutingPauliSharpRate β K k
  let η := etaCentered β κ
  let R := (1+η)/(1-η)
  let E0 := physicalDllPlainEnergy H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X
  have hE0 : 0 ≤ E0 := physicalDllPlainEnergy_nonneg H hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X
  have hi := sechTime_expMoment_integrable (c := 2*κ) hβ (by dsimp only [κ]; nlinarith)
  have hdom : Integrable (fun t : ℝ => (2 * sechTimeDensity β t) *
      ((R ^ 2 * Real.exp (2 * κ * |t|)) * E0)) := by
    have h := hi.mul_const (R ^ 2 * E0)
    convert h using 1
    funext t
    ring
  rw [physicalDllDampedEnergy_eq_sechAverage hβ]
  calc
    _ ≤ ∫ t : ℝ, (2 * sechTimeDensity β t) * ((R ^ 2 * Real.exp (2 * κ * |t|)) * E0) := by
      apply integral_mono
        (physicalDllTimePlainEnergy_sech_integrable hβ H hH (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X) hdom
      intro t
      exact mul_le_mul_of_nonneg_left
        (physicalDllTimePlainEnergy_le_noncommuting_centered hn w J hH β K hK0 k hk1 hk hK hrad heta t X)
        (mul_nonneg (by norm_num) (sechTimeDensity_pos hβ t).le)
    _ = ((∫ t : ℝ, 2 * sechTimeDensity β t * Real.exp (2 * κ * |t|)) * R ^ 2) * E0 := by
      rw [← integral_mul_const, ← integral_mul_const]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun t => by ring
    _ ≤ ((1 + 4 * (β*κ)/(Real.pi*(Real.pi-β*κ))) * R ^ 2) * E0 := by
      apply mul_le_mul_of_nonneg_right _ hE0
      exact mul_le_mul_of_nonneg_right
        (integral_sechTime_twoKappa_le_one_add hβ (noncommutingPauliSharpRate_nonneg β K k) hstrip)
        (sq_nonneg R)
    _ = _ := by
      unfold noncommutingCenteredParentConstant
      rw [abs_of_pos hβ]
      dsimp only [R, η, κ, E0, H]
      ring

/-- Explicit complete physical DLL comparison on x <= 1 / 8. -/
theorem physicalPauliProductDll_comparison_noncommuting_centered_highTemperature
    (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K ≤ (1 / 8 : ℝ))
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalDllDampedEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
      (3 / 2 : ℝ) * physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  have hη := etaCentered_noncommuting_le_one_eighteenth β K hK0 k hsmall
  have ha := noncommutingPauliSharpRate_scaled_le_nineteen_fiftieth β K hK0 k hsmall
  rw [abs_of_pos hβ] at ha
  have hp : (3 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
  have hs : Real.sqrt (2 : ℝ) < (3 : ℝ) := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg (2 : ℝ)]
  have h := physicalPauliProductDll_comparison_noncommuting_centered_parameters
    hn w J hH hβ K hK0 k hk1 hk hK (by linarith) (by linarith) (by linarith) X
  exact h.trans (mul_le_mul_of_nonneg_right (noncommutingCenteredParentConstant_le_three_halves β K hK0 k hsmall)
    (physicalDllPlainEnergy_nonneg _ hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X))

/-- The exact positive Gaussian source bridge preserves the same constant
for the complete physical CKG family, without deleting its Gaussian frame. -/
theorem physicalPauliProductCkg_comparison_noncommuting_centered_highTemperature
    (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K ≤ (1 / 8 : ℝ))
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalCkgDampedEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
      (3 / 2 : ℝ) * physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X :=
  localPauliCkg_comparison_of_dll n (pauliProductHamiltonian w J) hH β (3 / 2)
    (physicalPauliProductDll_comparison_noncommuting_centered_highTemperature
      hn w J hH hβ K hK0 k hk1 hk hK hsmall) X

/-- The general damped kernel plus the proved complete model comparison
recovers the actual plain DLL kernel in this noncommuting high-temperature
regime. No unrestricted plain-DLL irreducibility is asserted. -/
theorem physicalPauliProductDllPlainEnergy_eq_zero_iff_noncommuting_centered_highTemperature
    (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K ≤ (1 / 8 : ℝ))
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X = 0 ↔
      ∃ c : ℂ, X = c • CFC.sqrt (hermGibbs (pauliProductHamiltonian w J) hH β) := by
  constructor
  · intro hzero
    have hcmp := physicalPauliProductDll_comparison_noncommuting_centered_highTemperature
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
theorem physicalPauliProductDllPositiveGap_comparison_noncommuting_centered_highTemperature
    (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K ≤ (1 / 8 : ℝ)) :
    0 < physicalLocalPauliDllPlainPositiveGap n (pauliProductHamiltonian w J) hH β ∧
      physicalLocalPauliDllPlainPositiveGap n (pauliProductHamiltonian w J) hH β ≤
        physicalLocalPauliDllDampedPositiveGap n (pauliProductHamiltonian w J) hH β ∧
      physicalLocalPauliDllDampedPositiveGap n (pauliProductHamiltonian w J) hH β ≤
        (3 / 2 : ℝ) * physicalLocalPauliDllPlainPositiveGap n (pauliProductHamiltonian w J) hH β := by
  have hcmp := physicalPauliProductDll_comparison_noncommuting_centered_highTemperature
    hn w J hH hβ K hK0 k hk1 hk hK hsmall
  exact ⟨physicalLocalPauliDllPlainPositiveGap_pos_of_comparison hn _ hH hβ hcmp,
    physicalLocalPauliDllPlainPositiveGap_le_dampedPositiveGap_of_comparison hn _ hH hβ hcmp,
    physicalLocalPauliDllPositiveGap_comparison_general hn _ hH hβ hcmp⟩

/-- Actual complete CKG minimum gaps in the same noncommuting model. -/
theorem physicalPauliProductCkgPositiveGap_comparison_noncommuting_centered_highTemperature
    (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K ≤ (1 / 8 : ℝ)) :
    0 < physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β ∧
      physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β ≤
        physicalLocalPauliCkgDampedPositiveGap n (pauliProductHamiltonian w J) hH β ∧
      physicalLocalPauliCkgDampedPositiveGap n (pauliProductHamiltonian w J) hH β ≤
        (3 / 2 : ℝ) * physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β := by
  have hcmp := physicalPauliProductCkg_comparison_noncommuting_centered_highTemperature
    hn w J hH hβ K hK0 k hk1 hk hK hsmall
  have hup := physicalLocalPauliCkgPositiveGap_comparison hn (pauliProductHamiltonian w J) hH hβ
    (3 / 2) (by norm_num) hcmp
  refine ⟨physicalLocalPauliCkgPlainPositiveGap_pos hn _ hH hβ,
    physicalLocalPauliCkgPlainPositiveGap_le_dampedPositiveGap hn _ hH hβ, ?_⟩
  have h := (div_le_iff₀ (show (0 : ℝ) < 3 / 2 by norm_num)).mp hup
  nlinarith


/-- Explicit complete physical DLL comparison on x <= 2 / 5. -/
theorem physicalPauliProductDll_comparison_noncommuting_centered_wideTemperature
    (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K ≤ (2 / 5 : ℝ))
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalDllDampedEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
      (525 : ℝ) * physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X := by
  have hη := etaCentered_noncommuting_le_seven_eighths β K hK0 k hsmall
  have ha := noncommutingPauliSharpRate_scaled_le_sqrt_two β K hK0 k hsmall
  rw [abs_of_pos hβ] at ha
  have hp : (3 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
  have hs : Real.sqrt (2 : ℝ) < (3 : ℝ) := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg (2 : ℝ)]
  have h := physicalPauliProductDll_comparison_noncommuting_centered_parameters
    hn w J hH hβ K hK0 k hk1 hk hK (by linarith) (by linarith) (by linarith) X
  exact h.trans (mul_le_mul_of_nonneg_right (noncommutingCenteredParentConstant_le_525 β K hK0 k hsmall)
    (physicalDllPlainEnergy_nonneg _ hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X))

/-- The exact positive Gaussian source bridge preserves the same constant
for the complete physical CKG family, without deleting its Gaussian frame. -/
theorem physicalPauliProductCkg_comparison_noncommuting_centered_wideTemperature
    (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K ≤ (2 / 5 : ℝ))
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalCkgDampedEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X ≤
      (525 : ℝ) * physicalCkgPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X :=
  localPauliCkg_comparison_of_dll n (pauliProductHamiltonian w J) hH β (525)
    (physicalPauliProductDll_comparison_noncommuting_centered_wideTemperature
      hn w J hH hβ K hK0 k hk1 hk hK hsmall) X

/-- The general damped kernel plus the proved complete model comparison
recovers the actual plain DLL kernel in this noncommuting high-temperature
regime. No unrestricted plain-DLL irreducibility is asserted. -/
theorem physicalPauliProductDllPlainEnergy_eq_zero_iff_noncommuting_centered_wideTemperature
    (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K ≤ (2 / 5 : ℝ))
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    physicalDllPlainEnergy (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n) X = 0 ↔
      ∃ c : ℂ, X = c • CFC.sqrt (hermGibbs (pauliProductHamiltonian w J) hH β) := by
  constructor
  · intro hzero
    have hcmp := physicalPauliProductDll_comparison_noncommuting_centered_wideTemperature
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
theorem physicalPauliProductDllPositiveGap_comparison_noncommuting_centered_wideTemperature
    (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K ≤ (2 / 5 : ℝ)) :
    0 < physicalLocalPauliDllPlainPositiveGap n (pauliProductHamiltonian w J) hH β ∧
      physicalLocalPauliDllPlainPositiveGap n (pauliProductHamiltonian w J) hH β ≤
        physicalLocalPauliDllDampedPositiveGap n (pauliProductHamiltonian w J) hH β ∧
      physicalLocalPauliDllDampedPositiveGap n (pauliProductHamiltonian w J) hH β ≤
        (525 : ℝ) * physicalLocalPauliDllPlainPositiveGap n (pauliProductHamiltonian w J) hH β := by
  have hcmp := physicalPauliProductDll_comparison_noncommuting_centered_wideTemperature
    hn w J hH hβ K hK0 k hk1 hk hK hsmall
  exact ⟨physicalLocalPauliDllPlainPositiveGap_pos_of_comparison hn _ hH hβ hcmp,
    physicalLocalPauliDllPlainPositiveGap_le_dampedPositiveGap_of_comparison hn _ hH hβ hcmp,
    physicalLocalPauliDllPositiveGap_comparison_general hn _ hH hβ hcmp⟩

/-- Actual complete CKG minimum gaps in the same noncommuting model. -/
theorem physicalPauliProductCkgPositiveGap_comparison_noncommuting_centered_wideTemperature
    (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    {β : ℝ} (hβ : 0 < β) (K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K ≤ (2 / 5 : ℝ)) :
    0 < physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β ∧
      physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β ≤
        physicalLocalPauliCkgDampedPositiveGap n (pauliProductHamiltonian w J) hH β ∧
      physicalLocalPauliCkgDampedPositiveGap n (pauliProductHamiltonian w J) hH β ≤
        (525 : ℝ) * physicalLocalPauliCkgPlainPositiveGap n (pauliProductHamiltonian w J) hH β := by
  have hcmp := physicalPauliProductCkg_comparison_noncommuting_centered_wideTemperature
    hn w J hH hβ K hK0 k hk1 hk hK hsmall
  have hup := physicalLocalPauliCkgPositiveGap_comparison hn (pauliProductHamiltonian w J) hH hβ
    (525) (by norm_num) hcmp
  refine ⟨physicalLocalPauliCkgPlainPositiveGap_pos hn _ hH hβ,
    physicalLocalPauliCkgPlainPositiveGap_le_dampedPositiveGap hn _ hH hβ, ?_⟩
  have h := (div_le_iff₀ (show (0 : ℝ) < 525 by norm_num)).mp hup
  nlinarith


end QuantumAlgorithmResearch.GibbsParentHamiltonian
