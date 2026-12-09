import QuantumAlgorithmResearch.GibbsParentHamiltonian.NoncommutingTimeDifference
import QuantumAlgorithmResearch.GibbsParentHamiltonian.GaussianExponentialControls
import QuantumAlgorithmResearch.GibbsParentHamiltonian.NoncommutingHighTemperatureScalars
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily


/-!
# Actual complete noncommuting Gaussian relative coercivity

The original proposal Gaussian has variance beta²/4. The entire family of
same-Gibbs commutators is averaged as a Hilbert vector; exact Duhamel
transport supplies its relative displacement bound. A genuine Gaussian
second-moment estimate then gives eta=sqrt(2(exp(beta² kappa²/2)-1)) and
(1-eta)G <= G_Q <= (1+eta)G. No componentwise absolute proposal bound is
substituted for this relative estimate, and no physical label is removed.
The norm error here is first order in |beta|kappa. The stronger centered
analytic norm error is a separate result, not claimed by this module.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open MeasureTheory Matrix
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.Elementwise
namespace QuantumAlgorithmResearch.GibbsParentHamiltonian
variable {D : ℕ} {P : Type*} [Fintype P]

@[reducible] private noncomputable def gaussianFamilyContinuousENorm : ContinuousENorm (P → Operator D) :=
  inferInstanceAs (ContinuousENorm (P → Fin D → Fin D → ℂ))
attribute [local instance] gaussianFamilyContinuousENorm

theorem kmsCommutatorVector_physicalTime_integrable
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ) (A : P → Operator D) (Y : Operator D) :
    Integrable (fun t => kmsCommutatorVector (hermGibbs H hH β)
      (fun p => physicalRealTimeEvolution H hH t (A p)) Y) (dllProposalMeasure β) := by
  have hi : Integrable (fun t p => physicalRealTimeEvolution H hH t (A p)) (dllProposalMeasure β) := by
    apply integrable_pi_iff.mpr
    intro p
    exact physicalRealTimeEvolution_dllProposal_integrable H hH β (A p)
  exact integrable_kmsCommutatorVector (hermGibbs H hH β) Y _ hi

/-- The actual collective Gaussian error is the integral of the collective
time displacement, not the commutator of a norm bound. -/
theorem kmsCommutatorVector_physicalFilteredProposal_sub_integral
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ) (A : P → Operator D) (Y : Operator D) :
    kmsCommutatorVector (hermGibbs H hH β)
        (fun p => physicalFilteredProposal H hH β (A p) - A p) Y =
      ∫ t, kmsCommutatorVector (hermGibbs H hH β)
        (fun p => physicalRealTimeEvolution H hH t (A p) - A p) Y ∂dllProposalMeasure β := by
  have hv := kmsCommutatorVector_physicalTime_integrable H hH β A Y
  have hc : Integrable (fun _t : ℝ => kmsCommutatorVector (hermGibbs H hH β) A Y)
      (dllProposalMeasure β) := integrable_const _
  change kmsCommutatorVector (hermGibbs H hH β)
    ((fun p => physicalFilteredProposal H hH β (A p)) - A) Y = _
  rw [kmsCommutatorVector_sub, kmsCommutatorVector_physicalFilteredProposal_integral]
  have heq : (fun t => kmsCommutatorVector (hermGibbs H hH β)
        (fun p => physicalRealTimeEvolution H hH t (A p) - A p) Y) =
      (fun t => kmsCommutatorVector (hermGibbs H hH β)
        (fun p => physicalRealTimeEvolution H hH t (A p)) Y -
        kmsCommutatorVector (hermGibbs H hH β) A Y) := by
    funext t
    exact kmsCommutatorVector_sub _ _ _ _
  rw [heq, integral_sub hv hc, integral_const]
  simp only [probReal_univ, one_smul]

variable {n : ℕ} {ι : Type*} [Fintype ι]

/-- Genuine same-Gibbs relative Gaussian error for the complete original
local-Pauli family, derived from locality through actual Duhamel transport. -/
theorem kmsCommutatorVector_filteredLocalPauli_sub_le_relative
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K < 2)
    (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
      (fun p => physicalFilteredProposal (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) -
        Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) Y‖ ≤
      noncommutingPauliGaussianRelativeError β K k *
        ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) Y‖ := by
  let H := pauliProductHamiltonian w J
  let ρ := hermGibbs H hH β
  let κ := noncommutingPauliSharpRate β K k
  let B := ‖kmsCommutatorVector ρ (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) Y‖
  let V := fun t : ℝ => kmsCommutatorVector ρ
    (fun p => physicalRealTimeEvolution H hH t (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) - Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) Y
  let r := fun t : ℝ => Real.exp (κ * |t|) - 1
  have hκ : 0 ≤ κ := noncommutingPauliSharpRate_nonneg β K k
  have hr0 : ∀ t, 0 ≤ r t := by
    intro t
    exact sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hκ (abs_nonneg _)))
  have hr : Integrable r (dllProposalMeasure β) :=
    (dllProposal_exp_abs_integrable β κ).sub (integrable_const 1)
  have hr2 : Integrable (fun t => r t ^ 2) (dllProposalMeasure β) :=
    dllProposal_absDiff_sq_integrable β κ hκ
  have hV : Integrable V (dllProposalMeasure β) := by
    have heq : V = fun t => kmsCommutatorVector ρ
        (fun p => physicalRealTimeEvolution H hH t (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) Y -
        kmsCommutatorVector ρ (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) Y := by
      funext t
      exact kmsCommutatorVector_sub _ _ _ _
    rw [heq]
    exact (kmsCommutatorVector_physicalTime_integrable H hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) Y).sub
      (integrable_const _)
  have hbound (t : ℝ) : ‖V t‖ ≤ B * r t := by
    have h := kmsCommutatorVector_localPauli_timeDifference_le w J hH β K hK0 k hk1 hk hK hsmall Y t
    change ‖V t‖ ≤ r t * B at h
    simpa only [mul_comm] using h
  have hsecond := norm_integral_sq_le_scalar_second_moment_source V hV r hr0 hr hr2 B
    (norm_nonneg _) hbound
  have hscalar := integral_dllProposal_absDiff_sq_le β κ hκ
  have hsq : ‖∫ t, V t ∂dllProposalMeasure β‖ ^ 2 ≤
      (noncommutingPauliGaussianRelativeError β K k * B) ^ 2 := by
    calc
      _ ≤ B ^ 2 * ∫ t, r t ^ 2 ∂dllProposalMeasure β := hsecond
      _ ≤ B ^ 2 * (2 * (Real.exp (β ^ 2 * κ ^ 2 / 2) - 1)) :=
        mul_le_mul_of_nonneg_left hscalar (sq_nonneg B)
      _ = _ := by rw [mul_pow, noncommutingPauliGaussianRelativeError_sq]; ring
  rw [kmsCommutatorVector_physicalFilteredProposal_sub_integral]
  exact le_of_sq_le_sq hsq
    (mul_nonneg (noncommutingPauliGaussianRelativeError_nonneg β K k) (norm_nonneg _))

/-- Relative lower and upper filtered-gradient bounds; the lower coefficient
may be nonpositive outside a useful coercivity window but remains correct. -/
theorem kmsCommutatorVector_filteredLocalPauli_two_sided
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K < 2)
    (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    (1 - noncommutingPauliGaussianRelativeError β K k) *
        ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) Y‖ ≤
      ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
        (fun p => physicalFilteredProposal (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) Y‖ ∧
    ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
        (fun p => physicalFilteredProposal (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) Y‖ ≤
      (1 + noncommutingPauliGaussianRelativeError β K k) *
        ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) Y‖ := by
  let ρ := hermGibbs (pauliProductHamiltonian w J) hH β
  let q := kmsCommutatorVector ρ
    (fun p => physicalFilteredProposal (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) Y
  let b := kmsCommutatorVector ρ (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) Y
  have hdiff : ‖q - b‖ ≤ noncommutingPauliGaussianRelativeError β K k * ‖b‖ := by
    have h := kmsCommutatorVector_filteredLocalPauli_sub_le_relative w J hH β K hK0 k hk1 hk hK hsmall Y
    change ‖kmsCommutatorVector ρ
      ((fun p => physicalFilteredProposal (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) -
        Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) Y‖ ≤ _ at h
    rwa [kmsCommutatorVector_sub] at h
  have hu : ‖q‖ ≤ ‖q - b‖ + ‖b‖ := by simpa using norm_add_le (q - b) b
  have hl : ‖b‖ ≤ ‖q - b‖ + ‖q‖ := by
    have h := norm_sub_le q (q - b)
    simpa only [sub_sub_cancel, add_comm] using h
  constructor <;> dsimp only [q, b] at * <;> linarith

end QuantumAlgorithmResearch.GibbsParentHamiltonian
