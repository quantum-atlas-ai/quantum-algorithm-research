import QuantumAlgorithmResearch.GibbsParentHamiltonian.NoncommutingGaussianCoercivity
import QuantumAlgorithmResearch.GibbsParentHamiltonian.GaussianCenteredRemainder
import QuantumAlgorithmResearch.GibbsParentHamiltonian.NoncommutingCenteredTime
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily


open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open MeasureTheory Matrix
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.Elementwise
namespace QuantumAlgorithmResearch.GibbsParentHamiltonian
variable {D : ℕ} {P : Type*} [Fintype P]
@[reducible] private noncomputable def centeredFamilyContinuousENorm : ContinuousENorm (P → Operator D) :=
  inferInstanceAs (ContinuousENorm (P → Fin D → Fin D → ℂ))
attribute [local instance] centeredFamilyContinuousENorm

theorem kmsCommutatorVector_physicalNegTime_integrable
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ) (A : P → Operator D) (Y : Operator D) :
    Integrable (fun t => kmsCommutatorVector (hermGibbs H hH β)
      (fun p => physicalRealTimeEvolution H hH (-t) (A p)) Y) (dllProposalMeasure β) := by
  apply integrable_kmsCommutatorVector
  apply integrable_pi_iff.mpr
  intro p
  exact physicalRealTimeEvolution_neg_dllProposal_integrable H hH β (A p)

theorem kmsCommutatorVector_physicalNegTime_integral
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ) (A : P → Operator D) (Y : Operator D) :
    (∫ t, kmsCommutatorVector (hermGibbs H hH β)
      (fun p => physicalRealTimeEvolution H hH (-t) (A p)) Y ∂dllProposalMeasure β) =
      kmsCommutatorVector (hermGibbs H hH β)
        (fun p => physicalFilteredProposal H hH β (A p)) Y := by
  have hi : Integrable (fun t p => physicalRealTimeEvolution H hH (-t) (A p)) (dllProposalMeasure β) := by
    apply integrable_pi_iff.mpr
    intro p
    exact physicalRealTimeEvolution_neg_dllProposal_integrable H hH β (A p)
  have heq : (∫ t, (fun p => physicalRealTimeEvolution H hH (-t) (A p)) ∂dllProposalMeasure β) =
      (fun p => physicalFilteredProposal H hH β (A p)) := by
    funext p
    rw [eval_integral (fun p => physicalRealTimeEvolution_neg_dllProposal_integrable H hH β (A p))]
    exact physicalRealTimeEvolution_neg_dllProposal_integral H hH β (A p)
  have h := (kmsCommutatorVectorCLM (P := P) (hermGibbs H hH β) Y).integral_comp_comm hi
  change (∫ t, kmsCommutatorVector (hermGibbs H hH β)
    (fun p => physicalRealTimeEvolution H hH (-t) (A p)) Y ∂dllProposalMeasure β) = _ at h
  rw [heq] at h
  exact h

theorem kmsCommutatorVector_symmetricTimeError_eq
    (H : Operator D) (hH : H.IsHermitian) (β t : ℝ) (A : P → Operator D) (Y : Operator D) :
    kmsCommutatorVector (hermGibbs H hH β)
      (fun p => physicalRealTimeEvolution H hH t (A p) +
        physicalRealTimeEvolution H hH (-t) (A p) - (2 : ℂ) • A p) Y =
      kmsCommutatorVector (hermGibbs H hH β) (fun p => physicalRealTimeEvolution H hH t (A p)) Y +
      kmsCommutatorVector (hermGibbs H hH β) (fun p => physicalRealTimeEvolution H hH (-t) (A p)) Y -
      (2 : ℂ) • kmsCommutatorVector (hermGibbs H hH β) A Y := by
  change kmsCommutatorVectorCLM (hermGibbs H hH β) Y
      (((fun p => physicalRealTimeEvolution H hH t (A p)) +
        (fun p => physicalRealTimeEvolution H hH (-t) (A p))) - (2 : ℂ) • A) = _
  rw [map_sub, map_add, map_smul]
  rfl

theorem kmsCommutatorVector_symmetricTimeError_integrable
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ) (A : P → Operator D) (Y : Operator D) :
    Integrable (fun t => kmsCommutatorVector (hermGibbs H hH β)
      (fun p => physicalRealTimeEvolution H hH t (A p) +
        physicalRealTimeEvolution H hH (-t) (A p) - (2 : ℂ) • A p) Y) (dllProposalMeasure β) := by
  simp_rw [kmsCommutatorVector_symmetricTimeError_eq]
  exact ((kmsCommutatorVector_physicalTime_integrable H hH β A Y).add
    (kmsCommutatorVector_physicalNegTime_integrable H hH β A Y)).sub (integrable_const _)

/-- Centering occurs before taking a norm, on the actual complete family. -/
theorem kmsCommutatorVector_physicalFilteredProposal_sub_centered_integral
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ) (A : P → Operator D) (Y : Operator D) :
    kmsCommutatorVector (hermGibbs H hH β)
      (fun p => physicalFilteredProposal H hH β (A p) - A p) Y =
      (2 : ℂ)⁻¹ • ∫ t, kmsCommutatorVector (hermGibbs H hH β)
        (fun p => physicalRealTimeEvolution H hH t (A p) +
          physicalRealTimeEvolution H hH (-t) (A p) - (2 : ℂ) • A p) Y ∂dllProposalMeasure β := by
  simp_rw [kmsCommutatorVector_symmetricTimeError_eq]
  rw [integral_sub
    (f := fun t => kmsCommutatorVector (hermGibbs H hH β) (fun p => physicalRealTimeEvolution H hH t (A p)) Y +
      kmsCommutatorVector (hermGibbs H hH β) (fun p => physicalRealTimeEvolution H hH (-t) (A p)) Y)
    (g := fun _ : ℝ => (2 : ℂ) • kmsCommutatorVector (hermGibbs H hH β) A Y)
    ((kmsCommutatorVector_physicalTime_integrable H hH β A Y).add
      (kmsCommutatorVector_physicalNegTime_integrable H hH β A Y)) (integrable_const _),
    integral_add (kmsCommutatorVector_physicalTime_integrable H hH β A Y)
      (kmsCommutatorVector_physicalNegTime_integrable H hH β A Y),
    ← kmsCommutatorVector_physicalFilteredProposal_integral,
    kmsCommutatorVector_physicalNegTime_integral, integral_const]
  simp only [probReal_univ, one_smul]
  change kmsCommutatorVector (hermGibbs H hH β)
    ((fun p => physicalFilteredProposal H hH β (A p)) - A) Y = _
  rw [kmsCommutatorVector_sub, ← two_smul ℂ, ← smul_sub,
    inv_smul_smul₀ two_ne_zero]

/-- Actual collective centered time control transfers to a quadratic
Gaussian error. The premise concerns the same full time-evolved family. -/
theorem kmsCommutatorVector_filtered_sub_le_of_centered_time
    (H : Operator D) (hH : H.IsHermitian) (β κ B : ℝ)
    (A : P → Operator D) (Y : Operator D) (hB : 0 ≤ B)
    (htime : ∀ t : ℝ, ‖kmsCommutatorVector (hermGibbs H hH β)
      (fun p => physicalRealTimeEvolution H hH t (A p) +
        physicalRealTimeEvolution H hH (-t) (A p) - (2 : ℂ) • A p) Y‖ ≤
      2 * Real.sqrt 2 * gaussianCenteredRemainder κ t * B) :
    ‖kmsCommutatorVector (hermGibbs H hH β)
      (fun p => physicalFilteredProposal H hH β (A p) - A p) Y‖ ≤ etaCentered β κ * B := by
  let V := fun t => kmsCommutatorVector (hermGibbs H hH β)
    (fun p => physicalRealTimeEvolution H hH t (A p) +
      physicalRealTimeEvolution H hH (-t) (A p) - (2 : ℂ) • A p) Y
  have hV : Integrable V (dllProposalMeasure β) :=
    kmsCommutatorVector_symmetricTimeError_integrable H hH β A Y
  have hr := gaussianCenteredRemainder_integrable β κ
  have hdom : Integrable (fun t => 2 * Real.sqrt 2 * gaussianCenteredRemainder κ t * B)
      (dllProposalMeasure β) := (hr.const_mul _).mul_const B
  rw [kmsCommutatorVector_physicalFilteredProposal_sub_centered_integral, norm_smul]
  have hh : ‖(2 : ℂ)⁻¹‖ = (1 / 2 : ℝ) := by norm_num
  rw [hh]
  calc
    _ ≤ (1 / 2 : ℝ) * ∫ t, ‖V t‖ ∂dllProposalMeasure β :=
      mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm V) (by norm_num)
    _ ≤ (1 / 2 : ℝ) * ∫ t, 2 * Real.sqrt 2 * gaussianCenteredRemainder κ t * B ∂dllProposalMeasure β :=
      mul_le_mul_of_nonneg_left (integral_mono hV.norm hdom htime) (by norm_num)
    _ = (Real.sqrt 2 * B) * ∫ t, gaussianCenteredRemainder κ t ∂dllProposalMeasure β := by
      rw [integral_mul_const, integral_const_mul]
      ring
    _ ≤ (Real.sqrt 2 * B) * (2 * (Real.exp (β ^ 2 * κ ^ 2 / 8) - 1)) :=
      mul_le_mul_of_nonneg_left (integral_gaussianCenteredRemainder_le β κ)
        (mul_nonneg (Real.sqrt_nonneg _) hB)
    _ = _ := by unfold etaCentered; ring

variable {n : ℕ} {ι : Type*} [Fintype ι]

/-- The complete Gaussian family has genuinely quadratic norm error,
derived from the actual collective second source and centered time flow. -/
theorem kmsCommutatorVector_filteredLocalPauli_sub_le_centered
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
      etaCentered β (noncommutingPauliSharpRate β K k) *
        ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) Y‖ := by
  apply kmsCommutatorVector_filtered_sub_le_of_centered_time
    (pauliProductHamiltonian w J) hH β (noncommutingPauliSharpRate β K k)
    _ (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) Y (norm_nonneg _)
  intro t
  simpa only [gaussianCenteredRemainder] using
    kmsCommutatorVector_localPauli_centeredTimeDifference_le w J hH β K hK0 k hk1 hk hK hsmall Y t

/-- Relative lower and upper filtered-gradient bounds; the lower coefficient
may be nonpositive outside a useful coercivity window but remains correct. -/
theorem kmsCommutatorVector_filteredLocalPauli_two_sided_centered
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian)
    (β K : ℝ) (hK0 : 0 ≤ K) (k : ℕ) (hk1 : 0 < k)
    (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K)
    (hsmall : |β| * (k : ℝ) * K < 2)
    (Y : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    (1 - etaCentered β (noncommutingPauliSharpRate β K k)) *
        ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) Y‖ ≤
      ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
        (fun p => physicalFilteredProposal (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) Y‖ ∧
    ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β)
        (fun p => physicalFilteredProposal (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) Y‖ ≤
      (1 + etaCentered β (noncommutingPauliSharpRate β K k)) *
        ‖kmsCommutatorVector (hermGibbs (pauliProductHamiltonian w J) hH β) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) Y‖ := by
  let ρ := hermGibbs (pauliProductHamiltonian w J) hH β
  let q := kmsCommutatorVector ρ
    (fun p => physicalFilteredProposal (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p)) Y
  let b := kmsCommutatorVector ρ (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) Y
  have hdiff : ‖q - b‖ ≤ etaCentered β (noncommutingPauliSharpRate β K k) * ‖b‖ := by
    have h := kmsCommutatorVector_filteredLocalPauli_sub_le_centered w J hH β K hK0 k hk1 hk hK hsmall Y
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
