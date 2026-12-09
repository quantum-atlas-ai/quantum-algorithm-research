import QuantumAlgorithmResearch.GibbsParentHamiltonian.PhysicalFilterEstimates
import QuantumAlgorithmResearch.GibbsParentHamiltonian.WeightedMultipliers
import QuantumAlgorithmResearch.GibbsParentHamiltonian.LocalPauliNestedCommutator
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.LocalPauliNormalization
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
import Qatlib.Concepts.GibbsSource.SourceForms.PhysicalCoordinates


/-!
# Absolute local Gaussian filter control for noncommuting Pauli Hamiltonians

The original same-H Gibbs state is proved trace-normalized. Actual induced
operator-norm double-commutator bounds then give a quadratic absolute error
for every local physical proposal, and a size-independent squared sum over
all normalized 3n proposals. There is no pairwise interaction commutation or
global norm(H) premise. Absolute source approximation is not relative
weighted-gradient coercivity, nor a parent-gap comparison theorem.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian
variable {D : ℕ}

theorem kmsNorm_hermGibbs_le_opNorm [NeZero D]
    (H : Operator D) (hH : H.IsHermitian) (β : ℝ) (A : Operator D) :
    kmsNorm (hermGibbs H hH β) A ≤ ‖A‖ :=
  kmsNorm_le_opNorm (Qatlib.Concepts.GibbsSource.SourceForms.hermGibbs_isDensityOperator H hH β) A

variable {n : ℕ} {ι : Type*} [Fintype ι]

/-- A local original Pauli source has a second-order absolute Gaussian filter
error with no total Hamiltonian norm and no commutation of interaction terms. -/
theorem physicalFilteredProposal_localPauli_sub_le_noncommuting
    (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian) (β K : ℝ)
    (k : ℕ) (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K) (p : Fin n × Fin 3) :
    kmsNorm (hermGibbs (pauliProductHamiltonian w J) hH β)
      (physicalFilteredProposal (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) -
        Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) ≤ β ^ 2 * (k : ℝ) * K ^ 2 / 2 := by
  have hn : 0 < n := Nat.pos_of_ne_zero (by intro h; subst n; exact Fin.elim0 p.1)
  letI : NeZero (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) := ⟨by
    exact ne_of_gt (show 0 < Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n from by
      unfold Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim; positivity)⟩
  calc
    _ ≤ (β ^ 2 / 8) * kmsNorm (hermGibbs (pauliProductHamiltonian w J) hH β)
        (pauliProductHamiltonian w J *
          (pauliProductHamiltonian w J * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p -
            Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * pauliProductHamiltonian w J) -
          (pauliProductHamiltonian w J * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p -
            Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * pauliProductHamiltonian w J) *
            pauliProductHamiltonian w J) :=
      physicalFilteredProposal_sub_kmsNorm_le_double_commutator _ hH β _
    _ ≤ (β ^ 2 / 8) * ‖pauliProductHamiltonian w J *
          (pauliProductHamiltonian w J * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p -
            Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * pauliProductHamiltonian w J) -
          (pauliProductHamiltonian w J * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p -
            Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p * pauliProductHamiltonian w J) *
            pauliProductHamiltonian w J‖ :=
      mul_le_mul_of_nonneg_left (kmsNorm_hermGibbs_le_opNorm _ hH β _) (by positivity)
    _ ≤ (β ^ 2 / 8) * (4 * (k : ℝ) * K ^ 2) :=
      mul_le_mul_of_nonneg_left
        (norm_nested_commutator_pauliProductHamiltonian_localPauliMatrix_le w J K hK k hk p)
        (by positivity)
    _ = _ := by ring

/-- Squared scale of the complete original physical proposal family. -/
theorem norm_localPauliScale_sq_source (hn : 0 < n) :
    ‖Qatlib.Concepts.GibbsSource.SourceForms.localPauliScale n‖ ^ 2 = (3 * (n : ℝ))⁻¹ := by
  have hnonneg : 0 ≤ (3 * (n : ℝ))⁻¹ := by positivity
  have h := congrArg norm (Qatlib.Concepts.GibbsSource.SourceForms.localPauliScale_mul_self hn)
  simpa only [norm_mul, pow_two, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hnonneg] using h

/-- The sum of absolute Gaussian proposal errors for all original normalized
3n axes stays size-independent. This is NOT relative gradient coercivity. -/
theorem sum_normalizedLocalPauli_filter_error_sq_le_noncommuting
    (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian) (β K : ℝ)
    (k : ℕ) (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K) :
    (∑ p : Fin n × Fin 3,
      kmsNorm (hermGibbs (pauliProductHamiltonian w J) hH β)
        (physicalFilteredProposal (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n p) -
          Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n p) ^ 2) ≤ (β ^ 2 * (k : ℝ) * K ^ 2 / 2) ^ 2 := by
  let B := β ^ 2 * (k : ℝ) * K ^ 2 / 2
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have heach (p : Fin n × Fin 3) :
      kmsNorm (hermGibbs (pauliProductHamiltonian w J) hH β)
        (physicalFilteredProposal (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n p) -
          Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n p) ^ 2 ≤ (3 * (n : ℝ))⁻¹ * B ^ 2 := by
    rw [Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli, physicalFilteredProposal_smul, ← smul_sub,
      kmsNorm_smul_source, mul_pow, norm_localPauliScale_sq_source hn]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h := physicalFilteredProposal_localPauli_sub_le_noncommuting w J hH β K k hk hK p
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  calc
    _ ≤ ∑ _p : Fin n × Fin 3, (3 * (n : ℝ))⁻¹ * B ^ 2 :=
      Finset.sum_le_sum (fun p _ => heach p)
    _ = B ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, Qatlib.Concepts.GibbsSource.SourceForms.card_localPauliLabels, nsmul_eq_mul]
      push_cast
      rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt (mul_pos (by norm_num)
        (Nat.cast_pos.mpr hn))), one_mul]

end QuantumAlgorithmResearch.GibbsParentHamiltonian
