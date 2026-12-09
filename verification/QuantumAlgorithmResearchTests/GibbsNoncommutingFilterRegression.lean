import QuantumAlgorithmResearch.GibbsParentHamiltonian.NoncommutingLocalFilter
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli
import Qatlib.Concepts.GibbsSource.SourceForms.PhysicalCoordinates


/-!
# Literal full physical consumers of noncommuting local Gaussian errors

The conclusion is an absolute source approximation, not a relative gradient
or gap assertion. The arbitrary-word model, same Gibbs matrix, all original
3n proposal normalizations and zero-temperature boundary are retained.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Qatlib.Foundations.DirichletForm.KmsDirichlet
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace QuantumAlgorithmResearchTests.GibbsNoncommutingFilterRegression

variable {n : ℕ} {ι : Type*} [Fintype ι]

example {D : ℕ} [NeZero D] (H : Operator D) (hH : H.IsHermitian) (β : ℝ) :
    IsDensityOperator (hermGibbs H hH β) := Qatlib.Concepts.GibbsSource.SourceForms.hermGibbs_isDensityOperator H hH β

example {D : ℕ} [NeZero D] (H : Operator D) (hH : H.IsHermitian)
    (β : ℝ) (A : Operator D) :
    kmsNorm (hermGibbs H hH β) A ≤ ‖A‖ := kmsNorm_hermGibbs_le_opNorm H hH β A

example (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian) (β K : ℝ)
    (k : ℕ) (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K) (p : Fin n × Fin 3) :
    kmsNorm (hermGibbs (pauliProductHamiltonian w J) hH β)
      (physicalFilteredProposal (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) -
        Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) ≤ β ^ 2 * (k : ℝ) * K ^ 2 / 2 :=
  physicalFilteredProposal_localPauli_sub_le_noncommuting w J hH β K k hk hK p

example (hn : 0 < n) (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian) (β K : ℝ)
    (k : ℕ) (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K) :
    (∑ p : Fin n × Fin 3,
      kmsNorm (hermGibbs (pauliProductHamiltonian w J) hH β)
        (physicalFilteredProposal (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n p) -
          Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli n p) ^ 2) ≤ (β ^ 2 * (k : ℝ) * K ^ 2 / 2) ^ 2 :=
  sum_normalizedLocalPauli_filter_error_sq_le_noncommuting hn w J hH β K k hk hK

example (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian) (K : ℝ)
    (k : ℕ) (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ K) (p : Fin n × Fin 3) :
    kmsNorm (hermGibbs (pauliProductHamiltonian w J) hH 0)
      (physicalFilteredProposal (pauliProductHamiltonian w J) hH 0 (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) -
        Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) = 0 := by
  apply le_antisymm
  · simpa using physicalFilteredProposal_localPauli_sub_le_noncommuting w J hH 0 K k hk hK p
  · exact Real.sqrt_nonneg _

example (w : ι → List (Fin n × Fin 3)) (J : ι → ℝ)
    (hH : (pauliProductHamiltonian w J).IsHermitian) (β : ℝ)
    (k : ℕ) (hk : ∀ j, (pauliProductSupport (w j)).card ≤ k)
    (hK : ∀ i, pauliProductLocalStrength w J i ≤ 0) (p : Fin n × Fin 3) :
    kmsNorm (hermGibbs (pauliProductHamiltonian w J) hH β)
      (physicalFilteredProposal (pauliProductHamiltonian w J) hH β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) -
        Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n p) = 0 := by
  apply le_antisymm
  · simpa using physicalFilteredProposal_localPauli_sub_le_noncommuting w J hH β 0 k hk hK p
  · exact Real.sqrt_nonneg _

example (hn : 0 < n) : ‖Qatlib.Concepts.GibbsSource.SourceForms.localPauliScale n‖ ^ 2 = (3 * (n : ℝ))⁻¹ :=
  norm_localPauliScale_sq_source hn

#print axioms Qatlib.Concepts.GibbsSource.SourceForms.hermGibbs_isDensityOperator
#print axioms kmsNorm_hermGibbs_le_opNorm
#print axioms physicalFilteredProposal_localPauli_sub_le_noncommuting
#print axioms sum_normalizedLocalPauli_filter_error_sq_le_noncommuting

end QuantumAlgorithmResearchTests.GibbsNoncommutingFilterRegression
