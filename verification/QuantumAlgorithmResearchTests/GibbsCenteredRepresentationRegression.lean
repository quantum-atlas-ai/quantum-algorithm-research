import QuantumAlgorithmResearch.GibbsParentHamiltonian.NoncommutingCenteredComparison
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.LocalPauliNormalization
import Qatlib.Concepts.GibbsSource.SourceForms.NormalizedPauli


/-!
# Centered comparison for a genuinely noncommuting, non-termwise-Hermitian input

The four real-coefficient input terms are X, Z, XZ and ZX on the same site.
The last two cancel in the total Hamiltonian but are individually non-Hermitian;
the original local strength is still counted as K=4. All input supports have
one site although the last two words have length two and repeat that site.
No normalized representation or termwise Hermiticity is passed to the endpoint.
-/
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open Matrix
open scoped BigOperators MatrixOrder ComplexOrder

namespace QuantumAlgorithmResearchTests.GibbsCenteredRepresentationRegression

private def words : Bool × Bool → List (Fin 1 × Fin 3)
  | (false, false) => [(0, 0)]
  | (false, true) => [(0, 2)]
  | (true, false) => [(0, 0), (0, 2)]
  | (true, true) => [(0, 2), (0, 0)]
private def coeff : Bool × Bool → ℝ := fun _ => 1

private theorem zx_anti : Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) =
    -(Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2)) := by
  simpa only [localPauliMatrix_x, localPauliMatrix_z] using Qatlib.Concepts.GibbsSource.SourceForms.fullPauliZ_mul_X 1 0

private theorem xz_ne_zero :
    Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) ≠ 0 := by
  intro hzero
  have h := congrArg (fun M : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1) =>
    Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) * M * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2)) hzero
  have hleft : Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) *
      (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2)) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) = 1 := by
    calc
      _ = (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0)) *
          (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2)) := by noncomm_ring
      _ = 1 := by rw [Qatlib.Concepts.GibbsSource.SourceForms.localPauliMatrix_self_mul, Qatlib.Concepts.GibbsSource.SourceForms.localPauliMatrix_self_mul, Matrix.one_mul]
  rw [hleft, Matrix.mul_zero, Matrix.zero_mul] at h
  exact one_ne_zero h

private theorem xz_not_eq_neg :
    Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) ≠
      -(Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2)) := by
  intro h
  have hs : (2 : ℂ) • (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2)) = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp h
  exact xz_ne_zero ((smul_eq_zero.mp hs).resolve_left two_ne_zero)

theorem total_hamiltonian : pauliProductHamiltonian words coeff =
    Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) + Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2) := by
  simp only [pauliProductHamiltonian, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [words, coeff, Complex.ofReal_one, one_smul, pauliProduct,
    List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Matrix.mul_one]
  rw [zx_anti]
  abel

theorem total_hermitian : (pauliProductHamiltonian words coeff).IsHermitian := by
  rw [total_hamiltonian]
  exact (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily_isHermitian 1 (0, 0)).add (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily_isHermitian 1 (0, 2))

theorem term_not_hermitian : ¬ (pauliProduct (words (true, false))).IsHermitian := by
  simp only [words, pauliProduct, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, Matrix.mul_one]
  intro h
  have hstar : (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2))ᴴ =
      -(Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 0) * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 1 (0, 2)) := by
    rw [Matrix.conjTranspose_mul, (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily_isHermitian 1 (0, 2)).eq,
      (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily_isHermitian 1 (0, 0)).eq, zx_anti]
  exact xz_not_eq_neg (h.eq.symm.trans hstar)

theorem terms_not_pairwise_commuting :
    ¬ (∀ j l, Commute (pauliProduct (words j)) (pauliProduct (words l))) := by
  intro h
  have he := (h (false, false) (false, true)).eq
  simp only [words, pauliProduct, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, Matrix.mul_one] at he
  rw [zx_anti] at he
  exact xz_not_eq_neg he

private theorem support_bound (j : Bool × Bool) : (pauliProductSupport (words j)).card ≤ 1 := by
  rcases j with ⟨a,b⟩
  cases a <;> cases b <;> simp [words, pauliProductSupport]

private theorem strength_bound (i : Fin 1) : pauliProductLocalStrength words coeff i ≤ 4 := by
  have h : pauliProductLocalStrength words coeff i ≤ ∑ j : Bool × Bool, |coeff j| := by
    unfold pauliProductLocalStrength pauliProductIncidentTerms
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => abs_nonneg _)
  simpa [coeff] using h

example : ¬ ((words (true, false)).map Prod.fst).Nodup := by decide
example : ¬ (words (true, false)).length ≤ 1 := by decide
example : |(1 / 32 : ℝ)| * (1 : ℝ) * 4 = 1 / 8 := by norm_num

example (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1)) :
    physicalDllDampedEnergy (pauliProductHamiltonian words coeff) total_hermitian (1 / 32)
      (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 1) X ≤ (3 / 2 : ℝ) *
      physicalDllPlainEnergy (pauliProductHamiltonian words coeff) total_hermitian (1 / 32)
        (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 1) X :=
  physicalPauliProductDll_comparison_noncommuting_centered_highTemperature
    (by norm_num) words coeff total_hermitian (by norm_num) 4 (by norm_num) 1
    (by norm_num) support_bound strength_bound (by norm_num) X

example :
    0 < physicalLocalPauliCkgPlainPositiveGap 1 (pauliProductHamiltonian words coeff) total_hermitian (1 / 32) ∧
    physicalLocalPauliCkgPlainPositiveGap 1 (pauliProductHamiltonian words coeff) total_hermitian (1 / 32) ≤
      physicalLocalPauliCkgDampedPositiveGap 1 (pauliProductHamiltonian words coeff) total_hermitian (1 / 32) ∧
    physicalLocalPauliCkgDampedPositiveGap 1 (pauliProductHamiltonian words coeff) total_hermitian (1 / 32) ≤
      (3 / 2 : ℝ) * physicalLocalPauliCkgPlainPositiveGap 1
        (pauliProductHamiltonian words coeff) total_hermitian (1 / 32) :=
  physicalPauliProductCkgPositiveGap_comparison_noncommuting_centered_highTemperature
    (by norm_num) words coeff total_hermitian (by norm_num) 4 (by norm_num) 1
    (by norm_num) support_bound strength_bound (by norm_num)

example (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1)) :
    physicalDllPlainEnergy (pauliProductHamiltonian words coeff) total_hermitian (1 / 10)
      (Qatlib.Concepts.GibbsSource.SourceForms.normalizedLocalPauli 1) X = 0 ↔
      ∃ c : ℂ, X = c • CFC.sqrt (hermGibbs (pauliProductHamiltonian words coeff) total_hermitian (1 / 10)) :=
  physicalPauliProductDllPlainEnergy_eq_zero_iff_noncommuting_centered_wideTemperature
    (by norm_num) words coeff total_hermitian (by norm_num) 4 (by norm_num) 1
    (by norm_num) support_bound strength_bound (by norm_num) X

#print axioms total_hamiltonian
#print axioms total_hermitian
#print axioms term_not_hermitian
#print axioms terms_not_pairwise_commuting
end QuantumAlgorithmResearchTests.GibbsCenteredRepresentationRegression
