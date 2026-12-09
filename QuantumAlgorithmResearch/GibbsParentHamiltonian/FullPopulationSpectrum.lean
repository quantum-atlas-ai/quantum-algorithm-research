module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.FullMonomialPopulation
public import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentHamiltonian
public import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
public import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliSparse
public import Qatlib.Concepts.GibbsSource.SourceForms.FullSourceKernel
public import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceAssembly
public import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceGapEigenvalue
public import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceGapGeometry
public import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceGibbs
public import Qatlib.Concepts.GibbsSource.SourceForms.FullSpacePositivity
public import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceRayleighGap
public import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceRayleighMinimum

@[expose] public section

/-! # The actual population spectrum and common complete-space eigenvalues

Positivity and the Gibbs line of the compression are derived from the actual
complete source, not postulated for an auxiliary chain.  Scalar common
commutant suffices for uniqueness even without monomial support.  Monomial
support is used only when population eigenvectors are lifted to invariant
complete-space eigenvectors.  These results do not assert that the least
population eigenvalue is the least complete-space eigenvalue.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

open Matrix QuantumAlgorithm
open scoped BigOperators MatrixOrder ComplexOrder

variable {D : ℕ} {ι : Type*} [Fintype ι]

variable [Nonempty (Fin D)]

theorem fullPopulationGibbsVector_ne_zero (lam : Fin D → ℝ) (β : ℝ) :
    fullPopulationGibbsVector lam β ≠ 0 := by
  obtain ⟨i⟩ := ‹Nonempty (Fin D)›
  intro hz
  have hi := congrFun hz i
  change Qatlib.Concepts.GibbsSource.SourceForms.fullGibbsVector lam β (i, i) = 0 at hi
  rw [Qatlib.Concepts.GibbsSource.SourceForms.fullGibbsVector_diag] at hi
  exact (Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.exp_pos _))) hi

/-- Compression kills the actual population Gibbs vector.  A full-space
invariance hypothesis is unnecessary for this direction. -/
theorem fullPopulationMatrix_gibbsVector_eq_zero (lam : Fin D → ℝ) (β : ℝ)
    (A : ι → Operator D) :
    fullPopulationMatrix lam β A *ᵥ fullPopulationGibbsVector lam β = 0 := by
  funext i
  have h := congrArg (fun v : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord D → ℂ => v (i, i))
    (Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix_gibbsVector_eq_zero lam β (fun _ => 1) A)
  change (Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β (fun _ => 1) A *ᵥ Qatlib.Concepts.GibbsSource.SourceForms.fullGibbsVector lam β) (i, i) = 0 at h
  rw [← fullDiagonalVec_populationGibbs lam β,
    fullMatrix_mulVec_fullDiagonalVec] at h
  simpa [fullPopulationMatrix, Matrix.mulVec, dotProduct, Matrix.submatrix] using h

/-- The common population compression has exactly the Gibbs line as
kernel whenever the original proposals have scalar common commutant.
Positivity turns a zero compressed form into a zero complete-source vector. -/
theorem fullPopulationMatrix_gibbs_kernel (lam : Fin D → ℝ) {β : ℝ}
    (hβ : 0 < β) (A : ι → Operator D)
    (hscalar : ∀ Y : Operator D,
      (∀ P, Y * A P = A P * Y) → ∃ c : ℂ, Y = c • (1 : Operator D))
    (z : Fin D → ℂ) :
    fullPopulationMatrix lam β A *ᵥ z = 0 ↔
      ∃ c : ℂ, z = c • fullPopulationGibbsVector lam β := by
  constructor
  · intro hz
    have hq : Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh (Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β (fun _ => 1) A)
        (fullDiagonalVec z) = 0 := by
      rw [fullGramMatrix_plain_population_rayleigh]
      simp [Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh, hz]
    have hk := (Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh_eq_zero_iff
      (Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix_plain_posSemidef hβ lam A) (fullDiagonalVec z)).mp hq
    obtain ⟨c, hc⟩ := (Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix_plain_kernel lam hβ A hscalar
      (fullDiagonalVec z)).mp hk
    refine ⟨c, ?_⟩
    funext i
    have hi := congrFun hc (i, i)
    simpa [fullDiagonalVec, Qatlib.Concepts.GibbsSource.SourceForms.fullVec, Matrix.diagonal_apply,
      fullPopulationGibbsVector] using hi
  · rintro ⟨c, rfl⟩
    rw [Matrix.mulVec_smul, fullPopulationMatrix_gibbsVector_eq_zero, smul_zero]

/-- Strict positivity is finite-instance positivity, with no uniform
absolute lower bound claimed. -/
theorem fullPopulationGap_pos (hD : 2 ≤ D) (lam : Fin D → ℝ) {β : ℝ}
    (hβ : 0 < β) (A : ι → Operator D)
    (hscalar : ∀ Y : Operator D,
      (∀ P, Y * A P = A P * Y) → ∃ c : ℂ, Y = c • (1 : Operator D)) :
    0 < fullPopulationGap lam β A :=
  Qatlib.Concepts.GibbsSource.SourceForms.fullRayleighGap_pos (fullPopulationMatrix_posSemidef lam hβ A)
    (fullPopulationGibbsVector lam β) (fullPopulationGibbsVector_ne_zero lam β)
    (fun z hz => (fullPopulationMatrix_gibbs_kernel lam hβ A hscalar z).mp hz)
    (fullPopulationUnitOrthogonal_nonempty hD lam β)

/-- The existing infimum definition of the population gap has an actual
unit Gibbs-orthogonal eigenvector; there is no spectral-index convention. -/
theorem fullPopulationGap_eigenvector (hD : 2 ≤ D) (lam : Fin D → ℝ) {β : ℝ}
    (hβ : 0 < β) (A : ι → Operator D) :
    ∃ z ∈ Qatlib.Concepts.GibbsSource.SourceForms.fullUnitOrthogonal (fullPopulationGibbsVector lam β),
      fullPopulationMatrix lam β A *ᵥ z = (fullPopulationGap lam β A : ℂ) • z :=
  Qatlib.Concepts.GibbsSource.SourceForms.fullRayleighGap_eigenvector (fullPopulationMatrix_posSemidef lam hβ A).isHermitian
    (fullPopulationGibbsVector lam β) (fullPopulationGibbsVector_ne_zero lam β)
    (fullPopulationMatrix_gibbsVector_eq_zero lam β A)
    (fullPopulationUnitOrthogonal_nonempty hD lam β)

theorem fullPopulationGap_le_nonzero_eigenvalue (lam : Fin D → ℝ) {β : ℝ}
    (hβ : 0 < β) (A : ι → Operator D) (z : Fin D → ℂ) (hz : z ≠ 0)
    (r : ℝ) (hr : r ≠ 0)
    (he : fullPopulationMatrix lam β A *ᵥ z = (r : ℂ) • z) :
    fullPopulationGap lam β A ≤ r :=
  Qatlib.Concepts.GibbsSource.SourceForms.fullRayleighGap_le_nonzero_eigenvalue
    (fullPopulationMatrix_posSemidef lam hβ A).isHermitian
    (fullPopulationGibbsVector lam β) z
    (fullPopulationMatrix_gibbsVector_eq_zero lam β A) hz r hr he

/-- For an actual monomial source the attained population minimum is a
common complete-space eigenvalue, even if the common eigenvalue is zero. -/
theorem fullPopulationGap_monomial_common_eigenvector (hD : 2 ≤ D)
    (lam : Fin D → ℝ) {β : ℝ} (hβ : 0 < β)
    (A : ι → Operator D) (hA : ∀ P, Qatlib.Concepts.GibbsSource.SourceForms.fullMatrixOneSparse (A P)) :
    ∃ z ∈ Qatlib.Concepts.GibbsSource.SourceForms.fullUnitOrthogonal (Qatlib.Concepts.GibbsSource.SourceForms.fullGibbsVector lam β),
      (∀ p : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord D, p.1 ≠ p.2 → z p = 0) ∧
      Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β (fun _ => 1) A *ᵥ z =
          (fullPopulationGap lam β A : ℂ) • z ∧
      Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β (fun ω => 2 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β ω) A *ᵥ z =
          (fullPopulationGap lam β A : ℂ) • z := by
  obtain ⟨v, hv, he⟩ := fullPopulationGap_eigenvector hD lam hβ A
  refine ⟨fullDiagonalVec v, fullUnitOrthogonal_fullDiagonalVec lam β v hv,
    ?_, ?_, ?_⟩
  · intro p hp
    simp [fullDiagonalVec, Qatlib.Concepts.GibbsSource.SourceForms.fullVec, hp]
  · exact fullGramMatrix_monomial_population_eigenvector lam β (fun _ => 1) rfl
      A hA (fullPopulationGap lam β A : ℂ) v he
  · apply fullGramMatrix_monomial_population_eigenvector lam β
      (fun ω => 2 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β ω) _ A hA (fullPopulationGap lam β A : ℂ) v he
    norm_num [Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel_self]

omit [Nonempty (Fin D)] in
theorem fullDiagonalPauli_population_kernel (n : ℕ)
    (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ) {β : ℝ} (hβ : 0 < β)
    (z : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℂ) :
    fullPopulationMatrix lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) *ᵥ z = 0 ↔
      ∃ c : ℂ, z = c • fullPopulationGibbsVector lam β :=
  fullPopulationMatrix_gibbs_kernel lam hβ (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n)
    (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily_commutant_scalar n) z

omit [Nonempty (Fin D)] in
theorem fullDiagonalPauli_populationGap_pos (n : ℕ) (hn : 0 < n)
    (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ) {β : ℝ} (hβ : 0 < β) :
    0 < fullPopulationGap lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) :=
  fullPopulationGap_pos (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim_ge_two n hn) lam hβ (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n)
    (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily_commutant_scalar n)

omit [Nonempty (Fin D)] in
/-- The complete physical Pauli parents share a genuine positive
population eigenvalue and a complete-space unit eigenvector.  The missing
coherence lower bound is not hidden in this theorem's hypotheses. -/
theorem fullDiagonalPauli_populationGap_common_positive_eigenvalue
    (n : ℕ) (hn : 0 < n) (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ)
    {β : ℝ} (hβ : 0 < β) :
    0 < fullPopulationGap lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) ∧
      ∃ z ∈ Qatlib.Concepts.GibbsSource.SourceForms.fullUnitOrthogonal (Qatlib.Concepts.GibbsSource.SourceForms.fullGibbsVector lam β),
        (∀ p : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n), p.1 ≠ p.2 → z p = 0) ∧
        Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β (fun _ => 1) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) *ᵥ z =
            (fullPopulationGap lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) : ℂ) • z ∧
        Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β (fun ω => 2 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β ω) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) *ᵥ z =
            (fullPopulationGap lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) : ℂ) • z :=
  ⟨fullDiagonalPauli_populationGap_pos n hn lam hβ,
    fullPopulationGap_monomial_common_eigenvector (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim_ge_two n hn)
      lam hβ (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily_oneSparse n)⟩

end QuantumAlgorithmResearch.GibbsParentHamiltonian
