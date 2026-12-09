module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.FullPauliSingleMismatchEntries
public import QuantumAlgorithmResearch.GibbsParentHamiltonian.FullRealModulusComparison
public import QuantumAlgorithmResearch.GibbsParentHamiltonian.FullDiagonalPauliPopulation
public import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
public import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
public import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceGapGeometry
public import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceGapProjection
public import Qatlib.Concepts.GibbsSource.SourceForms.FullSpacePositivity

@[expose] public section

/-! # The actual single-mismatch coherence floor

The physical single-mismatch block contains the dephasing mass `2 C`.
After removing this scalar matrix, its real off-diagonal entries are
nonpositive and its entries dominate the averaged principal population
fibers. The modulus argument applies that entrywise comparison only to a
vector with nonnegative real coordinates. The proved population-fiber
bound and the actual `delta_pop ≤ 4 C` test-vector bound then imply that
the complete block lies above `delta_pop` on every complex vector.

All matrix entries and coordinate maps are those of the source Pauli
family. No block lower bound, compression identity, or entrywise estimate
is supplied as a hypothesis to the final statements.
-/


namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

open Matrix QuantumAlgorithm
open scoped BigOperators MatrixOrder ComplexOrder

private theorem realEntryMatrix_re_of_imag_eq_zero {κ : Type*}
    (M : Matrix κ κ ℂ) (hM : ∀ x y, (M x y).im = 0) :
    fullRealEntryMatrix (fun x y => (M x y).re) = M := by
  funext x y
  apply Complex.ext
  · rfl
  · exact (hM x y).symm

/-- Every actual one-mismatch block has energy at least the common
population gap, including both orientations and arbitrary complex inputs. -/
theorem fullPauliSingleMismatch_gap_quadratic (n : ℕ) (j : Fin n)
    (a : Fin 2) (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ) {β : ℝ} (hβ : 0 < β)
    (z : FullPauliZeroFiber n j → ℂ) :
    fullPopulationGap lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) * Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq z ≤
      Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh (fullPauliSingleMismatchMatrix n j a lam β) z := by
  classical
  let B := fullPauliSingleMismatchMatrix n j a lam β
  let A : Matrix (FullPauliZeroFiber n j) (FullPauliZeroFiber n j) ℝ :=
    fun x y => (fullPauliPopulationFiberAverage n j lam β x y).re
  let S : Matrix (FullPauliZeroFiber n j) (FullPauliZeroFiber n j) ℂ :=
    B - ((2 * Qatlib.Concepts.GibbsSource.CkgBounds.ckgC : ℝ) : ℂ) • 1
  let K : Matrix (FullPauliZeroFiber n j) (FullPauliZeroFiber n j) ℝ :=
    fun x y => (S x y).re
  have hA : fullRealEntryMatrix A = fullPauliPopulationFiberAverage n j lam β :=
    realEntryMatrix_re_of_imag_eq_zero _
      (fullPauliPopulationFiberAverage_imag_eq_zero n j lam hβ)
  have hS (x y : FullPauliZeroFiber n j) : (S x y).im = 0 := by
    by_cases hxy : x = y
    · subst y
      simp [S, B, smul_eq_mul,
        fullPauliSingleMismatchMatrix_imag_eq_zero n j a lam hβ]
    · simp [S, B, smul_eq_mul, hxy,
        fullPauliSingleMismatchMatrix_imag_eq_zero n j a lam hβ]
  have hK : fullRealEntryMatrix K = S :=
    realEntryMatrix_re_of_imag_eq_zero S hS
  have hKentry (x y : FullPauliZeroFiber n j) :
      K x y = (B x y).re - (if x = y then 2 * Qatlib.Concepts.GibbsSource.CkgBounds.ckgC else 0) := by
    by_cases hxy : x = y
    · subst y
      simp [K, S, Matrix.one_apply, smul_eq_mul]
    · simp [K, S, Matrix.one_apply, smul_eq_mul, hxy]
  have hKoff (x y : FullPauliZeroFiber n j) (hxy : x ≠ y) : K x y ≤ 0 := by
    rw [hKentry]
    simpa only [if_neg hxy, sub_zero] using
      fullPauliSingleMismatchMatrix_offdiag_nonpos n j a lam β x y hxy
  have hentry (x y : FullPauliZeroFiber n j) : A x y ≤ K x y := by
    rw [hKentry]
    exact fullPauliSingleMismatchMatrix_average_re_le n j a lam β x y
  have hAlower : (fullRealEntryMatrix A -
      ((fullPopulationGap lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) / 2 : ℝ) : ℂ) •
        (1 : Matrix (FullPauliZeroFiber n j) (FullPauliZeroFiber n j) ℂ)).PosSemidef := by
    rw [hA]
    exact fullPauliPopulationFiberAverage_gap_lowerBound n j lam hβ
  have hcoercive := fullRealEntryMatrix_coercivity_transfer A K
    (fullPopulationGap lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) / 2) hKoff hentry hAlower z
  rw [hK] at hcoercive
  dsimp only [S] at hcoercive
  rw [Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh_sub, Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh_real_smul, Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh_one] at hcoercive
  have hupper := fullDiagonalPauli_populationGap_le_fourC_of_site lam β j
  have hmass := mul_le_mul_of_nonneg_right hupper (Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq_nonneg z)
  change fullPopulationGap lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) * Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq z ≤
    Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh B z
  nlinarith

/-- A matrix-level version of the actual single-mismatch floor. -/
theorem fullPauliSingleMismatch_gap_lowerBound (n : ℕ) (j : Fin n)
    (a : Fin 2) (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ) {β : ℝ} (hβ : 0 < β) :
    (fullPauliSingleMismatchMatrix n j a lam β -
      ((fullPopulationGap lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) : ℝ) : ℂ) •
        (1 : Matrix (FullPauliZeroFiber n j) (FullPauliZeroFiber n j) ℂ)).PosSemidef := by
  classical
  have hB : (fullPauliSingleMismatchMatrix n j a lam β).IsHermitian :=
    ((Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix_plain_posSemidef hβ lam (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n)).submatrix
      (fullPauliSingleMismatchCoord n j a)).isHermitian
  have hH := hB.sub
    (Matrix.isHermitian_one.smul (show IsSelfAdjoint
      ((fullPopulationGap lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) : ℝ) : ℂ) by
        simp [IsSelfAdjoint]))
  apply (Qatlib.Concepts.GibbsSource.SourceForms.fullHermitian_posSemidef_iff hH).mpr
  intro z
  rw [Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh_sub, Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh_real_smul, Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh_one]
  exact sub_nonneg.mpr (fullPauliSingleMismatch_gap_quadratic n j a lam hβ z)

end QuantumAlgorithmResearch.GibbsParentHamiltonian
