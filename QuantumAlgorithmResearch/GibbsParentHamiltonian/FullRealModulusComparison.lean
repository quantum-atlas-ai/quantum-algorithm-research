module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.FullSpaceFiberGap
public import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceGapGeometry
public import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceGapProjection

@[expose] public section

/-! # Complex modulus comparison for real matrices with nonpositive off-diagonal entries

Replacing each complex coordinate by its absolute value can only decrease
the real quadratic form of a real matrix with nonpositive off-diagonal
entries. Entrywise comparison with a second real matrix is then used only
on this nonnegative-coordinate vector. No Loewner comparison of the two
matrices is inferred from their entrywise ordering.

The final consumers combine this argument with the proved two-fiber bound.
They do not assume the desired coherence lower bound as a premise.
-/

set_option backward.isDefEq.respectTransparency false

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

open Matrix QuantumAlgorithm
open scoped BigOperators MatrixOrder ComplexOrder

variable {ι : Type*} [Fintype ι]

def fullRealEntryMatrix (M : Matrix ι ι ℝ) : Matrix ι ι ℂ :=
  fun i j => (M i j : ℂ)

noncomputable def fullModulusVector (z : ι → ℂ) : ι → ℂ :=
  fun i => (‖z i‖ : ℂ)

theorem fullNormSq_modulusVector (z : ι → ℂ) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq (fullModulusVector z) = Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq z := by
  rw [Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq_eq_sum, Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq_eq_sum]
  apply Finset.sum_congr rfl
  intro i _
  change Complex.normSq (‖z i‖ : ℂ) = Complex.normSq (z i)
  rw [Complex.normSq_ofReal, ← Complex.sq_norm, pow_two]

theorem fullRayleigh_realEntryMatrix (M : Matrix ι ι ℝ) (z : ι → ℂ) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh (fullRealEntryMatrix M) z =
      ∑ i, ∑ j, M i j * (star (z i) * z j).re := by
  simp only [Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh, fullRealEntryMatrix, Matrix.mulVec, dotProduct,
    Pi.star_apply, Finset.mul_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [show star (z i) * ((M i j : ℂ) * z j) =
      (M i j : ℂ) * (star (z i) * z j) by ring]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]

theorem fullRayleigh_realEntryMatrix_modulus (M : Matrix ι ι ℝ)
    (z : ι → ℂ) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh (fullRealEntryMatrix M) (fullModulusVector z) =
      ∑ i, ∑ j, M i j * (‖z i‖ * ‖z j‖) := by
  rw [fullRayleigh_realEntryMatrix]
  simp only [fullModulusVector, Complex.star_def, Complex.conj_ofReal,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

/-- This is an inequality between quadratic evaluations on z and |z|,
not an ordering of two different matrices. -/
theorem fullRayleigh_modulus_le (K : Matrix ι ι ℝ)
    (hKoff : ∀ i j, i ≠ j → K i j ≤ 0) (z : ι → ℂ) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh (fullRealEntryMatrix K) (fullModulusVector z) ≤
      Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh (fullRealEntryMatrix K) z := by
  classical
  rw [fullRayleigh_realEntryMatrix_modulus, fullRayleigh_realEntryMatrix]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  by_cases hij : i = j
  · subst j
    have hself : star (z i) * z i = (Complex.normSq (z i) : ℂ) := by
      simpa only [mul_comm, Complex.star_def] using Complex.mul_conj (z i)
    rw [hself, Complex.ofReal_re, ← Complex.sq_norm, pow_two]
  · have hre : (star (z i) * z j).re ≤ ‖z i‖ * ‖z j‖ := by
      calc
        (star (z i) * z j).re ≤ ‖star (z i) * z j‖ := Complex.re_le_norm _
        _ = ‖z i‖ * ‖z j‖ := by rw [norm_mul, norm_star]
    exact mul_le_mul_of_nonpos_left hre (hKoff i j hij)

/-- Entrywise order is used only on a nonnegative-coordinate vector. -/
theorem fullRayleigh_modulus_mono (A K : Matrix ι ι ℝ)
    (hentry : ∀ i j, A i j ≤ K i j) (z : ι → ℂ) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh (fullRealEntryMatrix A) (fullModulusVector z) ≤
      Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh (fullRealEntryMatrix K) (fullModulusVector z) := by
  rw [fullRayleigh_realEntryMatrix_modulus, fullRayleigh_realEntryMatrix_modulus]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  exact mul_le_mul_of_nonneg_right (hentry i j)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))

theorem fullRayleigh_realEntryMatrix_compare (A K : Matrix ι ι ℝ)
    (hKoff : ∀ i j, i ≠ j → K i j ≤ 0)
    (hentry : ∀ i j, A i j ≤ K i j) (z : ι → ℂ) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh (fullRealEntryMatrix A) (fullModulusVector z) ≤
      Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh (fullRealEntryMatrix K) z :=
  (fullRayleigh_modulus_mono A K hentry z).trans
    (fullRayleigh_modulus_le K hKoff z)

/-- Transfer a proved comparison-matrix lower bound through the modulus
argument. The target matrix is not assumed to dominate the comparison
matrix in Loewner order. -/
theorem fullRealEntryMatrix_coercivity_transfer [DecidableEq ι]
    (A K : Matrix ι ι ℝ) (r : ℝ)
    (hKoff : ∀ i j, i ≠ j → K i j ≤ 0)
    (hentry : ∀ i j, A i j ≤ K i j)
    (hA : (fullRealEntryMatrix A - (r : ℂ) • (1 : Matrix ι ι ℂ)).PosSemidef)
    (z : ι → ℂ) :
    r * Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq z ≤ Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh (fullRealEntryMatrix K) z := by
  have h := Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh_nonneg hA (fullModulusVector z)
  rw [Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh_sub, Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh_real_smul, Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh_one,
    fullNormSq_modulusVector] at h
  exact (sub_nonneg.mp h).trans (fullRayleigh_realEntryMatrix_compare A K hKoff hentry z)

theorem fullRealEntryMatrix_lowerBound_transfer [DecidableEq ι]
    (A K : Matrix ι ι ℝ) (r : ℝ)
    (hK : (fullRealEntryMatrix K).IsHermitian)
    (hKoff : ∀ i j, i ≠ j → K i j ≤ 0)
    (hentry : ∀ i j, A i j ≤ K i j)
    (hA : (fullRealEntryMatrix A - (r : ℂ) • (1 : Matrix ι ι ℂ)).PosSemidef) :
    (fullRealEntryMatrix K - (r : ℂ) • (1 : Matrix ι ι ℂ)).PosSemidef := by
  have hH : (fullRealEntryMatrix K -
      (r : ℂ) • (1 : Matrix ι ι ℂ)).IsHermitian :=
    hK.sub (Matrix.isHermitian_one.smul (by simp [IsSelfAdjoint]))
  apply (Qatlib.Concepts.GibbsSource.SourceForms.fullHermitian_posSemidef_iff hH).mpr
  intro z
  rw [Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh_sub, Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh_real_smul, Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh_one]
  exact sub_nonneg.mpr (fullRealEntryMatrix_coercivity_transfer A K r hKoff hentry hA z)

variable {κ : Type*} [Fintype κ]

omit [Fintype κ] in
/-- The real entry matrix of the averaged principal fibers is the actual
complex average used by the two-fiber theorem. -/
theorem fullRealEntryMatrix_pairFiberAverage
    (P : Matrix (Fin 2 × κ) (Fin 2 × κ) ℝ) :
    fullRealEntryMatrix
      (fun i j => (P (0, i) (0, j) + P (1, i) (1, j)) / 2) =
      fullPairFiberAverage (fullRealEntryMatrix P) := by
  ext i j
  simp only [fullRealEntryMatrix, fullPairFiberAverage, Matrix.smul_apply,
    Matrix.add_apply, Matrix.submatrix, Matrix.of_apply, smul_eq_mul]
  push_cast
  ring

/-- The single-mismatch comparison step: the averaged-fiber lower bound
is proved from the full matrix, then transported by entrywise order on |z|. -/
theorem fullRealPairFiber_gap_quadratic
    (P : Matrix (Fin 2 × κ) (Fin 2 × κ) ℝ)
    (hP : (fullRealEntryMatrix P).PosSemidef) (g : Fin 2 × κ → ℂ)
    (K : Matrix κ κ ℝ) (hKoff : ∀ i j, i ≠ j → K i j ≤ 0)
    (hentry : ∀ i j, (P (0, i) (0, j) + P (1, i) (1, j)) / 2 ≤ K i j)
    (z : κ → ℂ) :
    (Qatlib.Concepts.GibbsSource.SourceForms.fullRayleighGap (fullRealEntryMatrix P) g / 2) * Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq z ≤
      Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh (fullRealEntryMatrix K) z := by
  classical
  have hA := fullPairFiberAverage_gap_lowerBound hP g
  rw [← fullRealEntryMatrix_pairFiberAverage P] at hA
  exact fullRealEntryMatrix_coercivity_transfer _ K
    (Qatlib.Concepts.GibbsSource.SourceForms.fullRayleighGap (fullRealEntryMatrix P) g / 2) hKoff hentry hA z

/-- A scalar coherence mass completes the comparison whenever the full
reference-orthogonal gap is at most twice that mass. -/
theorem fullRealPairFiber_shifted_gap_quadratic [DecidableEq κ]
    (P : Matrix (Fin 2 × κ) (Fin 2 × κ) ℝ)
    (hP : (fullRealEntryMatrix P).PosSemidef) (g : Fin 2 × κ → ℂ)
    (K : Matrix κ κ ℝ) (hKoff : ∀ i j, i ≠ j → K i j ≤ 0)
    (hentry : ∀ i j, (P (0, i) (0, j) + P (1, i) (1, j)) / 2 ≤ K i j)
    (m : ℝ) (hgap : Qatlib.Concepts.GibbsSource.SourceForms.fullRayleighGap (fullRealEntryMatrix P) g ≤ 2 * m)
    (z : κ → ℂ) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullRayleighGap (fullRealEntryMatrix P) g * Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq z ≤
      Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh ((m : ℂ) • (1 : Matrix κ κ ℂ) + fullRealEntryMatrix K) z := by
  have hK := fullRealPairFiber_gap_quadratic P hP g K hKoff hentry z
  have hmass := mul_le_mul_of_nonneg_right hgap (Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq_nonneg z)
  have hadd : Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh
      ((m : ℂ) • (1 : Matrix κ κ ℂ) + fullRealEntryMatrix K) z =
        Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh ((m : ℂ) • (1 : Matrix κ κ ℂ)) z +
          Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh (fullRealEntryMatrix K) z := by
    simp only [Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh, Matrix.add_mulVec, dotProduct_add, Complex.add_re]
  rw [hadd, Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh_real_smul, Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh_one]
  nlinarith

end QuantumAlgorithmResearch.GibbsParentHamiltonian
