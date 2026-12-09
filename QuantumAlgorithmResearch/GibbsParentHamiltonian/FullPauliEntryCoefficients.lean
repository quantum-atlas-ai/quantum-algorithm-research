module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.FullPauliSectors
public import QuantumAlgorithmResearch.GibbsParentHamiltonian.FullPopulationSource
public import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
public import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliCoordinates
public import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
public import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceAssembly

@[expose] public section

/-! # Source coefficients of computational-basis Pauli entries

The coefficient below counts actual local flips.  Its use keeps the argument
independent of a chosen enumeration of the remaining sites.  All identities
refer to the full source matrix and its actual population compression.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.CodingDecoding.CssTesters
open Qatlib.Concepts.QuantumGibbs.FormAlgebra

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

open Matrix QuantumAlgorithm
open scoped BigOperators MatrixOrder ComplexOrder

/-- The actual X/Y population cross coefficient, as a real scalar. -/
noncomputable def fullPauliFlipMultiplicity (n : ℕ)
    (x y : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) : ℝ :=
  ∑ i : Fin n, if x = Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n i y then 2 else 0

theorem fullPauliFlipMultiplicity_nonneg (n : ℕ)
    (x y : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) : 0 ≤ fullPauliFlipMultiplicity n x y := by
  classical
  exact Finset.sum_nonneg fun i _ => by split <;> norm_num

theorem fullPauliFamily_population_cross (n : ℕ)
    (x y : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hxy : x ≠ y) :
    (∑ P : Qatlib.Concepts.GibbsSource.SourceForms.FullPauliLabel n,
      Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n P x y * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n P y x) =
        (fullPauliFlipMultiplicity n x y : ℂ) := by
  classical
  rw [fullPauliFamily_entry_cross]
  simp only [fullPauliFlipMultiplicity, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hd : ¬(x = y ∧ y = x) := fun he => hxy he.1
  by_cases h : x = Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n i y
  · have h' := (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip_eq_iff n i x y).mp h
    rw [if_pos (And.intro h h'), ite_true, if_neg hd, if_pos h]
    norm_num
  · have hf : ¬(x = Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n i y ∧ y = Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n i x) :=
      fun he => h he.1
    rw [if_neg hf, if_neg hd, if_neg h]
    norm_num

theorem fullPauliFamily_diagonal_cross (n : ℕ)
    (x y : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    (∑ P : Qatlib.Concepts.GibbsSource.SourceForms.FullPauliLabel n,
      Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n P x x * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n P y y) =
      ∑ i : Fin n,
        phaseOfBit (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliBit n i x) * phaseOfBit (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliBit n i y) := by
  classical
  rw [fullPauliFamily_entry_cross]
  apply Finset.sum_congr rfl
  intro i _
  have hx : x ≠ Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n i x := (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip_ne n i x).symm
  simp [hx]

theorem fullPauliFamily_population_diagonal_cross (n : ℕ)
    (x : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    (∑ P : Qatlib.Concepts.GibbsSource.SourceForms.FullPauliLabel n,
      Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n P x x * Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n P x x) = (n : ℂ) := by
  rw [fullPauliFamily_diagonal_cross]
  simp [phaseOfBit_mul_self]

theorem fullPauliFamily_siteFlip_diagonal_cross (n : ℕ) (j : Fin n)
    (x : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    (∑ P : Qatlib.Concepts.GibbsSource.SourceForms.FullPauliLabel n,
      Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n P x x *
        Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n P (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n j x) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n j x)) =
      (n : ℂ) - 2 := by
  classical
  rw [fullPauliFamily_diagonal_cross]
  have hsite (i : Fin n) :
      phaseOfBit (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliBit n i x) *
        phaseOfBit (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliBit n i (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n j x)) =
          (1 : ℂ) - if i = j then 2 else 0 := by
    by_cases hij : i = j
    · subst i
      rw [fullPauliPhase_flip]
      norm_num [phaseOfBit_mul_self]
    · rw [Qatlib.Concepts.GibbsSource.SourceForms.fullPauliBit_flip_of_ne n j i hij]
      simp [phaseOfBit_mul_self, hij]
  simp_rw [hsite]
  simp [Finset.sum_sub_distrib]

theorem fullDiagonalPauli_population_diag (n : ℕ)
    (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ) (β : ℝ)
    (x : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    fullPopulationMatrix lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) x x =
      2 * fullPlainTheta lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) x x - (Qatlib.Concepts.GibbsSource.CkgBounds.ckgC : ℂ) * n := by
  classical
  change Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β (fun _ => 1) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) (x, x) (x, x) = _
  rw [fullGramMatrix_plain_entry lam β _ (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily_isHermitian n)]
  simp only [ite_true, sub_self, mul_zero, zero_div, Real.cosh_zero, mul_one]
  rw [fullPauliFamily_population_diagonal_cross]
  have hw : Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β 0 0 = Qatlib.Concepts.GibbsSource.CkgBounds.ckgC := by simp [Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight_self]
  rw [hw]
  ring

/-- Population off-diagonal entries include both physical X/Y proposals. -/
theorem fullDiagonalPauli_population_offdiag (n : ℕ)
    (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ) (β : ℝ)
    (x y : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hxy : x ≠ y) :
    fullPopulationMatrix lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) x y =
      (-(Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (lam y - lam x) (lam y - lam x) *
        fullPauliFlipMultiplicity n x y) : ℝ) := by
  classical
  change Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β (fun _ => 1) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) (x, x) (y, y) = _
  rw [fullGramMatrix_plain_entry lam β _ (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily_isHermitian n)]
  simp only [hxy, if_false, sub_self, mul_zero, zero_div, Real.cosh_zero,
    mul_one, zero_add, zero_sub]
  rw [fullPauliFamily_population_cross n x y hxy]
  push_cast
  ring

/-- Every actual population entry is real; positivity is used only on the
diagonal, and the off-diagonal identity is the source formula above. -/
theorem fullDiagonalPauli_population_imag_eq_zero (n : ℕ)
    (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ) {β : ℝ} (hβ : 0 < β)
    (x y : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    (fullPopulationMatrix lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) x y).im = 0 := by
  by_cases hxy : x = y
  · subst y
    have he := congrArg Complex.im
      ((fullPopulationMatrix_posSemidef lam hβ (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n)).isHermitian.apply x x)
    simp only [Complex.star_def, Complex.conj_im] at he
    linarith
  · rw [fullDiagonalPauli_population_offdiag n lam β x y hxy]
    rfl

/-- The single-mismatch diagonal is the mean of the two actual population
diagonals, plus exactly the local-Z mass `2 C`. The intermediate contraction
terms cancel without a separate formula for thermal escape rates. -/
theorem fullDiagonalPauli_siteFlip_diag (n : ℕ) (j : Fin n)
    (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ) (β : ℝ)
    (x : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β (fun _ => 1) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n)
        (x, Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n j x) (x, Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n j x) =
      (fullPopulationMatrix lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) x x +
        fullPopulationMatrix lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n)
          (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n j x) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n j x)) / 2 +
        (2 * Qatlib.Concepts.GibbsSource.CkgBounds.ckgC : ℝ) := by
  classical
  rw [fullGramMatrix_plain_entry lam β _ (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily_isHermitian n)]
  simp only [ite_true, sub_self, mul_zero, zero_div, Real.cosh_zero, mul_one]
  rw [fullPauliFamily_siteFlip_diagonal_cross, fullDiagonalPauli_population_diag,
    fullDiagonalPauli_population_diag]
  have hw : Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β 0 0 = Qatlib.Concepts.GibbsSource.CkgBounds.ckgC := by simp [Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight_self]
  rw [hw]
  push_cast
  ring

end QuantumAlgorithmResearch.GibbsParentHamiltonian
