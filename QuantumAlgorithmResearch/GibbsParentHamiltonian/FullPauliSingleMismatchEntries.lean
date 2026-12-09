module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.FullPauliEntryCoefficients
public import QuantumAlgorithmResearch.GibbsParentHamiltonian.FullPauliSingleMismatchCoordinates
public import QuantumAlgorithmResearch.GibbsParentHamiltonian.FullPopulationCoherenceBound
public import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
public import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliCoordinates
public import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
public import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceAssembly

@[expose] public section

/-! # Actual entries of a single-mismatch Pauli sector

The diagonal retains every population escape term and adds exactly `2 C`.
The off-diagonal entries are real and nonpositive. After removing this exact
diagonal mass, they dominate the mean of the two actual population fibers
entry by entry. This last statement is only an entrywise comparison; the
complex-vector quadratic comparison is proved separately.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.CodingDecoding.CssTesters
open Qatlib.Concepts.QuantumGibbs.FormAlgebra

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

open Matrix QuantumAlgorithm
open scoped BigOperators MatrixOrder ComplexOrder

theorem fullPauliFlipMultiplicity_siteFlip (n : ℕ) (j : Fin n)
    (x y : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    fullPauliFlipMultiplicity n (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n j x) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n j y) =
      fullPauliFlipMultiplicity n x y := by
  classical
  unfold fullPauliFlipMultiplicity
  apply Finset.sum_congr rfl
  intro i _
  have he : Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n j x = Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n i (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n j y) ↔
      x = Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n i y := by
    constructor
    · intro h
      calc
        x = Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n j (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n j x) := by simp
        _ = Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n j (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n i (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n j y)) :=
          congrArg (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n j) h
        _ = Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n i y := by rw [fullPauliFlip_commute n j i]; simp
    · intro h
      rw [h, fullPauliFlip_commute n j i]
  simp only [he]

/-- The physical X/Y phases cancel precisely on the selected mismatch;
every remaining allowed edge has the same coefficient as its population edge. -/
theorem fullPauliFamily_siteFlip_offdiag_cross (n : ℕ) (j : Fin n)
    (x y : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hxy : x ≠ y)
    (hsite : x ≠ Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n j y) :
    (∑ P : Qatlib.Concepts.GibbsSource.SourceForms.FullPauliLabel n, Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n P x y *
      Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n P (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n j y) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n j x)) =
        (fullPauliFlipMultiplicity n x y : ℂ) := by
  classical
  rw [fullPauliFamily_entry_cross]
  simp only [fullPauliFlipMultiplicity, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hd : ¬(x = y ∧ Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n j y = Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n j x) :=
    fun he => hxy he.1
  by_cases h : x = Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n i y
  · have hij : i ≠ j := by
      intro he
      subst i
      exact hsite h
    have hy : y = Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n i x := (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip_eq_iff n i x y).mp h
    have hf : Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n j y = Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n i (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n j x) := by
      rw [hy, fullPauliFlip_commute n j i]
    have hb : Qatlib.Concepts.GibbsSource.SourceForms.fullPauliBit n i x = Qatlib.Concepts.GibbsSource.SourceForms.fullPauliBit n i (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n j x) :=
      (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliBit_flip_of_ne n j i hij x).symm
    rw [if_pos (And.intro h hf), if_pos hb, if_neg hd, if_pos h]
    norm_num
  · have hf : ¬(x = Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n i y ∧
        Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n j y = Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n i (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n j x)) :=
      fun he => h he.1
    rw [if_neg hf, if_neg hd, if_neg h]
    norm_num

/-- A raw single-mismatch entry, before choosing the oriented zero-bit fiber. -/
theorem fullDiagonalPauli_siteFlip_offdiag (n : ℕ) (j : Fin n)
    (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ) (β : ℝ)
    (x y : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hxy : x ≠ y)
    (hsite : x ≠ Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n j y) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β (fun _ => 1) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n)
        (x, Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n j x) (y, Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n j y) =
      (-(Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (lam y - lam x)
          (lam (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n j y) - lam (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n j x)) *
        Real.cosh (β * ((lam y - lam x) -
          (lam (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n j y) - lam (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n j x))) / 4) *
        fullPauliFlipMultiplicity n x y) : ℝ) := by
  classical
  have hf : Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n j x ≠ Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n j y :=
    fun h => hxy ((Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlipEquiv n j).injective h)
  rw [fullGramMatrix_plain_entry lam β _ (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily_isHermitian n)]
  simp only [hxy, hf, if_false, zero_add, zero_sub]
  rw [fullPauliFamily_siteFlip_offdiag_cross n j x y hxy hsite]
  push_cast
  ring

theorem fullDiagonalPauli_siteFlip_offdiag_nonpos (n : ℕ) (j : Fin n)
    (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ) (β : ℝ)
    (x y : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hxy : x ≠ y)
    (hsite : x ≠ Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n j y) :
    (Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β (fun _ => 1) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n)
      (x, Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n j x) (y, Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n j y)).re ≤ 0 := by
  rw [fullDiagonalPauli_siteFlip_offdiag n j lam β x y hxy hsite]
  simp only [Complex.ofReal_re]
  apply neg_nonpos.mpr
  exact mul_nonneg
    (mul_nonneg (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight_pos _ _ _).le (Real.cosh_pos _).le)
    (fullPauliFlipMultiplicity_nonneg n x y)

/-- Actual source entries give the averaged-population lower bound.
Only the proved scalar CKG cross-weight inequality is used. -/
theorem fullDiagonalPauli_siteFlip_average_offdiag_re_le (n : ℕ) (j : Fin n)
    (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ) (β : ℝ)
    (x y : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hxy : x ≠ y)
    (hsite : x ≠ Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n j y) :
    ((fullPopulationMatrix lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) x y +
      fullPopulationMatrix lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n)
        (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n j x) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n j y)) / 2).re ≤
      (Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β (fun _ => 1) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n)
        (x, Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n j x) (y, Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n j y)).re := by
  have hf : Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n j x ≠ Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n j y :=
    fun h => hxy ((Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlipEquiv n j).injective h)
  let d := lam y - lam x
  let e := lam (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n j y) - lam (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n j x)
  let m := fullPauliFlipMultiplicity n x y
  have havg : (fullPopulationMatrix lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) x y +
      fullPopulationMatrix lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n)
        (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n j x) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n j y)) / 2 =
      (-((Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β d d + Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β e e) / 2) * m : ℝ) := by
    rw [fullDiagonalPauli_population_offdiag n lam β x y hxy,
      fullDiagonalPauli_population_offdiag n lam β _ _ hf,
      fullPauliFlipMultiplicity_siteFlip]
    dsimp only [d, e, m]
    push_cast
    ring
  rw [havg, fullDiagonalPauli_siteFlip_offdiag n j lam β x y hxy hsite]
  simp only [Complex.ofReal_re]
  have hc := mul_le_mul_of_nonneg_right
    (fullPopulation_sourceCross_cosh_le_self_add β d e)
    (fullPauliFlipMultiplicity_nonneg n x y)
  change -((Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β d d + Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β e e) / 2) * m ≤
    -(Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β d e * Real.cosh (β * (d - e) / 4) * m)
  change (2 * Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β d e * Real.cosh (β * (d - e) / 4)) * m ≤
    (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β d d + Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β e e) * m at hc
  nlinarith only [hc]

/-- The exact restriction of the complete plain source to an oriented
single-mismatch coordinate family. -/
noncomputable def fullPauliSingleMismatchMatrix (n : ℕ) (j : Fin n) (a : Fin 2)
    (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ) (β : ℝ) :
    Matrix (FullPauliZeroFiber n j) (FullPauliZeroFiber n j) ℂ :=
  (Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β (fun _ => 1) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n)).submatrix
    (fullPauliSingleMismatchCoord n j a) (fullPauliSingleMismatchCoord n j a)

theorem fullPauliPopulationFiberAverage_apply (n : ℕ) (j : Fin n)
    (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ) (β : ℝ)
    (x y : FullPauliZeroFiber n j) :
    fullPauliPopulationFiberAverage n j lam β x y =
      (fullPopulationMatrix lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) x.val y.val +
        fullPopulationMatrix lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n)
          (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n j x.val) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n j y.val)) / 2 := by
  change ((1 / 2 : ℝ) : ℂ) * (_ + _) = (_ + _) / 2
  dsimp only [Matrix.submatrix, Matrix.of_apply]
  push_cast
  ring

theorem fullPauliZeroFiber_ne_flip (n : ℕ) (j : Fin n)
    (x y : FullPauliZeroFiber n j) : x.val ≠ Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n j y.val := by
  intro h
  have he := congrArg (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliBit n j) h
  exact (zero_ne_one : (0 : ZMod 2) ≠ 1)
    (by simpa only [Qatlib.Concepts.GibbsSource.SourceForms.fullPauliBit_flip_self, x.property, y.property, zero_add] using he)

theorem fullPauliSingleMismatchMatrix_diag (n : ℕ) (j : Fin n) (a : Fin 2)
    (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ) (β : ℝ)
    (x : FullPauliZeroFiber n j) :
    fullPauliSingleMismatchMatrix n j a lam β x x =
      fullPauliPopulationFiberAverage n j lam β x x + (2 * Qatlib.Concepts.GibbsSource.CkgBounds.ckgC : ℝ) := by
  rw [fullPauliPopulationFiberAverage_apply]
  fin_cases a
  · change Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β (fun _ => 1) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n)
      (x.val, Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n j x.val) (x.val, Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n j x.val) = _
    exact fullDiagonalPauli_siteFlip_diag n j lam β x.val
  · change Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β (fun _ => 1) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n)
      (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n j x.val, x.val) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n j x.val, x.val) = _
    have he := fullDiagonalPauli_siteFlip_diag n j lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n j x.val)
    rw [Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip_flip] at he
    rw [he]
    ring

theorem fullPauliSingleMismatchMatrix_offdiag_nonpos (n : ℕ) (j : Fin n) (a : Fin 2)
    (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ) (β : ℝ)
    (x y : FullPauliZeroFiber n j) (hxy : x ≠ y) :
    (fullPauliSingleMismatchMatrix n j a lam β x y).re ≤ 0 := by
  have hval : x.val ≠ y.val := fun h => hxy (Subtype.ext h)
  fin_cases a
  · exact fullDiagonalPauli_siteFlip_offdiag_nonpos n j lam β x.val y.val hval
      (fullPauliZeroFiber_ne_flip n j x y)
  · have hf : Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n j x.val ≠ Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n j y.val :=
      fun h => hval ((Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlipEquiv n j).injective h)
    have hs : Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n j x.val ≠ Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n j (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n j y.val) := by
      simpa only [Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip_flip] using (fullPauliZeroFiber_ne_flip n j y x).symm
    simpa only [Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip_flip] using!
      fullDiagonalPauli_siteFlip_offdiag_nonpos n j lam β _ _ hf hs

theorem fullPauliPopulationFiberAverage_imag_eq_zero (n : ℕ) (j : Fin n)
    (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ) {β : ℝ} (hβ : 0 < β)
    (x y : FullPauliZeroFiber n j) :
    (fullPauliPopulationFiberAverage n j lam β x y).im = 0 := by
  rw [fullPauliPopulationFiberAverage_apply, div_eq_mul_inv]
  simp [Complex.mul_im, fullDiagonalPauli_population_imag_eq_zero n lam hβ]

theorem fullPauliSingleMismatchMatrix_imag_eq_zero (n : ℕ) (j : Fin n) (a : Fin 2)
    (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ) {β : ℝ} (hβ : 0 < β)
    (x y : FullPauliZeroFiber n j) :
    (fullPauliSingleMismatchMatrix n j a lam β x y).im = 0 := by
  by_cases hxy : x = y
  · subst y
    rw [fullPauliSingleMismatchMatrix_diag]
    simp only [Complex.add_im, Complex.ofReal_im, add_zero]
    exact fullPauliPopulationFiberAverage_imag_eq_zero n j lam hβ x x
  · have hval : x.val ≠ y.val := fun h => hxy (Subtype.ext h)
    fin_cases a
    · change (Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β (fun _ => 1) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n)
        (x.val, Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n j x.val) (y.val, Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n j y.val)).im = 0
      rw [fullDiagonalPauli_siteFlip_offdiag n j lam β _ _ hval
        (fullPauliZeroFiber_ne_flip n j x y)]
      rfl
    · have hf : Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n j x.val ≠ Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n j y.val :=
        fun h => hval ((Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlipEquiv n j).injective h)
      have hs : Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n j x.val ≠ Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n j (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n j y.val) := by
        simpa only [Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip_flip] using (fullPauliZeroFiber_ne_flip n j y x).symm
      have he := fullDiagonalPauli_siteFlip_offdiag n j lam β _ _ hf hs
      simp only [Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip_flip] at he
      change (Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β (fun _ => 1) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n)
        (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n j x.val, x.val) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n j y.val, y.val)).im = 0
      rw [he]
      rfl

/-- Removing exactly `2 C I` gives the entrywise comparison consumed by the
separate modulus-vector argument; it is not a Loewner inequality. -/
theorem fullPauliSingleMismatchMatrix_average_re_le (n : ℕ) (j : Fin n) (a : Fin 2)
    (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ) (β : ℝ)
    (x y : FullPauliZeroFiber n j) :
    (fullPauliPopulationFiberAverage n j lam β x y).re ≤
      (fullPauliSingleMismatchMatrix n j a lam β x y).re -
        (if x = y then 2 * Qatlib.Concepts.GibbsSource.CkgBounds.ckgC else 0) := by
  classical
  by_cases hxy : x = y
  · subst y
    rw [fullPauliSingleMismatchMatrix_diag]
    simp only [Complex.add_re, Complex.ofReal_re, ite_true]
    linarith
  · rw [if_neg hxy, sub_zero, fullPauliPopulationFiberAverage_apply]
    have hval : x.val ≠ y.val := fun h => hxy (Subtype.ext h)
    fin_cases a
    · exact fullDiagonalPauli_siteFlip_average_offdiag_re_le n j lam β _ _ hval
        (fullPauliZeroFiber_ne_flip n j x y)
    · have hf : Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n j x.val ≠ Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n j y.val :=
        fun h => hval ((Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlipEquiv n j).injective h)
      have hs : Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n j x.val ≠ Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n j (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n j y.val) := by
        simpa only [Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip_flip] using (fullPauliZeroFiber_ne_flip n j y x).symm
      have he := fullDiagonalPauli_siteFlip_average_offdiag_re_le n j lam β _ _ hf hs
      simp only [Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip_flip] at he
      simpa only [add_comm] using! he

end QuantumAlgorithmResearch.GibbsParentHamiltonian
