import QuantumAlgorithmResearch.GibbsParentHamiltonian.FullRealModulusComparison
import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceGapGeometry


/-! Strict consumers of the complex modulus comparison.

An explicit two-dimensional example satisfies the required entrywise order
while its matrix difference is not positive semidefinite. This makes the
distinction between nonnegative-vector comparison and Loewner order visible
in the consumer contract. The final example retains the actual source
zero-frequency constant in the `4C` population bound and `2C` coherence mass.
-/

open QuantumAlgorithmResearch.GibbsParentHamiltonian
open Matrix QuantumAlgorithm
open scoped BigOperators MatrixOrder ComplexOrder

namespace GibbsRealModulusRegression

/-- Arbitrary complex phases are retained on the right; only the comparison
evaluation on the left uses coordinatewise absolute values. -/
example {ι : Type*} [Fintype ι] (A K : Matrix ι ι ℝ)
    (hKoff : ∀ i j, i ≠ j → K i j ≤ 0)
    (hentry : ∀ i j, A i j ≤ K i j) (z : ι → ℂ) :
    (star (fun i => (‖z i‖ : ℂ)) ⬝ᵥ
      ((fun i j => (A i j : ℂ)) *ᵥ (fun i => (‖z i‖ : ℂ)))).re ≤
      (star z ⬝ᵥ ((fun i j => (K i j : ℂ)) *ᵥ z)).re :=
  fullRayleigh_realEntryMatrix_compare A K hKoff hentry z

private def aExample : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![2, -1], ![-1, 2]]

private def kExample : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![2, 0], ![0, 2]]

/-- The hypotheses do not imply K-A is PSD: the witness (1,-1) has energy
-2 for that difference, while the proved modulus comparison still holds. -/
example :
    (∀ z : Fin 2 → ℂ,
      Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh (fullRealEntryMatrix aExample) (fullModulusVector z) ≤
        Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh (fullRealEntryMatrix kExample) z) ∧
      ¬ (fullRealEntryMatrix kExample - fullRealEntryMatrix aExample).PosSemidef := by
  constructor
  · intro z
    apply fullRayleigh_realEntryMatrix_compare aExample kExample _ _ z
    · intro i j hij
      fin_cases i <;> fin_cases j <;> norm_num [kExample] at *
    · intro i j
      fin_cases i <;> fin_cases j <;> norm_num [aExample, kExample]
  · intro h
    have hn := Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh_nonneg h (![1, -1] : Fin 2 → ℂ)
    norm_num [Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh, fullRealEntryMatrix, aExample, kExample,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hn

/-- The actual full orthogonal minimum controls a real comparison matrix
through two principal fibers, without any K>=A Loewner premise. -/
example {κ : Type*} [Fintype κ]
    (P : Matrix (Fin 2 × κ) (Fin 2 × κ) ℝ)
    (hP : (Matrix.of (fun (i j : Fin 2 × κ) => (P i j : ℂ))).PosSemidef)
    (g : Fin 2 × κ → ℂ) (K : Matrix κ κ ℝ)
    (hKoff : ∀ i j, i ≠ j → K i j ≤ 0)
    (hentry : ∀ i j, (P (0, i) (0, j) + P (1, i) (1, j)) / 2 ≤ K i j)
    (z : κ → ℂ) :
    (Qatlib.Concepts.GibbsSource.SourceForms.fullRayleighGap (fun i j => (P i j : ℂ)) g / 2) *
        (star z ⬝ᵥ z).re ≤
      (star z ⬝ᵥ ((fun i j => (K i j : ℂ)) *ᵥ z)).re :=
  fullRealPairFiber_gap_quadratic P hP g K hKoff hentry z

/-- The mass is the actual `2 * W(0,0)`, while the separately supplied
population upper bound is `4 * W(0,0)`; no parent normalization is changed. -/
example {κ : Type*} [Fintype κ] [DecidableEq κ]
    (P : Matrix (Fin 2 × κ) (Fin 2 × κ) ℝ)
    (hP : (fullRealEntryMatrix P).PosSemidef) (g : Fin 2 × κ → ℂ)
    (K : Matrix κ κ ℝ) (hKoff : ∀ i j, i ≠ j → K i j ≤ 0)
    (hentry : ∀ i j, (P (0, i) (0, j) + P (1, i) (1, j)) / 2 ≤ K i j)
    (β : ℝ)
    (hgap : Qatlib.Concepts.GibbsSource.SourceForms.fullRayleighGap (fullRealEntryMatrix P) g ≤
      4 * Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β 0 0) (z : κ → ℂ) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullRayleighGap (fullRealEntryMatrix P) g * Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq z ≤
      Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh
        (((2 * Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β 0 0 : ℝ) : ℂ) • (1 : Matrix κ κ ℂ) +
          fullRealEntryMatrix K) z := by
  apply fullRealPairFiber_shifted_gap_quadratic P hP g K hKoff hentry
    (2 * Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β 0 0) _ z
  linarith

end GibbsRealModulusRegression
