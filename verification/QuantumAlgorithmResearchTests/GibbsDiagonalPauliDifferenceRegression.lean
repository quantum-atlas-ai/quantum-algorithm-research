import QuantumAlgorithmResearch.GibbsParentHamiltonian.FullDiagonalPauliDifferenceKernel
import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentHamiltonian
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.FullSourceGapForm
import Qatlib.Concepts.GibbsSource.SourceForms.FullSourceKernel
import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceAssembly
import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceGapGeometry
import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceGibbs


/-! Independent strict consumers of the actual physical difference matrix.

The coefficients below retain `(3/2) G_plain - G_damped`. The source-form
consumer keeps the original thermal factors and physical normalization.
The kernel statement also covers the empty register; positive-size spectral
claims are tested separately from that boundary case.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra

namespace QuantumAlgorithmResearchTests.GibbsDiagonalPauliDifferenceRegression

open QuantumAlgorithmResearch.GibbsParentHamiltonian
open Matrix QuantumAlgorithm
open scoped BigOperators MatrixOrder ComplexOrder

/-- Actual matrix domination, without a supplied source-domination premise. -/
example {n : ℕ} (E : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ) (β : ℝ) :
    ((3 / 2 : ℂ) • Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix E β (fun _ => 1) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) -
      Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix E β (fun ω => 2 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β ω) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n)).PosSemidef :=
  fullDiagonalPauliDifference_posSemidef E β

/-- The difference has a strict physical `C` coherence mass on every
complex zero-diagonal operator, expressed using the actual source forms. -/
example {n : ℕ} (E : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ) (β : ℝ)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) (hX : ∀ i, X i i = 0) :
    Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * (star (Qatlib.Concepts.GibbsSource.SourceForms.fullVec X) ⬝ᵥ Qatlib.Concepts.GibbsSource.SourceForms.fullVec X).re ≤
      (3 / 2 : ℝ) *
          (∑ P : Qatlib.Concepts.GibbsSource.SourceForms.FullPauliLabel n,
            (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourcePlainForm β (gibbsDiag E β) (Qatlib.Concepts.GibbsSource.SourceForms.fullNu E)
              (Qatlib.Concepts.GibbsSource.SourceForms.fullTransition (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n P)) X).re) -
        ∑ P : Qatlib.Concepts.GibbsSource.SourceForms.FullPauliLabel n,
          (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceDampedForm β (gibbsDiag E β) (Qatlib.Concepts.GibbsSource.SourceForms.fullNu E)
            (Qatlib.Concepts.GibbsSource.SourceForms.fullTransition (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n P)) X).re := by
  have h := fullDiagonalPauliDifference_coherence_lowerBound E β (Qatlib.Concepts.GibbsSource.SourceForms.fullVec X) hX
  rw [fullDiagonalPauliDifference, Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh_sub] at h
  have hc : (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) := by norm_num
  rw [hc, Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh_real_smul, Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix_plain_rayleigh_source,
    Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix_damped_rayleigh_source] at h
  simpa only [Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq, Qatlib.Concepts.GibbsSource.SourceForms.fullVec] using h

/-- The complete actual difference matrix has exactly the Gibbs line as
kernel. No nonzero-vector, positive-gap, or population-threshold input is used. -/
example {n : ℕ} (E : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ) {β : ℝ} (hβ : 0 < β)
    (z : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℂ) :
    ((3 / 2 : ℂ) • Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix E β (fun _ => 1) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) -
        Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix E β (fun ω => 2 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β ω) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n)) *ᵥ z = 0 ↔
      ∃ c : ℂ, z = c • Qatlib.Concepts.GibbsSource.SourceForms.fullGibbsVector E β :=
  fullDiagonalPauliDifference_kernel E hβ z

/-- The quantitative lower bound is on the complete Gibbs-orthogonal
complex space, not on a separately assumed invariant restriction. -/
example {n : ℕ} (E : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ) (β : ℝ)
    (z : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℂ)
    (hz : star (Qatlib.Concepts.GibbsSource.SourceForms.fullGibbsVector E β) ⬝ᵥ z = 0) :
    min (fullPopulationGap E β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) / 2) Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * (star z ⬝ᵥ z).re ≤
      (star z ⬝ᵥ
        (((3 / 2 : ℂ) • Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix E β (fun _ => 1) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) -
          Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix E β (fun ω => 2 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β ω) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n)) *ᵥ z)).re :=
  fullDiagonalPauliDifference_orthogonal_lowerBound E β z hz

/-- At positive register size the displayed floor is strictly positive
on every nonzero Gibbs-orthogonal vector, with arbitrary complex entries. -/
example {n : ℕ} (hn : 0 < n) (E : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ)
    {β : ℝ} (hβ : 0 < β) (z : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℂ)
    (hz : star (Qatlib.Concepts.GibbsSource.SourceForms.fullGibbsVector E β) ⬝ᵥ z = 0) (hz0 : z ≠ 0) :
    0 < (star z ⬝ᵥ
      (((3 / 2 : ℂ) • Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix E β (fun _ => 1) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) -
        Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix E β (fun ω => 2 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β ω) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n)) *ᵥ z)).re :=
  lt_of_lt_of_le
    (mul_pos (fullDiagonalPauliDifference_floor_pos hn E hβ) (Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq_pos z hz0))
    (fullDiagonalPauliDifference_orthogonal_lowerBound E β z hz)

/-- Equality in the physical 3/2 comparison has the same exact Gibbs-line
condition; the PSD zero-form implication is used rather than postulated. -/
example {n : ℕ} (E : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ) {β : ℝ} (hβ : 0 < β)
    (z : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℂ) :
    (3 / 2 : ℝ) *
        (star z ⬝ᵥ (Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix E β (fun _ => 1) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) *ᵥ z)).re -
      (star z ⬝ᵥ
        (Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix E β (fun ω => 2 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β ω) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) *ᵥ z)).re = 0 ↔
      ∃ c : ℂ, z = c • Qatlib.Concepts.GibbsSource.SourceForms.fullGibbsVector E β := by
  have he : Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh (fullDiagonalPauliDifference E β) z =
      (3 / 2 : ℝ) *
          (star z ⬝ᵥ (Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix E β (fun _ => 1) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) *ᵥ z)).re -
        (star z ⬝ᵥ
          (Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix E β (fun ω => 2 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β ω) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) *ᵥ z)).re := by
    rw [fullDiagonalPauliDifference, Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh_sub]
    have hc : (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) := by norm_num
    rw [hc, Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh_real_smul]
    rfl
  rw [← he, Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh_eq_zero_iff (fullDiagonalPauliDifference_posSemidef E β)]
  exact fullDiagonalPauliDifference_kernel E hβ z

/-- Zero qubits means an empty proposal family and a one-dimensional full
operator space. The kernel theorem correctly includes every vector there. -/
example (E : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 0) → ℝ) {β : ℝ} (hβ : 0 < β)
    (z : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 0) → ℂ) :
    ∃ c : ℂ, z = c • Qatlib.Concepts.GibbsSource.SourceForms.fullGibbsVector E β := by
  apply (fullDiagonalPauliDifference_kernel E hβ z).mp
  simp [fullDiagonalPauliDifference, Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix]

end QuantumAlgorithmResearchTests.GibbsDiagonalPauliDifferenceRegression
