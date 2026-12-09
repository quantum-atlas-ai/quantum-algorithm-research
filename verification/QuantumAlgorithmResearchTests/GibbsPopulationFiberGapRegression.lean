import QuantumAlgorithmResearch.GibbsParentHamiltonian.FullPopulationFiberGap
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentHamiltonian
import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceAssembly
import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceGapGeometry
import QuantumAlgorithmResearch.GibbsParentForm.FormAlgebra.PauliCommutantFin


/-! Strict consumers of the complex two-fiber gap lower bound.

The statements expand the actual orthogonal Rayleigh minimum and the mean
of principal compressions. They retain arbitrary complex test vectors and
do not impose a kernel theorem, reference normalization, or fiber invariance.
The last consumers use the actual source population matrix and its common
damped compression, rather than a supplied model matrix identity.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open Matrix QuantumAlgorithm
open scoped BigOperators MatrixOrder ComplexOrder

namespace GibbsPopulationFiberGapRegression

/-- The actual infimum on the full complex orthogonal unit set controls
two orthogonal equal-norm directions, without assuming the reference is a
kernel vector or that the gap is positive. -/
example {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) (hM : M.PosSemidef)
    (g u v : ι → ℂ) (huv : star u ⬝ᵥ v = 0)
    (hnorm : (star u ⬝ᵥ u).re = (star v ⬝ᵥ v).re) :
    sInf ((fun z : ι → ℂ => (star z ⬝ᵥ (M *ᵥ z)).re) ''
        {z | (star z ⬝ᵥ z).re = 1 ∧ star g ⬝ᵥ z = 0}) *
        (star u ⬝ᵥ u).re ≤
      (star u ⬝ᵥ (M *ᵥ u)).re + (star v ⬝ᵥ (M *ᵥ v)).re := by
  simpa only [Qatlib.Concepts.GibbsSource.SourceForms.fullRayleighGap, Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh, Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq, Qatlib.Concepts.GibbsSource.SourceForms.fullUnitOrthogonal] using!
    fullRayleighGap_mul_normSq_le_pair hM g u v huv hnorm

/-- The mean uses the unchanged two principal submatrices of M. -/
example {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : Matrix (Fin 2 × κ) (Fin 2 × κ) ℂ) (hM : M.PosSemidef)
    (g : Fin 2 × κ → ℂ) :
    (((1 / 2 : ℝ) : ℂ) •
        (Matrix.of (fun (i j : κ) => M (0, i) (0, j)) +
          Matrix.of (fun (i j : κ) => M (1, i) (1, j))) -
      ((Qatlib.Concepts.GibbsSource.SourceForms.fullRayleighGap M g / 2 : ℝ) : ℂ) •
        (1 : Matrix κ κ ℂ)).PosSemidef :=
  fullPairFiberAverage_gap_lowerBound hM g

/-- Permutation of all coordinates preserves the actual gap; no PSD or
invariance premise is required for this identity. -/
example {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix ι ι ℂ) (g : ι → ℂ) (e : κ ≃ ι) :
    sInf (Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh (fun i j => M (e i) (e j)) ''
      Qatlib.Concepts.GibbsSource.SourceForms.fullUnitOrthogonal (fun i => g (e i))) =
      sInf (Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh M '' Qatlib.Concepts.GibbsSource.SourceForms.fullUnitOrthogonal g) :=
  fullRayleighGap_comp_equiv M e g

/-- The lower bound is instantiated on the literal complete plain source
matrix's two population-fiber principal submatrices. -/
example {D : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (lam : Fin D → ℝ) {β : ℝ} (hβ : 0 < β) (A : ι → Operator D)
    (e : (Fin 2 × κ) ≃ Fin D) :
    (((1 / 2 : ℝ) : ℂ) •
      (((Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β (fun _ => 1) A).submatrix
          (fun i => (e (0, i), e (0, i)))
          (fun i => (e (0, i), e (0, i)))) +
        ((Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β (fun _ => 1) A).submatrix
          (fun i => (e (1, i), e (1, i)))
          (fun i => (e (1, i), e (1, i))))) -
      ((fullPopulationGap lam β A / 2 : ℝ) : ℂ) •
        (1 : Matrix κ κ ℂ)).PosSemidef :=
  fullPopulationFiberAverage_gap_lowerBound lam hβ A e

/-- The actual unscaled full Pauli damped source has the same population
compression, so its two principal fibers satisfy the same lower bound.
No population-invariance or full-gap-equality premise is added. -/
example {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ) {β : ℝ} (hβ : 0 < β)
    (e : (Fin 2 × κ) ≃ Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    (fullPairFiberAverage
      (((Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β (fun ω => 2 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β ω)
          (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n)).submatrix
          (fun i => (i, i)) (fun i => (i, i))).submatrix e e) -
      ((fullPopulationGap lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) / 2 : ℝ) : ℂ) •
        (1 : Matrix κ κ ℂ)).PosSemidef := by
  rw [fullPopulationMatrix_damped]
  exact fullPopulationFiberAverage_gap_lowerBound lam hβ (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) e

end GibbsPopulationFiberGapRegression
