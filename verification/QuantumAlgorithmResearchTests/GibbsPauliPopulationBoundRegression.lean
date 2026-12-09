import QuantumAlgorithmResearch.GibbsParentHamiltonian.FullDiagonalPauliPopulation
import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentHamiltonian
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliCoordinates
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.FullSourceGap
import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceAssembly
import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceGapGeometry


/-! Strict consumers of the actual population Dirichlet formula and `4 C` bound.
The statements retain the complete source, literal physical half, arbitrary
complex inputs, repeated energies and arbitrary real inverse temperature.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.CodingDecoding.CssTesters
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open Matrix QuantumAlgorithm
open scoped BigOperators MatrixOrder ComplexOrder

namespace GibbsPauliPopulationBoundRegression

/-- Direct full-source diagonal quadratic form, without a sparsity or
Hermiticity assumption on the arbitrary complex proposal family. -/
example {D : ℕ} {ι : Type*} [Fintype ι] (lam : Fin D → ℝ) (β : ℝ)
    (A : ι → Operator D) (z : Fin D → ℂ) :
    (star (Qatlib.Concepts.GibbsSource.SourceForms.fullVec (Matrix.diagonal z)) ⬝ᵥ
      (Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β (fun _ => 1) A *ᵥ Qatlib.Concepts.GibbsSource.SourceForms.fullVec (Matrix.diagonal z))).re =
      ∑ P, ∑ a : Fin D × Fin D,
        (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (lam a.1 - lam a.2) (lam a.1 - lam a.2) / 2) *
          Complex.normSq (A P a.1 a.2) * Complex.normSq
            ((Real.exp (-(β * (lam a.1 - lam a.2)) / 4) : ℂ) * z a.2 -
              (Real.exp (β * (lam a.1 - lam a.2) / 4) : ℂ) * z a.1) := by
  simpa only [Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh, fullDiagonalVec, Qatlib.Concepts.GibbsSource.SourceForms.fullNu, fullPopulationAmplitude] using
    (fullGramMatrix_plain_population_rayleigh lam β A z).trans
      (fullPopulationMatrix_rayleigh_eq_dirichlet_sum lam β A z)

/-- The physical damped parent gives the same literal squared-amplitude sum. -/
example {D : ℕ} {ι : Type*} [Fintype ι] (lam : Fin D → ℝ) (β : ℝ)
    (A : ι → Operator D) (z : Fin D → ℂ) :
    (star (Qatlib.Concepts.GibbsSource.SourceForms.fullVec (Matrix.diagonal z)) ⬝ᵥ
      (Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β (fun ω => 2 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β ω) A *ᵥ
        Qatlib.Concepts.GibbsSource.SourceForms.fullVec (Matrix.diagonal z))).re =
      ∑ P, ∑ a : Fin D × Fin D,
        (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (lam a.1 - lam a.2) (lam a.1 - lam a.2) / 2) *
          Complex.normSq (A P a.1 a.2) * Complex.normSq
            ((Real.exp (-(β * (lam a.1 - lam a.2)) / 4) : ℂ) * z a.2 -
              (Real.exp (β * (lam a.1 - lam a.2) / 4) : ℂ) * z a.1) := by
  simpa only [Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh, fullDiagonalVec, Qatlib.Concepts.GibbsSource.SourceForms.fullNu, fullPopulationAmplitude] using
    fullGramMatrix_damped_diagonal_dirichlet_sum lam β A z

/-- Complex centering is consumed before any norm or real-part reduction. -/
example {D : ℕ} (lam : Fin D → ℝ) (β : ℝ) (f : Fin D → ℂ)
    (c : ℂ) (i j : Fin D) :
    fullPopulationAmplitude lam β
      (fun k => (Real.exp (-(β * lam k) / 2) : ℂ) * (f k - c)) (i, j) =
      (Real.exp (-(β * (lam i + lam j)) / 4) : ℂ) * (f j - f i) := by
  simpa only [fullPopulationGibbsVector_apply] using
    fullPopulationAmplitude_gibbs_centered lam β f c (i, j)

/-- Every actual X/Y proposal is counted, with the original Pauli amplitude;
there is no division by the register size or by the number of proposals. -/
example {n : ℕ} (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ) (β : ℝ)
    (z : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℂ) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh (fullPopulationMatrix lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n)) z =
      ∑ i : Fin n, ∑ x : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n),
        Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (lam (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n i x) - lam x)
          (lam (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n i x) - lam x) * Complex.normSq
            ((Real.exp (-(β * (lam (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n i x) - lam x)) / 4) : ℂ) * z x -
              (Real.exp (β * (lam (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n i x) - lam x) / 4) : ℂ) *
                z (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n i x)) := by
  simpa only [fullPauliPopulationSiteEnergy, Qatlib.Concepts.GibbsSource.SourceForms.fullNu, fullPopulationAmplitude] using
    fullDiagonalPauli_population_dirichlet lam β z

/-- The bound applies to an arbitrary complex population vector at one site. -/
example {n : ℕ} (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ) (β : ℝ)
    (z : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℂ) (i : Fin n) :
    (∑ x, Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (lam (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n i x) - lam x)
        (lam (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n i x) - lam x) * Complex.normSq
          ((Real.exp (-(β * (lam (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n i x) - lam x)) / 4) : ℂ) * z x -
            (Real.exp (β * (lam (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n i x) - lam x) / 4) : ℂ) *
              z (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFlip n i x))) ≤
      4 * Qatlib.Concepts.GibbsSource.CkgBounds.ckgC * ∑ x, Complex.normSq (z x) := by
  simpa only [fullPauliPopulationSiteEnergy, Qatlib.Concepts.GibbsSource.SourceForms.fullNu, fullPopulationAmplitude,
    Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq_eq_sum] using fullPauliPopulationSiteEnergy_le_fourC lam β z i

/-- Expanding the endpoint checks that this is the actual population infimum,
not a supplied rate bound or a definition of the claimed constant. -/
example {n : ℕ} (hn : 0 < n) (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ) (β : ℝ) :
    sInf (Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh
      ((Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β (fun _ => 1) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n)).submatrix
        (fun i => (i, i)) (fun i => (i, i))) ''
      {z : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℂ |
        (star z ⬝ᵥ z).re = 1 ∧
          star (fun i => (Real.exp (-(β * lam i) / 2) : ℂ)) ⬝ᵥ z = 0}) ≤
      4 * (Real.exp (-(1 : ℝ) / 4) / (2 * Real.sqrt 2)) := by
  have hgfun : fullPopulationGibbsVector lam β =
      (fun i => (Real.exp (-(β * lam i) / 2) : ℂ)) := by
    funext i
    exact fullPopulationGibbsVector_apply lam β i
  simpa only [fullPopulationGap, fullPopulationMatrix, Qatlib.Concepts.GibbsSource.SourceForms.fullRayleighGap,
    Qatlib.Concepts.GibbsSource.SourceForms.fullUnitOrthogonal, Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq, hgfun, Qatlib.Concepts.GibbsSource.CkgBounds.ckgC] using
    fullDiagonalPauli_populationGap_le_fourC hn lam β

/-- Both complete parents inherit the same absolute upper bound from the
actual population test, for every real beta and every nonempty register. -/
example {n : ℕ} (hn : 0 < n) (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ) (β : ℝ) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullSourcePlainGap lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) ≤ 4 * Qatlib.Concepts.GibbsSource.CkgBounds.ckgC ∧
      Qatlib.Concepts.GibbsSource.SourceForms.fullSourceDampedGap lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) ≤ 4 * Qatlib.Concepts.GibbsSource.CkgBounds.ckgC := by
  have hp := fullDiagonalPauli_populationGap_le_fourC hn lam β
  exact ⟨(fullSourcePlainGap_le_population (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim_ge_two n hn) lam β
    (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n)).trans hp,
    (fullSourceDampedGap_le_population (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim_ge_two n hn) lam β
      (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n)).trans hp⟩

/-- The empty-register boundary is stated as zero population energy, without
asserting a positive gap on its empty Gibbs-orthogonal unit set. -/
example (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 0) → ℝ) (β : ℝ)
    (z : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 0) → ℂ) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh (fullPopulationMatrix lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 0)) z = 0 := by
  rw [fullDiagonalPauli_population_dirichlet]
  exact Finset.sum_eq_zero fun i _ => Fin.elim0 i

/-- A dense, non-Hermitian complex proposal is an explicit consumer of the
formula's unrestricted-proposal contract, with a completely degenerate table. -/
example (β : ℝ) (z : Fin 2 → ℂ) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh (fullPopulationMatrix (fun _ : Fin 2 => 0) β
      (fun _ : Unit => !![1, Complex.I; 2, 1 + Complex.I])) z =
      (5 * Qatlib.Concepts.GibbsSource.CkgBounds.ckgC / 2) * Complex.normSq (z 1 - z 0) := by
  rw [fullPopulationMatrix_rayleigh_eq_dirichlet_sum]
  norm_num [Fintype.sum_prod_type, Fin.sum_univ_two, fullPopulationAmplitude,
    Qatlib.Concepts.GibbsSource.SourceForms.fullNu, Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight_self, Complex.normSq_apply]
  ring

end GibbsPauliPopulationBoundRegression
