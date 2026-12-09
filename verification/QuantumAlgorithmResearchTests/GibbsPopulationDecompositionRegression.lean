import QuantumAlgorithmResearch.GibbsParentHamiltonian.FullDiagonalPauliGapBounds
import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliSparse
import Qatlib.Concepts.GibbsSource.SourceForms.FullSourceGap
import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceAssembly
import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceGapGeometry


open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra

namespace QuantumAlgorithmResearchTests.GibbsPopulationDecompositionRegression

open QuantumAlgorithmResearch.GibbsParentHamiltonian
open Matrix QuantumAlgorithm
open scoped BigOperators MatrixOrder ComplexOrder

-- A complex matrix is split by its literal diagonal and off-diagonal entries.
example {D : ℕ} (X : Operator D) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq (Qatlib.Concepts.GibbsSource.SourceForms.fullVec X) = Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq (fun i => X i i) +
      Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq (fun p : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord D => if p.1 = p.2 then 0 else X p.1 p.2) :=
  fullNormSq_population_coherence (Qatlib.Concepts.GibbsSource.SourceForms.fullVec X)

-- The decomposition applies to the literal source assembly and every
-- normalized real kernel, not merely the two physical symmetric kernels.
example {D : ℕ} {ι : Type*} [Fintype ι]
    (lam : Fin D → ℝ) (β : ℝ) (kern : ℝ → ℝ) (hkern : kern 0 = 1)
    (A : ι → Operator D) (hA : ∀ P, Qatlib.Concepts.GibbsSource.SourceForms.fullMatrixOneSparse (A P)) (X : Operator D) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh
        (∑ P, ∑ a : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord D, ∑ b : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord D,
          (((Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (Qatlib.Concepts.GibbsSource.SourceForms.fullNu lam a) (Qatlib.Concepts.GibbsSource.SourceForms.fullNu lam b) *
            kern (Qatlib.Concepts.GibbsSource.SourceForms.fullNu lam a - Qatlib.Concepts.GibbsSource.SourceForms.fullNu lam b)) / 2 : ℝ) : ℂ) •
            ((Qatlib.Concepts.GibbsSource.SourceForms.fullFactorMatrix lam β (A P) a)ᴴ * Qatlib.Concepts.GibbsSource.SourceForms.fullFactorMatrix lam β (A P) b))
        (Qatlib.Concepts.GibbsSource.SourceForms.fullVec X) =
      Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh (fullPopulationMatrix lam β A) (fun i => X i i) +
        Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh (Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β kern A)
          (fun p : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord D => if p.1 = p.2 then 0 else X p.1 p.2) := by
  exact fullGramMatrix_monomial_rayleigh_split lam β kern hkern A hA (Qatlib.Concepts.GibbsSource.SourceForms.fullVec X)

-- This actual complete-Pauli lower bound does not take a coherence estimate
-- as a hypothesis; it consumes the computed Z mass and 4C population bound.
example {n : ℕ} (hn : 0 < n) (E : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ)
    {β : ℝ} (hβ : 0 < β) :
    fullPopulationGap E β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) / 2 ≤
      Qatlib.Concepts.GibbsSource.SourceForms.fullSourcePlainGap E β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) ∧
    Qatlib.Concepts.GibbsSource.SourceForms.fullSourcePlainGap E β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) ≤
      Qatlib.Concepts.GibbsSource.SourceForms.fullSourceDampedGap E β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) ∧
    Qatlib.Concepts.GibbsSource.SourceForms.fullSourceDampedGap E β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) ≤
      fullPopulationGap E β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) := by
  have h := fullDiagonalPauli_population_gap_chain hn E hβ
  exact ⟨h.2.1, h.2.2.1, h.2.2.2.1⟩

-- The conditional equality has the genuine population Rayleigh minimum
-- as its condition. No statement about a principal-block surrogate is used.
example {n : ℕ} (hn : 0 < n) (E : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ)
    {β : ℝ} (hβ : 0 < β)
    (hpop : Qatlib.Concepts.GibbsSource.SourceForms.fullRayleighGap (fullPopulationMatrix E β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n))
      (fullPopulationGibbsVector E β) ≤ 2 * Qatlib.Concepts.GibbsSource.CkgBounds.ckgC) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullSourcePlainGap E β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) =
      Qatlib.Concepts.GibbsSource.SourceForms.fullSourceDampedGap E β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) := by
  have h := fullDiagonalPauli_gaps_eq_population_of_le_twoC hn E hβ hpop
  exact h.1.trans h.2.symm

end QuantumAlgorithmResearchTests.GibbsPopulationDecompositionRegression
