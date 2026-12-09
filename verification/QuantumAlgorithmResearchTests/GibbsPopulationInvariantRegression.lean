import QuantumAlgorithmResearch.GibbsParentHamiltonian.FullPopulationSpectrum
import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentHamiltonian
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliSparse
import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceAssembly
import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceGapGeometry
import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceGibbs


/-! Strict consumers for the actual complete source population sector.
The statements retain arbitrary complex vectors, all transitions and the
physical half.  Invariance is obtained from proposal support rather than
accepted as a block-matrix premise. -/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open Matrix QuantumAlgorithm
open scoped BigOperators MatrixOrder ComplexOrder

namespace GibbsPopulationInvariantRegression

/-- Independently stated literal complete source sum, including its
physical half and every cross-frequency pair within each proposal. -/
example {D : ℕ} {ι : Type*} [Fintype ι]
    (lam : Fin D → ℝ) (β : ℝ) (kern : ℝ → ℝ)
    (A : ι → Operator D) (hA : ∀ P, Qatlib.Concepts.GibbsSource.SourceForms.fullMatrixOneSparse (A P))
    (i : Fin D) (q : Fin D × Fin D) (hq : q.1 ≠ q.2) :
    (∑ P, ∑ a : Fin D × Fin D, ∑ b : Fin D × Fin D,
      (((Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (lam a.1 - lam a.2) (lam b.1 - lam b.2) *
          kern ((lam a.1 - lam a.2) - (lam b.1 - lam b.2))) / 2 : ℝ) : ℂ) •
        ((Qatlib.Concepts.GibbsSource.SourceForms.fullFactorMatrix lam β (A P) a)ᴴ * Qatlib.Concepts.GibbsSource.SourceForms.fullFactorMatrix lam β (A P) b))
      (i, i) q = 0 := by
  change Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β kern A (i, i) q = 0
  exact fullGramMatrix_monomial_population_coherence lam β kern A hA i q hq

/-- The reverse cross block is zero for any real kernel, even when no
symmetry of the source weight is assumed. -/
example {D : ℕ} {ι : Type*} [Fintype ι]
    (lam : Fin D → ℝ) (β : ℝ) (kern : ℝ → ℝ)
    (A : ι → Operator D) (hA : ∀ P, Qatlib.Concepts.GibbsSource.SourceForms.fullMatrixOneSparse (A P))
    (p : Fin D × Fin D) (hp : p.1 ≠ p.2) (i : Fin D) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β kern A p (i, i) = 0 :=
  fullGramMatrix_monomial_coherence_population lam β kern A hA p hp i

/-- A complex coherence input stays off diagonal, with no scalar
commutant, positive gap or frequency-injectivity premise. -/
example (n : ℕ) (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ) (β : ℝ)
    (kern : ℝ → ℝ) (z : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℂ)
    (hz : ∀ i, z (i, i) = 0) :
    ∀ i, (Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β kern (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) *ᵥ z) (i, i) = 0 :=
  fullGramMatrix_monomial_coherence_mulVec lam β kern (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n)
    (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily_oneSparse n) z hz

/-- The actual matrix action, using a literal diagonal operator embedding
and a potentially nonsymmetric kernel normalized only at zero. -/
example (n : ℕ) (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ) (β : ℝ)
    (z : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℂ) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β (fun ω => 1 + ω) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) *ᵥ
        Qatlib.Concepts.GibbsSource.SourceForms.fullVec (Matrix.diagonal z) =
      Qatlib.Concepts.GibbsSource.SourceForms.fullVec (Matrix.diagonal (fullPopulationMatrix lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) *ᵥ z)) := by
  exact fullDiagonalPauli_population_mulVec n lam β (fun ω => 1 + ω)
    (by norm_num) z

/-- Every nonzero complex population eigenvector is a nonzero simultaneous
eigenvector of the two actual complete Pauli matrices. -/
example (n : ℕ) (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ) (β : ℝ)
    (μ : ℂ) (z : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℂ) (hz : z ≠ 0)
    (he : fullPopulationMatrix lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) *ᵥ z = μ • z) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullVec (Matrix.diagonal z) ≠ 0 ∧
      Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β (fun _ => 1) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) *ᵥ
          Qatlib.Concepts.GibbsSource.SourceForms.fullVec (Matrix.diagonal z) = μ • Qatlib.Concepts.GibbsSource.SourceForms.fullVec (Matrix.diagonal z) ∧
      Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β (fun ω => 2 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β ω) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) *ᵥ
          Qatlib.Concepts.GibbsSource.SourceForms.fullVec (Matrix.diagonal z) = μ • Qatlib.Concepts.GibbsSource.SourceForms.fullVec (Matrix.diagonal z) :=
  ⟨fullDiagonalVec_ne_zero hz,
    fullDiagonalPauli_population_common_eigenvector n lam β μ z he⟩

/-- The full positive population gap is attained by one common complete
unit vector.  Its minimality is asserted only in the population sector. -/
example (n : ℕ) (hn : 0 < n) (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ)
    {β : ℝ} (hβ : 0 < β) :
    0 < fullPopulationGap lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) ∧
      ∃ z : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℂ,
        Qatlib.Concepts.GibbsSource.SourceForms.fullNormSq z = 1 ∧ star (Qatlib.Concepts.GibbsSource.SourceForms.fullGibbsVector lam β) ⬝ᵥ z = 0 ∧
        (∀ p, p.1 ≠ p.2 → z p = 0) ∧
        Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β (fun _ => 1) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) *ᵥ z =
            (fullPopulationGap lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) : ℂ) • z ∧
        Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β (fun ω => 2 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β ω) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) *ᵥ z =
            (fullPopulationGap lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) : ℂ) • z := by
  obtain ⟨hpos, z, hz, hs, h0, hg⟩ :=
    fullDiagonalPauli_populationGap_common_positive_eigenvalue n hn lam hβ
  exact ⟨hpos, z, hz.1, hz.2, hs, h0, hg⟩

/-- Empty registers retain their one-dimensional population kernel; no
positive gap is claimed on the empty orthogonal unit sphere. -/
example (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 0) → ℝ) {β : ℝ} (hβ : 0 < β)
    (z : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 0) → ℂ) :
    fullPopulationMatrix lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 0) *ᵥ z = 0 ↔
      ∃ c : ℂ, z = c • fullPopulationGibbsVector lam β :=
  fullDiagonalPauli_population_kernel 0 lam hβ z

/-- The exact compression kernel requires no one-sparse hypothesis: the
original proposal commutant and complete-source positivity suffice. -/
example {D : ℕ} [Nonempty (Fin D)] {ι : Type*} [Fintype ι]
    (lam : Fin D → ℝ) {β : ℝ} (hβ : 0 < β) (A : ι → Operator D)
    (hscalar : ∀ Y : Operator D,
      (∀ P, Y * A P = A P * Y) → ∃ c : ℂ, Y = c • (1 : Operator D))
    (z : Fin D → ℂ) :
    ((Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β (fun _ => 1) A).submatrix
      (fun i => (i, i)) (fun i => (i, i))) *ᵥ z = 0 ↔
      ∃ c : ℂ, z = c • fullPopulationGibbsVector lam β :=
  fullPopulationMatrix_gibbs_kernel lam hβ A hscalar z

private def complexCycle : Operator 3 :=
  ![![0, Complex.I, 0], ![0, 0, 1 + Complex.I], ![2, 0, 0]]

private theorem complexCycle_oneSparse : Qatlib.Concepts.GibbsSource.SourceForms.fullMatrixOneSparse complexCycle := by
  constructor
  · intro i
    refine ⟨![1, 2, 0] i, ?_⟩
    intro k hk
    fin_cases i <;> fin_cases k <;> simp_all [complexCycle]
  · intro j
    refine ⟨![2, 0, 1] j, ?_⟩
    intro k hk
    fin_cases j <;> fin_cases k <;> simp_all [complexCycle]

example : ¬ complexCycle.IsHermitian := by
  intro h
  change complexCycleᴴ = complexCycle at h
  have h01 := congrArg (fun M : Operator 3 => M 0 1) h
  change star (complexCycle 1 0) = complexCycle 0 1 at h01
  have hI : (0 : ℂ) = Complex.I := by
    simpa [complexCycle] using! h01
  exact Complex.I_ne_zero hI.symm

/-- A genuinely complex non-Hermitian proposal with a repeated energy
table still has the complete-space invariant population action. -/
example (β : ℝ) (z : Fin 3 → ℂ) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix ![0, 0, 1] β (fun ω => 2 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β ω)
        (fun _ : Fin 1 => complexCycle) *ᵥ fullDiagonalVec z =
      fullDiagonalVec (fullPopulationMatrix ![0, 0, 1] β
        (fun _ : Fin 1 => complexCycle) *ᵥ z) := by
  apply fullGramMatrix_monomial_diagonal_mulVec ![0, 0, 1] β
    (fun ω => 2 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β ω) _ (fun _ : Fin 1 => complexCycle)
    (fun _ => complexCycle_oneSparse) z
  norm_num [Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel_self]

end GibbsPopulationInvariantRegression
