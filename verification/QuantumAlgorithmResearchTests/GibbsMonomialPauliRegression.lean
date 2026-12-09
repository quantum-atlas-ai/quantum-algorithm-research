import QuantumAlgorithmResearch.GibbsParentHamiltonian.FullDiagonalPauliSource
import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentGap
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentHamiltonian
import Qatlib.Concepts.GibbsSource.SourceForms.FullMonomialDomination
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliSparse
import Qatlib.Concepts.GibbsSource.SourceForms.FullSourceGap
import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceAssembly
import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceGapGeometry
import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceGibbs


/-! Strict consumers of full monomial-source and diagonal-Pauli comparison.

The literal matrix consumer retains `W/2`, the conjugate-first factor Gram,
every transition, and every original local Pauli.  Arbitrary diagonal energy
tables include interacting Hamiltonians and repeated frequencies.  The last
fixture is a genuinely complex non-Hermitian three-cycle with three distinct
active Bohr frequencies; only its row and column support is supplied.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open QuantumAlgorithmResearch.GibbsParentHamiltonian
open Matrix QuantumAlgorithm
open scoped BigOperators MatrixOrder ComplexOrder

namespace GibbsMonomialPauliRegression

/-- Literal complete Pauli comparison: all `3n` proposals, all `D²`
transitions, the physical half, and every complex operator direction. -/
example {n : ℕ} (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ) (β : ℝ) :
    ((3 / 2 : ℂ) •
        (∑ P : Qatlib.Concepts.GibbsSource.SourceForms.FullPauliLabel n, ∑ a : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n),
          ∑ b : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n),
            ((Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (Qatlib.Concepts.GibbsSource.SourceForms.fullNu lam a) (Qatlib.Concepts.GibbsSource.SourceForms.fullNu lam b) / 2 : ℝ) : ℂ) •
              ((Qatlib.Concepts.GibbsSource.SourceForms.fullFactorMatrix lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n P) a)ᴴ *
                Qatlib.Concepts.GibbsSource.SourceForms.fullFactorMatrix lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n P) b)) -
      (∑ P : Qatlib.Concepts.GibbsSource.SourceForms.FullPauliLabel n, ∑ a : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n),
        ∑ b : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n),
          ((Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (Qatlib.Concepts.GibbsSource.SourceForms.fullNu lam a) (Qatlib.Concepts.GibbsSource.SourceForms.fullNu lam b) *
              (2 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β (Qatlib.Concepts.GibbsSource.SourceForms.fullNu lam a - Qatlib.Concepts.GibbsSource.SourceForms.fullNu lam b)) / 2 : ℝ) : ℂ) •
            ((Qatlib.Concepts.GibbsSource.SourceForms.fullFactorMatrix lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n P) a)ᴴ *
              Qatlib.Concepts.GibbsSource.SourceForms.fullFactorMatrix lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n P) b))).PosSemidef := by
  simpa only [Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix, Qatlib.Concepts.GibbsSource.SourceForms.fullWeight, mul_one] using
    fullDiagonalPauli_domination lam β

/-- The actual comparison is a complex quadratic-form statement, without
restricting the test vector to populations, Hermitian matrices, or real entries. -/
example {n : ℕ} (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ) (β : ℝ)
    (z : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℂ) :
    (star z ⬝ᵥ (Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β (fun ω => 2 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β ω)
      (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) *ᵥ z)).re ≤
      3 / 2 * (star z ⬝ᵥ (Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β (fun _ => 1)
        (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) *ᵥ z)).re :=
  fullDiagonalPauli_rayleigh_le lam β z

/-- These are the actual infima over the full Gibbs-orthogonal unit sphere,
not free parameters named gaps.  No condition on the energy table is supplied. -/
example {n : ℕ} (hn : 0 < n) (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ)
    {β : ℝ} (hβ : 0 < β) :
    0 < sInf (Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh (Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β (fun _ => 1)
        (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n)) '' Qatlib.Concepts.GibbsSource.SourceForms.fullUnitOrthogonal (Qatlib.Concepts.GibbsSource.SourceForms.fullGibbsVector lam β)) ∧
      sInf (Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh (Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β (fun _ => 1)
        (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n)) '' Qatlib.Concepts.GibbsSource.SourceForms.fullUnitOrthogonal (Qatlib.Concepts.GibbsSource.SourceForms.fullGibbsVector lam β)) ≤
        sInf (Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh (Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β (fun ω => 2 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β ω)
          (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n)) '' Qatlib.Concepts.GibbsSource.SourceForms.fullUnitOrthogonal (Qatlib.Concepts.GibbsSource.SourceForms.fullGibbsVector lam β)) ∧
      sInf (Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh (Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β (fun ω => 2 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β ω)
        (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n)) '' Qatlib.Concepts.GibbsSource.SourceForms.fullUnitOrthogonal (Qatlib.Concepts.GibbsSource.SourceForms.fullGibbsVector lam β)) ≤
        3 / 2 * sInf (Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh (Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β (fun _ => 1)
          (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n)) '' Qatlib.Concepts.GibbsSource.SourceForms.fullUnitOrthogonal (Qatlib.Concepts.GibbsSource.SourceForms.fullGibbsVector lam β)) := by
  simpa only [Qatlib.Concepts.GibbsSource.SourceForms.fullSourcePlainGap, Qatlib.Concepts.GibbsSource.SourceForms.fullSourceDampedGap, Qatlib.Concepts.GibbsSource.SourceForms.fullRayleighGap] using
    fullDiagonalPauli_gap_comparison hn lam hβ

example {n : ℕ} (hn : 0 < n) (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ)
    {β : ℝ} (hβ : 0 < β) :
    1 ≤ Qatlib.Concepts.GibbsSource.SourceForms.fullSourceDampedGap lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) /
        Qatlib.Concepts.GibbsSource.SourceForms.fullSourcePlainGap lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) ∧
      Qatlib.Concepts.GibbsSource.SourceForms.fullSourceDampedGap lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) /
        Qatlib.Concepts.GibbsSource.SourceForms.fullSourcePlainGap lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) ≤ 3 / 2 :=
  fullDiagonalPauli_gap_ratio hn lam hβ

/-- The normalized source form uses exactly `2/3` of the actual damped gap;
neither the parent nor its gap is divided by the proposal count. -/
example {n : ℕ} (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ) {β : ℝ} (hβ : 0 < β)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    (2 * Qatlib.Concepts.GibbsSource.SourceForms.fullSourceDampedGap lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) / 3) *
        Qatlib.Concepts.GibbsSource.FormAlgebra.hsVar (CFC.sqrt (gibbsDiag lam β)) X ≤
      ∑ P : Qatlib.Concepts.GibbsSource.SourceForms.FullPauliLabel n,
        (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourcePlainForm β (gibbsDiag lam β) (Qatlib.Concepts.GibbsSource.SourceForms.fullNu lam)
          (Qatlib.Concepts.GibbsSource.SourceForms.fullTransition (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n P)) X).re :=
  fullDiagonalPauli_plainGap_from_damped lam hβ X

/-- The same arbitrary diagonal physical Hamiltonian supplies every Bohr
transition; a noninteracting decomposition is not a premise. -/
example {n : ℕ} (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ)
    (P : Qatlib.Concepts.GibbsSource.SourceForms.FullPauliLabel n) (a : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    Matrix.diagonal (fun i => (lam i : ℂ)) *
        matUnit a.1 a.2 (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n P a.1 a.2) -
      matUnit a.1 a.2 (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n P a.1 a.2) *
        Matrix.diagonal (fun i => (lam i : ℂ)) =
      ((lam a.1 - lam a.2 : ℝ) : ℂ) •
        matUnit a.1 a.2 (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n P a.1 a.2) :=
  fullDiagonalPauliTransition_bohr lam P a

private def interactionTable (i : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2)) : ℝ :=
  if i.val = 3 then 1 else 0

/-- A two-site diagonal energy table with a rank-one interaction energy;
the remaining three energies coincide and no nondegeneracy is assumed. -/
example {β : ℝ} (hβ : 0 < β) :
    0 < Qatlib.Concepts.GibbsSource.SourceForms.fullSourcePlainGap interactionTable β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2) ∧
      Qatlib.Concepts.GibbsSource.SourceForms.fullSourcePlainGap interactionTable β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2) ≤
        Qatlib.Concepts.GibbsSource.SourceForms.fullSourceDampedGap interactionTable β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2) ∧
      Qatlib.Concepts.GibbsSource.SourceForms.fullSourceDampedGap interactionTable β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2) ≤
        3 / 2 * Qatlib.Concepts.GibbsSource.SourceForms.fullSourcePlainGap interactionTable β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2) :=
  fullDiagonalPauli_gap_comparison (by norm_num) interactionTable hβ

/-- Complete degeneracy retains every transition label. -/
example {n : ℕ} (a : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullNu (fun _ : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) => 0) a = 0 := by
  simp [Qatlib.Concepts.GibbsSource.SourceForms.fullNu]

private theorem zeroParents_equal (n : ℕ) (β : ℝ) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix (fun _ : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) => 0) β (fun _ => 1)
        (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) =
      Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix (fun _ : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) => 0) β
        (fun ω => 2 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β ω) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) := by
  norm_num [Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix, Qatlib.Concepts.GibbsSource.SourceForms.fullWeight, Qatlib.Concepts.GibbsSource.SourceForms.fullNu, Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel_self]

example {n : ℕ} (hn : 0 < n) {β : ℝ} (hβ : 0 < β) :
    0 < Qatlib.Concepts.GibbsSource.SourceForms.fullSourcePlainGap (fun _ : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) => 0) β
        (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) ∧
      Qatlib.Concepts.GibbsSource.SourceForms.fullSourcePlainGap (fun _ : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) => 0) β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) =
        Qatlib.Concepts.GibbsSource.SourceForms.fullSourceDampedGap (fun _ : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) => 0) β
          (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) := by
  refine ⟨(fullDiagonalPauli_gap_comparison hn (fun _ => 0) hβ).1, ?_⟩
  unfold Qatlib.Concepts.GibbsSource.SourceForms.fullSourcePlainGap Qatlib.Concepts.GibbsSource.SourceForms.fullSourceDampedGap
  rw [zeroParents_equal]

/-- The empty register has its exact plain kernel; there is no assertion of
a positive gap for an empty Gibbs-orthogonal unit sphere. -/
example (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 0) → ℝ) {β : ℝ} (hβ : 0 < β)
    (z : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 0) → ℂ) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β (fun _ => 1) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 0) *ᵥ z = 0 ↔
      ∃ c : ℂ, z = c • Qatlib.Concepts.GibbsSource.SourceForms.fullGibbsVector lam β :=
  fullDiagonalPauli_plain_kernel lam hβ z

/-- The two support labels are permitted to coincide; frequency-injectivity
and distinct-label premises are not silently added at the kernel step. -/
example (β : ℝ) (ν : Fin 3 → ℝ) (v : Fin 3 → ℂ)
    (hv : ∀ k, k ≠ (1 : Fin 3) → v k = 0) :
    0 ≤ ∑ k : Fin 3, ∑ l : Fin 3,
      (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (ν k) (ν l) *
        (3 / 4 - Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β (ν k - ν l))) * (star (v k) * v l).re :=
  Qatlib.Concepts.GibbsSource.SourceForms.fullSourcePairSupport_nonneg β ν 1 1 v (fun k hk _ => hv k hk)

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

/-- This fixture cannot acquire a hidden Hermiticity hypothesis. -/
example : ¬ complexCycle.IsHermitian := by
  intro h
  change complexCycleᴴ = complexCycle at h
  have h01 := congrArg (fun M : Operator 3 => M 0 1) h
  have hI : (0 : ℂ) = Complex.I := by
    change star (complexCycle 1 0) = complexCycle 0 1 at h01
    simpa [complexCycle] using! h01
  exact Complex.I_ne_zero hI.symm

private def repeatedTable : Fin 3 → ℝ := ![0, 0, 1]

/-- The three nonzero proposal entries have three different frequencies,
although the complete nine-label family also contains repeated frequencies. -/
example : Qatlib.Concepts.GibbsSource.SourceForms.fullNu repeatedTable (0, 1) = 0 ∧
    Qatlib.Concepts.GibbsSource.SourceForms.fullNu repeatedTable (1, 2) = -1 ∧
      Qatlib.Concepts.GibbsSource.SourceForms.fullNu repeatedTable (2, 0) = 1 := by
  norm_num [Qatlib.Concepts.GibbsSource.SourceForms.fullNu, repeatedTable]

example (β : ℝ) (X : Operator 3) :
    (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceDampedForm β (gibbsDiag repeatedTable β) (Qatlib.Concepts.GibbsSource.SourceForms.fullNu repeatedTable)
      (Qatlib.Concepts.GibbsSource.SourceForms.fullTransition complexCycle) X).re ≤
      3 / 2 * (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourcePlainForm β (gibbsDiag repeatedTable β)
        (Qatlib.Concepts.GibbsSource.SourceForms.fullNu repeatedTable) (Qatlib.Concepts.GibbsSource.SourceForms.fullTransition complexCycle) X).re :=
  Qatlib.Concepts.GibbsSource.SourceForms.fullMonomial_sourceDomination repeatedTable β complexCycle complexCycle_oneSparse X

example (β : ℝ) :
    ((3 / 2 : ℂ) •
        Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix repeatedTable β (fun _ => 1) (fun _ : Fin 1 => complexCycle) -
      Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix repeatedTable β (fun ω => 2 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β ω)
        (fun _ : Fin 1 => complexCycle)).PosSemidef :=
  Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix_monomial_domination repeatedTable β (fun _ : Fin 1 => complexCycle)
    (fun _ => complexCycle_oneSparse)

/-- No exact-kernel premise is needed for the attained Rayleigh-gap upper
comparison of a non-Hermitian sparse proposal family. -/
example (β : ℝ) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullSourceDampedGap repeatedTable β (fun _ : Fin 1 => complexCycle) ≤
      3 / 2 * Qatlib.Concepts.GibbsSource.SourceForms.fullSourcePlainGap repeatedTable β (fun _ : Fin 1 => complexCycle) :=
  Qatlib.Concepts.GibbsSource.SourceForms.fullSourceGap_monomial_upper (by norm_num) repeatedTable β
    (fun _ : Fin 1 => complexCycle) (fun _ => complexCycle_oneSparse)

end GibbsMonomialPauliRegression
