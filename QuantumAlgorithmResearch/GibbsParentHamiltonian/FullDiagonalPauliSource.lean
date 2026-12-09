module

public import Qatlib.Concepts.GibbsSource.SourceForms.FullMonomialDomination
public import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
public import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentGap
public import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentHamiltonian
public import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
public import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliSparse
public import Qatlib.Concepts.GibbsSource.SourceForms.FullSourceGap
public import Qatlib.Concepts.GibbsSource.SourceForms.FullSourceGapForm
public import Qatlib.Concepts.GibbsSource.SourceForms.FullSourceKernel
public import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceAssembly
public import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceGapGeometry
public import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceGibbs
public import QuantumAlgorithmResearch.GibbsParentForm.FormAlgebra.PauliCommutantFin
public import QuantumAlgorithmResearch.GibbsParentHamiltonian.FullSpaceSechGapTransport

@[expose] public section

/-! # Arbitrary-size diagonal Hamiltonians with the complete physical Pauli source

The computational basis is an explicit complete energy basis of the input
diagonal Hamiltonian. All `3n` original local Pauli proposals and every
matrix-unit transition are retained, including all repeated-frequency
cross terms. No locality, energy-width, or frequency-injectivity premise
is needed. These formal conclusions give the uniform `3/2` comparison;
the stronger population-gap equality is a separate analytic result.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

open Matrix QuantumAlgorithm
open scoped BigOperators MatrixOrder ComplexOrder

variable {n : ℕ}

/-- The actual physical input: an arbitrary real diagonal Hamiltonian in
the fixed computational-basis enumeration of the complete qubit register. -/
noncomputable def fullDiagonalPauliHamiltonian
    (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ) : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) :=
  Matrix.diagonal (fun i => (lam i : ℂ))

theorem fullDiagonalPauliHamiltonian_isHermitian (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ) :
    (fullDiagonalPauliHamiltonian lam).IsHermitian := by
  apply Matrix.isHermitian_diagonal_iff.mpr
  intro i
  exact Complex.conj_ofReal (lam i)

/-- Every retained component is a Bohr component of that same physical
Hamiltonian, with frequency `lambda_i-lambda_j`. -/
theorem fullDiagonalPauliTransition_bohr (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ)
    (P : Qatlib.Concepts.GibbsSource.SourceForms.FullPauliLabel n) (a : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    fullDiagonalPauliHamiltonian lam * Qatlib.Concepts.GibbsSource.SourceForms.fullTransition (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n P) a -
      Qatlib.Concepts.GibbsSource.SourceForms.fullTransition (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n P) a * fullDiagonalPauliHamiltonian lam =
        (Qatlib.Concepts.GibbsSource.SourceForms.fullNu lam a : ℂ) • Qatlib.Concepts.GibbsSource.SourceForms.fullTransition (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n P) a :=
  Qatlib.Concepts.GibbsSource.SourceForms.fullTransition_bohr lam (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n P) a

/-- Uniform comparison on the full `4^n` complex operator space. The
proposal sparsity premise is proved from the actual Pauli matrices. -/
theorem fullDiagonalPauli_domination (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ) (β : ℝ) :
    ((3 / 2 : ℂ) • Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β (fun _ => 1) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) -
      Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β (fun ω => 2 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β ω) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n)).PosSemidef :=
  Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix_monomial_domination lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n)
    (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily_oneSparse n)

theorem fullDiagonalPauli_rayleigh_le (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ) (β : ℝ)
    (z : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℂ) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh (Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β (fun ω => 2 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β ω)
      (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n)) z ≤
      3 / 2 * Qatlib.Concepts.GibbsSource.SourceForms.fullRayleigh (Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β (fun _ => 1) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n)) z :=
  Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix_monomial_rayleigh_le lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n)
    (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily_oneSparse n) z

/-- The complete physical source forms obey the same comparison. -/
theorem fullDiagonalPauli_sourceForm_le (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ) (β : ℝ)
    (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    (∑ P : Qatlib.Concepts.GibbsSource.SourceForms.FullPauliLabel n, (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceDampedForm β (gibbsDiag lam β) (Qatlib.Concepts.GibbsSource.SourceForms.fullNu lam)
      (Qatlib.Concepts.GibbsSource.SourceForms.fullTransition (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n P)) X).re) ≤
      3 / 2 * ∑ P : Qatlib.Concepts.GibbsSource.SourceForms.FullPauliLabel n,
        (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourcePlainForm β (gibbsDiag lam β) (Qatlib.Concepts.GibbsSource.SourceForms.fullNu lam)
          (Qatlib.Concepts.GibbsSource.SourceForms.fullTransition (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n P)) X).re := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun P _ =>
    Qatlib.Concepts.GibbsSource.SourceForms.fullMonomial_sourceDomination lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n P)
      (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily_oneSparse n P) X

theorem fullDiagonalPauli_plain_kernel (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ)
    {β : ℝ} (hβ : 0 < β) (z : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℂ) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β (fun _ => 1) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) *ᵥ z = 0 ↔
      ∃ c : ℂ, z = c • Qatlib.Concepts.GibbsSource.SourceForms.fullGibbsVector lam β :=
  Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix_plain_kernel lam hβ (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n)
    (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily_commutant_scalar n) z

theorem fullDiagonalPauli_damped_kernel (hn : 0 < n)
    (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ) {β : ℝ} (hβ : 0 < β)
    (z : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℂ) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix lam β (fun ω => 2 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β ω) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) *ᵥ z = 0 ↔
      ∃ c : ℂ, z = c • Qatlib.Concepts.GibbsSource.SourceForms.fullGibbsVector lam β :=
  Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix_damped_kernel (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim_ge_two n hn) lam hβ
    (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily_commutant_scalar n) z

/-- Both exact finite gaps are positive and obey a dimension-independent
comparison. Positivity here is not a uniform absolute lower bound. -/
theorem fullDiagonalPauli_gap_comparison (hn : 0 < n)
    (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ) {β : ℝ} (hβ : 0 < β) :
    0 < Qatlib.Concepts.GibbsSource.SourceForms.fullSourcePlainGap lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) ∧
      Qatlib.Concepts.GibbsSource.SourceForms.fullSourcePlainGap lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) ≤
        Qatlib.Concepts.GibbsSource.SourceForms.fullSourceDampedGap lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) ∧
      Qatlib.Concepts.GibbsSource.SourceForms.fullSourceDampedGap lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) ≤
        3 / 2 * Qatlib.Concepts.GibbsSource.SourceForms.fullSourcePlainGap lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) :=
  ⟨Qatlib.Concepts.GibbsSource.SourceForms.fullSourcePlainGap_pos (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim_ge_two n hn) lam hβ
      (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily_commutant_scalar n),
    Qatlib.Concepts.GibbsSource.SourceForms.fullSourceGap_lower (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim_ge_two n hn) lam hβ (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n),
    Qatlib.Concepts.GibbsSource.SourceForms.fullSourceGap_monomial_upper (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim_ge_two n hn) lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n)
      (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily_oneSparse n)⟩

theorem fullDiagonalPauli_gap_ratio (hn : 0 < n)
    (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ) {β : ℝ} (hβ : 0 < β) :
    1 ≤ Qatlib.Concepts.GibbsSource.SourceForms.fullSourceDampedGap lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) /
      Qatlib.Concepts.GibbsSource.SourceForms.fullSourcePlainGap lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) ∧
    Qatlib.Concepts.GibbsSource.SourceForms.fullSourceDampedGap lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) /
      Qatlib.Concepts.GibbsSource.SourceForms.fullSourcePlainGap lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) ≤ 3 / 2 := by
  have h := fullDiagonalPauli_gap_comparison hn lam hβ
  constructor
  · exact (le_div_iff₀ h.1).mpr (by simpa only [one_mul] using h.2.1)
  · exact (div_le_iff₀ h.1).mpr h.2.2

/-- The same actual damped gap transfers to the plain source form with
the normalized Gibbs variance, with the exact factor `2/3`. -/
theorem fullDiagonalPauli_plainGap_from_damped (lam : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℝ)
    {β : ℝ} (hβ : 0 < β) :
    Qatlib.Concepts.GibbsSource.FormAlgebra.FormGapAtLeast
      (fun X => ∑ P : Qatlib.Concepts.GibbsSource.SourceForms.FullPauliLabel n,
        (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourcePlainForm β (gibbsDiag lam β) (Qatlib.Concepts.GibbsSource.SourceForms.fullNu lam)
          (Qatlib.Concepts.GibbsSource.SourceForms.fullTransition (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n P)) X).re)
      (CFC.sqrt (gibbsDiag lam β))
      (2 * Qatlib.Concepts.GibbsSource.SourceForms.fullSourceDampedGap lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) / 3) := by
  have h := Qatlib.Concepts.GibbsSource.FormAlgebra.formGap_transfer (α := 3 / 2) (by norm_num)
    (fullDiagonalPauli_sourceForm_le lam β)
    (Qatlib.Concepts.GibbsSource.SourceForms.fullSourceDampedGap_sourceForm lam hβ (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n))
  have he : Qatlib.Concepts.GibbsSource.SourceForms.fullSourceDampedGap lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) / (3 / 2) =
      2 * Qatlib.Concepts.GibbsSource.SourceForms.fullSourceDampedGap lam β (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily n) / 3 := by ring
  rwa [he] at h

end QuantumAlgorithmResearch.GibbsParentHamiltonian
