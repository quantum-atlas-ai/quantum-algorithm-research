import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliSource
import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentGap
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentHamiltonian
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliSpectrum
import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceAssembly
import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceGapGeometry
import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceGibbs
import QuantumAlgorithmResearch.GibbsParentForm.FormAlgebra.PauliCommutantFin
import QuantumAlgorithmResearch.GibbsParentHamiltonian.FullSpaceSechGapTransport
open QuantumAlgorithmResearch.GibbsParentHamiltonian


/-! Strict consumers for the actual arbitrary-size complete Pauli source.

The first consumer uses the literal complete `W/2` matrix. The two physical
fixtures then force the fully degenerate frequency case and an actual
Hamiltonian with nonzero imaginary entries and automatically selected spectrum.
No scalar-commutant, target kernel, target gap, or external spectral-data
premise is supplied in these consumers.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Matrix QuantumAlgorithm
open scoped BigOperators MatrixOrder ComplexOrder

namespace GibbsFullPauliSourceRegression

/-- Literal full source weight, physical half, complex adjoint, and every
transition of all actual `3n` proposals. -/
example {n : ℕ} {H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)} (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) (z : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n) → ℂ) :
    (∑ P : Qatlib.Concepts.GibbsSource.SourceForms.FullPauliLabel n, ∑ a : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n),
      ∑ b : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n),
        ((Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (Qatlib.Concepts.GibbsSource.SourceForms.fullNu (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliHamiltonianEigenvalues hH) a)
          (Qatlib.Concepts.GibbsSource.SourceForms.fullNu (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliHamiltonianEigenvalues hH) b) / 2 : ℝ) : ℂ) •
          ((Qatlib.Concepts.GibbsSource.SourceForms.fullFactorMatrix (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliHamiltonianEigenvalues hH) β
            (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliHamiltonianFamily hH P) a)ᴴ *
            Qatlib.Concepts.GibbsSource.SourceForms.fullFactorMatrix (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliHamiltonianEigenvalues hH) β
              (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliHamiltonianFamily hH P) b)) *ᵥ z = 0 ↔
      ∃ c : ℂ, z = c • Qatlib.Concepts.GibbsSource.SourceForms.fullGibbsVector (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliHamiltonianEigenvalues hH) β := by
  simpa only [Qatlib.Concepts.GibbsSource.SourceForms.fullPauliSourceMatrix, Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix, Qatlib.Concepts.GibbsSource.SourceForms.fullWeight, mul_one,
    Qatlib.Concepts.GibbsSource.SourceForms.fullPauliSourceGibbsVector] using Qatlib.Concepts.GibbsSource.SourceForms.fullPauliSource_plain_kernel hH hβ z

/-- Arbitrary actual Hamiltonian and arbitrary positive size, with no
external eigenbasis or spectral-gap hypothesis. -/
example {n : ℕ} (hn : 0 < n) {H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)}
    (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β) :
    0 < Qatlib.Concepts.GibbsSource.SourceForms.fullPauliSourcePlainGap hH β ∧
      Qatlib.Concepts.GibbsSource.SourceForms.fullPauliSourcePlainGap hH β ≤ Qatlib.Concepts.GibbsSource.SourceForms.fullPauliSourceDampedGap hH β :=
  Qatlib.Concepts.GibbsSource.SourceForms.fullPauliSource_gap_comparison hn hH hβ

/-- The same gap is used with the normalized Gibbs square root and all
actual source forms. It is not rescaled by the proposal count. -/
example {n : ℕ} {H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)} (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullPauliSourceDampedGap hH β *
        Qatlib.Concepts.GibbsSource.FormAlgebra.hsVar (CFC.sqrt (gibbsDiag (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliHamiltonianEigenvalues hH) β)) X ≤
      ∑ P : Qatlib.Concepts.GibbsSource.SourceForms.FullPauliLabel n,
        (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceDampedForm β (gibbsDiag (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliHamiltonianEigenvalues hH) β)
          (Qatlib.Concepts.GibbsSource.SourceForms.fullNu (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliHamiltonianEigenvalues hH))
          (Qatlib.Concepts.GibbsSource.SourceForms.fullTransition (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliHamiltonianFamily hH P)) X).re :=
  Qatlib.Concepts.GibbsSource.SourceForms.fullPauliSource_dampedGap_form hH hβ X

private theorem zeroHermitian : (0 : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2)).IsHermitian :=
  Matrix.isHermitian_zero

private theorem zeroSpectrum : Qatlib.Concepts.GibbsSource.SourceForms.fullPauliHamiltonianEigenvalues zeroHermitian = 0 :=
  zeroHermitian.eigenvalues_eq_zero_iff.mpr rfl

/-- All sixteen matrix-unit transitions have the same Bohr frequency. -/
example (a : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2)) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullNu (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliHamiltonianEigenvalues zeroHermitian) a = 0 := by
  rw [zeroSpectrum]
  exact sub_self 0

/-- The actual complete six-Pauli parents agree for the completely
degenerate Hamiltonian, including the physical factor of two in damping. -/
private theorem zeroParents_equal (β : ℝ) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullPauliSourceMatrix zeroHermitian β (fun _ => 1) =
      Qatlib.Concepts.GibbsSource.SourceForms.fullPauliSourceMatrix zeroHermitian β (fun ω => 2 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β ω) := by
  unfold Qatlib.Concepts.GibbsSource.SourceForms.fullPauliSourceMatrix
  rw [zeroSpectrum]
  norm_num [Qatlib.Concepts.GibbsSource.SourceForms.fullGramMatrix, Qatlib.Concepts.GibbsSource.SourceForms.fullWeight, Qatlib.Concepts.GibbsSource.SourceForms.fullNu, Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel_self]

example {β : ℝ} (hβ : 0 < β) :
    0 < Qatlib.Concepts.GibbsSource.SourceForms.fullPauliSourcePlainGap zeroHermitian β ∧
      Qatlib.Concepts.GibbsSource.SourceForms.fullPauliSourcePlainGap zeroHermitian β = Qatlib.Concepts.GibbsSource.SourceForms.fullPauliSourceDampedGap zeroHermitian β := by
  refine ⟨(Qatlib.Concepts.GibbsSource.SourceForms.fullPauliSource_gap_comparison (by norm_num) zeroHermitian hβ).1, ?_⟩
  change Qatlib.Concepts.GibbsSource.SourceForms.fullRayleighGap (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliSourceMatrix zeroHermitian β (fun _ => 1))
      (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliSourceGibbsVector zeroHermitian β) =
    Qatlib.Concepts.GibbsSource.SourceForms.fullRayleighGap (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliSourceMatrix zeroHermitian β (fun ω => 2 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β ω))
      (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliSourceGibbsVector zeroHermitian β)
  rw [zeroParents_equal]

example {β : ℝ} (hβ : 0 < β) (z : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2) → ℂ) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullPauliSourceMatrix zeroHermitian β (fun ω => 2 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β ω) *ᵥ z = 0 ↔
      ∃ c : ℂ, z = c • Qatlib.Concepts.GibbsSource.SourceForms.fullPauliSourceGibbsVector zeroHermitian β :=
  Qatlib.Concepts.GibbsSource.SourceForms.fullPauliSource_damped_kernel (by norm_num) zeroHermitian hβ z

/-- The empty register is allowed for the kernel claim; no positive-gap
claim is made for its empty Gibbs-orthogonal unit sphere. -/
example {β : ℝ} (hβ : 0 < β) (z : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 0) → ℂ) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullPauliSourceMatrix (Matrix.isHermitian_zero (n := Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 0))
      (α := ℂ)) β (fun _ => 1) *ᵥ z = 0 ↔
      ∃ c : ℂ, z = c • Qatlib.Concepts.GibbsSource.SourceForms.fullPauliSourceGibbsVector Matrix.isHermitian_zero β :=
  Qatlib.Concepts.GibbsSource.SourceForms.fullPauliSource_plain_kernel Matrix.isHermitian_zero hβ z

private def probeIndex (i : Fin 4) : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2) :=
  ⟨i.val, by simpa only [Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim_eq_two_pow] using! i.isLt⟩

private noncomputable def complexTransition : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2) :=
  matUnit (probeIndex 0) (probeIndex 3) Complex.I +
    matUnit (probeIndex 1) (probeIndex 2) (1 + Complex.I)

private noncomputable def complexHamiltonian : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2) :=
  complexTransition + complexTransitionᴴ + Matrix.diagonal (fun i => (i.val : ℂ))

private theorem complexHamiltonian_hermitian : complexHamiltonian.IsHermitian := by
  unfold complexHamiltonian
  apply Matrix.IsHermitian.add
  · change (complexTransition + complexTransitionᴴ)ᴴ = complexTransition + complexTransitionᴴ
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]
  · apply Matrix.isHermitian_diagonal_iff.mpr
    intro i
    change star (i.val : ℂ) = (i.val : ℂ)
    exact star_natCast i.val

/-- This fixture has a literal nonzero imaginary off-diagonal entry. -/
example : (complexHamiltonian (probeIndex 0) (probeIndex 3)).im = 1 := by
  norm_num [complexHamiltonian, complexTransition, probeIndex, Matrix.add_apply,
    Matrix.conjTranspose_apply, matUnit_apply, Matrix.diagonal_apply]

/-- Its selected energy data reconstruct the same complex physical input. -/
example : complexHamiltonian =
    (hermUnitary complexHamiltonian complexHamiltonian_hermitian) *
      Matrix.diagonal (fun i =>
        (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliHamiltonianEigenvalues complexHamiltonian_hermitian i : ℂ)) *
      (hermUnitary complexHamiltonian complexHamiltonian_hermitian)ᴴ :=
  Qatlib.Concepts.GibbsSource.SourceForms.fullPauliHamiltonian_reconstruct complexHamiltonian_hermitian

/-- The actual local Pauli proposals reconstruct under that same basis. -/
example (P : Qatlib.Concepts.GibbsSource.SourceForms.FullPauliLabel 2) :
    hermUnitary complexHamiltonian complexHamiltonian_hermitian *
      Qatlib.Concepts.GibbsSource.SourceForms.fullPauliHamiltonianFamily complexHamiltonian_hermitian P *
      (hermUnitary complexHamiltonian complexHamiltonian_hermitian)ᴴ =
      Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily 2 P :=
  Qatlib.Concepts.GibbsSource.SourceForms.fullPauliHamiltonianFamily_reconstruct complexHamiltonian_hermitian P

example {β : ℝ} (hβ : 0 < β) (z : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2) → ℂ) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullPauliSourceMatrix complexHamiltonian_hermitian β (fun _ => 1) *ᵥ z = 0 ↔
      ∃ c : ℂ, z = c • Qatlib.Concepts.GibbsSource.SourceForms.fullPauliSourceGibbsVector complexHamiltonian_hermitian β :=
  Qatlib.Concepts.GibbsSource.SourceForms.fullPauliSource_plain_kernel complexHamiltonian_hermitian hβ z

example {β : ℝ} (hβ : 0 < β) :
    0 < Qatlib.Concepts.GibbsSource.SourceForms.fullPauliSourcePlainGap complexHamiltonian_hermitian β ∧
      Qatlib.Concepts.GibbsSource.SourceForms.fullPauliSourcePlainGap complexHamiltonian_hermitian β ≤
        Qatlib.Concepts.GibbsSource.SourceForms.fullPauliSourceDampedGap complexHamiltonian_hermitian β :=
  Qatlib.Concepts.GibbsSource.SourceForms.fullPauliSource_gap_comparison (by norm_num) complexHamiltonian_hermitian hβ

example {β : ℝ} (hβ : 0 < β) :
    ∃ z ∈ Qatlib.Concepts.GibbsSource.SourceForms.fullUnitOrthogonal (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliSourceGibbsVector complexHamiltonian_hermitian β),
      Qatlib.Concepts.GibbsSource.SourceForms.fullPauliSourceMatrix complexHamiltonian_hermitian β
        (fun ω => 2 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β ω) *ᵥ z =
          (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliSourceDampedGap complexHamiltonian_hermitian β : ℂ) • z :=
  (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliSource_gap_eigenvectors (by norm_num) complexHamiltonian_hermitian hβ).2

end GibbsFullPauliSourceRegression
