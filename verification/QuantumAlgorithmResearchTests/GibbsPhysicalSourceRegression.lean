import Qatlib.Papers.GibbsSampl26.MainResults.FullPauliPhysicalSource
import Qatlib.Concepts.GibbsSource.CkgBounds.CKGWeight
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentForm
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentGap
import Qatlib.Concepts.GibbsSource.FormAlgebra.ParentHamiltonian
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliFamily
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliSource
import Qatlib.Concepts.GibbsSource.SourceForms.FullPauliSpectrum
import Qatlib.Concepts.GibbsSource.SourceForms.FullPhysicalSource
import Qatlib.Concepts.GibbsSource.SourceForms.FullSpaceAssembly
import QuantumAlgorithmResearch.GibbsParentForm.FormAlgebra.PauliCommutantFin
import QuantumAlgorithmResearch.GibbsParentHamiltonian.FullSpaceSechGapTransport
open QuantumAlgorithmResearch.GibbsParentHamiltonian


/-! Strict consumers for the actual complete source in physical coordinates.

The literal Gram consumers retain `W/2`, all `3n` original unscaled proposals,
all ordered spectral transitions, and arbitrary complex physical inputs.
The fixtures force an actual complex Hermitian Hamiltonian, full degeneracy,
and the empty-register kernel edge case without target assumptions.
-/

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.QuantumGibbs.FormAlgebra
open Matrix QuantumAlgorithm
open scoped BigOperators MatrixOrder ComplexOrder

namespace GibbsPhysicalSourceRegression

/-- The direct physical Gram is expanded all the way to its thermal factors. -/
example {n : ℕ} {H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)} (hH : H.IsHermitian)
    (β : ℝ) (kern : ℝ → ℝ) (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    Qatlib.Papers.GibbsSampl26.MainResults.fullPauliPhysicalParentOp hH β kern X =
      ∑ P : Qatlib.Concepts.GibbsSource.SourceForms.FullPauliLabel n, ∑ a : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n),
        ∑ b : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n),
          ((Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (Qatlib.Concepts.GibbsSource.SourceForms.fullNu (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliHamiltonianEigenvalues hH) a)
              (Qatlib.Concepts.GibbsSource.SourceForms.fullNu (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliHamiltonianEigenvalues hH) b) *
              kern (Qatlib.Concepts.GibbsSource.SourceForms.fullNu (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliHamiltonianEigenvalues hH) a -
                Qatlib.Concepts.GibbsSource.SourceForms.fullNu (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliHamiltonianEigenvalues hH) b) / 2 : ℝ) : ℂ) •
            Qatlib.Concepts.GibbsSource.CkgBounds.parentFactorAdj (hermGibbs H hH β) (Qatlib.Papers.GibbsSampl26.MainResults.fullPauliPhysicalTransition hH P a)
              (parentFactor (hermGibbs H hH β) (Qatlib.Papers.GibbsSampl26.MainResults.fullPauliPhysicalTransition hH P b) X) := by
  simp only [Qatlib.Papers.GibbsSampl26.MainResults.fullPauliPhysicalParentOp_eq, LinearMap.sum_apply,
    Qatlib.Concepts.GibbsSource.CkgBounds.parentGramFamOp_apply, Qatlib.Concepts.GibbsSource.SourceForms.fullWeight]

/-- Kernel of the literal physical source, not only of a transported matrix. -/
example {n : ℕ} {H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)} (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    (∑ P : Qatlib.Concepts.GibbsSource.SourceForms.FullPauliLabel n, ∑ a : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n),
      ∑ b : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n),
        ((Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceWeight β (Qatlib.Concepts.GibbsSource.SourceForms.fullNu (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliHamiltonianEigenvalues hH) a)
          (Qatlib.Concepts.GibbsSource.SourceForms.fullNu (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliHamiltonianEigenvalues hH) b) / 2 : ℝ) : ℂ) •
          Qatlib.Concepts.GibbsSource.CkgBounds.parentFactorAdj (hermGibbs H hH β) (Qatlib.Papers.GibbsSampl26.MainResults.fullPauliPhysicalTransition hH P a)
            (parentFactor (hermGibbs H hH β) (Qatlib.Papers.GibbsSampl26.MainResults.fullPauliPhysicalTransition hH P b) X)) = 0 ↔
      ∃ c : ℂ, X = c • Qatlib.Papers.GibbsSampl26.MainResults.fullPauliPhysicalGibbsMatrix hH β := by
  simpa only [Qatlib.Papers.GibbsSampl26.MainResults.fullPauliPhysicalParentOp_eq, LinearMap.sum_apply,
    Qatlib.Concepts.GibbsSource.CkgBounds.parentGramFamOp_apply, Qatlib.Concepts.GibbsSource.SourceForms.fullWeight, mul_one] using
    Qatlib.Papers.GibbsSampl26.MainResults.fullPauliPhysical_plain_kernel hH hβ X

/-- The arbitrary actual H and all complex physical inputs use the same gap. -/
example {n : ℕ} {H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)} (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullPauliSourcePlainGap hH β * Qatlib.Concepts.GibbsSource.FormAlgebra.hsVar (CFC.sqrt (hermGibbs H hH β)) X ≤
      ∑ P : Qatlib.Concepts.GibbsSource.SourceForms.FullPauliLabel n,
        (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourcePlainForm β (hermGibbs H hH β)
          (Qatlib.Concepts.GibbsSource.SourceForms.fullNu (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliHamiltonianEigenvalues hH))
          (Qatlib.Papers.GibbsSampl26.MainResults.fullPauliPhysicalTransition hH P) X).re :=
  Qatlib.Papers.GibbsSampl26.MainResults.fullPauliPhysical_plainGap_form hH hβ X

example {n : ℕ} {H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)} (hH : H.IsHermitian)
    {β : ℝ} (hβ : 0 < β) (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullPauliSourceDampedGap hH β * Qatlib.Concepts.GibbsSource.FormAlgebra.hsVar (CFC.sqrt (hermGibbs H hH β)) X ≤
      ∑ P : Qatlib.Concepts.GibbsSource.SourceForms.FullPauliLabel n,
        (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceDampedForm β (hermGibbs H hH β)
          (Qatlib.Concepts.GibbsSource.SourceForms.fullNu (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliHamiltonianEigenvalues hH))
          (Qatlib.Papers.GibbsSampl26.MainResults.fullPauliPhysicalTransition hH P) X).re :=
  Qatlib.Papers.GibbsSampl26.MainResults.fullPauliPhysical_dampedGap_form hH hβ X

/-- No independent spectrum is supplied to this actual-H Bohr consumer. -/
example {n : ℕ} {H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)} (hH : H.IsHermitian)
    (P : Qatlib.Concepts.GibbsSource.SourceForms.FullPauliLabel n) (a : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)) :
    H * Qatlib.Papers.GibbsSampl26.MainResults.fullPauliPhysicalTransition hH P a -
      Qatlib.Papers.GibbsSampl26.MainResults.fullPauliPhysicalTransition hH P a * H =
        (Qatlib.Concepts.GibbsSource.SourceForms.fullNu (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliHamiltonianEigenvalues hH) a : ℂ) •
          Qatlib.Papers.GibbsSampl26.MainResults.fullPauliPhysicalTransition hH P a :=
  Qatlib.Papers.GibbsSampl26.MainResults.fullPauliPhysicalTransition_bohr hH P a

private def probeIndex (i : Fin 2) : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1) :=
  ⟨i.val, by simpa only [Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim_eq_two_pow, pow_one] using! i.isLt⟩

private noncomputable def complexTransition : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1) :=
  matUnit (probeIndex 0) (probeIndex 1) Complex.I

private noncomputable def complexHamiltonian : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1) :=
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

/-- The fixed one-qubit H has a literal nonzero imaginary off-diagonal entry. -/
example : (complexHamiltonian (probeIndex 0) (probeIndex 1)).im = 1 := by
  norm_num [complexHamiltonian, complexTransition, probeIndex, Matrix.add_apply,
    Matrix.conjTranspose_apply, matUnit_apply, Matrix.diagonal_apply]

example : Qatlib.Concepts.GibbsSource.SourceForms.fullPhysicalHamiltonian
    (hermUnitary complexHamiltonian complexHamiltonian_hermitian)
    (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliHamiltonianEigenvalues complexHamiltonian_hermitian) = complexHamiltonian :=
  Qatlib.Papers.GibbsSampl26.MainResults.fullPauliPhysicalHamiltonian_eq complexHamiltonian_hermitian

/-- Even the Y proposal is reconstructed in the original physical coordinates. -/
example :
    (∑ a : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1),
      Qatlib.Papers.GibbsSampl26.MainResults.fullPauliPhysicalTransition complexHamiltonian_hermitian (0, 1) a) = Qatlib.Concepts.GibbsSource.SourceForms.fullPauliY 1 0 := by
  rw [Qatlib.Papers.GibbsSampl26.MainResults.fullPauliPhysicalTransition_sum, Qatlib.Concepts.GibbsSource.SourceForms.fullPauliFamily_y]

example (P : Qatlib.Concepts.GibbsSource.SourceForms.FullPauliLabel 1) (a : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1)) :
    complexHamiltonian * Qatlib.Papers.GibbsSampl26.MainResults.fullPauliPhysicalTransition complexHamiltonian_hermitian P a -
      Qatlib.Papers.GibbsSampl26.MainResults.fullPauliPhysicalTransition complexHamiltonian_hermitian P a * complexHamiltonian =
        (Qatlib.Concepts.GibbsSource.SourceForms.fullNu (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliHamiltonianEigenvalues complexHamiltonian_hermitian) a : ℂ) •
          Qatlib.Papers.GibbsSampl26.MainResults.fullPauliPhysicalTransition complexHamiltonian_hermitian P a :=
  Qatlib.Papers.GibbsSampl26.MainResults.fullPauliPhysicalTransition_bohr complexHamiltonian_hermitian P a

example {β : ℝ} (hβ : 0 < β) (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1)) :
    Qatlib.Papers.GibbsSampl26.MainResults.fullPauliPhysicalParentOp complexHamiltonian_hermitian β (fun _ => 1) X = 0 ↔
      ∃ c : ℂ, X = c • Qatlib.Papers.GibbsSampl26.MainResults.fullPauliPhysicalGibbsMatrix complexHamiltonian_hermitian β :=
  Qatlib.Papers.GibbsSampl26.MainResults.fullPauliPhysical_plain_kernel complexHamiltonian_hermitian hβ X

example {β : ℝ} (hβ : 0 < β) (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1)) :
    Qatlib.Papers.GibbsSampl26.MainResults.fullPauliPhysicalParentOp complexHamiltonian_hermitian β
      (fun ω => 2 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β ω) X = 0 ↔
      ∃ c : ℂ, X = c • Qatlib.Papers.GibbsSampl26.MainResults.fullPauliPhysicalGibbsMatrix complexHamiltonian_hermitian β :=
  Qatlib.Papers.GibbsSampl26.MainResults.fullPauliPhysical_damped_kernel (by norm_num) complexHamiltonian_hermitian hβ X

example {β : ℝ} (hβ : 0 < β) (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1)) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullPauliSourceDampedGap complexHamiltonian_hermitian β *
        Qatlib.Concepts.GibbsSource.FormAlgebra.hsVar (CFC.sqrt (hermGibbs complexHamiltonian complexHamiltonian_hermitian β)) X ≤
      ∑ P : Qatlib.Concepts.GibbsSource.SourceForms.FullPauliLabel 1,
        (Qatlib.Concepts.GibbsSource.CkgBounds.ckgSourceDampedForm β (hermGibbs complexHamiltonian complexHamiltonian_hermitian β)
          (Qatlib.Concepts.GibbsSource.SourceForms.fullNu (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliHamiltonianEigenvalues complexHamiltonian_hermitian))
          (Qatlib.Papers.GibbsSampl26.MainResults.fullPauliPhysicalTransition complexHamiltonian_hermitian P) X).re :=
  Qatlib.Papers.GibbsSampl26.MainResults.fullPauliPhysical_dampedGap_form complexHamiltonian_hermitian hβ X

private theorem zeroHermitian : (0 : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2)).IsHermitian :=
  Matrix.isHermitian_zero

private theorem zeroSpectrum : Qatlib.Concepts.GibbsSource.SourceForms.fullPauliHamiltonianEigenvalues zeroHermitian = 0 :=
  zeroHermitian.eigenvalues_eq_zero_iff.mpr rfl

/-- All sixteen transition labels survive in the fully degenerate physical fixture. -/
example (a : Qatlib.Concepts.GibbsSource.SourceForms.FullCoord (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2)) :
    Qatlib.Concepts.GibbsSource.SourceForms.fullNu (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliHamiltonianEigenvalues zeroHermitian) a = 0 := by
  rw [zeroSpectrum]
  exact sub_self 0

example (β : ℝ) :
    Qatlib.Papers.GibbsSampl26.MainResults.fullPauliPhysicalParentOp zeroHermitian β (fun _ => 1) =
      Qatlib.Papers.GibbsSampl26.MainResults.fullPauliPhysicalParentOp zeroHermitian β (fun ω => 2 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β ω) := by
  have hw : Qatlib.Concepts.GibbsSource.SourceForms.fullWeight (0 : Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2) → ℝ) β (fun _ => 1) =
      Qatlib.Concepts.GibbsSource.SourceForms.fullWeight 0 β (fun ω => 2 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β ω) := by
    funext a b
    simp only [Qatlib.Concepts.GibbsSource.SourceForms.fullWeight, Qatlib.Concepts.GibbsSource.SourceForms.fullNu, Pi.zero_apply, sub_self, Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel_self]
    ring
  simp only [Qatlib.Papers.GibbsSampl26.MainResults.fullPauliPhysicalParentOp_eq, zeroSpectrum, hw]

example {β : ℝ} (hβ : 0 < β) (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 2)) :
    Qatlib.Papers.GibbsSampl26.MainResults.fullPauliPhysicalParentOp zeroHermitian β (fun ω => 2 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β ω) X = 0 ↔
      ∃ c : ℂ, X = c • Qatlib.Papers.GibbsSampl26.MainResults.fullPauliPhysicalGibbsMatrix zeroHermitian β :=
  Qatlib.Papers.GibbsSampl26.MainResults.fullPauliPhysical_damped_kernel (by norm_num) zeroHermitian hβ X

/-- Empty-register kernel coverage does not assert a positive physical gap. -/
example {β : ℝ} (hβ : 0 < β) (X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 0)) :
    Qatlib.Papers.GibbsSampl26.MainResults.fullPauliPhysicalParentOp (Matrix.isHermitian_zero (n := Fin (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 0))
      (α := ℂ)) β (fun _ => 1) X = 0 ↔
      ∃ c : ℂ, X = c • Qatlib.Papers.GibbsSampl26.MainResults.fullPauliPhysicalGibbsMatrix Matrix.isHermitian_zero β :=
  Qatlib.Papers.GibbsSampl26.MainResults.fullPauliPhysical_plain_kernel Matrix.isHermitian_zero hβ X

/-- The bounds are attained by unit physical eigenoperators in the actual Gibbs complement. -/
example {n : ℕ} (hn : 0 < n) {H : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n)}
    (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β) :
    ∃ X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim n),
      (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re = 1 ∧ Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (Qatlib.Papers.GibbsSampl26.MainResults.fullPauliPhysicalGibbsMatrix hH β) X = 0 ∧
        Qatlib.Papers.GibbsSampl26.MainResults.fullPauliPhysicalParentOp hH β (fun _ => 1) X =
          (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliSourcePlainGap hH β : ℂ) • X :=
  (Qatlib.Papers.GibbsSampl26.MainResults.fullPauliPhysical_gap_eigenvectors hn hH hβ).1

example {β : ℝ} (hβ : 0 < β) :
    ∃ X : Operator (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliDim 1),
      (Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner X X).re = 1 ∧
        Qatlib.Concepts.GibbsSource.FormAlgebra.hsInner (Qatlib.Papers.GibbsSampl26.MainResults.fullPauliPhysicalGibbsMatrix complexHamiltonian_hermitian β) X = 0 ∧
        Qatlib.Papers.GibbsSampl26.MainResults.fullPauliPhysicalParentOp complexHamiltonian_hermitian β
          (fun ω => 2 * Qatlib.Concepts.GibbsSource.FormAlgebra.phaseKernel β ω) X =
            (Qatlib.Concepts.GibbsSource.SourceForms.fullPauliSourceDampedGap complexHamiltonian_hermitian β : ℂ) • X :=
  (Qatlib.Papers.GibbsSampl26.MainResults.fullPauliPhysical_gap_eigenvectors (by norm_num) complexHamiltonian_hermitian hβ).2

end GibbsPhysicalSourceRegression
