import QuantumAlgorithmResearch.LCHSCommutatorScaling.ExactGram
import Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.Defs
import Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.SharpGramDefs
import Qatlib.Foundations.PureStateMath.Qubit
open Qatlib.Foundations.PureStateMath

/-! Independent complete exact-norm contract, its nonempty-register boundary,
and actual inverse norms at scalar and non-real Pauli examples. -/
set_option autoImplicit false
noncomputable section
namespace Qatlib.Tests.LCHSExactGram
open Matrix QuantumAlgorithmResearch.LCHSCommutatorScaling
open scoped Matrix.Norms.L2Operator

def G100 : Prop :=
  (∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I]
      (P Q : Matrix I I ℂ) (c h d : ℝ),
    P.IsHermitian → Q.IsHermitian →
    P * P = 1 → Q * Q = 1 → P * Q = -(Q * P) →
    c ^ 2 + h ^ 2 - d ^ 2 = 1 →
    let F := Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledStep P Q d h c 1
    let R := Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius d
    ‖F‖ = R ∧ ‖F⁻¹‖ = R) ∧
  (∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I]
      (P Q : Matrix I I ℂ) (a ω ν t : ℝ),
    P.IsHermitian → Q.IsHermitian →
    P * P = 1 → Q * Q = 1 → P * Q = -(Q * P) →
    0 < a → a < ω → 0 < ν → ν ^ 2 = ω ^ 2 - a ^ 2 →
    let F := Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledStep P Q a ω (Real.cos (ν * t)) (Real.sin (ν * t) / ν)
    let R := Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius (a * (Real.sin (ν * t) / ν))
    ‖F‖ = R ∧ ‖F⁻¹‖ = R)

example : G100 := exact_gram_bounds
#print axioms QuantumAlgorithmResearch.LCHSCommutatorScaling.exact_gram_bounds

/-- On an empty register the actual polynomial and its actual inverse have
norm zero while the proposed radius is one. Exact equalities need Nonempty. -/
theorem empty_norm_obstruction :
    let F := Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledStep (0 : Matrix (Fin 0) (Fin 0) ℂ) 0 0 0 1 1
    ‖F‖ = 0 ∧ ‖F⁻¹‖ = 0 ∧ Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius 0 = 1 ∧ ‖F‖ ≠ Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius 0 := by
  dsimp only
  have hF : Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledStep (0 : Matrix (Fin 0) (Fin 0) ℂ) 0 0 0 1 1 = 0 :=
    Subsingleton.elim _ _
  have hInv : (Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledStep (0 : Matrix (Fin 0) (Fin 0) ℂ) 0 0 0 1 1)⁻¹ = 0 :=
    Subsingleton.elim _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hF]; simp
  · rw [hInv]; simp
  · norm_num [Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius]
  · rw [hF]; norm_num [Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius]

private theorem x_hermitian : PauliX.IsHermitian :=
  permMatrix_conjTranspose Bool.not_not
private theorem z_hermitian : PauliZ.IsHermitian := pauliZ_conjTranspose
private theorem x_square : PauliX * PauliX = 1 := by
  ext i j
  cases i <;> cases j <;>
    norm_num [PauliX, permMatrix, Matrix.mul_apply, Fintype.sum_bool, Matrix.one_apply]
private theorem xz_anticommute : PauliX * PauliZ = -(PauliZ * PauliX) := by
  ext i j
  cases i <;> cases j <;>
    norm_num [PauliX, permMatrix, PauliZ, Matrix.mul_apply, Fintype.sum_bool]

/-- Both signs of the identity occur on the generic scalar curve at d=0. -/
example : Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledStep PauliX PauliZ 0 0 1 1 = 1 ∧
    Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledStep PauliX PauliZ 0 0 (-1) 1 = -1 := by
  constructor <;> simp [Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledStep, Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.shiftedGenerator]

theorem negative_identity_norms :
    ‖Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledStep PauliX PauliZ 0 0 (-1) 1‖ = 1 ∧
    ‖(Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledStep PauliX PauliZ 0 0 (-1) 1)⁻¹‖ = 1 := by
  have h := (show G100 from exact_gram_bounds).1 Bool PauliX PauliZ (-1) 0 0
    x_hermitian z_hermitian x_square pauliZ_mul_self xz_anticommute (by norm_num)
  simpa [Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius] using h

private theorem radius_three_quarters : Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius (3 / 4) = 2 := by
  have hs : 1 + (3 / 4 : ℝ) ^ 2 = (5 / 4 : ℝ) ^ 2 := by norm_num
  unfold Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.sharpGramRadius
  rw [hs, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 4)]
  norm_num

/-- This uses the actual matrix inverse of a non-real nonnormal polynomial,
and proves equalities rather than only the previously available upper bounds. -/
theorem numeric_inverse_norm :
    ‖Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledStep PauliX PauliZ (3 / 4) (5 / 4) 0 1‖ = 2 ∧
    ‖(Qatlib.Concepts.TrotterFormula.LieStrang.AnticommutingPropagator.rescaledStep PauliX PauliZ (3 / 4) (5 / 4) 0 1)⁻¹‖ = 2 := by
  have h := (show G100 from exact_gram_bounds).1 Bool PauliX PauliZ 0 (5 / 4) (3 / 4)
    x_hermitian z_hermitian x_square pauliZ_mul_self xz_anticommute (by norm_num)
  simpa only [radius_three_quarters] using h
#print axioms negative_identity_norms
#print axioms numeric_inverse_norm

end Qatlib.Tests.LCHSExactGram
