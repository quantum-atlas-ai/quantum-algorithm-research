import QuantumAlgorithmResearch.CouplingCPCharacterization.DyadicTargetFrame
import Qatlib.Foundations.PureStateMath.Qubit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath

/-! # Real two-coefficient target matrices, with their actual physical lift -/
namespace QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
set_option autoImplicit false
set_option maxHeartbeats 2000000
open Matrix
open scoped Classical

noncomputable def realRotation (a b : ℝ) : Matrix Bool Bool ℂ :=
  (a : ℂ) • 1 + (b : ℂ) • (PauliX * PauliZ)

theorem realRotation_mul (a b c d : ℝ) :
    realRotation a b * realRotation c d = realRotation (a * c - b * d) (a * d + b * c) := by
  ext i j
  cases i <;> cases j <;>
    simp [realRotation, Matrix.mul_apply, PauliX, PauliZ, permMatrix] <;> ring

theorem realRotation_star (a b : ℝ) : (realRotation a b)ᴴ = realRotation a (-b) := by
  ext i j
  cases i <;> cases j <;>
    simp [realRotation, Matrix.mul_apply, Matrix.conjTranspose_apply, PauliX, PauliZ, permMatrix]

theorem realRotation_add (a b c d : ℝ) :
    realRotation a b + realRotation c d = realRotation (a + c) (b + d) := by
  simp only [realRotation, Complex.ofReal_add, add_smul]
  abel

theorem realRotation_smul (r a b : ℝ) :
    (r : ℂ) • realRotation a b = realRotation (r * a) (r * b) := by
  simp only [realRotation, Complex.ofReal_mul, smul_add, smul_smul]

theorem realRotation_scalar (r : ℝ) : realRotation r 0 = (r : ℂ) • 1 := by
  simp [realRotation]

theorem realRotation_unitary (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    realRotation c s ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, realRotation_star,
    realRotation_mul]
  have h₁ : c * c - -s * s = 1 := by nlinarith
  have h₂ : c * s + -s * c = 0 := by ring
  rw [h₁, h₂, realRotation_scalar, Complex.ofReal_one, one_smul]

noncomputable def blockRealPart (q e₀ e₁ : ℕ) : ℝ :=
  ((e₀ : ℝ) - ((e₁ - e₀ : ℕ) : ℝ)) / ((2 ^ q : ℕ) : ℝ)

noncomputable def blockImagPart (q e₁ e₂ : ℕ) : ℝ :=
  ((((e₂ - e₁ : ℕ) : ℝ) - ((2 ^ q - e₂ : ℕ) : ℝ)) / ((2 ^ q : ℕ) : ℝ))

theorem blockTargetMatrix_real (q e₀ e₁ e₂ : ℕ) :
    blockTargetMatrix q e₀ e₁ e₂ =
      realRotation (blockRealPart q e₀ e₁) (blockImagPart q e₁ e₂) := by
  simp [blockTargetMatrix, realRotation, blockRealPart, blockImagPart]

end QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
