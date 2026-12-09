import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic.Ring
/-!
# Real rescaling of Ritz detail coordinates

Replacing a detail frame `W` by `h • W` scales its coupling and Ritz lift by
`h`, its Schur complement by `h ^ 2`, and a given two-sided Schur inverse by
`(h ^ 2)⁻¹`. The resulting inverse correction is unchanged. This is an
algebraic coordinate bridge, not a spectral estimate or a circuit-cost claim.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.RitzQuantumAccess

open Matrix

/-- Real detail rescaling derives the new Schur inverse and preserves the actual
Ritz correction. Only the original Schur complement's two inverse equations
are assumed; no Hermitian or spectral assumptions are needed for this identity. -/
theorem ritz_real_rescaling
    {F C D : Type*} [Fintype F] [Fintype C] [Fintype D]
    [DecidableEq F] [DecidableEq C] [DecidableEq D]
    (A : Matrix F F ℂ) (P : Matrix F C ℂ) (W : Matrix F D ℂ)
    (B : Matrix C C ℂ) (T : Matrix D D ℂ) (h : ℝ) (hh : h ≠ 0)
    (hleft : (Wᴴ * A * W - (Pᴴ * A * W)ᴴ * B * (Pᴴ * A * W)) * T = 1)
    (hright : T * (Wᴴ * A * W - (Pᴴ * A * W)ᴴ * B * (Pᴴ * A * W)) = 1) :
    let E := Pᴴ * A * W
    let J := W - P * (B * E)
    let S := Wᴴ * A * W - Eᴴ * B * E
    let Eh := Pᴴ * A * (h • W)
    let Jh := h • W - P * (B * Eh)
    let Sh := (h • W)ᴴ * A * (h • W) - Ehᴴ * B * Eh
    let Th := (h ^ 2)⁻¹ • T
    Eh = h • E ∧ Jh = h • J ∧ Sh = h ^ 2 • S ∧
    Sh * Th = 1 ∧ Th * Sh = 1 ∧
    Jh * Th * Jhᴴ = J * T * Jᴴ := by
  have hE : Pᴴ * A * (h • W) = h • (Pᴴ * A * W) := by
    rw [Matrix.mul_smul]
  have hJ : h • W - P * (B * (Pᴴ * A * (h • W))) =
      h • (W - P * (B * (Pᴴ * A * W))) := by
    simp only [Matrix.mul_smul, smul_sub]
  have hS : (h • W)ᴴ * A * (h • W) -
      (Pᴴ * A * (h • W))ᴴ * B * (Pᴴ * A * (h • W)) =
      h ^ 2 • (Wᴴ * A * W - (Pᴴ * A * W)ᴴ * B * (Pᴴ * A * W)) := by
    simp only [Matrix.conjTranspose_smul, star_trivial, Matrix.mul_smul,
      Matrix.smul_mul, smul_smul, smul_sub, pow_two]
  have hh2 : h ^ 2 ≠ 0 := pow_ne_zero 2 hh
  have hscale : h * ((h ^ 2)⁻¹ * h) = 1 := by
    calc
      h * ((h ^ 2)⁻¹ * h) = (h * h) * (h ^ 2)⁻¹ := by ring
      _ = 1 := by rw [← pow_two, mul_inv_cancel₀ hh2]
  dsimp only
  refine ⟨hE, hJ, hS, ?_, ?_, ?_⟩
  · rw [hS]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hleft,
      inv_mul_cancel₀ hh2, one_smul]
  · rw [hS]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hright,
      mul_inv_cancel₀ hh2, one_smul]
  · rw [hJ]
    simp only [Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, hscale, one_smul]

end QuantumAlgorithmResearch.RitzQuantumAccess
