module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Ring

/-!
# Two-leaf Schur elimination and stability of terminal readout

-/

namespace QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.GluedReadout

@[expose] public section

variable {X₁ X₂ Y : Type*}
variable [AddCommGroup X₁] [Module ℝ X₁]
variable [AddCommGroup X₂] [Module ℝ X₂]
variable [AddCommGroup Y] [Module ℝ Y]

/-- The Schur operator of one leaf. -/
def schurApply {X : Type*} [AddCommGroup X] [Module ℝ X]
    (A : X ≃ₗ[ℝ] X) (B : Y →ₗ[ℝ] X) (C : X →ₗ[ℝ] Y) (D : Y →ₗ[ℝ] Y)
    (y : Y) : Y :=
  D y - C (A.symm (B y))

/-- The terminal demand obtained by eliminating one leaf's interior. -/
def projectedInterior {X : Type*} [AddCommGroup X] [Module ℝ X]
    (A : X ≃ₗ[ℝ] X) (C : X →ₗ[ℝ] Y) (b : X) : Y :=
  C (A.symm b)

/-- Solving the glued blocks gives the same terminal equation as projecting both demands. -/
theorem terminal_equation
    (A₁ : X₁ ≃ₗ[ℝ] X₁) (B₁ : Y →ₗ[ℝ] X₁) (C₁ : X₁ →ₗ[ℝ] Y)
    (D₁ : Y →ₗ[ℝ] Y)
    (A₂ : X₂ ≃ₗ[ℝ] X₂) (B₂ : Y →ₗ[ℝ] X₂) (C₂ : X₂ →ₗ[ℝ] Y)
    (D₂ W : Y →ₗ[ℝ] Y)
    (b₁ x₁ : X₁) (b₂ x₂ : X₂) (q y : Y)
    (h₁ : A₁ x₁ + B₁ y = (2 : ℝ) • b₁)
    (h₂ : A₂ x₂ + B₂ y = (2 : ℝ) • b₂)
    (ht : (1 / 2 : ℝ) • (C₁ x₁ + D₁ y + (C₂ x₂ + D₂ y)) + W y = q) :
    (1 / 2 : ℝ) • (schurApply A₁ B₁ C₁ D₁ y + schurApply A₂ B₂ C₂ D₂ y) +
      W y = q - (projectedInterior A₁ C₁ b₁ + projectedInterior A₂ C₂ b₂) := by
  have hx₁ : x₁ = A₁.symm ((2 : ℝ) • b₁ - B₁ y) := by
    rw [← h₁, add_sub_cancel_right, LinearEquiv.symm_apply_apply]
  have hx₂ : x₂ = A₂.symm ((2 : ℝ) • b₂ - B₂ y) := by
    rw [← h₂, add_sub_cancel_right, LinearEquiv.symm_apply_apply]
  simp only [hx₁, hx₂, map_sub, map_smul] at ht
  unfold schurApply projectedInterior
  rw [← ht]
  module

section Readout

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Cancel the two Dirichlet energy norms in the cross-block perturbation estimate. -/
theorem projection_error {η u h e : ℝ} (hη : 0 ≤ η) (hη₁ : η < 1) (hu : 0 ≤ u)
    (he : 0 ≤ e) (hcoercive : (1 - η) * u ^ 2 ≤ u * Real.sqrt h)
    (hcross : e ≤ η * u * Real.sqrt e) :
    Real.sqrt e ≤ (η / (1 - η)) * Real.sqrt h := by
  have hp : 0 < 1 - η := by linarith
  have hbound : (1 - η) * u ≤ Real.sqrt h := by
    by_cases hzero : u = 0
    · simp [hzero]
    · have hu' : 0 < u := lt_of_le_of_ne hu (Ne.symm hzero)
      apply (mul_le_mul_iff_of_pos_right hu').mp
      calc
        (1 - η) * u * u = (1 - η) * u ^ 2 := by ring
        _ ≤ u * Real.sqrt h := hcoercive
        _ = Real.sqrt h * u := mul_comm _ _
  have he' : Real.sqrt e ≤ η * u := by
    by_cases hs : Real.sqrt e = 0
    · simpa [hs] using mul_nonneg hη hu
    · have hs' : 0 < Real.sqrt e := lt_of_le_of_ne (Real.sqrt_nonneg e) (Ne.symm hs)
      apply (mul_le_mul_iff_of_pos_right hs').mp
      calc
        Real.sqrt e * Real.sqrt e = e := by rw [← pow_two, Real.sq_sqrt he]
        _ ≤ η * u * Real.sqrt e := hcross
  calc
    Real.sqrt e ≤ η * u := he'
    _ ≤ (η / (1 - η)) * Real.sqrt h := by
      rw [div_mul_eq_mul_div₀, le_div_iff₀ hp]
      calc
        η * u * (1 - η) = η * ((1 - η) * u) := by ring
        _ ≤ η * Real.sqrt h := mul_le_mul_of_nonneg_left hbound hη

/-- An error in energy norm controls the relative error of the squared terminal norm. -/
theorem terminal_norm_square (x y : E) {r θ : ℝ}
    (hr : 0 ≤ r) (hθ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (hx : ‖x‖ ≤ r) (hxy : ‖y - x‖ ≤ θ * r) :
    |‖y‖ ^ 2 - ‖x‖ ^ 2| ≤ 3 * θ * r ^ 2 := by
  have hd : |‖y‖ - ‖x‖| ≤ θ * r := (abs_norm_sub_norm_le y x).trans hxy
  have hy : ‖y‖ ≤ (1 + θ) * r := by
    have hh := (abs_le.mp hd).2
    nlinarith
  have hsum : ‖y‖ + ‖x‖ ≤ 3 * r := by
    have hh := mul_le_mul_of_nonneg_right (show 1 + θ ≤ 2 by linarith) hr
    nlinarith
  calc
    |‖y‖ ^ 2 - ‖x‖ ^ 2| = |‖y‖ - ‖x‖| * (‖y‖ + ‖x‖) := by
      rw [show ‖y‖ ^ 2 - ‖x‖ ^ 2 = (‖y‖ - ‖x‖) * (‖y‖ + ‖x‖) by ring,
        abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    _ ≤ (θ * r) * (3 * r) :=
      mul_le_mul hd hsum (add_nonneg (norm_nonneg _) (norm_nonneg _)) (mul_nonneg hθ hr)
    _ = 3 * θ * r ^ 2 := by ring

end Readout
end
end QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.GluedReadout
