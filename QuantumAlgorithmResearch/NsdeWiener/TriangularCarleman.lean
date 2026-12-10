module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

# Exact triangular Carleman projection and dissipativity

The constant, the first coordinate, its square, and the second coordinate
form a closed linear system for a triangular quadratic flow.
-/

namespace QuantumAlgorithmResearch.NsdeWiener

open Set

/-- Two scalar affine trajectories with the same initial value agree on the interval. -/
private theorem affine_coordinate_unique
    {left right a : ℝ} {f u v : ℝ → ℝ}
    (hu : ∀ t ∈ Icc left right, HasDerivWithinAt u (-a * u t + f t) (Icc left right) t)
    (hv : ∀ t ∈ Icc left right, HasDerivWithinAt v (-a * v t + f t) (Icc left right) t)
    (h₀ : u left = v left) : EqOn u v (Icc left right) := by
  have hderiv (t : ℝ) (ht : t ∈ Icc left right) :
      HasDerivWithinAt (fun s => u s - v s) (-a * (u t - v t)) (Icc left right) t := by
    convert (hu t ht).sub (hv t ht) using 1 <;> ring
  have hcontinuous : ContinuousOn (fun t => u t - v t) (Icc left right) :=
    fun t ht => (hderiv t ht).continuousWithinAt
  have hz : ∀ t ∈ Icc left right, u t - v t = 0 :=
    eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
      (K := |a|) hcontinuous
      (fun t ht => (hderiv t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ht))
      (sub_eq_zero.mpr h₀)
      (fun t _ => by
        change ‖-a * (u t - v t)‖ ≤ |a| * ‖u t - v t‖
        simp only [Real.norm_eq_abs, abs_mul, abs_neg, le_refl])
  exact fun t ht => sub_eq_zero.mp (hz t ht)

/-- The closed degree-two lift reproduces both original coordinates and the
quadratic coordinate throughout the interval. The one-sided endpoint formulation
also applies to each segment of a piecewise constant forcing. -/
public theorem triangular_carleman_exact
    {left right a b γ : ℝ} {f g x y u q v : ℝ → ℝ}
    (hx : ∀ t ∈ Icc left right, HasDerivWithinAt x (-a * x t + f t) (Icc left right) t)
    (hy : ∀ t ∈ Icc left right,
      HasDerivWithinAt y (-b * y t + γ * x t ^ 2 + g t) (Icc left right) t)
    (hu : ∀ t ∈ Icc left right, HasDerivWithinAt u (-a * u t + f t) (Icc left right) t)
    (hq : ∀ t ∈ Icc left right,
      HasDerivWithinAt q (-(2 * a) * q t + 2 * f t * u t) (Icc left right) t)
    (hv : ∀ t ∈ Icc left right,
      HasDerivWithinAt v (-b * v t + γ * q t + g t) (Icc left right) t)
    (hu₀ : u left = x left) (hq₀ : q left = x left ^ 2) (hv₀ : v left = y left) :
    ∀ t ∈ Icc left right, u t = x t ∧ q t = x t ^ 2 ∧ v t = y t := by
  have hux := affine_coordinate_unique hu hx hu₀
  have hsq (t : ℝ) (ht : t ∈ Icc left right) :
      HasDerivWithinAt (fun s => x s ^ 2) (-(2 * a) * x t ^ 2 + 2 * f t * u t)
        (Icc left right) t := by
    rw [hux ht]
    convert (hx t ht).fun_pow 2 using 1 <;> ring
  have hqx := affine_coordinate_unique hq hsq hq₀
  have hvy : EqOn v y (Icc left right) :=
    affine_coordinate_unique
      (a := b) (f := fun t => γ * q t + g t)
      (fun t ht => (hv t ht).congr_deriv (by simp only [add_assoc]))
      (fun t ht => by
        change HasDerivWithinAt y (-b * y t + (γ * q t + g t)) (Icc left right) t
        rw [hqx ht]
        exact (hy t ht).congr_deriv (by simp only [add_assoc])) hv₀
  exact fun t ht => ⟨hux ht, hqx ht, hvy ht⟩

/-- An off-diagonal bound controls the cross term by half that bound
 times the sum of the two squared coordinates. -/
private theorem cross_term_le {a M u v : ℝ} (hM : 0 ≤ M) (ha : |a| ≤ M) :
    a * u * v ≤ M * (u ^ 2 + v ^ 2) / 2 := by
  calc
    a * u * v ≤ |a * u * v| := le_abs_self _
    _ = |a| * (|u| * |v|) := by simp only [abs_mul, mul_assoc]
    _ ≤ M * (|u| * |v|) := mul_le_mul_of_nonneg_right ha (by positivity)
    _ ≤ M * ((u ^ 2 + v ^ 2) / 2) := by
      apply mul_le_mul_of_nonneg_left _ hM
      nlinarith [sq_nonneg (|u| - |v|), sq_abs u, sq_abs v]
    _ = M * (u ^ 2 + v ^ 2) / 2 := by ring

/-- Bounding the scaled edges of the triangular lift yields a dissipative
generator after a shift by twice the reciprocal horizon, including the constant coordinate. -/
public theorem triangular_carleman_shifted_dissipative
    {T a b f g γ B C : ℝ} (hT : 0 < T) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hB : 0 < B) (hC : 0 < C)
    (hf : T * |f| ≤ B) (hg : T * |g| ≤ C) (hγ : T * |γ| * B ^ 2 ≤ C)
    (u₀ u₁ u₂ u₃ : ℝ) :
    u₀ * (-(2 / T) * u₀) +
      u₁ * (f / B * u₀ - (a + 2 / T) * u₁) +
      u₂ * (2 * (f / B) * u₁ - (2 * a + 2 / T) * u₂) +
      u₃ * (g / C * u₀ + γ * B ^ 2 / C * u₂ - (b + 2 / T) * u₃) ≤ 0 := by
  have scale {c s : ℝ} (hs : 0 < s) (hc : T * |c| ≤ s) : |c / s| ≤ 1 / T := by
    rw [abs_div, abs_of_pos hs, div_le_div_iff₀ hs hT, one_mul, mul_comm |c| T]
    exact hc
  have hF := scale hB hf
  have hG := scale hC hg
  have hQ : |γ * B ^ 2 / C| ≤ 1 / T := by
    apply scale hC
    rw [abs_mul, abs_of_nonneg (sq_nonneg B), ← mul_assoc]
    exact hγ
  have h2F : |2 * (f / B)| ≤ 2 / T := by
    calc
      |2 * (f / B)| = 2 * |f / B| := by norm_num [abs_mul]
      _ ≤ 2 * (1 / T) := mul_le_mul_of_nonneg_left hF (by norm_num)
      _ = 2 / T := by ring
  have h₁ := cross_term_le (by positivity : 0 ≤ 1 / T) hF (u := u₀) (v := u₁)
  have h₂ := cross_term_le (by positivity : 0 ≤ 2 / T) h2F (u := u₁) (v := u₂)
  have h₃ := cross_term_le (by positivity : 0 ≤ 1 / T) hG (u := u₀) (v := u₃)
  have h₄ := cross_term_le (by positivity : 0 ≤ 1 / T) hQ (u := u₂) (v := u₃)
  have hshift₁ := mul_nonneg (by positivity : 0 ≤ T⁻¹) (sq_nonneg u₀)
  have hshift₂ := mul_nonneg (by positivity : 0 ≤ T⁻¹) (sq_nonneg u₁)
  have hshift₃ := mul_nonneg (by positivity : 0 ≤ T⁻¹) (sq_nonneg u₂)
  have hshift₄ := mul_nonneg (by positivity : 0 ≤ T⁻¹) (sq_nonneg u₃)
  simp only [div_eq_mul_inv] at h₁ h₂ h₃ h₄ ⊢
  linarith only [h₁, h₂, h₃, h₄, hshift₁, hshift₂, hshift₃, hshift₄,
    mul_nonneg ha (sq_nonneg u₁), mul_nonneg ha (sq_nonneg u₂),
    mul_nonneg hb (sq_nonneg u₃)]

/-- Integrating a quadratic coefficient of a linearly interpolated forcing
gives the exact coefficient of the cell-averaged triangular lift. -/
public theorem triangular_quadratic_cell_average (l r c₀ c₁ c₂ : ℝ) :
    (∫ u in (0 : ℝ)..1, c₀ + c₁ * (l + (r - l) * u) + c₂ * (l + (r - l) * u) ^ 2) =
      c₀ + c₁ * ((l + r) / 2) + c₂ * ((l ^ 2 + l * r + r ^ 2) / 3) := by
  let a := c₀ + c₁ * l + c₂ * l ^ 2
  let b := (c₁ + 2 * c₂ * l) * (r - l)
  let c := c₂ * (r - l) ^ 2
  let F (u : ℝ) := a * u + (b / 2 * u ^ 2 + c / 3 * u ^ 3)
  have hF (u : ℝ) (_ : u ∈ uIcc (0 : ℝ) 1) :
      HasDerivAt F (c₀ + c₁ * (l + (r - l) * u) + c₂ * (l + (r - l) * u) ^ 2) u := by
    have h₁ := (hasDerivAt_id' u).const_mul a
    have h₂ := (hasDerivAt_pow 2 u).const_mul (b / 2)
    have h₃ := (hasDerivAt_pow 3 u).const_mul (c / 3)
    apply (h₁.add (h₂.add h₃)).congr_deriv
    dsimp [a, b, c]
    norm_num
    ring
  have hContinuous : Continuous
      (fun u : ℝ => c₀ + c₁ * (l + (r - l) * u) + c₂ * (l + (r - l) * u) ^ 2) := by
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hContinuous.intervalIntegrable 0 1)]
  dsimp [F, a, b, c]
  ring

end QuantumAlgorithmResearch.NsdeWiener
