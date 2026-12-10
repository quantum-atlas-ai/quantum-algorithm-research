module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

# Weighted grid residuals for a signed triangular terminal state

The Gaussian taper bounds the square of every residual in the first
three chaoses by its coefficient energy times the geometric volume.
A compact Itô response removes both grid observations on a cell while
also vanishing at the exact physical terminal point.
-/

namespace QuantumAlgorithmResearch.NsdeWiener

open scoped BigOperators

/-- The normalized product Hermite polynomials of total degree at most
two in three independent standard Gaussian coordinates. -/
@[expose] public noncomputable def threeGaussianQuadraticBasis (x y z : ℝ) : Fin 10 → ℝ :=
  ![1, x, y, z, (x ^ 2 - 1) / Real.sqrt 2, (y ^ 2 - 1) / Real.sqrt 2,
    (z ^ 2 - 1) / Real.sqrt 2, x * y, x * z, y * z]

/-- The Gaussian taper times the sum of squared normalized Hermite values
has a uniform upper bound, independent of the shifts of any integration region. -/
public theorem three_gaussian_quadratic_basis_weight_le (x y z : ℝ) :
    Real.exp (-((x ^ 2 + y ^ 2 + z ^ 2) / 2)) *
      (∑ j, threeGaussianQuadraticBasis x y z j ^ 2) ≤ 4 := by
  let energy := (x ^ 2 + y ^ 2 + z ^ 2) / 2
  have hEnergy : 0 ≤ energy := by
    dsimp only [energy]
    positivity
  have hSum :
      (∑ j, threeGaussianQuadraticBasis x y z j ^ 2) = 5 / 2 + 2 * energy ^ 2 := by
    simp [threeGaussianQuadraticBasis, Fin.sum_univ_succ, div_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), energy] <;> ring
  change Real.exp (-energy) * _ ≤ _
  rw [hSum, Real.exp_neg, inv_mul_eq_div]
  apply (div_le_iff₀ (Real.exp_pos energy)).2
  have hExp := Real.quadratic_le_exp_of_nonneg hEnergy
  linarith only [hExp, hEnergy]

/-- In a finite quadrature, quadratic Hermite residuals have weighted
second moment at most four times the selected volume and coefficient energy.
The weights contain the Gaussian taper and the nonnegative cell volumes. -/
public theorem three_gaussian_quadratic_weighted_sum_le
    {I : Type*} (region : Finset I) (volume x y z : I → ℝ)
    (coefficient : Fin 10 → ℝ) (totalVolume : ℝ)
    (hVolume : ∀ i ∈ region, 0 ≤ volume i)
    (hRegion : (∑ i ∈ region, volume i) ≤ totalVolume) :
    (∑ i ∈ region, volume i * Real.exp (-(((x i) ^ 2 + (y i) ^ 2 + (z i) ^ 2) / 2)) *
      (∑ j, coefficient j * threeGaussianQuadraticBasis (x i) (y i) (z i) j) ^ 2) ≤
      4 * totalVolume * ∑ j, coefficient j ^ 2 := by
  let energy := ∑ j, coefficient j ^ 2
  have hEnergy : 0 ≤ energy := Finset.sum_nonneg (fun j _ => sq_nonneg (coefficient j))
  have hLocal (i : I) (hi : i ∈ region) :
      volume i * Real.exp (-(((x i) ^ 2 + (y i) ^ 2 + (z i) ^ 2) / 2)) *
          (∑ j, coefficient j * threeGaussianQuadraticBasis (x i) (y i) (z i) j) ^ 2 ≤
        volume i * (4 * energy) := by
    have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ coefficient
      (threeGaussianQuadraticBasis (x i) (y i) (z i))
    have hTaper := three_gaussian_quadratic_basis_weight_le (x i) (y i) (z i)
    calc
      _ ≤ volume i * Real.exp (-(((x i) ^ 2 + (y i) ^ 2 + (z i) ^ 2) / 2)) *
          (energy * ∑ j, threeGaussianQuadraticBasis (x i) (y i) (z i) j ^ 2) :=
        mul_le_mul_of_nonneg_left hCS (mul_nonneg (hVolume i hi) (Real.exp_nonneg _))
      _ = (volume i * energy) *
          (Real.exp (-(((x i) ^ 2 + (y i) ^ 2 + (z i) ^ 2) / 2)) *
            ∑ j, threeGaussianQuadraticBasis (x i) (y i) (z i) j ^ 2) := by ring
      _ ≤ volume i * energy * 4 :=
        mul_le_mul_of_nonneg_left hTaper (mul_nonneg (hVolume i hi) hEnergy)
      _ = _ := by ring
  calc
    _ ≤ ∑ i ∈ region, volume i * (4 * energy) := Finset.sum_le_sum hLocal
    _ = (∑ i ∈ region, volume i) * (4 * energy) := (Finset.sum_mul ..).symm
    _ ≤ totalVolume * (4 * energy) :=
      mul_le_mul_of_nonneg_right hRegion (mul_nonneg (by norm_num) hEnergy)
    _ = _ := by ring

/-- The unit-cell profile of a compact Itô response that avoids the
observed increment, area, and physical terminal abscissa. -/
@[expose] public def gridHiddenResponse (u : ℝ) : ℝ :=
  -5 * u ^ 4 + 10 * u ^ 3 - 6 * u ^ 2 + u

/-- The derivative of the compact unit-cell Itô profile. -/
@[expose] public def gridHiddenSlope (u : ℝ) : ℝ :=
  -20 * u ^ 3 + 30 * u ^ 2 - 12 * u + 1

private theorem grid_integral_from_primitive {f F : ℝ → ℝ} (hf : Continuous f)
    (hF : ∀ x, HasDerivAt F (f x) x) :
    (∫ x in (0 : ℝ)..1, f x) = F 1 - F 0 :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF x) (hf.intervalIntegrable _ _)

private theorem hasDerivAt_gridHiddenResponse (u : ℝ) :
    HasDerivAt gridHiddenResponse (gridHiddenSlope u) u := by
  unfold gridHiddenResponse gridHiddenSlope
  convert ((((hasDerivAt_pow 4 u).const_mul (-5)).add
    ((hasDerivAt_pow 3 u).const_mul 10)).sub
      ((hasDerivAt_pow 2 u).const_mul 6)).add (hasDerivAt_id' u) using 1 <;> ring

/-- The compact response has zero endpoint values. Every derivative and
damping combination generating it has zero increment and area moments. -/
public theorem grid_hidden_response_input_moments (slopeScale damping : ℝ) :
    gridHiddenResponse 0 = 0 ∧ gridHiddenResponse 1 = 0 ∧
      (∫ u in (0 : ℝ)..1, slopeScale * gridHiddenSlope u + damping * gridHiddenResponse u) = 0 ∧
      (∫ u in (0 : ℝ)..1,
        u * (slopeScale * gridHiddenSlope u + damping * gridHiddenResponse u)) = 0 := by
  let primitive (u : ℝ) := -u ^ 5 + (5 / 2) * u ^ 4 - 2 * u ^ 3 + (1 / 2) * u ^ 2
  let weighted (u : ℝ) := -(5 / 6) * u ^ 6 + 2 * u ^ 5 - (3 / 2) * u ^ 4 + (1 / 3) * u ^ 3
  have hPrimitive (u : ℝ) : HasDerivAt primitive (gridHiddenResponse u) u := by
    dsimp only [primitive, gridHiddenResponse]
    convert ((((hasDerivAt_pow 5 u).neg.add ((hasDerivAt_pow 4 u).const_mul (5 / 2))).sub
      ((hasDerivAt_pow 3 u).const_mul 2)).add
      ((hasDerivAt_pow 2 u).const_mul (1 / 2))) using 1 <;> ring
  have hWeighted (u : ℝ) : HasDerivAt weighted (u * gridHiddenResponse u) u := by
    dsimp only [weighted, gridHiddenResponse]
    convert (((((hasDerivAt_pow 6 u).const_mul (-(5 / 6))).add
      ((hasDerivAt_pow 5 u).const_mul 2)).sub ((hasDerivAt_pow 4 u).const_mul (3 / 2))).add
      ((hasDerivAt_pow 3 u).const_mul (1 / 3))) using 1 <;> ring
  refine ⟨by norm_num [gridHiddenResponse], by norm_num [gridHiddenResponse], ?_, ?_⟩
  · have h := grid_integral_from_primitive
      (f := fun u => slopeScale * gridHiddenSlope u + damping * gridHiddenResponse u)
      (F := fun u => slopeScale * gridHiddenResponse u + damping * primitive u)
      (by unfold gridHiddenResponse gridHiddenSlope; fun_prop)
      (fun u => ((hasDerivAt_gridHiddenResponse u).const_mul slopeScale).add
        ((hPrimitive u).const_mul damping))
    exact h.trans (by norm_num [gridHiddenResponse, primitive])
  · have h := grid_integral_from_primitive
      (f := fun u => u * (slopeScale * gridHiddenSlope u + damping * gridHiddenResponse u))
      (F := fun u =>
        slopeScale * (u * gridHiddenResponse u - primitive u) + damping * weighted u)
      (by unfold gridHiddenResponse gridHiddenSlope; fun_prop)
      (fun u => by
        convert ((((hasDerivAt_id' u).mul (hasDerivAt_gridHiddenResponse u)).sub
          (hPrimitive u)).const_mul slopeScale).add
          ((hWeighted u).const_mul damping) using 1 <;> ring)
    exact h.trans (by norm_num [gridHiddenResponse, primitive, weighted])

/-- The response and its slope have exact energies on a unit cell. -/
public theorem grid_hidden_response_unit_energies :
    (∫ u in (0 : ℝ)..1, gridHiddenResponse u ^ 2) = 1 / 630 ∧
      (∫ u in (0 : ℝ)..1, gridHiddenSlope u ^ 2) = 1 / 7 := by
  constructor
  · have h := grid_integral_from_primitive
      (f := fun u => gridHiddenResponse u ^ 2)
      (F := fun u => (1 / 3) * u ^ 3 - 3 * u ^ 4 + (56 / 5) * u ^ 5 -
        (65 / 3) * u ^ 6 + (160 / 7) * u ^ 7 - (25 / 2) * u ^ 8 + (25 / 9) * u ^ 9)
      (by unfold gridHiddenResponse; fun_prop)
      (fun u => by
        unfold gridHiddenResponse
        convert (((((((hasDerivAt_pow 3 u).const_mul (1 / 3)).sub
          ((hasDerivAt_pow 4 u).const_mul 3)).add ((hasDerivAt_pow 5 u).const_mul (56 / 5))).sub
          ((hasDerivAt_pow 6 u).const_mul (65 / 3))).add
          ((hasDerivAt_pow 7 u).const_mul (160 / 7))).sub
          ((hasDerivAt_pow 8 u).const_mul (25 / 2))).add
          ((hasDerivAt_pow 9 u).const_mul (25 / 9)) using 1 <;> ring)
    exact h.trans (by norm_num)
  · have h := grid_integral_from_primitive
      (f := fun u => gridHiddenSlope u ^ 2)
      (F := fun u => u - 12 * u ^ 2 + 68 * u ^ 3 - 190 * u ^ 4 +
        276 * u ^ 5 - 200 * u ^ 6 + (400 / 7) * u ^ 7)
      (by unfold gridHiddenSlope; fun_prop)
      (fun u => by
        unfold gridHiddenSlope
        convert ((((((hasDerivAt_id' u).sub ((hasDerivAt_pow 2 u).const_mul 12)).add
          ((hasDerivAt_pow 3 u).const_mul 68)).sub ((hasDerivAt_pow 4 u).const_mul 190)).add
          ((hasDerivAt_pow 5 u).const_mul 276)).sub ((hasDerivAt_pow 6 u).const_mul 200)).add
          ((hasDerivAt_pow 7 u).const_mul (400 / 7)) using 1 <;> ring)
    exact h.trans (by norm_num)

end QuantumAlgorithmResearch.NsdeWiener
