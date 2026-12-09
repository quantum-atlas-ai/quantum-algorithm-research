module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import QuantumAlgorithmResearch.GibbsParentHamiltonian.SechFourier

@[expose] public section

/-!
# Paired shifted sech bounds: the scalar layer of the damped comparison

This file formalizes the decisive scalar factor of the pointwise density
comparison in
the research draft of the source repository.
For all real `x y`, the symmetrized pair of shifted hyperbolic secants
satisfies the exact rational identity

`cosh x * ((1/cosh (x-y)) + (1/cosh (x+y))) / 2
    = cosh y * cosh x ^ 2 / (cosh x ^ 2 + sinh y ^ 2)`

together with positivity, the exact value `1 / cosh y` at `x = 0`, and the
sandwich `1 / cosh y ≤ … ≤ cosh y`. Transported through the physical
mass-`1/2` time density `sechTimeDensity β t = 1 / (β * cosh (2π t / β))`
via `x = 2π t / β` and `y = 2π s / β` for `β > 0`, this bounds the
symmetrized shifted density pair by `sechTimeDensity β t` times
`1 / cosh (2π s / β)` and `cosh (2π s / β)`.

Only this scalar / physical-density layer is proved here. The Gaussian
convolution density comparison and the integrated full-space parent
matrix comparison of the draft are NOT claimed in this file.
-/

open QuantumAlgorithmResearch.GibbsParentHamiltonian

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

section ScalarPair

/-- Exact product identity: the cosh values at the two shifted points
multiply to `cosh x ^ 2 + sinh y ^ 2`. -/
theorem cosh_sub_mul_cosh_add (x y : ℝ) :
    Real.cosh (x - y) * Real.cosh (x + y)
      = Real.cosh x ^ 2 + Real.sinh y ^ 2 := by
  have hx := Real.cosh_sq x
  have hy := Real.cosh_sq y
  have hy' := Real.sinh_sq y
  rw [Real.cosh_sub, Real.cosh_add]
  nlinarith [hx, hy, hy']

/-- Paired identity for the symmetrized shifted hyperbolic secants:
the average of `sech (x - y)` and `sech (x + y)`, weighted by `cosh x`,
is the exact rational function `cosh y * cosh x ^ 2 / (cosh x ^ 2 + sinh y ^ 2)`.
This is the scalar ratio `R (a, b)` of the damped-source comparison draft. -/
theorem sechPair_eq (x y : ℝ) :
    Real.cosh x * ((1 / Real.cosh (x - y)) + 1 / Real.cosh (x + y)) / 2
      = Real.cosh y * Real.cosh x ^ 2 / (Real.cosh x ^ 2 + Real.sinh y ^ 2) := by
  have h1 : Real.cosh (x - y) ≠ 0 := ne_of_gt (Real.cosh_pos _)
  have h2 : Real.cosh (x + y) ≠ 0 := ne_of_gt (Real.cosh_pos _)
  have hsum : Real.cosh (x - y) + Real.cosh (x + y)
      = 2 * Real.cosh x * Real.cosh y := by
    rw [Real.cosh_sub, Real.cosh_add]; ring
  have hprod := cosh_sub_mul_cosh_add x y
  rw [div_add_div _ _ h1 h2, one_mul, mul_one, add_comm, hsum, hprod]
  field_simp

/-- Positivity of the paired ratio: the symmetrized shifted sech pair,
weighted by `cosh x`, is strictly positive for all real `x y`. -/
theorem sechPair_pos (x y : ℝ) :
    0 < Real.cosh x * ((1 / Real.cosh (x - y)) + 1 / Real.cosh (x + y)) / 2 := by
  rw [sechPair_eq]; positivity

/-- Exact value at `x = 0`: the weighted symmetrized pair of shifts by `± y`
equals the unshifted hyperbolic secant `1 / cosh y`. -/
theorem sechPair_eq_sech_at_zero (y : ℝ) :
    Real.cosh 0 * ((1 / Real.cosh (0 - y)) + 1 / Real.cosh (0 + y)) / 2
      = 1 / Real.cosh y := by
  have h0 : Real.cosh 0 = 1 := by simp
  have hn : Real.cosh (0 - y) = Real.cosh y := by
    rw [zero_sub, Real.cosh_neg]
  rw [h0, hn, zero_add]
  field_simp
  ring

/-- Lower bound of the paired sandwich: the weighted symmetrized shifted
sech pair is at least `1 / cosh y`. -/
theorem sech_le_sechPair (x y : ℝ) :
    1 / Real.cosh y
      ≤ Real.cosh x * ((1 / Real.cosh (x - y)) + 1 / Real.cosh (x + y)) / 2 := by
  rw [sechPair_eq]
  have hcy : 0 < Real.cosh y := Real.cosh_pos y
  have hcx : 0 < Real.cosh x := Real.cosh_pos x
  have hden : 0 < Real.cosh x ^ 2 + Real.sinh y ^ 2 := by positivity
  have hx := Real.cosh_sq x
  have hy := Real.cosh_sq y
  have hone : (1 : ℝ) ≤ Real.cosh x ^ 2 := by
    have := Real.one_le_cosh x
    nlinarith [this, sq_nonneg (Real.cosh x)]
  have hsq : Real.sinh y ^ 2 ≤ Real.cosh x ^ 2 * Real.sinh y ^ 2 := by
    nlinarith [hone, sq_nonneg (Real.sinh y)]
  field_simp
  nlinarith [hone, hx, hy, hsq, sq_nonneg (Real.sinh y), sq_nonneg (Real.cosh x),
    sq_nonneg (Real.sinh x), sq_nonneg (Real.cosh y)]

/-- Upper bound of the paired sandwich: the weighted symmetrized shifted
sech pair is at most `cosh y`. -/
theorem sechPair_le_cosh (x y : ℝ) :
    Real.cosh x * ((1 / Real.cosh (x - y)) + 1 / Real.cosh (x + y)) / 2
      ≤ Real.cosh y := by
  rw [sechPair_eq]
  have hcy : 0 < Real.cosh y := Real.cosh_pos y
  have hcx : 0 < Real.cosh x := Real.cosh_pos x
  have hden : 0 < Real.cosh x ^ 2 + Real.sinh y ^ 2 := by positivity
  field_simp
  nlinarith [sq_nonneg (Real.sinh y)]

end ScalarPair

section TimeDensity

/-!
The physical mass-`1/2` time density `sechTimeDensity β t` of the damped
source is transported through `x = 2π t / β` and `y = 2π s / β`. The
symmetrized shifted pair at `t ± s`, divided by the centered density at `t`,
is exactly the paired ratio above, so the scalar sandwich bounds the pair
between `sechTimeDensity β t / cosh (2π s / β)` and
`sechTimeDensity β t * cosh (2π s / β)`. All statements use the original
physical density with mass `1/2`; by homogeneity the doubled probability
density `2 * sechTimeDensity β` satisfies the same bounds.
-/

variable {β : ℝ}

/-- Paired identity for the physical time density: the average of the two
`± s`-shifted densities equals the centered density times the exact paired
ratio `R = cosh y * cosh x ^ 2 / (cosh x ^ 2 + sinh y ^ 2)` with
`x = 2π t / β` and `y = 2π s / β`. -/
theorem sechTimeDensity_pair_eq (hβ : 0 < β) (t s : ℝ) :
    (sechTimeDensity β (t - s) + sechTimeDensity β (t + s)) / 2
      = sechTimeDensity β t * (Real.cosh (2 * Real.pi * s / β)
          * Real.cosh (2 * Real.pi * t / β) ^ 2
            / (Real.cosh (2 * Real.pi * t / β) ^ 2
                + Real.sinh (2 * Real.pi * s / β) ^ 2)) := by
  have hxy : (2 : ℝ) * Real.pi * (t - s) / β
      = 2 * Real.pi * t / β - 2 * Real.pi * s / β := by ring
  have hxy' : (2 : ℝ) * Real.pi * (t + s) / β
      = 2 * Real.pi * t / β + 2 * Real.pi * s / β := by ring
  unfold sechTimeDensity
  rw [hxy, hxy']
  rw [← sechPair_eq (2 * Real.pi * t / β) (2 * Real.pi * s / β)]
  field_simp

/-- Positivity of the shifted physical density pair. -/
theorem sechTimeDensity_pair_pos (hβ : 0 < β) (t s : ℝ) :
    0 < (sechTimeDensity β (t - s) + sechTimeDensity β (t + s)) / 2 := by
  rw [sechTimeDensity_pair_eq hβ t s]
  exact mul_pos (sechTimeDensity_pos hβ t) (by positivity)

/-- At `s = 0` the symmetrized pair collapses to the unshifted density. -/
theorem sechTimeDensity_pair_eq_at_zero (t : ℝ) :
    (sechTimeDensity β (t - 0) + sechTimeDensity β (t + 0)) / 2
      = sechTimeDensity β t := by
  simp only [sub_zero, add_zero]
  ring

/-- Lower bound of the shifted physical density sandwich. -/
theorem sech_le_sechTimeDensity_pair (hβ : 0 < β) (t s : ℝ) :
    sechTimeDensity β t * (1 / Real.cosh (2 * Real.pi * s / β))
      ≤ (sechTimeDensity β (t - s) + sechTimeDensity β (t + s)) / 2 := by
  rw [sechTimeDensity_pair_eq hβ t s]
  have hscalar : 1 / Real.cosh (2 * Real.pi * s / β)
      ≤ Real.cosh (2 * Real.pi * s / β) * Real.cosh (2 * Real.pi * t / β) ^ 2
        / (Real.cosh (2 * Real.pi * t / β) ^ 2
            + Real.sinh (2 * Real.pi * s / β) ^ 2) := by
    rw [← sechPair_eq]
    exact sech_le_sechPair (2 * Real.pi * t / β) (2 * Real.pi * s / β)
  exact mul_le_mul_of_nonneg_left hscalar
    (le_of_lt (sechTimeDensity_pos hβ t))

/-- Upper bound of the shifted physical density sandwich. -/
theorem sechTimeDensity_pair_le (hβ : 0 < β) (t s : ℝ) :
    (sechTimeDensity β (t - s) + sechTimeDensity β (t + s)) / 2
      ≤ sechTimeDensity β t * Real.cosh (2 * Real.pi * s / β) := by
  rw [sechTimeDensity_pair_eq hβ t s]
  have hscalar : Real.cosh (2 * Real.pi * s / β) * Real.cosh (2 * Real.pi * t / β) ^ 2
        / (Real.cosh (2 * Real.pi * t / β) ^ 2
            + Real.sinh (2 * Real.pi * s / β) ^ 2)
      ≤ Real.cosh (2 * Real.pi * s / β) := by
    rw [← sechPair_eq]
    exact sechPair_le_cosh (2 * Real.pi * t / β) (2 * Real.pi * s / β)
  exact mul_le_mul_of_nonneg_left hscalar
    (le_of_lt (sechTimeDensity_pos hβ t))

end TimeDensity

end QuantumAlgorithmResearch.GibbsParentHamiltonian
