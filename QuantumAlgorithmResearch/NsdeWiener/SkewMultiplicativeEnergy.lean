module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!

# Itô energy cancellation for linear skew multiplicative noise

This module proves the pointwise generator and martingale coefficient
identities. The stochastic integration and the commuting gauge are
handled in the research argument.
-/

namespace QuantumAlgorithmResearch.NsdeWiener

open scoped BigOperators InnerProductSpace

/-- For the squared norm, half the square of each skew noise operator
cancels its quadratic variation. The remaining drift is exactly the
scalar damping if the nonlinear contribution is energy tangent, and
each stochastic energy coefficient vanishes. -/
public theorem skew_multiplicative_ito_energy
    {I E : Type*} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : I → E →ₗ[ℝ] E)
    (hK : ∀ i x y, ⟪x, K i y⟫_ℝ + ⟪K i x, y⟫_ℝ = 0)
    (a : ℝ) (z tangent : E) (hQ : ⟪z, tangent⟫_ℝ = 0) :
    (2 * ⟪z, (-a) • z + tangent + ∑ i, (1 / 2 : ℝ) • K i (K i z)⟫_ℝ +
      ∑ i, ‖K i z‖ ^ 2) = -2 * a * ‖z‖ ^ 2 ∧
      (∀ i, 2 * ⟪z, K i z⟫_ℝ = 0) := by
  have hSquare (i : I) : ⟪z, K i (K i z)⟫_ℝ = -‖K i z‖ ^ 2 := by
    have h := hK i z (K i z)
    rw [real_inner_self_eq_norm_sq] at h
    linarith only [h]
  have hCorrection :
      (∑ i, (1 / 2 : ℝ) * ⟪z, K i (K i z)⟫_ℝ) =
        (-(1 / 2 : ℝ)) * ∑ i, ‖K i z‖ ^ 2 := by
    calc
      _ = ∑ i, (-(1 / 2 : ℝ)) * ‖K i z‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hSquare]
        ring
      _ = _ := (Finset.mul_sum ..).symm
  constructor
  · simp only [inner_add_right, inner_sum, real_inner_smul_right, real_inner_self_eq_norm_sq,
      hQ, add_zero, hCorrection]
    ring
  · intro i
    have h := hK i z z
    rw [real_inner_comm z (K i z)] at h
    linarith only [h]

end QuantumAlgorithmResearch.NsdeWiener
