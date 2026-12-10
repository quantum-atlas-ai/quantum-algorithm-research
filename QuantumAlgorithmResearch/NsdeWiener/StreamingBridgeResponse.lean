module

public import Mathlib.Analysis.InnerProductSpace.Orthonormal

import Mathlib.Tactic.Abel

/-!

# Shared observation correction for local Gaussian responses

A local filter can remove the coarse observation in its innovations
and state, with the same Gram matrix as projecting its final kernels.
-/

namespace QuantumAlgorithmResearch.NsdeWiener

open scoped BigOperators InnerProductSpace

/-- Remove the response along the finite coarse observations from
a Wiener kernel. Linearity permits the same correction on every
innovation of a deterministic state update. -/
public noncomputable def coarseObservationResidual
    {O E : Type*} [Fintype O] [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (observe : O → E) : E →ₗ[ℝ] E where
  toFun x := x - ∑ i, ⟪observe i, x⟫_ℝ • observe i
  map_add' x y := by
    simp only [inner_add_right, add_smul, Finset.sum_add_distrib]
    abel
  map_smul' c x := by
    simp only [real_inner_smul_right, mul_smul, RingHom.id_apply, smul_sub, Finset.smul_sum]

/-- With orthonormal coarse observation kernels, a single shared
subtraction removes their cross-Gram product from the raw response
Gram. The identity holds for distinct state and output readouts. -/
public theorem coarse_observation_residual_gram
    {O E : Type*} [Fintype O] [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (observe : O → E) (hObserve : Orthonormal ℝ observe) (x y : E) :
    ⟪coarseObservationResidual observe x, coarseObservationResidual observe y⟫_ℝ =
      ⟪x, y⟫_ℝ - ∑ i, ⟪observe i, x⟫_ℝ * ⟪observe i, y⟫_ℝ := by
  have hZero (i : O) : ⟪observe i, coarseObservationResidual observe y⟫_ℝ = 0 := by
    change ⟪observe i, y - ∑ j, ⟪observe j, y⟫_ℝ • observe j⟫_ℝ = 0
    rw [inner_sub_right, hObserve.inner_right_fintype (fun j => ⟪observe j, y⟫_ℝ) i, sub_self]
  calc
    _ = ⟪x, coarseObservationResidual observe y⟫_ℝ := by
      change ⟪x - (∑ i, ⟪observe i, x⟫_ℝ • observe i), coarseObservationResidual observe y⟫_ℝ =
        ⟪x, coarseObservationResidual observe y⟫_ℝ
      simp only [inner_sub_left, sum_inner, real_inner_smul_left, hZero, mul_zero,
        Finset.sum_const_zero, sub_zero]
    _ = _ := by
      change ⟪x, y - ∑ i, ⟪observe i, y⟫_ℝ • observe i⟫_ℝ = _
      rw [inner_sub_right]
      apply congrArg (fun s : ℝ => ⟪x, y⟫_ℝ - s)
      rw [inner_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [real_inner_smul_right, real_inner_comm (observe i) x, mul_comm]

/-- Removing the coarse observation from each incoming state
coordinate and the local innovation gives the same result as
correcting the entire outgoing row. -/
public theorem coarse_observation_residual_filter_row
    {O E D : Type*} [Fintype O] [Fintype D]
    [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (observe : O → E) (row : D → ℝ) (state : D → E) (innovation : E) :
    coarseObservationResidual observe ((∑ j, row j • state j) + innovation) =
      (∑ j, row j • coarseObservationResidual observe (state j)) +
        coarseObservationResidual observe innovation := by
  simp only [map_add, map_sum, map_smul]

end QuantumAlgorithmResearch.NsdeWiener
