module

public import QuantumAlgorithmResearch.TrotterDissipation.Model
public import Mathlib.LinearAlgebra.Center

@[expose] public section

/-!
# Rigidity of exact linear simulation of an invertible target

A fixed linear branch that maps every vector to the target ray can only use a
single scalar multiplier. A finite family therefore has one total scalar weight.
These statements do not require a nonzero space or a nonempty outcome family.
-/

namespace QuantumAlgorithmResearch.TrotterDissipation
open scoped BigOperators
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Exact preservation of all target rays forbids input-dependent rescaling. -/
theorem rayCorrect_iff_scalar (M : E ≃L[ℂ] E) (K : E →L[ℂ] E) :
    PreservesTargetRays M K ↔ ∃ c : ℂ, K = c • M.toContinuousLinearMap := by
  constructor
  · intro h
    let F : E →ₗ[ℂ] E := M.symm.toLinearEquiv.toLinearMap.comp K.toLinearMap
    have hF (x : E) : ∃ c : ℂ, F x = c • x := by
      obtain ⟨c, hc⟩ := h x
      refine ⟨c, ?_⟩
      change M.symm (K x) = c • x
      rw [hc, map_smul, M.symm_apply_apply]
    have hdep (x : E) : ¬ LinearIndependent ℂ ![x, F x] := by
      obtain ⟨c, hc⟩ := hF x
      intro hli
      have hz : (-c) • x + (1 : ℂ) • F x = 0 := by
        rw [hc]
        simp
      exact one_ne_zero ((LinearIndependent.pair_iff.mp hli) (-c) 1 hz).2
    obtain ⟨c, hc⟩ :=
      LinearMap.exists_eq_smul_id_of_forall_notLinearIndependent (f := F) hdep
    refine ⟨c, ?_⟩
    ext x
    change K x = c • M x
    have hx := congrArg (fun f : E →ₗ[ℂ] E => f x) hc
    change M.symm (K x) = c • x at hx
    calc
      K x = M (M.symm (K x)) := (M.apply_symm_apply (K x)).symm
      _ = M (c • x) := congrArg M hx
      _ = c • M x := map_smul M c x
  · rintro ⟨c, rfl⟩
    intro x
    exact ⟨c, rfl⟩

/-- All successful exact branches combine into a nonnegative global weight. -/
theorem branchMass_eq_weighted_target {J : Type*} [Fintype J]
    (M : E ≃L[ℂ] E) (K : J → E →L[ℂ] E)
    (hK : ∀ j, PreservesTargetRays M (K j)) :
    ∃ w : ℝ, 0 ≤ w ∧ ∀ x, branchMass K x = w * ‖M x‖ ^ 2 := by
  classical
  choose c hc using fun j => (rayCorrect_iff_scalar M (K j)).mp (hK j)
  refine ⟨∑ j, ‖c j‖ ^ 2, Finset.sum_nonneg (fun j _ => sq_nonneg ‖c j‖), ?_⟩
  intro x
  simp only [branchMass, hc, ContinuousLinearMap.smul_apply, norm_smul, mul_pow]
  rw [Finset.sum_mul]
  rfl

end QuantumAlgorithmResearch.TrotterDissipation
