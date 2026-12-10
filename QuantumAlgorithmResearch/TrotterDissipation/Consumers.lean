module

public import QuantumAlgorithmResearch.TrotterDissipation.SuccessBound
public import QuantumAlgorithmResearch.TrotterDissipation.OptimalBranch
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

/-!
# Exact achievable success and common exponential attenuation

These consumers quantify over actual linear successful branches. Their cost
model is one arbitrary unknown input, without an input preparation inverse.
No efficient dilation or simulation oracle is inferred from the existence of a
contractive branch.
-/

namespace QuantumAlgorithmResearch.TrotterDissipation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Complete characterization of attainable uniform success in the exact single-branch model.
The upper bound in `exact_success_le_conditionNumber` also allows any finite branch family. -/
theorem achievable_uniform_success_iff [Nontrivial E] (M : E ≃L[ℂ] E) (p : ℝ) :
    (∃ K : E →L[ℂ] E, PreservesTargetRays M K ∧
      TraceContractive (fun _ : Unit => K) ∧ UniformSuccess (fun _ : Unit => K) p) ↔
      p ≤ (conditionNumber M)⁻¹ ^ 2 := by
  constructor
  · rintro ⟨K, hray, htrace, hsuccess⟩
    exact exact_success_le_conditionNumber M (fun _ : Unit => K) p
      (fun _ => hray) htrace hsuccess
  · intro hp
    obtain ⟨hray, htrace, hsuccess⟩ := optimalBranch_attains M
    refine ⟨optimalBranch M, hray, htrace, ?_⟩
    intro x
    exact (mul_le_mul_of_nonneg_right hp (sq_nonneg ‖x‖)).trans (hsuccess x)

/-- A computable positive common exponential attenuation has no effect on the
canonical successful operator. This is not a statement about the unnormalized
survival probability or about the cost of constructing the unattenuated target. -/
theorem exponential_attenuation_cancels (T : E →L[ℂ] E) (γ t : ℝ) :
    (‖(Real.exp (-γ * t) : ℂ) • T‖⁻¹ : ℂ) •
        ((Real.exp (-γ * t) : ℂ) • T) = (‖T‖⁻¹ : ℂ) • T :=
  optimalBranch_positive_scale T (Real.exp (-γ * t)) (Real.exp_pos _)

end QuantumAlgorithmResearch.TrotterDissipation
