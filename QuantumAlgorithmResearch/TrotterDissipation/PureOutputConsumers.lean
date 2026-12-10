module

public import QuantumAlgorithmResearch.TrotterDissipation.PureOutput
public import QuantumAlgorithmResearch.TrotterDissipation.SuccessBound
public import QuantumAlgorithmResearch.TrotterDissipation.OptimalBranch

@[expose] public section

/-!
# Optimal success from the unread pure output

These consumers obtain branchwise correctness from the actual total output.
They keep the existing single unknown input and trace-contraction model;
no input-preparation inverse or efficient circuit synthesis is supplied.
-/

namespace QuantumAlgorithmResearch.TrotterDissipation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- G38 connects pure total-output correctness to the established optimal cap. -/
theorem pureOutput_success_le_conditionNumber [Nontrivial E]
    {J : Type*} [Fintype J] (M : E ≃L[ℂ] E)
    (K : J → E →L[ℂ] E) (p : ℝ)
    (hpure : HasPureSuccessOutput M K) (htrace : TraceContractive K)
    (hsuccess : UniformSuccess K p) : p ≤ (conditionNumber M)⁻¹ ^ 2 :=
  exact_success_le_conditionNumber M K p
    (rays_of_pureSuccessOutput M K hpure) htrace hsuccess

/-- The existing canonical branch has the correct unread pure output. -/
theorem optimalBranch_hasPureSuccessOutput [Nontrivial E] (M : E ≃L[ℂ] E) :
    HasPureSuccessOutput M (fun _ : Unit => optimalBranch M) :=
  pureSuccessOutput_of_rays M _ (fun _ => (optimalBranch_attains M).1)

/-- Exact attainable uniform success, with correctness stated only for total output. -/
theorem achievable_pure_uniform_success_iff [Nontrivial E]
    (M : E ≃L[ℂ] E) (p : ℝ) :
    (∃ K : E →L[ℂ] E, HasPureSuccessOutput M (fun _ : Unit => K) ∧
      TraceContractive (fun _ : Unit => K) ∧ UniformSuccess (fun _ : Unit => K) p) ↔
      p ≤ (conditionNumber M)⁻¹ ^ 2 := by
  constructor
  · rintro ⟨K, hpure, htrace, hsuccess⟩
    exact pureOutput_success_le_conditionNumber M (fun _ : Unit => K) p
      hpure htrace hsuccess
  · intro hp
    obtain ⟨_, htrace, hsuccess⟩ := optimalBranch_attains M
    refine ⟨optimalBranch M, optimalBranch_hasPureSuccessOutput M, htrace, ?_⟩
    intro x
    exact (mul_le_mul_of_nonneg_right hp (sq_nonneg ‖x‖)).trans (hsuccess x)

end QuantumAlgorithmResearch.TrotterDissipation
