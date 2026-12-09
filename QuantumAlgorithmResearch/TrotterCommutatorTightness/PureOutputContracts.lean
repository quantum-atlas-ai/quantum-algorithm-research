import QuantumAlgorithmResearch.TrotterDissipation.PureOutputModel
/-! Frozen G38 bridge and its required existing-success-bound consumer.
The original G1–G5 contracts and model retain their existing meanings. -/
namespace QuantumAlgorithmResearch.TrotterDissipation.PureOutputContracts
open QuantumAlgorithmResearch.TrotterDissipation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Persistent G38: unread pure successful output forces every branch ray. -/
def G38 : Prop := ∀ {J : Type*} [Fintype J]
    (M : E ≃L[ℂ] E) (K : J → E →L[ℂ] E),
    HasPureSuccessOutput M K → ∀ j, PreservesTargetRays M (K j)

/-- Persistent G38 consumer: derive the optimal cap from total-output correctness. -/
def G38_success [Nontrivial E] : Prop := ∀ {J : Type*} [Fintype J]
    (M : E ≃L[ℂ] E) (K : J → E →L[ℂ] E) (p : ℝ),
    HasPureSuccessOutput M K → TraceContractive K → UniformSuccess K p →
      p ≤ (conditionNumber M)⁻¹ ^ 2

end QuantumAlgorithmResearch.TrotterDissipation.PureOutputContracts
