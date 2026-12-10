import QuantumAlgorithmResearch.TrotterDissipation.Model
open Qatlib.Foundations.PureStateMath
namespace QuantumAlgorithmResearch.TrotterDissipation.Contracts
open QuantumAlgorithmResearch.TrotterDissipation
open scoped BigOperators
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

-- G1: no state-dependent rescaling of an invertible target by a fixed linear branch.
def G1 : Prop := ∀ (M : E ≃L[ℂ] E) (K : E →L[ℂ] E),
  PreservesTargetRays M K ↔ ∃ c : ℂ, K = c • M.toContinuousLinearMap

-- G2: exact finite-family reduction, including empty outcome sets.
def G2 : Prop := ∀ {J : Type*} [Fintype J] (M : E ≃L[ℂ] E)
    (K : J → E →L[ℂ] E), (∀ j, PreservesTargetRays M (K j)) →
    ∃ w : ℝ, 0 ≤ w ∧ ∀ x, branchMass K x = w * ‖M x‖ ^ 2

-- G3: optimal worst-input success cap for every exact successful family.
def G3 [Nontrivial E] : Prop := ∀ {J : Type*} [Fintype J]
    (M : E ≃L[ℂ] E) (K : J → E →L[ℂ] E) (p : ℝ),
    (∀ j, PreservesTargetRays M (K j)) → TraceContractive K →
    UniformSuccess K p → p ≤ (conditionNumber M)⁻¹ ^ 2

-- G4: the cap is attained in the abstract contraction/Kraus model.
-- This does not assert a free circuit synthesis for arbitrary matrices.
def G4 [Nontrivial E] : Prop := ∀ (M : E ≃L[ℂ] E),
  PreservesTargetRays M (optimalBranch M) ∧
  TraceContractive (fun _ : Unit => optimalBranch M) ∧
  UniformSuccess (fun _ : Unit => optimalBranch M) ((conditionNumber M)⁻¹ ^ 2)

-- G5: positive common attenuation cancels in the canonical success operator.
def G5 : Prop := ∀ (T : E →L[ℂ] E) (s : ℝ), 0 < s →
  (‖(s : ℂ) • T‖⁻¹ : ℂ) • ((s : ℂ) • T) =
    (‖T‖⁻¹ : ℂ) • T

end QuantumAlgorithmResearch.TrotterDissipation.Contracts
