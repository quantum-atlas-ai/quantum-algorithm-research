module

public import QuantumAlgorithmResearch.TrotterDissipation.Model
public import Mathlib.Analysis.InnerProductSpace.LinearMap

@[expose] public section

/-!
# Unread successful output of a finite Kraus family

The rank-one operator acts as `z ↦ ⟪y, z⟫ • y`. Summing these actual
operators discards the success outcome. No branchwise ray assumption is
part of `HasPureSuccessOutput`; zero output has coefficient zero.
-/

namespace QuantumAlgorithmResearch.TrotterDissipation
open scoped BigOperators
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The unnormalized pure-state operator `|y⟩⟨y|`. -/
noncomputable def pureOutput (y : E) : E →L[ℂ] E :=
  (innerSL ℂ y).smulRight y

/-- Actual successful output after the finite outcome label is discarded. -/
noncomputable def successOutput {J : Type*} [Fintype J]
    (K : J → E →L[ℂ] E) (x : E) : E →L[ℂ] E :=
  ∑ j, pureOutput (K j x)

/-- Total output is supported on the target ray, with zero success allowed. -/
def HasPureSuccessOutput {J : Type*} [Fintype J]
    (M : E ≃L[ℂ] E) (K : J → E →L[ℂ] E) : Prop :=
  ∀ x, ∃ a : ℝ, 0 ≤ a ∧ successOutput K x = (a : ℂ) • pureOutput (M x)

end QuantumAlgorithmResearch.TrotterDissipation

/-! Unit-input definitions integrated verbatim from LCHS research head
55bce666822dae97300247279e222fb7863a07c1. The original all-input definitions
above are retained; their equivalence is proved in `PureOutput.lean`. -/

namespace QuantumAlgorithmResearch.TrotterDissipation

open scoped BigOperators

/-- The total successful output on every unit input is proportional to the
target rank-one operator. Zero successful output is permitted. -/
def TotalPureOutput {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {J : Type*} [Fintype J] (M : E ≃L[ℂ] E) (K : J → E →L[ℂ] E) : Prop :=
  ∀ x : E, ‖x‖ = 1 → ∃ r : ℂ,
    (∑ j, InnerProductSpace.rankOne ℂ (K j x) (K j x)) =
      r • InnerProductSpace.rankOne ℂ (M x) (M x)

/-- Complete total-output-to-branch rigidity and success-bound specification.
The first layer includes zero spaces and empty families. The second layer uses
the original trace-contraction and homogeneous uniform-success predicates. -/
def TotalPureOutputSpecification : Prop :=
  (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
      (J : Type) [Fintype J] (M : E ≃L[ℂ] E) (K : J → E →L[ℂ] E),
    TotalPureOutput M K →
    (∀ j, PreservesTargetRays M (K j)) ∧
    (∃ c : J → ℂ, ∀ j, K j = c j • M.toContinuousLinearMap) ∧
    (∃ w : ℝ, 0 ≤ w ∧ ∀ x, branchMass K x = w * ‖M x‖ ^ 2)) ∧
  (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Nontrivial E]
      (J : Type) [Fintype J] (M : E ≃L[ℂ] E) (K : J → E →L[ℂ] E) (p : ℝ),
    TotalPureOutput M K → TraceContractive K → UniformSuccess K p →
      p ≤ (conditionNumber M)⁻¹ ^ 2)

end QuantumAlgorithmResearch.TrotterDissipation
