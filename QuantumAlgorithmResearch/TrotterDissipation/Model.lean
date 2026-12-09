module

public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Analysis.Complex.Basic
public import Qatlib.Foundations.PureStateMath.MixedState

@[expose] public section

open Qatlib.Foundations.PureStateMath
/-!
# Exact projective simulation and its single-input success model

The input is one arbitrary unknown vector. A finite family of successful linear
branches preserves the target ray separately in every branch. Trace contraction
bounds their total Born mass. This model does not supply preparation inverses or
input reflections. For Hilbert spaces, the squared norms are the success
probabilities on unit inputs; the algebra also makes sense on normed spaces.
-/

namespace QuantumAlgorithmResearch.TrotterDissipation
open scoped BigOperators
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Exact ray correctness includes a zero-probability successful branch. -/
def PreservesTargetRays (M : E ≃L[ℂ] E) (K : E →L[ℂ] E) : Prop :=
  ∀ x, ∃ c : ℂ, K x = c • M x

/-- Total mass of the successful outcomes, before conditioning. -/
noncomputable def branchMass {J : Type*} [Fintype J]
    (K : J → E →L[ℂ] E) (x : E) : ℝ := ∑ j, ‖K j x‖ ^ 2

/-- Successful outcomes form a trace-nonincreasing operation on pure inputs. -/
def TraceContractive {J : Type*} [Fintype J] (K : J → E →L[ℂ] E) : Prop :=
  ∀ x, branchMass K x ≤ ‖x‖ ^ 2

/-- Homogeneous form of a worst-input success lower bound. -/
def UniformSuccess {J : Type*} [Fintype J] (K : J → E →L[ℂ] E) (p : ℝ) : Prop :=
  ∀ x, p * ‖x‖ ^ 2 ≤ branchMass K x

/-- Spectral condition number when `E` is a Hilbert space. -/
noncomputable def conditionNumber (M : E ≃L[ℂ] E) : ℝ :=
  ‖M.toContinuousLinearMap‖ * ‖M.symm.toContinuousLinearMap‖

/-- The canonical maximally rescaled single success operator. -/
noncomputable def optimalBranch (M : E ≃L[ℂ] E) : E →L[ℂ] E :=
  (‖M.toContinuousLinearMap‖⁻¹ : ℂ) • M.toContinuousLinearMap

end QuantumAlgorithmResearch.TrotterDissipation
