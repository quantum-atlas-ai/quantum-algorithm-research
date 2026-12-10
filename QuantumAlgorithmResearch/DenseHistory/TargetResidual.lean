import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Complex.Basic
import Qatlib.Foundations.PureStateMath.MixedState
open Qatlib.Foundations.PureStateMath
/-! Target-sensitive residual control in a fixed normed representation.
The inverse and target norm must still be bounded by the actual history system. -/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A left inverse transports the residual to the actual target error. -/
theorem target_residual_identity
    (M R : E →L[ℂ] E) (ell : E →L[ℂ] ℂ)
    (hleft : R.comp M = ContinuousLinearMap.id ℂ E)
    (b y z : E) (hy : M y = b) :
    ell (y - z) = (ell.comp R) (b - M z) := by
  have hinv (x : E) : R (M x) = x := by
    have h := congrArg (fun f : E →L[ℂ] E => f x) hleft
    simpa using h
  simp only [ContinuousLinearMap.comp_apply, map_sub, ← hy, hinv]

/-- The target norm can be smaller than the full inverse norm, but is not free. -/
theorem target_residual_bound
    (M R : E →L[ℂ] E) (ell : E →L[ℂ] ℂ)
    (hleft : R.comp M = ContinuousLinearMap.id ℂ E)
    (b y z : E) (hy : M y = b) :
    ‖ell (y - z)‖ ≤ ‖ell.comp R‖ * ‖b - M z‖ := by
  rw [target_residual_identity M R ell hleft b y z hy]
  exact (ell.comp R).le_opNorm _

end QuantumAlgorithmResearch.DenseHistory
