import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PoissonRankOneUniformLower
import Qatlib.Foundations.PureStateMath.MixedState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.ShadowModels.ShadowChannel

/-! Independent uniform lower contract: no large-n or caller-rho premise. -/
set_option autoImplicit false
set_option warningAsError true
namespace Qatlib.Tests.PoissonRankOneUniformLowerRegression
open QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open scoped Classical

example : ∀ (alpha beta : ℝ), 0 < alpha → alpha < beta → beta < 1 →
    0 < poissonRankOneLowerConstant alpha beta := @poisson_rankOne_lower_constant_pos

example : ∀ (n : ℕ), 0 < n → ∀ (alpha beta epsilon : ℝ),
    0 < alpha → alpha < beta → beta < 1 → 0 < epsilon →
    epsilon ≤ (beta-alpha)/8 →
    ∀ (u v : Qatlib.Foundations.PureStateMath.QState (Fin (n+1))), Qatlib.Foundations.PureStateMath.Normalized u → Qatlib.Foundations.PureStateMath.Normalized v →
    ∀ (k : ℕ) (P : ObservedCircuit (Fin ((n+1)*k))), observedWellFormed P →
    ∀ (psi : Qatlib.Foundations.PureStateMath.QState (Fin ((n+1)*k))), Qatlib.Foundations.PureStateMath.Normalized psi →
    ∀ (decode : List (ℕ×ℕ) → ℝ),
    (∀ U : Operator (n+1), U ∈ Matrix.unitaryGroup (Fin (n+1)) ℂ →
      alpha ≤ poissonRankOneAmplitude u v U → poissonRankOneAmplitude u v U ≤ beta →
      (2/3:ℝ) ≤ observedEventMass (amplitudeOracleLift k U) P psi
        (fun t => decide (|decode t.outcomes-poissonRankOneAmplitude u v U| ≤ epsilon))) →
    poissonRankOneLowerConstant alpha beta * min (n+1:ℝ) (1/epsilon^2) ≤
      observedQueryBudget P := @poisson_rankOne_uniform_query_lower

example : poissonRankOneLowerConstant (1/4) (3/4) = (25/995328:ℝ) := by
  norm_num [poissonRankOneLowerConstant]

-- Both branches of the uniform constant are positive independently of data size.
example : 0 < poissonRankOneLowerConstant (1/3) (2/3) :=
  poisson_rankOne_lower_constant_pos _ _ (by norm_num) (by norm_num) (by norm_num)

#print axioms poisson_rankOne_lower_constant_pos
#print axioms poisson_rankOne_uniform_query_lower
end Qatlib.Tests.PoissonRankOneUniformLowerRegression
