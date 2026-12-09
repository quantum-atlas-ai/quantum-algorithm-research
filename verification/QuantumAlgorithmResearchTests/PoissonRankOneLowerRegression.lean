import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PoissonRankOneLower
import Qatlib.Foundations.PureStateMath.MixedState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.ShadowModels.ShadowChannel

/-! Independent complete interface: original given rank-one target, arbitrary workspace. -/
set_option autoImplicit false
set_option warningAsError true
namespace Qatlib.Tests.PoissonRankOneLowerRegression
open QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open scoped Classical

example : ∀ (n : ℕ), 0 < n → ∀ (alpha beta epsilon rho : ℝ),
    0 < alpha → alpha < beta → beta < 1 → 0 < epsilon → 0 < rho → rho ≤ 1 →
    2*epsilon ≤ (1-(alpha+beta)/2)*rho →
    5*((1-(alpha+beta)/2)*rho) ≤ 2*(beta-alpha) → 384 ≤ (n:ℝ)*rho^2 →
    ∀ (u v : Qatlib.Foundations.PureStateMath.QState (Fin (n+1))), Qatlib.Foundations.PureStateMath.Normalized u → Qatlib.Foundations.PureStateMath.Normalized v →
    ∀ (k : ℕ) (P : ObservedCircuit (Fin ((n+1)*k))), observedWellFormed P →
    ∀ (psi : Qatlib.Foundations.PureStateMath.QState (Fin ((n+1)*k))), Qatlib.Foundations.PureStateMath.Normalized psi →
    ∀ (decode : List (ℕ×ℕ) → ℝ),
    (∀ U : Operator (n+1), U ∈ Matrix.unitaryGroup (Fin (n+1)) ℂ →
      alpha ≤ poissonRankOneAmplitude u v U → poissonRankOneAmplitude u v U ≤ beta →
      (2/3:ℝ) ≤ observedEventMass (amplitudeOracleLift k U) P psi
        (fun t => decide (|decode t.outcomes-poissonRankOneAmplitude u v U| ≤ epsilon))) →
    (25:ℝ)/(1296*rho^2) ≤ observedQueryBudget P := @poisson_rankOne_workspace_lower

-- Empty auxiliary space is allowed in the algebra but has no normalized input.
example (n : ℕ) (psi : Qatlib.Foundations.PureStateMath.QState (Fin ((n+1)*0))) : ¬ Qatlib.Foundations.PureStateMath.Normalized psi := by
  simp [Qatlib.Foundations.PureStateMath.Normalized]

#print axioms poisson_rankOne_workspace_lower
end Qatlib.Tests.PoissonRankOneLowerRegression
