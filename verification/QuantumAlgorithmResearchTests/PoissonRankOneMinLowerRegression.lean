import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PoissonRankOneMinLower
import Qatlib.Foundations.PureStateMath.MixedState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.ShadowModels.ShadowChannel

/-! The final given-target workspace theorem has no caller-supplied rho. -/
set_option autoImplicit false
set_option warningAsError true
namespace Qatlib.Tests.PoissonRankOneMinLowerRegression
open QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open scoped Classical

example : ∀ (n : ℕ), 0 < n → ∀ (alpha beta epsilon : ℝ),
    0 < alpha → alpha < beta → beta < 1 → 0 < epsilon →
    epsilon ≤ (beta-alpha)/5 →
    2400*(1-(alpha+beta)/2)^2/(beta-alpha)^2 ≤ (n:ℝ) →
    ∀ (u v : Qatlib.Foundations.PureStateMath.QState (Fin (n+1))), Qatlib.Foundations.PureStateMath.Normalized u → Qatlib.Foundations.PureStateMath.Normalized v →
    ∀ (k : ℕ) (P : ObservedCircuit (Fin ((n+1)*k))), observedWellFormed P →
    ∀ (psi : Qatlib.Foundations.PureStateMath.QState (Fin ((n+1)*k))), Qatlib.Foundations.PureStateMath.Normalized psi →
    ∀ (decode : List (ℕ×ℕ) → ℝ),
    (∀ U : Operator (n+1), U ∈ Matrix.unitaryGroup (Fin (n+1)) ℂ →
      alpha ≤ poissonRankOneAmplitude u v U → poissonRankOneAmplitude u v U ≤ beta →
      (2/3:ℝ) ≤ observedEventMass (amplitudeOracleLift k U) P psi
        (fun t => decide (|decode t.outcomes-poissonRankOneAmplitude u v U| ≤ epsilon))) →
    (25/1296:ℝ)*min ((1-(alpha+beta)/2)^2/(4*epsilon^2)) ((n:ℝ)/384) ≤
      observedQueryBudget P := @poisson_rankOne_workspace_min_lower

#print axioms poisson_rankOne_workspace_min_lower
end Qatlib.Tests.PoissonRankOneMinLowerRegression
