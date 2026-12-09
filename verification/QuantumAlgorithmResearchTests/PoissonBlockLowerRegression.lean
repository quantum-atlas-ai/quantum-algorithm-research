import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PoissonBlockLower
import Qatlib.Foundations.PureStateMath.MixedState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.ShadowModels.ShadowChannel

/-! Independent complete contracts for the higher-rank execution consumer. -/
set_option autoImplicit false
set_option warningAsError true
namespace Tests.PoissonBlockLowerRegression
open Matrix
open QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open scoped Classical

example {d n k m : ℕ} (select : Fin d → Option (Fin n))
    (z : Fin m → ℂ) (w : Fin n → Fin m) :
    amplitudeOracleLift k (poissonSelectedPhase select z w) =
      poissonSelectedPhase (poissonLiftedSelector k select) z w :=
  poisson_selected_phase_workspace select z w

example {d n r : ℕ} (e : (Fin (n+1) ⊕ Fin r) ≃ Fin d) (hn : 0 < n)
    (alpha beta epsilon rho : ℝ) (ha : 0 < alpha) (hab : alpha < beta) (hb : beta < 1)
    (he : 0 < epsilon) (hr : 0 < rho) (hr1 : rho ≤ 1)
    (hsep : 2*epsilon ≤ (1-(alpha+beta)/2)*rho)
    (hwidth : 5*((1-(alpha+beta)/2)*rho) ≤ 2*(beta-alpha))
    (hsize : 384 ≤ (n:ℝ)*rho^2)
    (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (hv : Qatlib.Foundations.PureStateMath.Normalized v) (k : ℕ)
    (P : ObservedCircuit (Fin (d*k))) (hP : observedWellFormed P)
    (psi : Qatlib.Foundations.PureStateMath.QState (Fin (d*k))) (hpsi : Qatlib.Foundations.PureStateMath.Normalized psi)
    (decode : List (ℕ×ℕ) → ℝ)
    (hsuccess : ∀ U : Operator d, U ∈ Matrix.unitaryGroup (Fin d) ℂ →
      alpha ≤ poissonBlockAmplitude (poissonBlockGate e
        (poissonOffsetProjector n ((alpha+beta)/2))) v U →
      poissonBlockAmplitude (poissonBlockGate e
        (poissonOffsetProjector n ((alpha+beta)/2))) v U ≤ beta →
      (2/3:ℝ) ≤ observedEventMass (amplitudeOracleLift k U) P psi (fun t => decide
        (|decode t.outcomes-poissonBlockAmplitude (poissonBlockGate e
          (poissonOffsetProjector n ((alpha+beta)/2))) v U| ≤ epsilon))) :
    (25:ℝ)/(1296*rho^2) ≤ observedQueryBudget P :=
  poisson_block_workspace_lower e hn alpha beta epsilon rho ha hab hb he hr hr1
    hsep hwidth hsize v hv k P hP psi hpsi decode hsuccess

-- The generic selector law also includes an empty auxiliary space.
example {d n m : ℕ} (select : Fin d → Option (Fin n))
    (z : Fin m → ℂ) (w : Fin n → Fin m) :
    amplitudeOracleLift 0 (poissonSelectedPhase select z w) =
      poissonSelectedPhase (poissonLiftedSelector 0 select) z w :=
  poisson_selected_phase_workspace select z w

#print axioms poisson_selected_phase_workspace
#print axioms poisson_block_workspace_lower
end Tests.PoissonBlockLowerRegression
