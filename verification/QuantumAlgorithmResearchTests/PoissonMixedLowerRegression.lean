import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PoissonMixedLower
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum

/-! Independent full native-density endpoint; no input-purity hypothesis. -/
set_option autoImplicit false
set_option warningAsError true
namespace Qatlib.Tests.PoissonMixedLowerRegression
open Matrix
open QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open scoped Classical ComplexOrder

example {d : ℕ} (Pi : Operator d) (hPi : IsOrthogonalProjector Pi)
    (h0 : Pi ≠ 0) (h1 : Pi ≠ 1) (alpha beta epsilon : ℝ)
    (ha : 0 < alpha) (hab : alpha < beta) (hb : beta < 1)
    (he : 0 < epsilon) (hew : epsilon ≤ (beta-alpha)/8)
    (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (hv : Qatlib.Foundations.PureStateMath.Normalized v)
    (k : ℕ) (P : ObservedCircuit (Fin (d*k))) (hP : observedWellFormed P)
    (rho : Operator (d*k)) (hrho : IsDensityOperator rho)
    (decode : List (ℕ×ℕ) → ℝ)
    (hsuccess : ∀ U : Operator d, U ∈ Matrix.unitaryGroup (Fin d) ℂ →
      alpha ≤ poissonBlockAmplitude Pi v U → poissonBlockAmplitude Pi v U ≤ beta →
      (2/3:ℝ) ≤ mixedObservedEventMass (amplitudeOracleLift k U) P rho
        (fun _ rec => decide (|decode rec-poissonBlockAmplitude Pi v U| ≤ epsilon))) :
    poissonAllRankLowerConstant alpha beta * min (d:ℝ) (1/epsilon^2) ≤
      observedQueryBudget P :=
  poisson_mixed_uniform_query_lower Pi hPi h0 h1 alpha beta epsilon
    ha hab hb he hew v hv k P hP rho hrho decode hsuccess

#print axioms poisson_mixed_uniform_query_lower
end Qatlib.Tests.PoissonMixedLowerRegression
