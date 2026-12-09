import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PoissonProjectorUniformLower
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum
open Qatlib.Concepts.ShadowModels.ShadowChannel

/-! Independent full original-projector contracts, not supplied-frame versions. -/
set_option autoImplicit false
set_option warningAsError true
namespace Tests.PoissonProjectorLowerRegression
open Matrix
open QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open scoped Classical

variable {d : ℕ} (Pi : Operator d) (hPi : IsOrthogonalProjector Pi)
  (h0 : Pi ≠ 0) (h1 : Pi ≠ 1)
  (alpha beta epsilon : ℝ) (ha : 0 < alpha) (hab : alpha < beta) (hb : beta < 1)
  (he : 0 < epsilon) (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (hv : Qatlib.Foundations.PureStateMath.Normalized v)
  (k : ℕ) (P : ObservedCircuit (Fin (d*k))) (hP : observedWellFormed P)
  (psi : Qatlib.Foundations.PureStateMath.QState (Fin (d*k))) (hpsi : Qatlib.Foundations.PureStateMath.Normalized psi)
  (decode : List (ℕ×ℕ) → ℝ)
  (hsuccess : ∀ U : Operator d, U ∈ Matrix.unitaryGroup (Fin d) ℂ →
    alpha ≤ poissonBlockAmplitude Pi v U → poissonBlockAmplitude Pi v U ≤ beta →
    (2/3:ℝ) ≤ observedEventMass (amplitudeOracleLift k U) P psi
      (fun t => decide (|decode t.outcomes-poissonBlockAmplitude Pi v U| ≤ epsilon)))

-- The rank belongs to the original Pi and auxiliary dimension is unconstrained.
example (rho : ℝ) (hr : 0 < rho) (hr1 : rho ≤ 1)
    (hsep : 2*epsilon ≤ (1-(alpha+beta)/2)*rho)
    (hwidth : 5*((1-(alpha+beta)/2)*rho) ≤ 2*(beta-alpha))
    (hsize : 384 ≤ ((d-Matrix.rank Pi:ℕ):ℝ)*rho^2) :
    (25:ℝ)/(1296*rho^2) ≤ observedQueryBudget P :=
  poisson_projector_query_lower Pi hPi h0 h1 alpha beta epsilon rho ha hab hb he hr hr1
    hsep hwidth hsize v hv k P hP psi hpsi decode hsuccess

-- No externally supplied rho, but the sharp bound retains its stated domain.
example (hew : epsilon ≤ (beta-alpha)/5)
    (hsize : 2400*(1-(alpha+beta)/2)^2/(beta-alpha)^2 ≤ ((d-Matrix.rank Pi:ℕ):ℝ)) :
    (25/1296:ℝ)*min ((1-(alpha+beta)/2)^2/(4*epsilon^2))
      (((d-Matrix.rank Pi:ℕ):ℝ)/384) ≤ observedQueryBudget P :=
  poisson_projector_min_lower Pi hPi h0 h1 alpha beta epsilon ha hab hb he hew hsize
    v hv k P hP psi hpsi decode hsuccess

-- All original dimensions, with no large-nullity or caller-supplied spectral frame.
example (hew : epsilon ≤ (beta-alpha)/8) :
    poissonRankOneLowerConstant alpha beta *
      min (((d-Matrix.rank Pi:ℕ):ℝ)+1) (1/epsilon^2) ≤ observedQueryBudget P :=
  poisson_projector_uniform_nullity_lower Pi hPi h0 h1 alpha beta epsilon
    ha hab hb he hew v hv k P hP psi hpsi decode hsuccess

#print axioms poisson_projector_query_lower
#print axioms poisson_projector_min_lower
#print axioms poisson_projector_uniform_nullity_lower
end Tests.PoissonProjectorLowerRegression
