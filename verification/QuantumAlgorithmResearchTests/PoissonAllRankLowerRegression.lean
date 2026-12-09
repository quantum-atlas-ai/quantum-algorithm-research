import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PoissonAllRankLower
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum
open Qatlib.Concepts.ShadowModels.ShadowChannel

/-! Full original all-rank contract. The rank, spectral frame, phase gap and
product-state hypothesis are not supplied to this endpoint. -/
set_option autoImplicit false
set_option warningAsError true
namespace Tests.PoissonAllRankLowerRegression
open Matrix
open QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open scoped Classical

example (alpha beta : ℝ) (ha : 0 < alpha) (hab : alpha < beta) (hb : beta < 1) :
    0 < poissonAllRankLowerConstant alpha beta :=
  poisson_allRank_constant_pos alpha beta ha hab hb

example {d : ℕ} (Pi : Operator d) (hPi : IsOrthogonalProjector Pi)
    (h0 : Pi ≠ 0) (h1 : Pi ≠ 1)
    (alpha beta epsilon : ℝ) (ha : 0 < alpha) (hab : alpha < beta) (hb : beta < 1)
    (he : 0 < epsilon) (hew : epsilon ≤ (beta-alpha)/8)
    (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (hv : Qatlib.Foundations.PureStateMath.Normalized v)
    (k : ℕ) (P : ObservedCircuit (Fin (d*k))) (hP : observedWellFormed P)
    (psi : Qatlib.Foundations.PureStateMath.QState (Fin (d*k))) (hpsi : Qatlib.Foundations.PureStateMath.Normalized psi)
    (decode : List (ℕ×ℕ) → ℝ)
    (hsuccess : ∀ U : Operator d, U ∈ Matrix.unitaryGroup (Fin d) ℂ →
      alpha ≤ poissonBlockAmplitude Pi v U → poissonBlockAmplitude Pi v U ≤ beta →
      (2/3:ℝ) ≤ observedEventMass (amplitudeOracleLift k U) P psi
        (fun t => decide (|decode t.outcomes-poissonBlockAmplitude Pi v U| ≤ epsilon))) :
    poissonAllRankLowerConstant alpha beta * min (d:ℝ) (1/epsilon^2) ≤
      observedQueryBudget P :=
  poisson_allRank_uniform_query_lower Pi hPi h0 h1 alpha beta epsilon ha hab hb
    he hew v hv k P hP psi hpsi decode hsuccess

-- Every legal fixed interior interval gives a nonzero lower-bound constant.
example : 0 < poissonAllRankLowerConstant (1/4) (3/4) :=
  poisson_allRank_constant_pos _ _ (by norm_num) (by norm_num) (by norm_num)

-- The definition includes the large-transformed-error branch, not only /rho².
example (alpha beta : ℝ) :
    poissonAllRankLowerConstant alpha beta ≤
      (Real.sqrt (1-alpha^2)-Real.sqrt (1-beta^2))^2 /
        (64*(beta/Real.sqrt (1-beta^2))^2) :=
  (min_le_right _ _).trans (min_le_right _ _)

#print axioms poisson_allRank_constant_pos
#print axioms poisson_allRank_uniform_query_lower
end Tests.PoissonAllRankLowerRegression
