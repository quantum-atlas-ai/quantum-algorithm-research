import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PoissonRankOneLower
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PoissonGapParameter
import Qatlib.Foundations.PureStateMath.MixedState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.ShadowModels.ShadowChannel

/-! # Eliminate the phase-gap parameter for given rank-one targets

This theorem selects rho itself and retains exact constants in the
small-error / sufficiently-large-data regime. The auxiliary dimension is
arbitrary and does not enter the lower bound. Remaining parameter regimes,
higher-rank targets and mixed/seed execution are not certified here.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Matrix
open scoped Classical

/-- A dimension/precision lower bound without a supplied phase-gap parameter. -/
theorem poisson_rankOne_workspace_min_lower (n : ℕ) (hn : 0 < n)
    (alpha beta epsilon : ℝ) (ha : 0 < alpha) (hab : alpha < beta) (hb : beta < 1)
    (he : 0 < epsilon) (hew : epsilon ≤ (beta-alpha)/5)
    (hnlarge : 2400*(1-(alpha+beta)/2)^2/(beta-alpha)^2 ≤ (n:ℝ))
    (u v : Qatlib.Foundations.PureStateMath.QState (Fin (n+1))) (hu : Qatlib.Foundations.PureStateMath.Normalized u) (hv : Qatlib.Foundations.PureStateMath.Normalized v)
    (k : ℕ) (P : ObservedCircuit (Fin ((n+1)*k))) (hP : observedWellFormed P)
    (psi : Qatlib.Foundations.PureStateMath.QState (Fin ((n+1)*k))) (hpsi : Qatlib.Foundations.PureStateMath.Normalized psi)
    (decode : List (ℕ×ℕ) → ℝ)
    (hsuccess : ∀ U : Operator (n+1), U ∈ Matrix.unitaryGroup (Fin (n+1)) ℂ →
      alpha ≤ poissonRankOneAmplitude u v U → poissonRankOneAmplitude u v U ≤ beta →
      (2/3:ℝ) ≤ observedEventMass (amplitudeOracleLift k U) P psi
        (fun t => decide (|decode t.outcomes-poissonRankOneAmplitude u v U| ≤ epsilon))) :
    (25/1296:ℝ)*min ((1-(alpha+beta)/2)^2/(4*epsilon^2)) ((n:ℝ)/384) ≤
      observedQueryBudget P := by
  let q := 1-(alpha+beta)/2
  let w := beta-alpha
  have hq : 0 < q := by dsimp [q]; linarith
  have hw : 0 < w := by dsimp [w]; linarith
  have hwq : w < 2*q := by dsimp [w,q]; linarith
  have hp := poisson_gap_parameter_valid n hn q w epsilon hq hw hwq he hew hnlarge
  let rho := poissonGapParameter n q epsilon
  have hr : 0 < rho := hp.1
  have hl := poisson_rankOne_workspace_lower n hn alpha beta epsilon rho
    ha hab hb he hr hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2
    u v hu hv k P hP psi hpsi decode hsuccess
  have hi := poisson_gap_parameter_inverse n hn q epsilon hq he
  calc
    _ = (25/1296:ℝ)*(1/rho^2) := by rw [hi]
    _ = (25:ℝ)/(1296*rho^2) := by ring
    _ ≤ observedQueryBudget P := hl

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
