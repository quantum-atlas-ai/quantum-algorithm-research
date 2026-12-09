import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PoissonCanonicalWorkspace
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PoissonRankOneTransport
import Qatlib.Concepts.AdversaryBounds.AdvDuality.ObservedQueryLeftFactor
import Qatlib.Foundations.PureStateMath.MixedState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.ShadowModels.ShadowChannel

/-! # A given rank-one target with arbitrary finite identity workspace

The supplied normalized vector u defines the original projector u*u†. Known
left multiplication changes the canonical target without changing the data
space or the ordinary oracle U tensor I. The estimator may begin in an
arbitrary entangled pure state. No basis or output correctness certificate is
required. General higher-rank projectors and mixed/seed models remain separate.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Qatlib Matrix
open scoped Classical

/-- Original rank-one amplitude lower bound, with an honest U tensor I oracle. -/
theorem poisson_rankOne_workspace_lower (n : ℕ) (hn : 0 < n)
    (alpha beta epsilon rho : ℝ) (ha : 0 < alpha) (hab : alpha < beta) (hb : beta < 1)
    (he : 0 < epsilon) (hr : 0 < rho) (hr1 : rho ≤ 1)
    (hsep : 2*epsilon ≤ (1-(alpha+beta)/2)*rho)
    (hwidth : 5*((1-(alpha+beta)/2)*rho) ≤ 2*(beta-alpha))
    (hsize : 384 ≤ (n:ℝ)*rho^2)
    (u v : Qatlib.Foundations.PureStateMath.QState (Fin (n+1))) (hu : Qatlib.Foundations.PureStateMath.Normalized u) (hv : Qatlib.Foundations.PureStateMath.Normalized v)
    (k : ℕ) (P : ObservedCircuit (Fin ((n+1)*k))) (hP : observedWellFormed P)
    (psi : Qatlib.Foundations.PureStateMath.QState (Fin ((n+1)*k))) (hpsi : Qatlib.Foundations.PureStateMath.Normalized psi)
    (decode : List (ℕ×ℕ) → ℝ)
    (hsuccess : ∀ U : Operator (n+1), U ∈ Matrix.unitaryGroup (Fin (n+1)) ℂ →
      alpha ≤ poissonRankOneAmplitude u v U → poissonRankOneAmplitude u v U ≤ beta →
      (2/3:ℝ) ≤ observedEventMass (amplitudeOracleLift k U) P psi
        (fun t => decide (|decode t.outcomes-poissonRankOneAmplitude u v U| ≤ epsilon))) :
    (25:ℝ)/(1296*rho^2) ≤ observedQueryBudget P := by
  let m := (alpha+beta)/2
  have hm0 : 0 ≤ m := by dsimp [m]; linarith
  have hm1 : m ≤ 1 := by dsimp [m]; linarith
  let L := poissonRankOneRotation n m u
  have hL := (poisson_rankOne_rotation n hn m hm0 hm1 u hu).1
  let R := observedQueryLeftFactor (amplitudeOracleLift k L) P
  have hR : observedWellFormed R := observedQueryLeftFactor_wellFormed _
    (amplitude_oracle_lift_unitary k L hL) P hP
  have h := poisson_canonical_workspace_lower n hn alpha beta epsilon rho
    ha hab hb he hr hr1 hsep hwidth hsize v hv k R hR psi hpsi decode (by
      intro U hU haU hbU
      have heq : poissonRankOneAmplitude u v (L*U) = poissonCanonicalAmplitude m v U :=
        poisson_rankOne_amplitude_transport n hn m hm0 hm1 u hu v U
      have hs := hsuccess (L*U) ((Matrix.unitaryGroup _ ℂ).mul_mem hL hU)
        (by rw [heq]; exact haU) (by rw [heq]; exact hbU)
      rw [heq] at hs
      dsimp only [R]
      rw [observedQueryLeftFactor_event (event := fun _ rec => decide
        (|decode rec-poissonCanonicalAmplitude m v U| ≤ epsilon)),
        ← poisson_amplitude_lift_mul]
      exact hs)
  simpa only [R, observedQueryLeftFactor_budget] using h

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
