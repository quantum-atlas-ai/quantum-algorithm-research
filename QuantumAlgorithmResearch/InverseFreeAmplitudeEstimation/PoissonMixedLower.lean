import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PoissonAllRankLower
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.AmplitudePurificationWorkspace
import Qatlib.Concepts.AdversaryBounds.AdvDuality.DensityPurification
import Qatlib.Concepts.AdversaryBounds.AdvDuality.ObservedPurification
import Qatlib.Concepts.AdversaryBounds.AdvDuality.ObservedRelabel
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! # Original all-rank lower bound for native mixed-state execution

The initial density matrix is purified by an actual existence theorem and the
entire original mixed record is recovered by partial trace. The auxiliary
reference is regrouped into the identity workspace, so the oracle and query
budget are unchanged. No componentwise success or input-purity certificate is
assumed. This does not compile arbitrary channels or unbounded stopping.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Qatlib Matrix
open scoped Classical ComplexOrder

/-- The same original finite program and mixed input serve every promised U. -/
theorem poisson_mixed_uniform_query_lower {d : ℕ} (Pi : Operator d)
    (hPi : IsOrthogonalProjector Pi) (h0 : Pi ≠ 0) (h1 : Pi ≠ 1)
    (alpha beta epsilon : ℝ) (ha : 0 < alpha) (hab : alpha < beta) (hb : beta < 1)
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
      observedQueryBudget P := by
  obtain ⟨psi,hpsi,hmarg⟩ := density_purification_normalized rho hrho
  let e := amplitudePurificationEquiv d k (d*k)
  let R := relabelObserved e (liftObservedEnvironment (E := Fin (d*k)) P)
  have hR : observedWellFormed R := relabelObserved_wellFormed e _
    (liftObservedEnvironment_wellFormed P hP)
  have hnorm : Qatlib.Foundations.PureStateMath.Normalized (relabelState e psi) := normalized_relabelState e hpsi
  have h := poisson_allRank_uniform_query_lower Pi hPi h0 h1
    alpha beta epsilon ha hab hb he hew v hv (k*(d*k)) R hR
    (relabelState e psi) hnorm decode (by
      intro U hU hlo hhi
      have hs := hsuccess U hU hlo hhi
      dsimp only [R,e]
      rw [← amplitude_purification_oracle k (d*k) U,
        relabelObserved_event (event := fun _ rec => decide
          (|decode rec-poissonBlockAmplitude Pi v U| ≤ epsilon)),
        observed_purification_event (event := fun _ rec => decide
          (|decode rec-poissonBlockAmplitude Pi v U| ≤ epsilon)), hmarg]
      exact hs)
  simpa only [R, relabelObserved_budget, liftObservedEnvironment_budget] using h

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
