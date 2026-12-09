import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PoissonSeedLower
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.AmplitudeLowerProtocol
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! # Both known lower-bound components on one original randomized mixed estimator

This combines the dimension and precision components without changing the
oracle, seed distribution, initial density matrix, decoder or cost model.
It is not a matching upper bound or a new asymptotic lower-bound order.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Matrix
open scoped Classical ComplexOrder

private theorem block_amplitude_eq_local {d : ℕ} (Pi U : Operator d)
    (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) : poissonBlockAmplitude Pi v U = localBaseAmplitude Pi U v := by
  let x := ApplyGate Pi (ApplyGate U v)
  change Real.sqrt (branchMass x) = ‖toEuclidean_fromVec x‖
  rw [show branchMass x = ‖toEuclidean_fromVec x‖^2 from
    (norm_toEuclidean_fromVec_sq x).symm, Real.sqrt_sq (norm_nonneg _)]

/-- Both components use the same actual randomized Kraus estimator. -/
theorem poisson_seed_mixed_combined_lower {d s : ℕ} (Pi : Operator d)
    (hPi : IsOrthogonalProjector Pi) (h0 : Pi ≠ 0) (h1 : Pi ≠ 1)
    (alpha beta epsilon : ℝ) (ha : 0 < alpha) (hab : alpha < beta) (hb : beta < 1)
    (he : 0 < epsilon) (hew : epsilon ≤ (beta-alpha)/8)
    (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (hv : Qatlib.Foundations.PureStateMath.Normalized v) (k : ℕ)
    (p : FinDist (Fin s)) (P : Fin s → ObservedCircuit (Fin (d*k)))
    (hP : ∀ j, observedWellFormed (P j)) (N : ℕ)
    (hN : ∀ j, observedQueryBudget (P j) ≤ N)
    (rho : Operator (d*k)) (hrho : IsDensityOperator rho)
    (decode : Fin s → List (ℕ×ℕ) → ℝ)
    (hsuccess : ∀ U : Operator d, ∀ hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ,
      alpha ≤ poissonBlockAmplitude Pi v U → poissonBlockAmplitude Pi v U ≤ beta →
      (2/3:ℝ) ≤ amplitudeSeedEventMass p P hP (amplitudeOracleLift k U)
        (amplitude_oracle_lift_unitary k U hU) rho
        (fun j rec => |decode j rec-poissonBlockAmplitude Pi v U| ≤ epsilon)) :
    max ((1-beta)/(12*epsilon))
      (poissonAllRankLowerConstant alpha beta * min (d:ℝ) (1/epsilon^2)) ≤ (N:ℝ) := by
  apply max_le
  · have hd : 0 < d := by
      by_contra h
      have hd0 : d = 0 := by omega
      subst d
      exact h0 (Subsingleton.elim _ _)
    apply interior_amplitude_adaptive_lower Pi v ⟨0,hd⟩ hPi h0 h1 hv
      alpha beta epsilon ha hab hb he hew k p P hP N hN rho hrho.1
      (by rw [hrho.2]; rfl) decode
    intro U hU hlo hhi
    have hs := hsuccess U hU
      (by rw [block_amplitude_eq_local]; exact hlo)
      (by rw [block_amplitude_eq_local]; exact hhi)
    simpa only [block_amplitude_eq_local] using hs
  · exact poisson_seed_mixed_uniform_query_lower Pi hPi h0 h1
      alpha beta epsilon ha hab hb he hew v hv k p P hP N hN rho hrho decode hsuccess

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
