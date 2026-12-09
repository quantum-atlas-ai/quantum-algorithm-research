import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PoissonBlockLower
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PoissonProjectorBasis
import Qatlib.Concepts.AdversaryBounds.AdvDuality.ObservedQueryLeftFactor
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.ShadowModels.ShadowChannel

/-! # Original arbitrary-projector lower bound from a produced spectral frame
The projector, its rank, the target anchor and the identity workspace are all
original inputs. The spectral block basis is produced within the proof. It is
not a correctness field or advice given to the estimator. Known left/right
factors are compiled around ordinary queries on every structural branch. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Qatlib Matrix
open scoped Classical

private theorem projected_rotation_amplitude {d n r : ℕ}
    (e : (Fin (n+1) ⊕ Fin r) ≃ Fin d) (m : ℝ) (Pi W : Operator d)
    (hW : W ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hPW : Pi*W = W*poissonBlockGate e (poissonOffsetProjector n m))
    (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (U : Operator d) :
    poissonBlockAmplitude Pi v (W*U) =
      poissonBlockAmplitude (poissonBlockGate e (poissonOffsetProjector n m)) v U := by
  unfold poissonBlockAmplitude
  rw [applyGate_mul, ← applyGate_mul Pi W, hPW, applyGate_mul]
  congr 1
  exact measureProb_applyGate_univ hW _

/-- Arbitrary nontrivial original projector: a nullity-sensitive phase-gap lower bound. -/
theorem poisson_projector_query_lower {d : ℕ} (Pi : Operator d)
    (hPi : IsOrthogonalProjector Pi) (h0 : Pi ≠ 0) (h1 : Pi ≠ 1)
    (alpha beta epsilon rho : ℝ) (ha : 0 < alpha) (hab : alpha < beta) (hb : beta < 1)
    (he : 0 < epsilon) (hr : 0 < rho) (hr1 : rho ≤ 1)
    (hsep : 2*epsilon ≤ (1-(alpha+beta)/2)*rho)
    (hwidth : 5*((1-(alpha+beta)/2)*rho) ≤ 2*(beta-alpha))
    (hsize : 384 ≤ ((d-Matrix.rank Pi : ℕ):ℝ)*rho^2)
    (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (hv : Qatlib.Foundations.PureStateMath.Normalized v)
    (k : ℕ) (P : ObservedCircuit (Fin (d*k))) (hP : observedWellFormed P)
    (psi : Qatlib.Foundations.PureStateMath.QState (Fin (d*k))) (hpsi : Qatlib.Foundations.PureStateMath.Normalized psi)
    (decode : List (ℕ×ℕ) → ℝ)
    (hsuccess : ∀ U : Operator d, U ∈ Matrix.unitaryGroup (Fin d) ℂ →
      alpha ≤ poissonBlockAmplitude Pi v U → poissonBlockAmplitude Pi v U ≤ beta →
      (2/3:ℝ) ≤ observedEventMass (amplitudeOracleLift k U) P psi
        (fun t => decide (|decode t.outcomes-poissonBlockAmplitude Pi v U| ≤ epsilon))) :
    (25:ℝ)/(1296*rho^2) ≤ observedQueryBudget P := by
  let m := (alpha+beta)/2
  have hm0 : 0 ≤ m := by dsimp [m]; linarith
  have hm1 : m ≤ 1 := by dsimp [m]; linarith
  obtain ⟨n,r,e,W,hn,hW,hPW,hd,hrank⟩ :=
    poisson_projector_block_basis Pi hPi h0 h1 m hm0 hm1
  have hnull : d-Matrix.rank Pi = n := by omega
  rw [hnull] at hsize
  let R := observedQueryLeftFactor (amplitudeOracleLift k W) P
  have hR : observedWellFormed R := observedQueryLeftFactor_wellFormed _
    (amplitude_oracle_lift_unitary k W hW) P hP
  have h := poisson_block_workspace_lower e hn alpha beta epsilon rho
    ha hab hb he hr hr1 hsep hwidth hsize v hv k R hR psi hpsi decode (by
      intro U hU haU hbU
      have heq := projected_rotation_amplitude e m Pi W hW hPW v U
      have hs := hsuccess (W*U) ((Matrix.unitaryGroup _ ℂ).mul_mem hW hU)
        (by rw [heq]; exact haU) (by rw [heq]; exact hbU)
      rw [heq] at hs
      dsimp only [R]
      rw [observedQueryLeftFactor_event (event := fun _ rec => decide
        (|decode rec-poissonBlockAmplitude (poissonBlockGate e
          (poissonOffsetProjector n m)) v U| ≤ epsilon)),
        ← poisson_amplitude_lift_mul]
      exact hs)
  simpa only [R, observedQueryLeftFactor_budget] using h

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
