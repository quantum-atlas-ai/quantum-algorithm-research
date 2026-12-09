import Qatlib.Concepts.AdversaryBounds.AdvDuality.KrausCircuitMixed
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.SeedDependentMixedExpectedLower
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! # Expected lower bound for finite explicit known-Kraus feedback

Known instruments are compiled with fine measurement and conditional memory
reset at every node. The same outcome-register arity is used throughout a tree.
The original data oracle is still U tensor identity, all fine histories remain,
and each external seed may choose its own initial mixed state. Costs below are
actual unconditioned query expectations, constrained only on promised oracles.
This does not extract Kraus matrices from abstract CP maps or compile unbounded
stopping, changing register dimensions, or elementary-gate synthesis.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Qatlib Matrix
open scoped Classical ComplexOrder

private theorem kraus_initial_density {D s n : ℕ}
    (e : (Fin D × Fin s) ≃ Fin n) (zero : Fin s)
    (rho : Operator D) (hrho : IsDensityOperator rho) :
    IsDensityOperator (relabelGate e (TensorGate rho (outerProduct (Qatlib.Foundations.PureStateMath.Ket zero)))) := by
  constructor
  · exact (hrho.1.kronecker (outerProduct_posSemidef (Qatlib.Foundations.PureStateMath.Ket zero))).submatrix e.symm
  · change (∑ i, (TensorGate rho (outerProduct (Qatlib.Foundations.PureStateMath.Ket zero))) (e.symm i) (e.symm i)) = 1
    rw [e.symm.sum_comp (fun i => (TensorGate rho (outerProduct (Qatlib.Foundations.PureStateMath.Ket zero))) i i)]
    simp only [tensorGate_apply, Fintype.sum_prod_type, outerProduct_apply, ket_apply]
    simpa [Matrix.trace] using hrho.2

/-- Fixed finite known instruments, correlated initial states, and promise-only cost. -/
theorem kraus_feedback_expected_combined_lower {d r s : ℕ} (Pi : Operator d)
    (hPi : IsOrthogonalProjector Pi) (h0 : Pi ≠ 0) (h1 : Pi ≠ 1)
    (alpha beta epsilon : ℝ) (ha : 0 < alpha) (hab : alpha < beta) (hb : beta < 1)
    (he : 0 < epsilon) (hew : epsilon ≤ (beta-alpha)/8)
    (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (hv : Qatlib.Foundations.PureStateMath.Normalized v) (k : ℕ) (zero : Fin s)
    (p : FinDist (Fin r)) (P : Fin r → KrausCircuit (d*k) s)
    (hP : ∀ j, krausCircuitWellFormed (P j))
    (rho : Fin r → Operator (d*k)) (hrho : ∀ j, IsDensityOperator (rho j))
    (decode : Fin r → List (ℕ×ℕ) → ℝ)
    (hsuccess : ∀ U : Operator d, U ∈ Matrix.unitaryGroup (Fin d) ℂ →
      alpha ≤ poissonBlockAmplitude Pi v U → poissonBlockAmplitude Pi v U ≤ beta →
      (2/3:ℝ) ≤ ∑ j, p.prob j * krausCircuitEventMass (amplitudeOracleLift k U)
        (P j) (rho j) (fun _ rec => decide (|decode j rec-poissonBlockAmplitude Pi v U| ≤ epsilon)))
    (Q : ℝ)
    (hQ : ∀ U : Operator d, U ∈ Matrix.unitaryGroup (Fin d) ℂ →
      alpha ≤ poissonBlockAmplitude Pi v U → poissonBlockAmplitude Pi v U ≤ beta →
      (∑ j, p.prob j * krausCircuitExpectedQueries (amplitudeOracleLift k U) (P j) (rho j)) ≤ Q) :
    max ((1-beta)/(12*epsilon))
      ((poissonAllRankLowerConstant alpha beta/96)*min (d:ℝ) (1/epsilon^2)) ≤ Q := by
  let e := amplitudePurificationEquiv d k s
  let R := fun j => relabelObserved e (compileKrausCircuit zero (P j) (hP j))
  let sigma := fun j => relabelGate e (TensorGate (rho j) (outerProduct (Qatlib.Foundations.PureStateMath.Ket zero)))
  have hR : ∀ j, observedWellFormed (R j) := fun j =>
    relabelObserved_wellFormed e _ (compileKrausCircuit_wellFormed zero (P j) (hP j))
  have hsigma : ∀ j, IsDensityOperator (sigma j) := fun j =>
    kraus_initial_density e zero (rho j) (hrho j)
  apply seed_dependent_mixed_expected_combined_lower Pi hPi h0 h1
    alpha beta epsilon ha hab hb he hew v hv (k*s) p R hR sigma hsigma decode ?_ Q ?_
  · intro U hU hlo hhi
    rw [seed_dependent_mixed_event_average]
    have hevent (j : Fin r) : mixedObservedEventMass (amplitudeOracleLift (k*s) U)
        (R j) (sigma j) (fun _ rec => decide
          (|decode j rec-poissonBlockAmplitude Pi v U| ≤ epsilon)) =
        krausCircuitEventMass (amplitudeOracleLift k U) (P j) (rho j)
          (fun _ rec => decide (|decode j rec-poissonBlockAmplitude Pi v U| ≤ epsilon)) := by
      dsimp only [R, sigma, e]
      rw [← amplitude_purification_oracle k s U]
      exact kraus_compiled_event _ zero _ (P j) (hP j) (rho j) _
    simp_rw [hevent]
    exact hsuccess U hU hlo hhi
  · intro U hU hlo hhi
    rw [seed_dependent_mixed_expected_average]
    have hcost (j : Fin r) : mixedExpectedQueries (amplitudeOracleLift (k*s) U)
        (R j) (sigma j) = krausCircuitExpectedQueries (amplitudeOracleLift k U) (P j) (rho j) := by
      dsimp only [R, sigma, e]
      rw [← amplitude_purification_oracle k s U]
      exact kraus_compiled_expected _ zero _ (P j) (hP j) (rho j)
    simp_rw [hcost]
    exact hQ U hU hlo hhi

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
