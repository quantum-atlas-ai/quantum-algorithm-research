import Qatlib.Concepts.AdversaryBounds.AdvDuality.InstrumentMachineReadout
import Qatlib.Concepts.AdversaryBounds.AdvDuality.InstrumentMachineEnsemble
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.InstrumentCircuitObservedSimulation
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FinitePoissonSeedChallenge
import Mathlib.Algebra.Order.Floor.Semiring
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.Execution.CircuitCompile
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum

/-!
# Promise-only expected queries of actual native infinite execution

The finite challenge is fixed before a common clock is selected. Known native
readout, actual finite CP compilation and seed-dependent mixed simulation then
precede genuine query truncation. No almost-sure termination or off-promise
expected-cost bound is required. The original nullity-size condition remains.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Qatlib Matrix
open scoped Classical ComplexOrder ENNReal

/-- Actual seed-averaged infinite native queries obey the weak Poisson lower
bound, on fixed quantum space and arbitrary classical control. -/
theorem instrument_machine_expected_poisson_lower {d r : ℕ} {C : Type*}
    (Pi : Operator d) (hPi : IsOrthogonalProjector Pi) (h0 : Pi ≠ 0) (h1 : Pi ≠ 1)
    (alpha beta epsilon rho : ℝ) (ha : 0 < alpha) (hab : alpha < beta) (hb : beta < 1)
    (he : 0 < epsilon) (hr : 0 < rho) (hr1 : rho ≤ 1)
    (hsep : 2*epsilon ≤ (1-(alpha+beta)/2)*rho)
    (hwidth : 5*((1-(alpha+beta)/2)*rho) ≤ 2*(beta-alpha))
    (hsize : 384 ≤ ((d-Matrix.rank Pi : ℕ):ℝ)*rho^2)
    (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (hv : Qatlib.Foundations.PureStateMath.Normalized v) (k : ℕ)
    (p : FinDist (Fin r)) (M : Fin r → InstrumentMachine (d*k) C)
    (hM : ∀ j, instrumentMachineWellFormed (M j)) (c : Fin r → C)
    (sigma : Fin r → Operator (d*k)) (hsigma : ∀ j, IsDensityOperator (sigma j))
    (decode : Fin r → C → Bool → List (ℕ×ℕ) → ℝ) (Q : ℝ) (hQ0 : 0 ≤ Q)
    (hsuccess : ∀ U : Operator d, U ∈ Matrix.unitaryGroup (Fin d) ℂ →
      alpha ≤ poissonBlockAmplitude Pi v U → poissonBlockAmplitude Pi v U ≤ beta →
      ENNReal.ofReal (2/3:ℝ) ≤ instrumentMachineSeedInfiniteHaltMass p M
        (amplitudeOracleLift k U) c sigma
        (fun j e b rec => decide (|decode j e b rec-poissonBlockAmplitude Pi v U| ≤ epsilon)))
    (hQ : ∀ U : Operator d, U ∈ Matrix.unitaryGroup (Fin d) ℂ →
      alpha ≤ poissonBlockAmplitude Pi v U → poissonBlockAmplitude Pi v U ≤ beta →
      instrumentMachineSeedInfiniteExpectedQueries p M (amplitudeOracleLift k U) c sigma ≤
        ENNReal.ofReal Q) :
    (2*(5/8:ℝ)*(23/24)-1)^2/(96*rho^2) ≤ Q := by
  let N := Nat.floor (24*Q)
  have hfloor : (N:ℝ) ≤ 24*Q := Nat.floor_le (by positivity)
  have hnext : 24*Q < (N:ℝ)+1 := Nat.lt_floor_add_one (24*Q)
  have hloss : Q/((N+1:ℕ):ℝ) < (1/24:ℝ) := by
    apply (div_lt_iff₀ (by positivity : (0:ℝ) < ((N+1:ℕ):ℝ))).2
    push_cast
    linarith
  let confidence : ℝ := 5/8
  let threshold : ℝ := confidence + Q/((N+1:ℕ):ℝ)
  have hthreshold0 : 0 ≤ threshold := by dsimp [threshold, confidence]; positivity
  have hthreshold : threshold < (2/3:ℝ) := by dsimp [threshold, confidence]; linarith
  obtain ⟨U,good,hU,hpromise,hhard⟩ := exists_finite_poisson_seed_challenge
    Pi hPi h0 h1 N alpha beta epsilon rho ha hab hb he hr hr1 hsep hwidth hsize v hv
  let J := {i : Bool × (Fin (d-Matrix.rank Pi) → Fin (N+2)) // good i}
  let O : J → Operator (d*k) := fun i => amplitudeOracleLift k (U i.val)
  let E : J → Fin r → C → Bool → List (ℕ×ℕ) → Bool := fun i j e b rec =>
    decide (|decode j e b rec-poissonBlockAmplitude Pi v (U i.val)| ≤ epsilon)
  have hthresholds (i : J) : ENNReal.ofReal threshold <
      instrumentMachineSeedInfiniteHaltMass p M (O i) c sigma (E i) := by
    apply lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0:ℝ) < 2/3)).2 hthreshold)
    exact hsuccess (U i.val) (hU i.val) (hpromise i.val i.property).1
      (hpromise i.val i.property).2
  obtain ⟨T,hT⟩ := instrumentMachineSeedHaltMass_finite_approx p M O c sigma
    (fun j => (hsigma j).1) E (fun _ => ENNReal.ofReal threshold) hthresholds
  let P : Fin r → InstrumentCircuit (d*k) := fun j => unrollInstrumentMachine (M j) T (c j)
  have hP : ∀ j, instrumentCircuitWellFormed (P j) := fun j =>
    unrollInstrumentMachine_wellFormed (M j) (hM j) T (c j)
  let report := fun j => instrumentMachineDecode (M j) T (c j) (decode j)
  obtain ⟨l,R,tau,out,hR,htau,hsim⟩ :=
    instrument_circuit_observed_simulation k P hP sigma hsigma report
  have haccuracy : ∀ i, good i → threshold ≤ ∑ j, p.prob j *
      mixedObservedEventMass (amplitudeOracleLift l (U i)) (R j) (tau j)
        (fun _ rec => decide (|out j rec-poissonBlockAmplitude Pi v (U i)| ≤ epsilon)) := by
    intro i hi
    have ht := hT (⟨i,hi⟩ : J)
    have htReal : threshold < instrumentMachineSeedHaltMass p M
        (amplitudeOracleLift k (U i)) T c sigma
        (fun j e b rec => decide (|decode j e b rec-poissonBlockAmplitude Pi v (U i)| ≤ epsilon)) :=
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hthreshold0).mp ht
    apply htReal.le.trans
    unfold instrumentMachineSeedHaltMass
    apply Finset.sum_le_sum
    intro j _
    apply mul_le_mul_of_nonneg_left _ (p.nonneg j)
    rw [(hsim (U i)).1 j (poissonBlockAmplitude Pi v (U i)) epsilon]
    exact instrumentMachineHaltMass_le_unroll_scalar (M j) (amplitudeOracleLift k (U i))
      T (c j) (sigma j) (hsigma j).1 (decode j) (poissonBlockAmplitude Pi v (U i)) epsilon
  have hcost : ∀ i, good i → (∑ j, p.prob j *
      mixedExpectedQueries (amplitudeOracleLift l (U i)) (R j) (tau j)) ≤ Q := by
    intro i hi
    have hprefix := (instrumentMachineSeedExpectedQueries_le_infinite p M
      (amplitudeOracleLift k (U i)) T c sigma (fun j => (hsigma j).1)).trans
      (hQ (U i) (hU i) (hpromise i hi).1 (hpromise i hi).2)
    have hpReal := (ENNReal.ofReal_le_iff_le_toReal ENNReal.ofReal_ne_top).mp hprefix
    rw [ENNReal.toReal_ofReal hQ0] at hpReal
    have heq : (∑ j, p.prob j * mixedExpectedQueries
        (amplitudeOracleLift l (U i)) (R j) (tau j)) =
        instrumentMachineSeedExpectedQueries p M (amplitudeOracleLift k (U i)) T c sigma := by
      unfold instrumentMachineSeedExpectedQueries
      apply Finset.sum_congr rfl
      intro j _
      rw [(hsim (U i)).2 j]
      congr 1
      exact unrollInstrumentMachine_expected (M j) (amplitudeOracleLift k (U i)) T (c j) (sigma j)
    rw [heq]
    exact hpReal
  have hlower := hhard l r p R hR tau htau out confidence Q
    (by norm_num [confidence]) (by norm_num [confidence]) haccuracy hcost
  have hbound : (2*(5/8:ℝ)*(23/24)-1)^2/(4*rho^2) ≤ 24*Q :=
    hlower.trans hfloor
  calc
    _ = ((2*(5/8:ℝ)*(23/24)-1)^2/(4*rho^2))/24 := by ring
    _ ≤ Q := (div_le_iff₀ (by norm_num : (0:ℝ) < 24)).2 (by nlinarith only [hbound])

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
