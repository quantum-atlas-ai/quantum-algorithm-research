import Qatlib.Concepts.AdversaryBounds.AdvDuality.InstrumentMachineReadout
import Qatlib.Concepts.AdversaryBounds.AdvDuality.InstrumentMachineEnsemble
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.InstrumentCircuitObservedSimulation
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.SeedDependentTwoPointConfidence
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.AmplitudeLowerProtocol
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PoissonBlockModel
import Qatlib.Concepts.QueryComplexity.AdaptiveQuery.ForwardHybrid.AmplitudeExpectedHybrid
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
import Qatlib.Foundations.OperatorErrors.OperatorError
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.Execution.CircuitCompile
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum
open Qatlib.Concepts.CopyEvolution.Discriminate

/-!
# Two-point expected lower bounds for actual native infinite execution

A finite pair of actual ordinary oracles has one common clock at every success
threshold below 2/3. Genuine native outputs are transported into actual observed
mixed programs. A variable threshold recovers the full 1/3 discrimination gap
without assuming the limiting 2/3 success is attained at a finite clock.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Qatlib Matrix
open scoped Classical ComplexOrder ENNReal Matrix.Norms.L2Operator

private theorem native_pair_finite_observed {d r : ℕ} {C : Type*}
    (k : ℕ) (p : FinDist (Fin r)) (M : Fin r → InstrumentMachine (d*k) C)
    (hM : ∀ j, instrumentMachineWellFormed (M j)) (c : Fin r → C)
    (sigma : Fin r → Operator (d*k)) (hsigma : ∀ j, IsDensityOperator (sigma j))
    (decode : Fin r → C → Bool → List (ℕ×ℕ) → ℝ)
    (U V : Operator d) (a b epsilon Q confidence : ℝ) (hQ0 : 0 ≤ Q)
    (hc0 : 0 ≤ confidence) (hc : confidence < 2/3)
    (hsuccess : ∀ s : Bool, ENNReal.ofReal (2/3:ℝ) ≤
      instrumentMachineSeedInfiniteHaltMass p M (amplitudeOracleLift k (if s then V else U))
        c sigma (fun j e z rec => decide (|decode j e z rec-(if s then b else a)| ≤ epsilon)))
    (hQ : ∀ s : Bool, instrumentMachineSeedInfiniteExpectedQueries p M
      (amplitudeOracleLift k (if s then V else U)) c sigma ≤ ENNReal.ofReal Q) :
    ∃ (l : ℕ) (R : Fin r → ObservedCircuit (Fin (d*l)))
      (tau : Fin r → Operator (d*l)) (out : Fin r → List (ℕ×ℕ) → ℝ),
      (∀ j, observedWellFormed (R j)) ∧ (∀ j, IsDensityOperator (tau j)) ∧
      (∀ s : Bool, confidence ≤ ∑ j, p.prob j * mixedObservedEventMass
        (amplitudeOracleLift l (if s then V else U)) (R j) (tau j)
        (fun _ rec => decide (|out j rec-(if s then b else a)| ≤ epsilon))) ∧
      (∀ s : Bool, (∑ j, p.prob j * mixedExpectedQueries
        (amplitudeOracleLift l (if s then V else U)) (R j) (tau j)) ≤ Q) := by
  let O := fun s : Bool => amplitudeOracleLift k (if s then V else U)
  let E := fun (s : Bool) j e z rec => decide (|decode j e z rec-(if s then b else a)| ≤ epsilon)
  have hthreshold (s : Bool) : ENNReal.ofReal confidence <
      instrumentMachineSeedInfiniteHaltMass p M (O s) c sigma (E s) :=
    ((ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0:ℝ) < 2/3)).2 hc).trans_le (hsuccess s)
  obtain ⟨T,hT⟩ := instrumentMachineSeedHaltMass_finite_approx p M O c sigma
    (fun j => (hsigma j).1) E (fun _ => ENNReal.ofReal confidence) hthreshold
  let P := fun j => unrollInstrumentMachine (M j) T (c j)
  have hP : ∀ j, instrumentCircuitWellFormed (P j) := fun j =>
    unrollInstrumentMachine_wellFormed (M j) (hM j) T (c j)
  let report := fun j => instrumentMachineDecode (M j) T (c j) (decode j)
  obtain ⟨l,R,tau,out,hR,htau,hsim⟩ :=
    instrument_circuit_observed_simulation k P hP sigma hsigma report
  refine ⟨l,R,tau,out,hR,htau,?_,?_⟩
  · intro s
    have htReal : confidence < instrumentMachineSeedHaltMass p M (O s) T c sigma (E s) :=
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hc0).mp (hT s)
    apply htReal.le.trans
    unfold instrumentMachineSeedHaltMass
    apply Finset.sum_le_sum
    intro j _
    apply mul_le_mul_of_nonneg_left _ (p.nonneg j)
    rw [(hsim (if s then V else U)).1 j (if s then b else a) epsilon]
    exact instrumentMachineHaltMass_le_unroll_scalar (M j) (O s)
      T (c j) (sigma j) (hsigma j).1 (decode j) (if s then b else a) epsilon
  · intro s
    have hprefix := (instrumentMachineSeedExpectedQueries_le_infinite p M
      (O s) T c sigma (fun j => (hsigma j).1)).trans (hQ s)
    have hpReal := (ENNReal.ofReal_le_iff_le_toReal ENNReal.ofReal_ne_top).mp hprefix
    rw [ENNReal.toReal_ofReal hQ0] at hpReal
    have heq : (∑ j, p.prob j * mixedExpectedQueries
        (amplitudeOracleLift l (if s then V else U)) (R j) (tau j)) =
        instrumentMachineSeedExpectedQueries p M (O s) T c sigma := by
      unfold instrumentMachineSeedExpectedQueries
      apply Finset.sum_congr rfl
      intro j _
      rw [(hsim (if s then V else U)).2 j]
      congr 1
      exact unrollInstrumentMachine_expected (M j) (O s) T (c j) (sigma j)
    rw [heq]
    exact hpReal

/-- The actual infinite executions on two separated oracle outputs require the
full 1/3 expected discrimination gap, without a common finite stopping time. -/
theorem instrument_machine_two_point_expected_lower {d r : ℕ} {C : Type*}
    (k : ℕ) (p : FinDist (Fin r)) (M : Fin r → InstrumentMachine (d*k) C)
    (hM : ∀ j, instrumentMachineWellFormed (M j)) (c : Fin r → C)
    (sigma : Fin r → Operator (d*k)) (hsigma : ∀ j, IsDensityOperator (sigma j))
    (decode : Fin r → C → Bool → List (ℕ×ℕ) → ℝ)
    (U V : Operator d) (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (a b epsilon Q : ℝ) (hsep : 2*epsilon < b-a) (hQ0 : 0 ≤ Q)
    (hsuccess : ∀ s : Bool, ENNReal.ofReal (2/3:ℝ) ≤
      instrumentMachineSeedInfiniteHaltMass p M (amplitudeOracleLift k (if s then V else U))
        c sigma (fun j e z rec => decide (|decode j e z rec-(if s then b else a)| ≤ epsilon)))
    (hQ : ∀ s : Bool, instrumentMachineSeedInfiniteExpectedQueries p M
      (amplitudeOracleLift k (if s then V else U)) c sigma ≤ ENNReal.ofReal Q) :
    (1/3:ℝ) ≤ ‖U-V‖*Q := by
  by_contra hbad
  have hlt : ‖U-V‖*Q < (1/3:ℝ) := lt_of_not_ge hbad
  let confidence := (7/12:ℝ) + ‖U-V‖*Q/4
  have hc0 : 0 ≤ confidence := by dsimp [confidence]; positivity
  have hc : confidence < (2/3:ℝ) := by dsimp [confidence]; linarith
  obtain ⟨l,R,tau,out,hR,htau,haccuracy,hcost⟩ := native_pair_finite_observed
    k p M hM c sigma hsigma decode U V a b epsilon Q confidence hQ0 hc0 hc hsuccess hQ
  have hgap := seed_dependent_two_point_confidence_lower p R hR
    (amplitudeOracleLift l U) (amplitudeOracleLift l V)
    (amplitude_oracle_lift_unitary l U hU) (amplitude_oracle_lift_unitary l V hV)
    tau htau out a b epsilon confidence hsep
    (by simpa only [Bool.false_eq_true, ↓reduceIte] using haccuracy false)
    (by simpa only [↓reduceIte] using haccuracy true)
  have hnonneg : 0 ≤ ∑ j, p.prob j *
      mixedExpectedQueries (amplitudeOracleLift l U) (R j) (tau j) :=
    Finset.sum_nonneg fun j _ => mul_nonneg (p.nonneg j)
      (Qatlib.Concepts.QueryComplexity.AdaptiveQuery.ForwardAdaptiveHybrid.amplitude_expected_queries_nonneg _ (R j) (tau j) (htau j).1)
  have hcostU : (∑ j, p.prob j *
      mixedExpectedQueries (amplitudeOracleLift l U) (R j) (tau j)) ≤ Q := by
    simpa only [Bool.false_eq_true, ↓reduceIte] using hcost false
  have hbound := hgap.trans (mul_le_mul (amplitude_oracle_lift_distance l U V)
    hcostU hnonneg (norm_nonneg _))
  dsimp [confidence] at hbound
  linarith

private theorem precision_block_amplitude_local {d : ℕ}
    (Pi U : Operator d) (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) :
    poissonBlockAmplitude Pi v U = localBaseAmplitude Pi U v := by
  let x := ApplyGate Pi (ApplyGate U v)
  change Real.sqrt (branchMass x) = ‖toEuclidean_fromVec x‖
  have hx : branchMass x = ‖toEuclidean_fromVec x‖^2 :=
    (norm_toEuclidean_fromVec_sq x).symm
  rw [hx, Real.sqrt_sq (norm_nonneg _)]

/-- Original nontrivial projectors of every rank obey inverse-precision and
positive expected native query bounds; no nullity-size premise is supplied. -/
theorem instrument_machine_expected_precision_lower {d r : ℕ} {C : Type*}
    (Pi : Operator d) (hPi : IsOrthogonalProjector Pi) (h0 : Pi ≠ 0) (h1 : Pi ≠ 1)
    (alpha beta epsilon : ℝ) (ha : 0 < alpha) (hab : alpha < beta) (hb : beta < 1)
    (he : 0 < epsilon) (hew : epsilon ≤ (beta-alpha)/8)
    (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (hv : Qatlib.Foundations.PureStateMath.Normalized v) (k : ℕ)
    (p : FinDist (Fin r)) (M : Fin r → InstrumentMachine (d*k) C)
    (hM : ∀ j, instrumentMachineWellFormed (M j)) (c : Fin r → C)
    (sigma : Fin r → Operator (d*k)) (hsigma : ∀ j, IsDensityOperator (sigma j))
    (decode : Fin r → C → Bool → List (ℕ×ℕ) → ℝ) (Q : ℝ) (hQ0 : 0 ≤ Q)
    (hsuccess : ∀ U : Operator d, U ∈ Matrix.unitaryGroup (Fin d) ℂ →
      alpha ≤ poissonBlockAmplitude Pi v U → poissonBlockAmplitude Pi v U ≤ beta →
      ENNReal.ofReal (2/3:ℝ) ≤ instrumentMachineSeedInfiniteHaltMass p M
        (amplitudeOracleLift k U) c sigma
        (fun j e z rec => decide (|decode j e z rec-poissonBlockAmplitude Pi v U| ≤ epsilon)))
    (hQ : ∀ U : Operator d, U ∈ Matrix.unitaryGroup (Fin d) ℂ →
      alpha ≤ poissonBlockAmplitude Pi v U → poissonBlockAmplitude Pi v U ≤ beta →
      instrumentMachineSeedInfiniteExpectedQueries p M (amplitudeOracleLift k U) c sigma ≤
        ENNReal.ofReal Q) :
    max ((1-beta)/(12*epsilon)) (1/6:ℝ) ≤ Q := by
  have hd : 0 < d := by
    by_contra h
    have hd0 : d = 0 := by omega
    subst d
    exact h0 (Subsingleton.elim _ _)
  obtain ⟨U,V,hU,hV,hlU,huU,hlV,huV,hgap,hdist⟩ :=
    amplitude_original_hard_pair Pi v ⟨0,hd⟩ hPi h0 h1 hv alpha beta epsilon ha hab hb he hew
  have hsep : 2*epsilon < localBaseAmplitude Pi V v-localBaseAmplitude Pi U v := by
    rw [hgap]; linarith
  have hpU : alpha ≤ poissonBlockAmplitude Pi v U ∧ poissonBlockAmplitude Pi v U ≤ beta := by
    simpa only [precision_block_amplitude_local] using And.intro hlU huU
  have hpV : alpha ≤ poissonBlockAmplitude Pi v V ∧ poissonBlockAmplitude Pi v V ≤ beta := by
    simpa only [precision_block_amplitude_local] using And.intro hlV huV
  have ht := instrument_machine_two_point_expected_lower k p M hM c sigma hsigma decode
    U V hU hV (localBaseAmplitude Pi U v) (localBaseAmplitude Pi V v) epsilon Q hsep hQ0
    (by intro s; cases s with
        | false => simpa only [Bool.false_eq_true, ↓reduceIte, precision_block_amplitude_local] using
            hsuccess U hU hpU.1 hpU.2
        | true => simpa only [↓reduceIte, precision_block_amplitude_local] using
            hsuccess V hV hpV.1 hpV.2)
    (by intro s; cases s with
        | false => exact hQ U hU hpU.1 hpU.2
        | true => exact hQ V hV hpV.1 hpV.2)
  apply max_le
  · have hbound := ht.trans (mul_le_mul_of_nonneg_right hdist hQ0)
    have hmult : (1/3:ℝ) ≤ Q*(4*epsilon)/(1-beta) := by
      calc
        _ ≤ (4*epsilon/(1-beta))*Q := hbound
        _ = _ := by ring
    have hc := (le_div_iff₀ (by linarith : 0 < 1-beta)).mp hmult
    apply (div_le_iff₀ (by positivity : 0 < 12*epsilon)).mpr
    nlinarith
  · have hnorm : ‖U-V‖ ≤ 2 := (norm_sub_le _ _).trans (by
      have hUn := l2_norm_unitary_le_one hU
      have hVn := l2_norm_unitary_le_one hV
      linarith)
    have hbound := ht.trans (mul_le_mul_of_nonneg_right hnorm hQ0)
    linarith

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
