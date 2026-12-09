import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.RamseyInstrument
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshSampling
import Qatlib.Concepts.SketchArith.SketchBuild.FiniteBoundedDifferences
import Qatlib.Concepts.AmplitudeCore.InvFreeSampling.BernoulliTail
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PhaseUnwrap
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.RamseyQueryBudget
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PinchingExponentialError
import Qatlib.Concepts.BlockEncoding.Postselection
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.LocalAmplitude
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.QsvtCore.QueryLowerBound
open Qatlib.Concepts.SketchArith.SketchBuild
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.ReferenceError.MixturePaths
open Qatlib.Foundations.QueryWordCore.Circuit.IsUnitaryCircuit
open Qatlib.Concepts.AmplitudeCore.InvFreeSampling
open Qatlib.Concepts.HhlAlgorithms.Postselection
open Qatlib.Concepts.HhlAlgorithms.Postselection.SignalProcessing
open Qatlib.Concepts.CopyEvolution.Discriminate

/-!
# Actual forward Ramsey laws, fresh experiments, and concentration

The readout probabilities are obtained from the normalized output of the same
executed circuit whose queries and fixed-matrix steps are counted. Oracle and
known-gate unitarity are explicit inputs; no output probability certificate,
independence assumption, or eigenvector promise is supplied.

Heterogeneous trials execute separate forward-only programs from known basis
states and use complete full-space square-root Kraus measurements. Their actual
joint Born law is proved to factor. Finite concentration is centered on the
actual instrument means, not ideal trigonometric signals. The preparation
ledger includes each known input gate W; readout synthesis is not counted.

The literal dyadic schedule is compiled into this same physical experiment.
Its simultaneous statistical good event has probability at least 23/24. Under
an explicit 1/16 bound on the actual signed means' bias from the ideal signals,
the original total decoder achieves the phase tolerance with fewer than
40000/epsilon ordinary queries. No success or independence certificate is input.

The calibrated variant derives the signed-mean bias as 48q times the squared
residual norm from G15, the actual known preparation, and real spectral action
of the pinched generator. It preserves arbitrary unit-modulus global phases.
No eigenvector promise is imposed on the actual four-pulse word.

The amplitude variant also consumes the known gradient's rank-one decomposition
and the proved Taylor remainder. One residual smallness bound supplies every
phase and Taylor condition, and the same physical experiment estimates the
original Hilbert amplitude with success at least 23/24 and fewer than
40000/epsilon ordinary queries. The clipped report uses only known data and
the observed phase; failed records still produce a report in [0,1].

Producing the paid calibration, known gradient decomposition, input gate, and
projective residual logarithm with its smallness bound from a finite coarse
record remains an obligation of the full coarse-plus-fine algorithm.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation

open Qatlib Matrix

/-- A physical execution of the repeated forward word gives nonnegative Ramsey
outcome probabilities of total mass one and charges its actual circuit steps. -/
theorem ramsey_executed_probability_and_cost
    (d : ℕ) (U U0 G1 G2 G3 : Matrix (Fin d) (Fin d) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hG1 : G1 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hG2 : G2 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hG3 : G3 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (ep em psi : Qatlib.Foundations.PureStateMath.QState (Fin d)) (hp : Qatlib.Foundations.PureStateMath.Normalized ep) (hm : Qatlib.Foundations.PureStateMath.Normalized em)
    (hpm : Qatlib.Foundations.PureStateMath.Inner ep em = 0) (hpsi : Qatlib.Foundations.PureStateMath.Normalized psi) (q : ℕ) (axis : Bool) :
    let out := Run U (RepeatCircuit (ramseyForwardWord U0 G1 G2 G3) q) psi
    let mass := fun b : Bool => instrumentProb
      (Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.ofPOVM (ramseyPOVM ep em hp hm hpm axis)) (outerProduct out) b
    (∀ b : Bool, 0 ≤ mass b) ∧ (∑ b : Bool, mass b) = 1 ∧
      QueryCount (RepeatCircuit (ramseyForwardWord U0 G1 G2 G3) q) = 4 * q ∧
      GateCount (RepeatCircuit (ramseyForwardWord U0 G1 G2 G3) q) = 10 * q := by
  dsimp only
  have hU0adj : U0.conjTranspose ∈ Matrix.unitaryGroup (Fin d) ℂ :=
    Qatlib.Concepts.Execution.WorkspaceCP.adjoint_unitary hU0
  have hword : IsUnitaryCircuit (ramseyForwardWord U0 G1 G2 G3) := by
    simp [ramseyForwardWord, hU0adj, hG1, hG2, hG3]
  have hout : Qatlib.Foundations.PureStateMath.Normalized
      (Run U (RepeatCircuit (ramseyForwardWord U0 G1 G2 G3) q) psi) :=
    (hword.repeatCircuit q).normalized_run hU hpsi
  have hrho : IsDensityOperator
      (outerProduct (Run U (RepeatCircuit (ramseyForwardWord U0 G1 G2 G3) q) psi)) :=
    isDensityOperator_outerProduct hout
  exact ⟨fun b => instrumentProb_nonneg _ hrho.1 b,
    sum_instrumentProb_isDensityOperator _ hrho,
    (ramsey_forward_power_run_cost U U0 G1 G2 G3 q psi).2⟩

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation

namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation

open Qatlib Matrix

variable {d : ℕ}

/-- One actual forward trial, including a known input-preparation matrix. -/
noncomputable def ramseyPreparedTrial (U0 G1 G2 G3 W : Matrix (Fin d) (Fin d) ℂ)
    (q : ℕ) : List (PreparedStep (Fin d)) :=
  (repeatAdjointWord (localPinchingWord U0 G1 G2 G3) q).map preparedOfAdjoint ++ [.gate W]

/-- The known preparation is charged as a matrix step, never as a free unknown copy. -/
theorem ramseyPreparedTrial_counts (U0 G1 G2 G3 W : Matrix (Fin d) (Fin d) ℂ) (q : ℕ) :
    preparedDataQueries (ramseyPreparedTrial U0 G1 G2 G3 W q) = 4 * q ∧
    preparedInputQueries (ramseyPreparedTrial U0 G1 G2 G3 W q) = 0 ∧
    preparedFixedGates (ramseyPreparedTrial U0 G1 G2 G3 W q) = 10 * q + 1 := by
  have hmap (cs : List (AdjointStep (Fin d))) :
      preparedDataQueries (cs.map preparedOfAdjoint) = adjointQueryCount cs ∧
      preparedInputQueries (cs.map preparedOfAdjoint) = 0 ∧
      preparedFixedGates (cs.map preparedOfAdjoint) = adjointGateCount cs := by
    induction cs with
    | nil => exact ⟨rfl, rfl, rfl⟩
    | cons c cs ih =>
      cases c <;> simp [preparedOfAdjoint, preparedDataQueries, preparedInputQueries,
        preparedFixedGates, adjointQueryCount, adjointGateCount, ih.1, ih.2.1, ih.2.2]
  have hcost := localPinchingWord_repeat_semantics_cost (1 : Matrix (Fin d) (Fin d) ℂ)
    U0 G1 G2 G3 q
  unfold ramseyPreparedTrial
  refine ⟨?_, ?_, ?_⟩
  · rw [(preparedCounts_append _ _).1, (hmap _).1, hcost.2.1]
    rfl
  · rw [(preparedCounts_append _ _).2.1, (hmap _).2.1]
    rfl
  · rw [(preparedCounts_append _ _).2.2, (hmap _).2.2, hcost.2.2.1]
    rfl

/-- Product-order preparation agrees with the same chronological Ramsey execution. -/
theorem ramseyPreparedTrial_run (U U0 G1 G2 G3 W : Matrix (Fin d) (Fin d) ℂ)
    (zero : Fin d) (q : ℕ) :
    ApplyGate (evaluatePrepared U 1 (ramseyPreparedTrial U0 G1 G2 G3 W q)) (Qatlib.Foundations.PureStateMath.Ket zero) =
      Run U (RepeatCircuit (ramseyForwardWord U0 G1 G2 G3) q) (ApplyGate W (Qatlib.Foundations.PureStateMath.Ket zero)) := by
  rw [ramseyPreparedTrial, evaluatePrepared_append, evaluatePrepared_map,
    (localPinchingWord_repeat_semantics_cost U U0 G1 G2 G3 q).1,
    (ramsey_forward_power_run_cost U U0 G1 G2 G3 q _).1]
  simp [evaluatePrepared, preparedInstruction, ApplyGate, Matrix.mulVec_mulVec]

/-- Every source instruction is an ordinary forward call or a known matrix step. -/
theorem ramseyPreparedTrial_forward_only (U0 G1 G2 G3 W : Matrix (Fin d) (Fin d) ℂ)
    (q : ℕ) (s : PreparedStep (Fin d)) (hs : s ∈ ramseyPreparedTrial U0 G1 G2 G3 W q) :
    s = .dataForward ∨ ∃ V, s = .gate V := by
  rcases List.mem_append.mp hs with hs | hs
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hs
    have hn := (localPinchingWord_repeat_semantics_cost
      (1 : Matrix (Fin d) (Fin d) ℂ) U0 G1 G2 G3 q).2.2.2 c hc
    cases c with
    | forward => exact Or.inl rfl
    | gate V => exact Or.inr ⟨V, rfl⟩
    | backward => exact (hn rfl).elim
  · exact Or.inr ⟨W, List.mem_singleton.mp hs⟩

/-- Known gatewise legality is proved for the literal prepared program. -/
theorem ramseyPreparedTrial_valid (U0 G1 G2 G3 W : Matrix (Fin d) (Fin d) ℂ)
    (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hG1 : G1 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hG2 : G2 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hG3 : G3 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hW : W ∈ Matrix.unitaryGroup (Fin d) ℂ) (q : ℕ) :
    PreparedCircuitValid (ramseyPreparedTrial U0 G1 G2 G3 W q) := by
  have hU0adj := Qatlib.Concepts.Execution.WorkspaceCP.adjoint_unitary hU0
  have hlocal : ∀ s ∈ localPinchingWord U0 G1 G2 G3,
      PreparedInstructionValid (preparedOfAdjoint s) := by
    simp [localPinchingWord, preparedOfAdjoint, PreparedInstructionValid, hU0adj, hG1, hG2, hG3]
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hc
    change s ∈ (List.replicate q (localPinchingWord U0 G1 G2 G3)).flatten at hs
    obtain ⟨word, hw, hs⟩ := List.mem_flatten.mp hs
    have heq := List.eq_of_mem_replicate hw
    subst word
    exact hlocal s hs
  · have heq : c = .gate W := List.mem_singleton.mp hc
    subst c
    exact hW

/-- The actual full-space POVM's square-root Kraus operators. -/
noncomputable def ramseyReadoutKraus (ep em : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (hp : Qatlib.Foundations.PureStateMath.Normalized ep) (hm : Qatlib.Foundations.PureStateMath.Normalized em) (hpm : Qatlib.Foundations.PureStateMath.Inner ep em = 0)
    (axis b : Bool) : Matrix (Fin d) (Fin d) ℂ :=
  ((ramseyPOVM ep em hp hm hpm axis).mats b ^ (1 / 2 : ℝ)).mat

/-- The readout retains all complementary-space mass. -/
theorem ramseyReadoutKraus_complete (ep em : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (hp : Qatlib.Foundations.PureStateMath.Normalized ep) (hm : Qatlib.Foundations.PureStateMath.Normalized em) (hpm : Qatlib.Foundations.PureStateMath.Inner ep em = 0) (axis : Bool) :
    ∑ b, (ramseyReadoutKraus ep em hp hm hpm axis b).conjTranspose *
      ramseyReadoutKraus ep em hp hm hpm axis b = 1 :=
  povm_sqrt_complete (ramseyPOVM ep em hp hm hpm axis)

private theorem ramseyReadoutKraus_mass (ep em : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (hp : Qatlib.Foundations.PureStateMath.Normalized ep) (hm : Qatlib.Foundations.PureStateMath.Normalized em) (hpm : Qatlib.Foundations.PureStateMath.Inner ep em = 0)
    (axis b : Bool) (psi : Qatlib.Foundations.PureStateMath.QState (Fin d)) :
    Qatlib.Foundations.PureStateMath.MeasureProb (ApplyGate (ramseyReadoutKraus ep em hp hm hpm axis b) psi) Finset.univ =
      instrumentProb (Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.ofPOVM (ramseyPOVM ep em hp hm hpm axis)) (outerProduct psi) b := by
  change _ = (Matrix.trace (conjBranch (ramseyReadoutKraus ep em hp hm hpm axis b)
    (outerProduct psi))).re
  rw [conjBranch_outerProduct, trace_outerProduct]
  rfl

/-- Whole-register Born mass after the actual heterogeneous forward preparations. -/
noncomputable def ramseyFreshMass (U U0 G1 G2 G3 W : Matrix (Fin d) (Fin d) ℂ)
    (zero : Fin d) (ep em : Qatlib.Foundations.PureStateMath.QState (Fin d)) (hp : Qatlib.Foundations.PureStateMath.Normalized ep) (hm : Qatlib.Foundations.PureStateMath.Normalized em)
    (hpm : Qatlib.Foundations.PureStateMath.Inner ep em = 0) {n : ℕ} (q : Fin n → ℕ) (axis : Fin n → Bool)
    (omega : Fin n → Bool) : ℝ :=
  freshFamilyMass U 1 (fun i => ramseyPreparedTrial U0 G1 G2 G3 W (q i)) zero
    (fun i => ramseyReadoutKraus ep em hp hm hpm (axis i)) (encodeFreshOutcomes n omega)

/-- The executed full-record law factors into the same one-trial instruments as G16. -/
theorem ramsey_fresh_mass_eq_product
    (d : ℕ) (U U0 G1 G2 G3 W : Matrix (Fin d) (Fin d) ℂ)
    (zero : Fin d) (ep em : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (hp : Qatlib.Foundations.PureStateMath.Normalized ep) (hm : Qatlib.Foundations.PureStateMath.Normalized em) (hpm : Qatlib.Foundations.PureStateMath.Inner ep em = 0)
    (n : ℕ) (q : Fin n → ℕ) (axis : Fin n → Bool) (omega : Fin n → Bool) :
    ramseyFreshMass U U0 G1 G2 G3 W zero ep em hp hm hpm q axis omega =
      ∏ i, instrumentProb (Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.ofPOVM (ramseyPOVM ep em hp hm hpm (axis i)))
        (outerProduct (Run U (RepeatCircuit (ramseyForwardWord U0 G1 G2 G3) (q i))
          (ApplyGate W (Qatlib.Foundations.PureStateMath.Ket zero)))) (omega i) := by
  rw [ramseyFreshMass, freshFamilyMass_eq_prod]
  simp only [freshOutcomeAt_encode, ramseyPreparedTrial_run, ramseyReadoutKraus_mass]

/-- The full heterogeneous readout, not just its restriction to the two signal vectors. -/
theorem ramsey_fresh_kraus_complete (ep em : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (hp : Qatlib.Foundations.PureStateMath.Normalized ep) (hm : Qatlib.Foundations.PureStateMath.Normalized em) (hpm : Qatlib.Foundations.PureStateMath.Inner ep em = 0)
    (n : ℕ) (axis : Fin n → Bool) :
    let K := fun i => ramseyReadoutKraus ep em hp hm hpm (axis i)
    ∑ os, (freshFamilyKraus n K os).conjTranspose * freshFamilyKraus n K os = 1 :=
  freshFamilyKraus_complete n _ (fun i => ramseyReadoutKraus_complete ep em hp hm hpm (axis i))

/-- The same compiled preparations charge every forward call and every known input gate. -/
theorem ramsey_fresh_counts (U0 G1 G2 G3 W : Matrix (Fin d) (Fin d) ℂ)
    (n : ℕ) (q : Fin n → ℕ) :
    let cs := compileFreshFamily n (fun i => ramseyPreparedTrial U0 G1 G2 G3 W (q i))
    freshDataQueries cs = 4 * (∑ i, q i) ∧ freshInputQueries cs = 0 ∧
      freshFixedGates cs = 10 * (∑ i, q i) + n := by
  dsimp only
  rcases compileFreshFamily_counts n (fun i => ramseyPreparedTrial U0 G1 G2 G3 W (q i)) with
    ⟨hq, hp, hg⟩
  refine ⟨hq.trans ?_, hp.trans ?_, hg.trans ?_⟩
  · calc
      _ = ∑ i, 4 * q i := Finset.sum_congr rfl fun i _ =>
        (ramseyPreparedTrial_counts U0 G1 G2 G3 W (q i)).1
      _ = _ := (Finset.mul_sum _ _ _).symm
  · exact Finset.sum_eq_zero fun i _ =>
      (ramseyPreparedTrial_counts U0 G1 G2 G3 W (q i)).2.1
  · calc
      _ = ∑ i, (10 * q i + 1) := Finset.sum_congr rfl fun i _ =>
        (ramseyPreparedTrial_counts U0 G1 G2 G3 W (q i)).2.2
      _ = _ := by simp [Finset.sum_add_distrib, ← Finset.mul_sum]

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation

namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation

open Qatlib Matrix

section PhysicalFamilies
variable {d : ℕ} (U U0 G1 G2 G3 : Matrix (Fin d) (Fin d) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hG1 : G1 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hG2 : G2 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hG3 : G3 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (ep em psi : Qatlib.Foundations.PureStateMath.QState (Fin d)) (hp : Qatlib.Foundations.PureStateMath.Normalized ep) (hm : Qatlib.Foundations.PureStateMath.Normalized em)
    (hpm : Qatlib.Foundations.PureStateMath.Inner ep em = 0) (hpsi : Qatlib.Foundations.PureStateMath.Normalized psi)

/-- A finite law induced by G16's proved physical execution, not a supplied certificate. -/
noncomputable def ramseyOutcomeLaw (q : ℕ) (axis : Bool) : FinDist Bool where
  prob b := instrumentProb (Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.ofPOVM (ramseyPOVM ep em hp hm hpm axis))
    (outerProduct (Run U (RepeatCircuit (ramseyForwardWord U0 G1 G2 G3) q) psi)) b
  nonneg := (ramsey_executed_probability_and_cost d U U0 G1 G2 G3 hU hU0 hG1 hG2 hG3
    ep em psi hp hm hpm hpsi q axis).1
  sum_one := (ramsey_executed_probability_and_cost d U U0 G1 G2 G3 hU hU0 hG1 hG2 hG3
    ep em psi hp hm hpm hpsi q axis).2.1

end PhysicalFamilies

section KnownPreparedFamilies
variable {d : ℕ} (U U0 G1 G2 G3 W : Matrix (Fin d) (Fin d) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hG1 : G1 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hG2 : G2 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hG3 : G3 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hW : W ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (zero : Fin d) (ep em : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (hp : Qatlib.Foundations.PureStateMath.Normalized ep) (hm : Qatlib.Foundations.PureStateMath.Normalized em) (hpm : Qatlib.Foundations.PureStateMath.Inner ep em = 0)

include hU hU0 hG1 hG2 hG3 hW in
/-- The literal whole-workspace preparation is physically unitary. -/
theorem ramsey_fresh_program_unitary (n : ℕ) (q : Fin n → ℕ) :
    evaluateFresh U 1 (compileFreshFamily n (fun i => ramseyPreparedTrial U0 G1 G2 G3 W (q i))) ∈
      Matrix.unitaryGroup (FreshRegister (Fin d) n) ℂ :=
  evaluateFreshFamily_unitary hU (Matrix.unitaryGroup _ _).one_mem n _
    (fun i => ramseyPreparedTrial_valid U0 G1 G2 G3 W hU0 hG1 hG2 hG3 hW (q i))

/-- Independence and each coordinate's physical law follow from the same executed batch. -/
theorem ramsey_fresh_mass_law {n : ℕ} (q : Fin n → ℕ)
    (axis : Fin n → Bool) (omega : Fin n → Bool) :
    ramseyFreshMass U U0 G1 G2 G3 W zero ep em hp hm hpm q axis omega =
      (independentSampleLaw (fun i => ramseyOutcomeLaw U U0 G1 G2 G3 hU hU0 hG1 hG2 hG3
        ep em (ApplyGate W (Qatlib.Foundations.PureStateMath.Ket zero)) hp hm hpm
        (normalized_applyGate hW (normalized_ket zero)) (q i) (axis i))).prob omega :=
  ramsey_fresh_mass_eq_product d U U0 G1 G2 G3 W zero ep em hp hm hpm n q axis omega

/-- A normalized finite distribution with actual whole-workspace Born masses as its fields. -/
noncomputable def ramseyFreshLaw {n : ℕ} (q : Fin n → ℕ) (axis : Fin n → Bool) :
    FinDist (Fin n → Bool) where
  prob := ramseyFreshMass U U0 G1 G2 G3 W zero ep em hp hm hpm q axis
  nonneg omega := freshFamilyMass_nonneg U 1 _ zero _ (encodeFreshOutcomes n omega)
  sum_one := by
    simp_rw [ramsey_fresh_mass_law U U0 G1 G2 G3 W hU hU0 hG1 hG2 hG3 hW
      zero ep em hp hm hpm]
    exact (independentSampleLaw _).sum_one

open scoped Classical in
/-- Finite Hoeffding for actual fresh readouts, centered on the actual instrument's mean. -/
theorem ramsey_fresh_average_tail (q : ℕ) (axis : Bool) (n : ℕ) (delta : ℝ)
    (hn : 0 < n) (hd0 : 0 < delta) (hd1 : delta < 1) :
    let p := ramseyOutcomeLaw U U0 G1 G2 G3 hU hU0 hG1 hG2 hG3
      ep em (ApplyGate W (Qatlib.Foundations.PureStateMath.Ket zero)) hp hm hpm
      (normalized_applyGate hW (normalized_ket zero)) q axis
    (∑ omega ∈ Finset.univ.filter (fun omega : Fin n → Bool =>
      Real.sqrt (Real.log (2 / delta) / (2 * (n : ℝ))) ≤
        |Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist.avg (fun b => if b then (1 : ℝ) else 0) omega - p.prob true|),
      ramseyFreshMass U U0 G1 G2 G3 W zero ep em hp hm hpm
        (fun _ => q) (fun _ => axis) omega) ≤ delta := by
  let p := ramseyOutcomeLaw U U0 G1 G2 G3 hU hU0 hG1 hG2 hG3
    ep em (ApplyGate W (Qatlib.Foundations.PureStateMath.Ket zero)) hp hm hpm
    (normalized_applyGate hW (normalized_ket zero)) q axis
  have ht := finite_iid_bounded_average_tail p (fun b => if b then (1 : ℝ) else 0)
    n 1 delta hn (by norm_num) hd0 hd1 (by intro b; cases b <;> norm_num)
  have hmean : p.expect (fun b => if b then (1 : ℝ) else 0) = p.prob true := by
    simp [Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist.expect]
  dsimp only
  simp_rw [ramsey_fresh_mass_law U U0 G1 G2 G3 W hU hU0 hG1 hG2 hG3 hW zero ep em hp hm hpm]
  change p.probEvent (fun omega : Fin n → Bool =>
    Real.sqrt (Real.log (2 / delta) / (2 * (n : ℝ))) ≤
      |Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist.avg (fun b => if b then (1 : ℝ) else 0) omega - p.prob true|) ≤ delta
  simpa only [one_pow, one_mul, hmean] using ht

open scoped Classical in
/-- Heterogeneous powers and axes share a concentration theorem for their actual joint law. -/
theorem ramsey_fresh_bounded_differences_tail (n : ℕ) (q : Fin n → ℕ) (axis : Fin n → Bool)
    (f : (Fin n → Bool) → ℝ) (c : Fin n → ℝ) (u : ℝ)
    (hc : ∀ i, 0 ≤ c i) (hs : 0 < ∑ i, (c i)^2) (hu : 0 < u)
    (hf : ∀ i omega tau, (∀ j, j ≠ i → omega j = tau j) → |f omega - f tau| ≤ c i) :
    let p := independentSampleLaw (fun i => ramseyOutcomeLaw U U0 G1 G2 G3 hU hU0 hG1 hG2 hG3
      ep em (ApplyGate W (Qatlib.Foundations.PureStateMath.Ket zero)) hp hm hpm
      (normalized_applyGate hW (normalized_ket zero)) (q i) (axis i))
    (∑ omega ∈ Finset.univ.filter (fun omega : Fin n → Bool => u ≤ |f omega - p.expect f|),
      ramseyFreshMass U U0 G1 G2 G3 W zero ep em hp hm hpm q axis omega) ≤
        2 * Real.exp (-2 * u^2 / (∑ i, (c i)^2)) := by
  dsimp only
  simp_rw [ramsey_fresh_mass_law U U0 G1 G2 G3 W hU hU0 hG1 hG2 hG3 hW zero ep em hp hm hpm]
  exact (finite_product_bounded_differences_tail Bool n _ f c u hc hs hu hf).2

end KnownPreparedFamilies
end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation

namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Qatlib Matrix
open scoped Classical BigOperators

/-- Each block has one dyadic level and one readout axis. -/
abbrev RamseyScheduleBlock (L : ℕ) := Fin (L + 1) × Bool
/-- Every physical shot has its own register; no padding queries are hidden. -/
abbrev RamseyScheduleSlot (L : ℕ) :=
  Σ b : RamseyScheduleBlock L, Fin (ramseyShotCount L b.1)
abbrev RamseyScheduleRecord (L : ℕ) :=
  (b : RamseyScheduleBlock L) → Fin (ramseyShotCount L b.1) → Bool
noncomputable def ramseyScheduleSize (L : ℕ) : ℕ := Fintype.card (RamseyScheduleSlot L)
noncomputable def ramseyScheduleIndex (L : ℕ) :
    RamseyScheduleSlot L ≃ Fin (ramseyScheduleSize L) := Fintype.equivFin _
noncomputable def ramseySchedulePower (L : ℕ) (i : Fin (ramseyScheduleSize L)) : ℕ :=
  2 ^ ((ramseyScheduleIndex L).symm i).1.1.val
noncomputable def ramseyScheduleAxis (L : ℕ) (i : Fin (ramseyScheduleSize L)) : Bool :=
  ((ramseyScheduleIndex L).symm i).1.2

/-- Reindex every record, including zero-mass records, into the actual register order. -/
noncomputable def ramseyScheduleRecordsEquiv (L : ℕ) :
    RamseyScheduleRecord L ≃ (Fin (ramseyScheduleSize L) → Bool) where
  toFun omega i := omega ((ramseyScheduleIndex L).symm i).1 ((ramseyScheduleIndex L).symm i).2
  invFun omega b k := omega (ramseyScheduleIndex L ⟨b, k⟩)
  left_inv omega := by
    funext b k
    exact congrArg (fun t : RamseyScheduleSlot L => omega t.1 t.2)
      ((ramseyScheduleIndex L).symm_apply_apply ⟨b, k⟩)
  right_inv omega := by funext i; simp

/-- The full literal schedule in the located ordinary-query syntax. -/
noncomputable def ramseyScheduledProgram {d : ℕ} (U0 G1 G2 G3 W : Matrix (Fin d) (Fin d) ℂ)
    (L : ℕ) : List (FreshStep (Fin d) (ramseyScheduleSize L)) :=
  compileFreshFamily _ (fun i => ramseyPreparedTrial U0 G1 G2 G3 W (ramseySchedulePower L i))

/-- Every scheduled source is ordinary forward U or an explicit known matrix gate. -/
theorem ramsey_scheduled_forward_only {d : ℕ}
    (U0 G1 G2 G3 W : Matrix (Fin d) (Fin d) ℂ) (L : ℕ) :
    ∀ s ∈ ramseyScheduledProgram U0 G1 G2 G3 W L,
      s.source = Qatlib.Concepts.LchsSimulation.StaticLchs.PreparedStep.dataForward ∨ ∃ V, s.source = Qatlib.Concepts.LchsSimulation.StaticLchs.PreparedStep.gate V := by
  intro s hs
  obtain ⟨i, hi⟩ := compileFreshFamily_source _ _ s hs
  exact ramseyPreparedTrial_forward_only U0 G1 G2 G3 W (ramseySchedulePower L i) s.source hi

/-- The old arithmetic budget counts precisely the newly executed all-level program. -/
theorem ramsey_scheduled_queries {d : ℕ} (U0 G1 G2 G3 W : Matrix (Fin d) (Fin d) ℂ) (L : ℕ) :
    freshDataQueries (ramseyScheduledProgram U0 G1 G2 G3 W L) =
      dyadicQueryCount L (ramseyShotCount L) := by
  rw [ramseyScheduledProgram, (ramsey_fresh_counts U0 G1 G2 G3 W _ _).1]
  have hi : (∑ i, ramseySchedulePower L i) = ∑ t : RamseyScheduleSlot L, 2 ^ t.1.1.val :=
    (ramseyScheduleIndex L).symm.sum_comp (fun t => 2 ^ t.1.1.val)
  rw [hi, Fintype.sum_sigma, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_bool,
    nsmul_eq_mul, Nat.cast_id]
  rw [← Finset.mul_sum]
  rw [Fin.sum_univ_eq_sum_range (fun j => ramseyShotCount L j * (2 : ℕ)^j)]
  unfold dyadicQueryCount
  ring

/-- This is a Born mass from the whole compiled experiment, not a product definition. -/
noncomputable def ramseyScheduledMass {d : ℕ} (U U0 G1 G2 G3 W : Matrix (Fin d) (Fin d) ℂ)
    (zero : Fin d) (ep em : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (hp : Qatlib.Foundations.PureStateMath.Normalized ep) (hm : Qatlib.Foundations.PureStateMath.Normalized em) (hpm : Qatlib.Foundations.PureStateMath.Inner ep em = 0)
    (L : ℕ) (omega : RamseyScheduleRecord L) : ℝ :=
  ramseyFreshMass U U0 G1 G2 G3 W zero ep em hp hm hpm
    (ramseySchedulePower L) (ramseyScheduleAxis L) (ramseyScheduleRecordsEquiv L omega)

section ScheduledPhysical
variable {d : ℕ} (U U0 G1 G2 G3 W : Matrix (Fin d) (Fin d) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hG1 : G1 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hG2 : G2 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hG3 : G3 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hW : W ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (zero : Fin d) (ep em : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (hp : Qatlib.Foundations.PureStateMath.Normalized ep) (hm : Qatlib.Foundations.PureStateMath.Normalized em) (hpm : Qatlib.Foundations.PureStateMath.Inner ep em = 0)

noncomputable def ramseyScheduleBlockLaw (L : ℕ) (b : RamseyScheduleBlock L) : FinDist Bool :=
  ramseyOutcomeLaw U U0 G1 G2 G3 hU hU0 hG1 hG2 hG3 ep em (ApplyGate W (Qatlib.Foundations.PureStateMath.Ket zero))
    hp hm hpm (normalized_applyGate hW (normalized_ket zero)) (2 ^ b.1.val) b.2

/-- The full record is a product of blocks only after the actual Born law is proved. -/
theorem ramsey_scheduled_mass_product (L : ℕ) (omega : RamseyScheduleRecord L) :
    ramseyScheduledMass U U0 G1 G2 G3 W zero ep em hp hm hpm L omega =
      ∏ b, (ramseyScheduleBlockLaw U U0 G1 G2 G3 W hU hU0 hG1 hG2 hG3 hW
        zero ep em hp hm hpm L b).probOf (omega b) := by
  rw [ramseyScheduledMass, ramsey_fresh_mass_eq_product]
  change (∏ i, (ramseyScheduleBlockLaw U U0 G1 G2 G3 W hU hU0 hG1 hG2 hG3 hW
    zero ep em hp hm hpm L ((ramseyScheduleIndex L).symm i).1).prob
      (omega ((ramseyScheduleIndex L).symm i).1 ((ramseyScheduleIndex L).symm i).2)) = _
  rw [(ramseyScheduleIndex L).symm.prod_comp (fun t =>
    (ramseyScheduleBlockLaw U U0 G1 G2 G3 W hU hU0 hG1 hG2 hG3 hW
      zero ep em hp hm hpm L t.1).prob (omega t.1 t.2)), Fintype.prod_sigma]
  rfl

include hU hU0 hG1 hG2 hG3 hW in
/-- Normalization includes every fine-stage record, not only successful records. -/
theorem ramsey_scheduled_mass_sum (L : ℕ) :
    (∑ omega, ramseyScheduledMass U U0 G1 G2 G3 W zero ep em hp hm hpm L omega) = 1 := by
  simp_rw [ramsey_scheduled_mass_product U U0 G1 G2 G3 W hU hU0 hG1 hG2 hG3 hW zero ep em hp hm hpm]
  rw [← Fintype.prod_sum]
  simp only [Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist.sum_probOf, Finset.prod_const_one]

include hU hU0 hG1 hG2 hG3 hW in
/-- Unitarity is proved for the same full schedule whose queries are counted. -/
theorem ramsey_scheduled_program_unitary (L : ℕ) :
    evaluateFresh U 1 (ramseyScheduledProgram U0 G1 G2 G3 W L) ∈
      Matrix.unitaryGroup (FreshRegister (Fin d) (ramseyScheduleSize L)) ℂ :=
  ramsey_fresh_program_unitary U U0 G1 G2 G3 W hU hU0 hG1 hG2 hG3 hW _ _

/-- The actual fine-stage program has the original no-extra-log worst-query bound. -/
theorem ramsey_scheduled_query_bound (epsilon : ℝ) (he0 : 0 < epsilon) (he1 : epsilon < 1 / 4) :
    (freshDataQueries (ramseyScheduledProgram U0 G1 G2 G3 W (ramseyFinalLevel epsilon)) : ℝ) <
      40000 / epsilon := by
  rw [ramsey_scheduled_queries]
  exact ramsey_fine_query_count epsilon he0 he1

end ScheduledPhysical
end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation

namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Qatlib Matrix
open scoped Classical BigOperators

/-- The signed empirical mean is computed only from observed Boolean outcomes. -/
noncomputable def ramseySignedAverage {n : ℕ} (omega : Fin n → Bool) : ℝ :=
  2 * Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist.avg (fun b => if b then (1 : ℝ) else 0) omega - 1

/-- Every block of the literal schedule attains signed error 1/16 about its actual mean. -/
theorem ramsey_shots_success (p : FinDist Bool) (L j : ℕ) :
    1 - ramseyStageFailure L j ≤ p.probEvent
      (fun omega : Fin (ramseyShotCount L j) → Bool =>
        |ramseySignedAverage omega - (2 * p.prob true - 1)| < 1 / 16) := by
  let good := fun omega : Fin (ramseyShotCount L j) → Bool =>
    |ramseySignedAverage omega - (2 * p.prob true - 1)| < 1 / 16
  have ht := finite_iid_bounded_average_tail p (fun b => if b then (1 : ℝ) else 0)
    (ramseyShotCount L j) 1 (ramseyStageFailure L j) (ramsey_shot_count_pos L j)
    (by norm_num) (ramsey_stage_failure_pos L j) (ramsey_stage_failure_lt_one L j)
    (by intro b; cases b <;> norm_num)
  have hmean : p.expect (fun b => if b then (1 : ℝ) else 0) = p.prob true := by
    simp [Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist.expect]
  simp only [one_pow, one_mul, hmean] at ht
  have hb : p.probEvent (fun omega => ¬good omega) ≤ ramseyStageFailure L j := by
    apply le_trans ?_ ht
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro omega ho
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      have ho' : 1 / 16 ≤ |ramseySignedAverage omega - (2 * p.prob true - 1)| :=
        le_of_not_gt (Finset.mem_filter.mp ho).2
      have he : |ramseySignedAverage omega - (2 * p.prob true - 1)| =
          2 * |Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist.avg (fun b => if b then (1 : ℝ) else 0) omega - p.prob true| := by
        rw [ramseySignedAverage, show 2 * Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist.avg (fun b => if b then (1 : ℝ) else 0) omega - 1 -
          (2 * p.prob true - 1) = 2 * (Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist.avg (fun b => if b then (1 : ℝ) else 0) omega - p.prob true) by ring,
          abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      rw [he] at ho'
      exact (ramsey_shot_radius L j).trans (by linarith)
    · intro omega _ _
      exact Finset.prod_nonneg (fun i _ => p.nonneg (omega i))
  have hc := Qatlib.Concepts.AmplitudeCore.InvFreeSampling.probEvent_compl p good
  change 1 - ramseyStageFailure L j ≤ p.probEvent good
  linarith

/-- Total classical postprocessing, defined on bad records as well. -/
noncomputable def ramseyScheduleMean (L : ℕ) (omega : RamseyScheduleRecord L)
    (axis : Bool) (j : ℕ) : ℝ :=
  if h : j ≤ L then ramseySignedAverage (omega (⟨j, by omega⟩, axis)) else 0

noncomputable def ramseyScheduledEstimate (L : ℕ) (omega : RamseyScheduleRecord L) : ℝ :=
  ramseyPhaseUnwrap (ramseyScheduleMean L omega false) (ramseyScheduleMean L omega true) L

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation

namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Qatlib Matrix
open scoped Classical BigOperators

private theorem product_failure_union {I : Type} [DecidableEq I]
    (p : I → ℝ) (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i ≤ 1) (s : Finset I) :
    1 - ∑ i ∈ s, (1 - p i) ≤ ∏ i ∈ s, p i := by
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hz : 0 ≤ ∑ i ∈ s, (1 - p i) := Finset.sum_nonneg (fun i _ => sub_nonneg.mpr (h1 i))
    have hm := mul_le_mul_of_nonneg_left ih (h0 a)
    have hc := mul_le_mul_of_nonneg_right (h1 a) hz
    nlinarith

section ScheduledStatistics
variable {d : ℕ} (U U0 G1 G2 G3 W : Matrix (Fin d) (Fin d) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hG1 : G1 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hG2 : G2 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hG3 : G3 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hW : W ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (zero : Fin d) (ep em : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (hp : Qatlib.Foundations.PureStateMath.Normalized ep) (hm : Qatlib.Foundations.PureStateMath.Normalized em) (hpm : Qatlib.Foundations.PureStateMath.Inner ep em = 0)

/-- All actual signed means are simultaneously estimated by the same physical record. -/
theorem ramsey_scheduled_all_good (L : ℕ) :
    23 / 24 ≤ ∑ omega ∈ Finset.univ.filter (fun omega : RamseyScheduleRecord L =>
      ∀ b, |ramseySignedAverage (omega b) -
        (2 * (ramseyScheduleBlockLaw U U0 G1 G2 G3 W hU hU0 hG1 hG2 hG3 hW
          zero ep em hp hm hpm L b).prob true - 1)| < 1 / 16),
      ramseyScheduledMass U U0 G1 G2 G3 W zero ep em hp hm hpm L omega := by
  let p := ramseyScheduleBlockLaw U U0 G1 G2 G3 W hU hU0 hG1 hG2 hG3 hW zero ep em hp hm hpm L
  let good := fun b : RamseyScheduleBlock L => fun omega : Fin (ramseyShotCount L b.1) → Bool =>
    |ramseySignedAverage omega - (2 * (p b).prob true - 1)| < 1 / 16
  have hf : (∑ omega ∈ Finset.univ.filter (fun omega : RamseyScheduleRecord L => ∀ b, good b (omega b)),
      ramseyScheduledMass U U0 G1 G2 G3 W zero ep em hp hm hpm L omega) =
        ∏ b, (p b).probEvent (good b) := by
    simp_rw [ramsey_scheduled_mass_product U U0 G1 G2 G3 W hU hU0 hG1 hG2 hG3 hW zero ep em hp hm hpm]
    simp only [Finset.sum_filter]
    rw [show (∑ omega : RamseyScheduleRecord L,
        if ∀ b, good b (omega b) then ∏ b, (p b).probOf (omega b) else 0) =
        ∑ omega : RamseyScheduleRecord L, ∏ b, if good b (omega b) then (p b).probOf (omega b) else 0 by
      apply Finset.sum_congr rfl
      intro omega _
      exact (Fintype.prod_ite_zero (p := fun b => good b (omega b))).symm]
    simp only [Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist.probEvent, Finset.sum_filter]
    exact (Fintype.prod_sum
      (fun (b : RamseyScheduleBlock L) (r : Fin (ramseyShotCount L b.1) → Bool) =>
        if good b r then (p b).probOf r else 0)).symm
  have hnonneg (b : RamseyScheduleBlock L) : 0 ≤ (p b).probEvent (good b) :=
    Finset.sum_nonneg (fun omega _ => Finset.prod_nonneg (fun i _ => (p b).nonneg (omega i)))
  have hleone (b : RamseyScheduleBlock L) : (p b).probEvent (good b) ≤ 1 := by
    calc
      _ ≤ ∑ omega : Fin (ramseyShotCount L b.1) → Bool, (p b).probOf omega := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro omega _ _
        exact Finset.prod_nonneg (fun i _ => (p b).nonneg (omega i))
      _ = 1 := (p b).sum_probOf _
  have hprod := product_failure_union (fun b => (p b).probEvent (good b)) hnonneg hleone Finset.univ
  have hloss : (∑ b, (1 - (p b).probEvent (good b))) ≤ 1 / 24 := by
    calc
      _ ≤ ∑ b : RamseyScheduleBlock L, ramseyStageFailure L b.1 := by
        apply Finset.sum_le_sum
        intro b _
        have hb := ramsey_shots_success (p b) L b.1
        change 1 - ramseyStageFailure L b.1 ≤ (p b).probEvent (good b) at hb
        linarith
      _ = 2 * ∑ j : Fin (L + 1), ramseyStageFailure L j := by
        rw [Fintype.sum_prod_type]
        simp [two_mul, Finset.sum_add_distrib]
      _ ≤ 1 / 24 := by linarith [ramsey_stage_failure_sum L]
  change 23 / 24 ≤ ∑ omega ∈ Finset.univ.filter (fun omega : RamseyScheduleRecord L =>
    ∀ b, good b (omega b)), ramseyScheduledMass U U0 G1 G2 G3 W zero ep em hp hm hpm L omega
  rw [hf]
  linarith

/-- The physical good event supplies the decoder's angle inputs; signal bias remains explicit. -/
theorem ramsey_scheduled_phase_success (L : ℕ) (theta : ℝ)
    (htheta : |theta| ≤ Real.pi / 4)
    (hsignal : ∀ b : RamseyScheduleBlock L,
      |(2 * (ramseyScheduleBlockLaw U U0 G1 G2 G3 W hU hU0 hG1 hG2 hG3 hW
        zero ep em hp hm hpm L b).prob true - 1) -
          (if b.2 then Real.sin ((2 : ℝ)^b.1.val * theta)
            else Real.cos ((2 : ℝ)^b.1.val * theta))| ≤ 1 / 16) :
    23 / 24 ≤ ∑ omega ∈ Finset.univ.filter (fun omega : RamseyScheduleRecord L =>
      |ramseyScheduledEstimate L omega - theta| ≤ Real.pi / (8 * (2 : ℝ)^L)),
      ramseyScheduledMass U U0 G1 G2 G3 W zero ep em hp hm hpm L omega := by
  have hg := ramsey_scheduled_all_good U U0 G1 G2 G3 W hU hU0 hG1 hG2 hG3 hW
    zero ep em hp hm hpm L
  apply hg.trans
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro omega ho
    have hgood := (Finset.mem_filter.mp ho).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hcoord (j : ℕ) (hj : j ≤ L) (axis : Bool) :
        |ramseyScheduleMean L omega axis j -
          (if axis then Real.sin ((2 : ℝ)^j * theta) else Real.cos ((2 : ℝ)^j * theta))| ≤ 1 / 8 := by
      let b : RamseyScheduleBlock L := (⟨j, by omega⟩, axis)
      have ht := (hgood b).le
      have hb := hsignal b

      rw [ramseyScheduleMean, dif_pos hj]
      change |ramseySignedAverage (omega b) -
        (if b.2 then Real.sin ((2 : ℝ)^b.1.val * theta) else Real.cos ((2 : ℝ)^b.1.val * theta))| ≤ 1 / 8
      have ha := abs_sub_le (ramseySignedAverage (omega b))
        (2 * (ramseyScheduleBlockLaw U U0 G1 G2 G3 W hU hU0 hG1 hG2 hG3 hW
          zero ep em hp hm hpm L b).prob true - 1)
        (if b.2 then Real.sin ((2 : ℝ)^b.1.val * theta) else Real.cos ((2 : ℝ)^b.1.val * theta))
      linarith
    exact ramsey_quadrature_unwrap_accuracy _ _ theta L htheta
      (fun j hj => by simpa only [Bool.false_eq_true, if_false] using hcoord j hj false)
      (fun j hj => by simpa only [if_true] using hcoord j hj true)
  · intro omega _ _
    exact (ramseyFreshLaw U U0 G1 G2 G3 W hU hU0 hG1 hG2 hG3 hW zero ep em hp hm hpm
      (ramseySchedulePower L) (ramseyScheduleAxis L)).nonneg (ramseyScheduleRecordsEquiv L omega)

/-- A conditional fine-stage guarantee: same Born record, total decoder, and actual query cap. -/
theorem ramsey_scheduled_fine_success_and_queries (epsilon theta : ℝ)
    (he0 : 0 < epsilon) (he1 : epsilon < 1 / 4) (htheta : |theta| ≤ Real.pi / 4)
    (hsignal : ∀ b : RamseyScheduleBlock (ramseyFinalLevel epsilon),
      |(2 * (ramseyScheduleBlockLaw U U0 G1 G2 G3 W hU hU0 hG1 hG2 hG3 hW
        zero ep em hp hm hpm (ramseyFinalLevel epsilon) b).prob true - 1) -
          (if b.2 then Real.sin ((2 : ℝ)^b.1.val * theta)
            else Real.cos ((2 : ℝ)^b.1.val * theta))| ≤ 1 / 16) :
    (23 / 24 ≤ ∑ omega ∈ Finset.univ.filter (fun omega : RamseyScheduleRecord (ramseyFinalLevel epsilon) =>
      |ramseyScheduledEstimate (ramseyFinalLevel epsilon) omega - theta| ≤ epsilon),
      ramseyScheduledMass U U0 G1 G2 G3 W zero ep em hp hm hpm (ramseyFinalLevel epsilon) omega) ∧
      (freshDataQueries (ramseyScheduledProgram U0 G1 G2 G3 W (ramseyFinalLevel epsilon)) : ℝ) <
        40000 / epsilon := by
  refine ⟨?_, ramsey_scheduled_query_bound U0 G1 G2 G3 W epsilon he0 he1⟩
  have hphase := ramsey_scheduled_phase_success U U0 G1 G2 G3 W hU hU0 hG1 hG2 hG3 hW
    zero ep em hp hm hpm (ramseyFinalLevel epsilon) theta htheta hsignal
  have hr : Real.pi / (8 * (2 : ℝ)^ramseyFinalLevel epsilon) ≤ epsilon := by
    have hl := (div_le_iff₀ (by positivity : 0 < 8 * epsilon)).mp
      (ramsey_final_power_lower epsilon he0)
    apply (div_le_iff₀ (by positivity : 0 < 8 * (2 : ℝ)^ramseyFinalLevel epsilon)).mpr
    nlinarith
  apply hphase.trans
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro omega ho
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((Finset.mem_filter.mp ho).2).trans hr⟩
  · intro omega _ _
    exact (ramseyFreshLaw U U0 G1 G2 G3 W hU hU0 hG1 hG2 hG3 hW zero ep em hp hm hpm
      (ramseySchedulePower (ramseyFinalLevel epsilon)) (ramseyScheduleAxis (ramseyFinalLevel epsilon))).nonneg
        (ramseyScheduleRecordsEquiv (ramseyFinalLevel epsilon) omega)

end ScheduledStatistics
end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation

namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Qatlib Matrix
open scoped Matrix.Norms.L2Operator

section CalibratedDynamics
variable {d : ℕ} (U U0 P Q H W : Matrix (Fin d) (Fin d) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hW : W ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hPid : P * P = P) (hQid : Q * Q = Q)
    (hPh : P.conjTranspose = P) (hQh : Q.conjTranspose = Q)
    (hPQ : P * Q = 0) (hQP : Q * P = 0) (hH : H.IsHermitian)
    (ζ : ℂ) (hζ : ‖ζ‖ = 1)
    (hres : U0.conjTranspose * U = ζ • NormedSpace.exp (Complex.I • H))
    (zero : Fin d) (ep em : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (hp : Qatlib.Foundations.PureStateMath.Normalized ep) (hm : Qatlib.Foundations.PureStateMath.Normalized em) (hpm : Qatlib.Foundations.PureStateMath.Inner ep em = 0)
    (lp lm : ℝ)
local notation "GP" => (1 : Matrix (Fin d) (Fin d) ℂ) - (2 : ℂ) • P
local notation "GQ" => (1 : Matrix (Fin d) (Fin d) ℂ) - (2 : ℂ) • Q
local notation "K" => P * H * P + Q * H * Q + (1 - P - Q) * H * (1 - P - Q)
variable
    (hkp : (P * H * P + Q * H * Q + (1 - P - Q) * H * (1 - P - Q)) *ᵥ ep = (lp : ℂ) • ep)
    (hkm : (P * H * P + Q * H * Q + (1 - P - Q) * H * (1 - P - Q)) *ᵥ em = (lm : ℂ) • em)
    (hprep : ApplyGate W (Qatlib.Foundations.PureStateMath.Ket zero) = ramseyPhaseState ep em 0)

include hU hU0 hW hPid hQid hPh hQh hPQ hQP hH hζ hres hkp hkm hprep in
/-- The G18 signal-bias premise is derived from the calibrated G15 dynamics. -/
theorem ramsey_calibrated_mean_bias (q : ℕ) (axis : Bool) :
    |(2 * instrumentProb (Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.ofPOVM (ramseyPOVM ep em hp hm hpm axis))
      (outerProduct (Run U (RepeatCircuit (ramseyForwardWord U0 GP GQ (GP * GQ)) q)
        (ApplyGate W (Qatlib.Foundations.PureStateMath.Ket zero)))) true - 1) -
      (if axis then Real.sin ((q : ℝ) * (4 * (lp - lm)))
        else Real.cos ((q : ℝ) * (4 * (lp - lm))))| ≤ 48 * (q : ℝ) * ‖H‖ ^ 2 := by
  have hGP := sign_gate_unitary P hPid hPh
  have hGQ := sign_gate_unitary Q hQid hQh
  have hG3 := (Matrix.unitaryGroup (Fin d) ℂ).mul_mem hGP hGQ
  let psi0 := ApplyGate W (Qatlib.Foundations.PureStateMath.Ket zero)
  let out := Run U (RepeatCircuit (ramseyForwardWord U0 GP GQ (GP * GQ)) q) psi0
  let M := localPinchingBlock U U0 GP GQ (GP * GQ)
  let E := NormedSpace.exp (Complex.I • ((4 * (q : ℂ)) • K))
  let c := (ζ ^ 4) ^ q
  let gamma := c * Complex.exp (((4 * (q : ℝ) * lm : ℝ) : ℂ) * Complex.I)
  have hn0 : Qatlib.Foundations.PureStateMath.Normalized psi0 := normalized_applyGate hW (normalized_ket zero)
  have hword : IsUnitaryCircuit (ramseyForwardWord U0 GP GQ (GP * GQ)) := by
    simp [ramseyForwardWord, Qatlib.Concepts.Execution.WorkspaceCP.adjoint_unitary hU0, hGP, hGQ, hG3]
  have hout : Qatlib.Foundations.PureStateMath.Normalized out := (hword.repeatCircuit q).normalized_run hU hn0
  have hgamma : ‖gamma‖ = 1 := by
    simp only [gamma, c, norm_mul, norm_pow, hζ, one_pow,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have herr : ‖M ^ q - c • E‖ ≤ 12 * (q : ℝ) * ‖H‖ ^ 2 :=
    local_pinching_calibrated_power_error d U U0 P Q H ζ hζ hres
      hPid hQid hPh hQh hPQ hQP hH q
  have hvec := Qatlib.Concepts.BlockEncoding.Postselection.stateVector_mulVec_norm_le (M ^ q - c • E) psi0
  have hn : ‖Qatlib.Concepts.BlockEncoding.Postselection.stateVector psi0‖ = 1 :=
    (normalized_iff_norm_toEuclidean_fromVec psi0).mp hn0
  rw [hn, mul_one] at hvec
  have hclose : ‖toEuclidean_fromVec (M ^ q *ᵥ psi0 - (c • E) *ᵥ psi0)‖ ≤
      12 * (q : ℝ) * ‖H‖ ^ 2 := by
    simpa only [Matrix.sub_mulVec, Qatlib.Concepts.BlockEncoding.Postselection.stateVector, toEuclidean_fromVec] using
      hvec.trans herr
  have he : E *ᵥ psi0 =
      Complex.exp (((4 * (q : ℝ) * lm : ℝ) : ℂ) * Complex.I) •
        ramseyPhaseState ep em ((q : ℝ) * (4 * (lp - lm))) := by
    dsimp only [E, psi0]
    rw [hprep]
    convert pinching_exponential_phase_state d K ep em lp lm (4 * (q : ℝ)) hkp hkm using 1
    · push_cast
      rfl
    · congr 2
      ring
  have hr : out = M ^ q *ᵥ psi0 :=
    (ramsey_forward_power_run_cost U U0 GP GQ (GP * GQ) q psi0).1
  rw [Matrix.smul_mulVec, he, smul_smul, ← hr] at hclose
  have hs := ramsey_signed_signal_error d ep em out hp hm hpm hout gamma hgamma
    (4 * (lp - lm)) q axis
  change ‖toEuclidean_fromVec (out - gamma •
    ramseyPhaseState ep em ((q : ℝ) * (4 * (lp - lm))))‖ ≤ _ at hclose
  exact hs.trans (by nlinarith [hclose])

include hU hU0 hW hPid hQid hPh hQh hPQ hQP hH hζ hres hkp hkm hprep in
open scoped Classical in
/-- Same executed fine program: calibrated dynamics supplies every signal-bias bound. -/
theorem ramsey_calibrated_fine_success_and_queries (epsilon : ℝ)
    (he0 : 0 < epsilon) (he1 : epsilon < 1 / 4)
    (htheta : |4 * (lp - lm)| ≤ Real.pi / 4)
    (hsmall : (2 : ℝ) ^ ramseyFinalLevel epsilon * ‖H‖ ^ 2 ≤ 1 / 768) :
    (23 / 24 ≤ ∑ omega ∈ Finset.univ.filter
      (fun omega : RamseyScheduleRecord (ramseyFinalLevel epsilon) =>
        |ramseyScheduledEstimate (ramseyFinalLevel epsilon) omega - 4 * (lp - lm)| ≤ epsilon),
      ramseyScheduledMass U U0 GP GQ (GP * GQ) W zero ep em hp hm hpm
        (ramseyFinalLevel epsilon) omega) ∧
    (freshDataQueries (ramseyScheduledProgram U0 GP GQ (GP * GQ) W
      (ramseyFinalLevel epsilon)) : ℝ) < 40000 / epsilon := by
  have hGP := sign_gate_unitary P hPid hPh
  have hGQ := sign_gate_unitary Q hQid hQh
  have hG3 := (Matrix.unitaryGroup (Fin d) ℂ).mul_mem hGP hGQ
  apply ramsey_scheduled_fine_success_and_queries U U0 GP GQ (GP * GQ) W
    hU hU0 hGP hGQ hG3 hW zero ep em hp hm hpm epsilon (4 * (lp - lm)) he0 he1 htheta
  intro b
  have hb := ramsey_calibrated_mean_bias U U0 P Q H W hU hU0 hW
    hPid hQid hPh hQh hPQ hQP hH ζ hζ hres zero ep em hp hm hpm lp lm hkp hkm hprep
    (2 ^ b.1.val) b.2
  have hj : b.1.val ≤ ramseyFinalLevel epsilon := Nat.le_of_lt_succ b.1.isLt
  have hpow : (2 : ℝ) ^ b.1.val ≤ (2 : ℝ) ^ ramseyFinalLevel epsilon :=
    pow_le_pow_right₀ (by norm_num) hj
  have hmulpow := mul_le_mul_of_nonneg_right hpow (sq_nonneg ‖H‖)
  have hbound : 48 * ((2 ^ b.1.val : ℕ) : ℝ) * ‖H‖ ^ 2 ≤ 1 / 16 := by
    push_cast
    nlinarith [hsmall]
  have htotal := hb.trans hbound
  simpa only [ramseyScheduleBlockLaw, ramseyOutcomeLaw, Nat.cast_pow, Nat.cast_ofNat] using htotal

end CalibratedDynamics
end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation

namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Qatlib Matrix
open scoped Matrix.Norms.L2Operator

/-- The amplitude report uses no unknown residual, eigenvalue, or global phase. -/
noncomputable def ramseyAmplitudeEstimate {d : ℕ} (P U0 : Matrix (Fin d) (Fin d) ℂ)
    (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (g : ℝ) (L : ℕ) (omega : RamseyScheduleRecord L) : ℝ :=
  localAmplitudeReport (localBaseAmplitude P U0 v) g (ramseyScheduledEstimate L omega)

private theorem amplitude_precision_conditions (alpha epsilon h : ℝ)
    (ha0 : 0 < alpha) (ha1 : alpha ≤ 1) (he0 : 0 < epsilon) (he1 : epsilon < 1 / 4)
    (hh0 : 0 ≤ h) (hh : h^2 ≤ alpha^2 * epsilon / 768) :
    (2 : ℝ)^ramseyFinalLevel epsilon * h^2 ≤ 1 / 768 ∧
      h ≤ alpha / 4 ∧ h ≤ 1 / 32 ∧ 3 * h^2 / alpha ≤ epsilon / 2 := by
  have ha2 : alpha^2 ≤ 1 := by nlinarith
  have haa : alpha^2 ≤ alpha := by nlinarith
  have ham := mul_le_mul_of_nonneg_right ha2 he0.le
  have hat := mul_le_mul_of_nonneg_left he1.le (sq_nonneg alpha)
  have hquarter : h ≤ alpha / 4 := by nlinarith
  have hbound : h ≤ 1 / 32 := by nlinarith
  have hpower : (2 : ℝ)^ramseyFinalLevel epsilon < 1 / epsilon := by
    apply (ramsey_final_power_upper epsilon he0 he1).trans
    apply (div_lt_div_iff₀ (by positivity : 0 < 4 * epsilon) he0).mpr
    nlinarith [Real.pi_lt_four]
  refine ⟨?_, hquarter, hbound, ?_⟩
  · calc
      _ ≤ (2 : ℝ)^ramseyFinalLevel epsilon * (alpha^2 * epsilon / 768) :=
        mul_le_mul_of_nonneg_left hh (by positivity)
      _ ≤ (1 / epsilon) * (alpha^2 * epsilon / 768) :=
        mul_le_mul_of_nonneg_right hpower.le (by positivity)
      _ = alpha^2 / 768 := by field_simp
      _ ≤ 1 / 768 := by linarith
  · apply (div_le_iff₀ ha0).mpr
    have hma := mul_le_mul_of_nonneg_right haa he0.le
    nlinarith

open scoped Classical in
/-- Original Hilbert amplitude success on the same physical fine experiment.
The calibration and known gradient decomposition remain explicit structural inputs. -/
theorem ramsey_calibrated_amplitude_success_and_queries
    (d : ℕ) (Pi U U0 H W : Matrix (Fin d) (Fin d) ℂ) (v ep em : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (hPi : IsOrthogonalProjector Pi) (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hU0 : U0 ∈ Matrix.unitaryGroup (Fin d) ℂ) (hW : W ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hH : H.IsHermitian) (hv : Qatlib.Foundations.PureStateMath.Normalized v)
    (hp : Qatlib.Foundations.PureStateMath.Normalized ep) (hm : Qatlib.Foundations.PureStateMath.Normalized em) (hpm : Qatlib.Foundations.PureStateMath.Inner ep em = 0)
    (z : ℂ) (hz : ‖z‖ = 1)
    (hres : U0.conjTranspose * U = z • NormedSpace.exp (Complex.I • H))
    (zero : Fin d) (hprep : ApplyGate W (Qatlib.Foundations.PureStateMath.Ket zero) = ramseyPhaseState ep em 0)
    (g : ℝ) (hg : |g| ≤ 1)
    (hgrad : localAmplitudeGradient Pi U0 v = (g : ℂ) • (outerProduct ep - outerProduct em))
    (alpha epsilon : ℝ) (ha0 : 0 < alpha) (ha1 : alpha ≤ 1)
    (hbase : alpha / 2 ≤ localBaseAmplitude Pi U0 v)
    (he0 : 0 < epsilon) (he1 : epsilon < 1 / 4)
    (hsmall : ‖H‖^2 ≤ alpha^2 * epsilon / 768) :
    let GP := (1 : Matrix (Fin d) (Fin d) ℂ) - (2 : ℂ) • outerProduct ep
    let GQ := (1 : Matrix (Fin d) (Fin d) ℂ) - (2 : ℂ) • outerProduct em
    (23 / 24 ≤ ∑ omega ∈ Finset.univ.filter
      (fun omega : RamseyScheduleRecord (ramseyFinalLevel epsilon) =>
        |ramseyAmplitudeEstimate Pi U0 v g (ramseyFinalLevel epsilon) omega -
          localBaseAmplitude Pi U v| ≤ epsilon),
      ramseyScheduledMass U U0 GP GQ (GP * GQ) W zero ep em hp hm hpm
        (ramseyFinalLevel epsilon) omega) ∧
      (freshDataQueries (ramseyScheduledProgram U0 GP GQ (GP * GQ) W
        (ramseyFinalLevel epsilon)) : ℝ) < 40000 / epsilon := by
  let P := outerProduct ep
  let Q := outerProduct em
  let GP := (1 : Matrix (Fin d) (Fin d) ℂ) - (2 : ℂ) • P
  let GQ := (1 : Matrix (Fin d) (Fin d) ℂ) - (2 : ℂ) • Q
  let lp := (Qatlib.Foundations.PureStateMath.Inner ep (H *ᵥ ep)).re
  let lm := (Qatlib.Foundations.PureStateMath.Inner em (H *ᵥ em)).re
  have hP := isOrthogonalProjector_outerProduct hp
  have hQ := isOrthogonalProjector_outerProduct hm
  have hmp : Qatlib.Foundations.PureStateMath.Inner em ep = 0 := by rw [Qatlib.Foundations.PureStateMath.BornBridge.inner_conj_symm, hpm]; simp
  have hQep : Q *ᵥ ep = 0 := by rw [outerProduct_mulVec, hmp, zero_smul]
  have hPem : P *ᵥ em = 0 := by rw [outerProduct_mulVec, hpm, zero_smul]
  have hPQ : P * Q = 0 := by
    change P * Matrix.vecMulVec em (star em) = 0
    rw [Matrix.mul_vecMulVec, hPem, Matrix.zero_vecMulVec]
  have hQP : Q * P = 0 := by
    change Q * Matrix.vecMulVec ep (star ep) = 0
    rw [Matrix.mul_vecMulVec, hQep, Matrix.zero_vecMulVec]
  have hkp := pinching_rank_one_action d H Q ep hp hQep hH
  have hkm := pinching_rank_one_action d H P em hm hPem hH
  dsimp only at hkp hkm
  have hswap : (1 : Matrix (Fin d) (Fin d) ℂ) - Q - P = 1 - P - Q := by abel
  rw [hswap, add_comm (Q * H * Q) (P * H * P)] at hkm
  obtain ⟨hpower, hquarter, hnorm, hrem⟩ :=
    amplitude_precision_conditions alpha epsilon ‖H‖ ha0 ha1 he0 he1 (norm_nonneg _) hsmall
  have htheta : |4 * (lp - lm)| ≤ Real.pi / 4 := by
    have hlp := local_frame_expectation_bound d H ep hp
    have hlm := local_frame_expectation_bound d H em hm
    have hd := abs_sub lp lm
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    change |lp| ≤ ‖H‖ at hlp
    change |lm| ≤ ‖H‖ at hlm
    nlinarith [Real.pi_gt_three]
  have hf := ramsey_calibrated_fine_success_and_queries U U0 P Q H W hU hU0 hW
    hP.1 hQ.1 hP.2 hQ.2 hPQ hQP hH z hz hres zero ep em hp hm hpm lp lm
    hkp hkm hprep epsilon he0 he1 htheta hpower
  dsimp only
  refine ⟨?_, hf.2⟩
  apply hf.1.trans
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro omega ho
    have hphase := (Finset.mem_filter.mp ho).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have he := local_amplitude_report_error d Pi U U0 H v ep em hPi hU hU0 hH hv
      z hz hres g hgrad alpha ha0 ha1 hbase (by linarith)
      (ramseyScheduledEstimate (ramseyFinalLevel epsilon) omega)
    change |ramseyAmplitudeEstimate Pi U0 v g (ramseyFinalLevel epsilon) omega -
      localBaseAmplitude Pi U v| ≤ |g| *
        |ramseyScheduledEstimate (ramseyFinalLevel epsilon) omega - 4 * (lp - lm)| / 4 +
        3 * ‖H‖^2 / alpha at he
    have hb := mul_le_mul hg hphase (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
    nlinarith
  · intro omega _ _
    have hGP := sign_gate_unitary P hP.1 hP.2
    have hGQ := sign_gate_unitary Q hQ.1 hQ.2
    exact (ramseyFreshLaw U U0 GP GQ (GP * GQ) W hU hU0 hGP hGQ
      ((Matrix.unitaryGroup _ _).mul_mem hGP hGQ) hW zero ep em hp hm hpm
      (ramseySchedulePower (ramseyFinalLevel epsilon))
      (ramseyScheduleAxis (ramseyFinalLevel epsilon))).nonneg
        (ramseyScheduleRecordsEquiv _ omega)

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
