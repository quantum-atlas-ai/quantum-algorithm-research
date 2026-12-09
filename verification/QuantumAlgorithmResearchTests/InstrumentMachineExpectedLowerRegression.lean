import Qatlib.Concepts.AdversaryBounds.AdvDuality.InstrumentMachineReadout
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.InstrumentMachineExpectedLower
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.Execution.CircuitCompile
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum

/-! Actual halted scalar reports and the native expected-query lower endpoint. -/

set_option autoImplicit false

namespace Qatlib.Tests.InstrumentMachineExpectedLowerRegression

open Matrix
open QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open scoped Classical ComplexOrder ENNReal

-- Raw control/readout statements retain arbitrary control types, oracle and input matrices.
example {D : ℕ} {C : Type*}
    (M : InstrumentMachine D C) (O : Operator D) (T : ℕ) (c : C) (rho : Operator D)
    (t : InstrumentMachineTrace D C) (ht : t ∈ instrumentMachineTraces M O T c rho)
    (hhalt : t.endpoint.halted = true) :
    M t.endpoint.control = .halt t.accepted :=
  instrumentMachineHalted_instruction M O T c rho t ht hhalt

example {D : ℕ} {C : Type*}
    (M : InstrumentMachine D C) (O : Operator D) (T : ℕ) (c : C) (rho : Operator D)
    (decode : C → Bool → List (ℕ×ℕ) → ℝ)
    (t : InstrumentMachineTrace D C) (ht : t ∈ instrumentMachineTraces M O T c rho)
    (hhalt : t.endpoint.halted = true) :
    instrumentMachineDecode M T c decode t.outcomes =
      decode t.endpoint.control t.accepted t.outcomes :=
  instrumentMachineDecode_correct M O T c rho decode t ht hhalt

-- Only PSD is required for the event inclusion; neither unitary matrices nor
-- normalized inputs nor source well-formedness are added to this interface.
example {D : ℕ} {C : Type*}
    (M : InstrumentMachine D C) (O : Operator D) (T : ℕ) (c : C) (rho : Operator D)
    (hrho : rho.PosSemidef) (decode : C → Bool → List (ℕ×ℕ) → ℝ) (a epsilon : ℝ) :
    instrumentMachineHaltMass M O T c rho
      (fun c b rec => decide (|decode c b rec-a| ≤ epsilon)) ≤
    instrumentCircuitEventMass O (unrollInstrumentMachine M T c) rho
      (fun _ rec => decide (|instrumentMachineDecode M T c decode rec-a| ≤ epsilon)) :=
  instrumentMachineHaltMass_le_unroll_scalar M O T c rho hrho decode a epsilon

def falseHalt : InstrumentMachine 1 Unit := fun _ => .halt false
def scalarReport (_ : Unit) (b : Bool) (_ : List (ℕ×ℕ)) : ℝ := if b then 7 else 3

def rejectingTrace : InstrumentMachineTrace 1 Unit :=
  ⟨⟨1,false,0,0,0,[]⟩,⟨(),true⟩⟩

lemma rejectingTrace_mem : rejectingTrace ∈ instrumentMachineTraces falseHalt 1 1 () 1 := by
  simp [rejectingTrace, instrumentMachineTraces, falseHalt]

-- A genuine false halt is an actual terminal output, rather than a timeout.
example : falseHalt rejectingTrace.endpoint.control = .halt rejectingTrace.accepted :=
  instrumentMachineHalted_instruction falseHalt 1 1 () 1 rejectingTrace rejectingTrace_mem rfl

example : instrumentMachineDecode falseHalt 1 () scalarReport [] = 3 := by
  have h := instrumentMachineDecode_correct falseHalt 1 1 () 1 scalarReport
    rejectingTrace rejectingTrace_mem rfl
  simpa [rejectingTrace, scalarReport] using h

example : instrumentMachineHaltMass falseHalt 1 1 () 1
    (fun c b rec => decide (|scalarReport c b rec-3| ≤ (1/4:ℝ))) = 1 := by
  norm_num [instrumentMachineHaltMass, instrumentMachineTraces, falseHalt,
    scalarReport, mixedMass, Matrix.trace, Fin.sum_univ_one]

-- No state, ground truth or oracle is consulted when decoding malformed records.
example : instrumentMachineDecode falseHalt 1 () scalarReport [(9,0)] = 0 ∧
    instrumentMachineDecode falseHalt 0 () scalarReport [] = 0 ∧
    instrumentMachineDecode falseHalt 0 () scalarReport [(1,0)] = 0 := by
  norm_num [instrumentMachineDecode, instrumentMachineReplay, falseHalt]

lemma pending_surplus :
    instrumentMachineHaltMass falseHalt 1 0 () 1
      (fun c b rec => decide (|scalarReport c b rec| ≤ (1/4:ℝ))) = 0 ∧
    instrumentCircuitEventMass 1 (unrollInstrumentMachine falseHalt 0 ()) 1
      (fun _ rec => decide (|instrumentMachineDecode falseHalt 0 () scalarReport rec| ≤
        (1/4:ℝ))) = 1 := by
  norm_num [instrumentMachineHaltMass, instrumentMachineTraces,
    instrumentCircuitEventMass, instrumentCircuitMixedTraces, unrollInstrumentMachine,
    instrumentMachineDecode, instrumentMachineReplay, mixedMass, Matrix.trace,
    Fin.sum_univ_one]

-- The default zero can create extra finite-prefix successes. Equality is false.
example : instrumentMachineHaltMass falseHalt 1 0 () 1
    (fun c b rec => decide (|scalarReport c b rec| ≤ (1/4:ℝ))) <
    instrumentCircuitEventMass 1 (unrollInstrumentMachine falseHalt 0 ()) 1
      (fun _ rec => decide (|instrumentMachineDecode falseHalt 0 () scalarReport rec| ≤
        (1/4:ℝ))) := by
  rw [pending_surplus.1, pending_surplus.2]
  norm_num

-- PSD is essential for that inclusion: a negative pending mass reverses it.
example : ¬ (instrumentMachineHaltMass falseHalt 1 0 () (-1)
    (fun c b rec => decide (|scalarReport c b rec| ≤ (1/4:ℝ))) ≤
    instrumentCircuitEventMass 1 (unrollInstrumentMachine falseHalt 0 ()) (-1)
      (fun _ rec => decide (|instrumentMachineDecode falseHalt 0 () scalarReport rec| ≤
        (1/4:ℝ)))) := by
  norm_num [instrumentMachineHaltMass, instrumentMachineTraces,
    instrumentCircuitEventMass, instrumentCircuitMixedTraces, unrollInstrumentMachine,
    instrumentMachineDecode, instrumentMachineReplay, mixedMass, Matrix.trace,
    Fin.sum_univ_one]

def queryThenReject : InstrumentMachine 1 Bool :=
  fun c => if c then .halt false else .query true

def queryReport (_ : Bool) (b : Bool) (_ : List (ℕ×ℕ)) : ℝ := if b then 7 else 3

-- Merely reaching a control whose next instruction halts does not observe that
-- halt. One more clock unit recovers the genuine rejecting output.
example : instrumentMachineDecode queryThenReject 1 false queryReport [] = 0 ∧
    instrumentMachineDecode queryThenReject 2 false queryReport [] = 3 := by
  norm_num [instrumentMachineDecode, instrumentMachineReplay, queryThenReject, queryReport]

-- Literal full native lower type: arbitrary classical control, original input
-- densities and averaged infinite costs. No clock cap or termination is supplied.
example {d r : ℕ} {C : Type*}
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
    (2*(5/8:ℝ)*(23/24)-1)^2/(96*rho^2) ≤ Q :=
  instrument_machine_expected_poisson_lower Pi hPi h0 h1 alpha beta epsilon rho
    ha hab hb he hr hr1 hsep hwidth hsize v hv k p M hM c sigma hsigma decode Q hQ0
    hsuccess hQ

-- Correct native halt reports cannot have zero averaged infinite query cost.
-- This consumer also keeps arbitrary C and allows all original zero-query loops;
-- neither AST nor a per-seed bound is added to rule out the zero-average case.
example {d r : ℕ} {C : Type*}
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
    (decode : Fin r → C → Bool → List (ℕ×ℕ) → ℝ)
    (hsuccess : ∀ U : Operator d, U ∈ Matrix.unitaryGroup (Fin d) ℂ →
      alpha ≤ poissonBlockAmplitude Pi v U → poissonBlockAmplitude Pi v U ≤ beta →
      ENNReal.ofReal (2/3:ℝ) ≤ instrumentMachineSeedInfiniteHaltMass p M
        (amplitudeOracleLift k U) c sigma
        (fun j e b rec => decide (|decode j e b rec-poissonBlockAmplitude Pi v U| ≤ epsilon))) :
    ¬ (∀ U : Operator d, U ∈ Matrix.unitaryGroup (Fin d) ℂ →
      alpha ≤ poissonBlockAmplitude Pi v U → poissonBlockAmplitude Pi v U ≤ beta →
      instrumentMachineSeedInfiniteExpectedQueries p M (amplitudeOracleLift k U) c sigma ≤ 0) := by
  intro hzero
  have h := instrument_machine_expected_poisson_lower Pi hPi h0 h1 alpha beta epsilon rho
    ha hab hb he hr hr1 hsep hwidth hsize v hv k p M hM c sigma hsigma decode 0
    (by norm_num) hsuccess (by
      intro U hU hlo hhi
      simpa only [ENNReal.ofReal_zero] using hzero U hU hlo hhi)
  have hpos : 0 < (2*(5/8:ℝ)*(23/24)-1)^2/(96*rho^2) := by
    apply div_pos
    · norm_num
    · positivity
  exact (not_le_of_gt hpos) h

end Qatlib.Tests.InstrumentMachineExpectedLowerRegression
