import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.InstrumentMachineComplement
import Mathlib.Tactic.NormNum
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

set_option autoImplicit false

namespace Qatlib.Tests.InstrumentMachineComplementRegression

open Matrix
open QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open scoped Classical ComplexOrder ENNReal

-- Complete public type: each seed has its own raw positive input, and the
-- threshold need not be a normalized real probability.
example {d r : ℕ} {C : Type*}
    (Pi : Operator d) (hPi : IsOrthogonalProjector Pi)
    (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (hv : Qatlib.Foundations.PureStateMath.Normalized v)
    (alpha beta epsilon : ℝ) (prob : ℝ≥0∞)
    (ha : 0 < alpha) (hab : alpha < beta) (hb : beta < 1) (he : 0 ≤ epsilon)
    (k : ℕ) (p : FinDist (Fin r)) (M : Fin r → InstrumentMachine (d*k) C)
    (c : Fin r → C) (rho : Fin r → Operator (d*k))
    (hrho : ∀ j, (rho j).PosSemidef)
    (decode : Fin r → C → Bool → List (ℕ×ℕ) → ℝ)
    (hsuccess : ∀ U : Operator d, U ∈ Matrix.unitaryGroup (Fin d) ℂ →
      alpha ≤ poissonBlockAmplitude Pi v U → poissonBlockAmplitude Pi v U ≤ beta →
      prob ≤ instrumentMachineSeedInfiniteHaltMass p M (amplitudeOracleLift k U) c rho
        (fun j e b rec => decide (|decode j e b rec-poissonBlockAmplitude Pi v U| ≤ epsilon))) :
    ∀ U : Operator d, U ∈ Matrix.unitaryGroup (Fin d) ℂ →
      Real.sqrt (1-beta^2) ≤ poissonBlockAmplitude (1-Pi) v U →
      poissonBlockAmplitude (1-Pi) v U ≤ Real.sqrt (1-alpha^2) →
      prob ≤ instrumentMachineSeedInfiniteHaltMass p M (amplitudeOracleLift k U) c rho
        (fun j e b rec => decide
          (|poissonComplementReport alpha beta (decode j e b rec)-
            poissonBlockAmplitude (1-Pi) v U| ≤ (beta/Real.sqrt (1-beta^2))*epsilon)) :=
  instrument_machine_complement_success_transport Pi hPi v hv alpha beta epsilon prob
    ha hab hb he k p M c rho hrho decode hsuccess

def oneSeed : FinDist (Fin 1) where
  prob _ := 1
  nonneg _ := by norm_num
  sum_one := by simp

def actualHalt : InstrumentMachine 2 Unit := fun _ => .halt true

-- Fuel zero stays pending even when the very next instruction is a halt.
example (O : Operator 2) :
    instrumentMachineHaltMass actualHalt O 0 () 1 (fun _ _ _ => true) = 0 := by
  simp [instrumentMachineHaltMass, instrumentMachineTraces]

-- Identity on dimension two is positive with trace two, so this success mass
-- exceeds one and exercises the absence of a normalization requirement.
lemma actual_halt_threshold (O : Operator 2)
    (E : Unit → Bool → List (ℕ×ℕ) → Bool) (hE : E () true [] = true) :
    ENNReal.ofReal (2:ℝ) ≤ instrumentMachineSeedInfiniteHaltMass oneSeed
      (fun _ => actualHalt) O (fun _ => ()) (fun _ => 1) (fun _ => E) := by
  unfold instrumentMachineSeedInfiniteHaltMass
  rw [Fin.sum_univ_one]
  simp only [oneSeed, ENNReal.ofReal_one, one_mul]
  unfold instrumentMachineInfiniteHaltMass
  apply le_iSup_of_le 1
  apply ENNReal.ofReal_le_ofReal
  norm_num [instrumentMachineHaltMass, instrumentMachineTraces, actualHalt,
    hE, mixedMass, Matrix.trace, Fin.sum_univ_two]

-- A real known midpoint report is accurate throughout [1/4,3/4]. The original
-- native halt mass two survives its complementary scalar transformation.
example (Pi : Operator 2) (hPi : IsOrthogonalProjector Pi)
    (v : Qatlib.Foundations.PureStateMath.QState (Fin 2)) (hv : Qatlib.Foundations.PureStateMath.Normalized v) :
    ∀ U : Operator 2, U ∈ Matrix.unitaryGroup (Fin 2) ℂ →
      Real.sqrt (1-(3/4:ℝ)^2) ≤ poissonBlockAmplitude (1-Pi) v U →
      poissonBlockAmplitude (1-Pi) v U ≤ Real.sqrt (1-(1/4:ℝ)^2) →
      ENNReal.ofReal (2:ℝ) ≤ instrumentMachineSeedInfiniteHaltMass oneSeed
        (fun _ => actualHalt) (amplitudeOracleLift 1 U) (fun _ => ()) (fun _ => 1)
        (fun _ _ _ _ => decide
          (|poissonComplementReport (1/4) (3/4) (1/2)-poissonBlockAmplitude (1-Pi) v U| ≤
            ((3/4)/Real.sqrt (1-(3/4:ℝ)^2))*(1/4))) := by
  apply instrument_machine_complement_success_transport Pi hPi v hv
    (1/4) (3/4) (1/4) (ENNReal.ofReal (2:ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    1 oneSeed (fun _ => actualHalt) (fun _ => ()) (fun _ => 1)
    (fun _ => Matrix.PosSemidef.one) (fun _ _ _ _ => 1/2)
  intro U hU hlo hhi
  apply actual_halt_threshold
  apply decide_eq_true
  apply abs_le.mpr
  constructor <;> linarith

end Qatlib.Tests.InstrumentMachineComplementRegression
