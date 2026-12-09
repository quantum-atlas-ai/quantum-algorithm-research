import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.InstrumentMachinePrecisionLower
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum

/-! Native infinite expected-query lower interfaces and an actual two-oracle consumer. -/

set_option autoImplicit false

namespace Qatlib.Tests.InstrumentMachinePrecisionLowerRegression

open Matrix
open QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open scoped Classical ComplexOrder ENNReal Matrix.Norms.L2Operator

-- Literal full pair interface: no finite-control, stopping-time or per-seed cap.
-- Epsilon is unrestricted except for the actual separated target condition.
example {d r : ℕ} {C : Type*}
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
    (1/3:ℝ) ≤ ‖U-V‖*Q :=
  instrument_machine_two_point_expected_lower k p M hM c sigma hsigma decode
    U V hU hV a b epsilon Q hsep hQ0 hsuccess hQ

-- Literal original-projector interface. No Poisson rho or nullity-size premise
-- is present; both inverse precision and the 1/6 expected-query floor are kept.
example {d r : ℕ} {C : Type*}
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
    max ((1-beta)/(12*epsilon)) (1/6:ℝ) ≤ Q :=
  instrument_machine_expected_precision_lower Pi hPi h0 h1 alpha beta epsilon
    ha hab hb he hew v hv k p M hM c sigma hsigma decode Q hQ0 hsuccess hQ

def swapGate : Operator 2 := !![0,1;1,0]
def oneTarget : Operator 2 := !![0,0;0,1]

lemma swapGate_unitary : swapGate ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [swapGate, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.one_apply, Fin.sum_univ_two, vecHead, vecTail]

-- The numerical labels used below are actual amplitudes of the literal I/X pair.
-- This is a two-point consumer; these endpoints are not a strict interior promise.
example : poissonBlockAmplitude oneTarget (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 2)) 1 = 0 ∧
    poissonBlockAmplitude oneTarget (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 2)) swapGate = 1 := by
  norm_num [poissonBlockAmplitude, oneTarget, swapGate, branchMass, Qatlib.Foundations.PureStateMath.MeasureProb,
    BornProb, ApplyGate, Qatlib.Foundations.PureStateMath.Ket, Matrix.mulVec, dotProduct, Matrix.one_apply,
    Fin.sum_univ_two, vecHead, vecTail]

-- An actual finite oracle pair excludes zero averaged native infinite queries.
-- The seed-dependent states and arbitrary control type are left completely generic.
example {r : ℕ} {C : Type*}
    (k : ℕ) (p : FinDist (Fin r)) (M : Fin r → InstrumentMachine (2*k) C)
    (hM : ∀ j, instrumentMachineWellFormed (M j)) (c : Fin r → C)
    (sigma : Fin r → Operator (2*k)) (hsigma : ∀ j, IsDensityOperator (sigma j))
    (decode : Fin r → C → Bool → List (ℕ×ℕ) → ℝ)
    (hsuccess : ∀ s : Bool, ENNReal.ofReal (2/3:ℝ) ≤
      instrumentMachineSeedInfiniteHaltMass p M
        (amplitudeOracleLift k (if s then swapGate else (1 : Operator 2))) c sigma
        (fun j e z rec => decide (|decode j e z rec-(if s then (1:ℝ) else 0)| ≤ (1/8:ℝ)))) :
    ¬ (∀ s : Bool, instrumentMachineSeedInfiniteExpectedQueries p M
      (amplitudeOracleLift k (if s then swapGate else (1 : Operator 2))) c sigma ≤ 0) := by
  intro hzero
  have h := instrument_machine_two_point_expected_lower k p M hM c sigma hsigma decode
    (1 : Operator 2) swapGate (Submonoid.one_mem _) swapGate_unitary
    0 1 (1/8) 0 (by norm_num) (by norm_num) hsuccess (by
      intro s
      simpa only [ENNReal.ofReal_zero] using hzero s)
  norm_num at h

end Qatlib.Tests.InstrumentMachinePrecisionLowerRegression
