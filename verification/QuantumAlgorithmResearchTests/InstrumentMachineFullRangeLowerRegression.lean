import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.InstrumentMachineFullRangeLower
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum

/-! Full-range native lower interface and a precision beyond the former width/8 domain. -/

set_option autoImplicit false

namespace Qatlib.Tests.InstrumentMachineFullRangeLowerRegression

open Matrix
open QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open scoped Classical ComplexOrder ENNReal

example {d r : ℕ} {C : Type*}
    (Pi : Operator d) (hPi : IsOrthogonalProjector Pi) (h0 : Pi ≠ 0) (h1 : Pi ≠ 1)
    (alpha beta epsilon : ℝ) (ha : 0 < alpha) (hab : alpha < beta) (hb : beta < 1)
    (he : 0 < epsilon) (hew : epsilon < (beta-alpha)/4)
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
    max ((1-beta)/(12*epsilon))
      ((min (poissonAllRankLowerConstant alpha beta) ((1-beta)*(beta-alpha))/96)*
        min (d:ℝ) (1/epsilon^2)) ≤ Q :=
  instrument_machine_expected_full_range_lower Pi hPi h0 h1 alpha beta epsilon
    ha hab hb he hew v hv k p M hM c sigma hsigma decode Q hQ0 hsuccess hQ

-- The source is correct at epsilon=3/32 itself: it is not assumed correct at
-- a smaller error. This epsilon exceeds width/8 and remains below width/4.
example {d r : ℕ} {C : Type*}
    (Pi : Operator d) (hPi : IsOrthogonalProjector Pi) (h0 : Pi ≠ 0) (h1 : Pi ≠ 1)
    (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (hv : Qatlib.Foundations.PureStateMath.Normalized v) (k : ℕ)
    (p : FinDist (Fin r)) (M : Fin r → InstrumentMachine (d*k) C)
    (hM : ∀ j, instrumentMachineWellFormed (M j)) (c : Fin r → C)
    (sigma : Fin r → Operator (d*k)) (hsigma : ∀ j, IsDensityOperator (sigma j))
    (decode : Fin r → C → Bool → List (ℕ×ℕ) → ℝ) (Q : ℝ) (hQ0 : 0 ≤ Q)
    (hsuccess : ∀ U : Operator d, U ∈ Matrix.unitaryGroup (Fin d) ℂ →
      (1/4:ℝ) ≤ poissonBlockAmplitude Pi v U → poissonBlockAmplitude Pi v U ≤ (3/4:ℝ) →
      ENNReal.ofReal (2/3:ℝ) ≤ instrumentMachineSeedInfiniteHaltMass p M
        (amplitudeOracleLift k U) c sigma
        (fun j e z rec => decide (|decode j e z rec-poissonBlockAmplitude Pi v U| ≤ (3/32:ℝ))))
    (hQ : ∀ U : Operator d, U ∈ Matrix.unitaryGroup (Fin d) ℂ →
      (1/4:ℝ) ≤ poissonBlockAmplitude Pi v U → poissonBlockAmplitude Pi v U ≤ (3/4:ℝ) →
      instrumentMachineSeedInfiniteExpectedQueries p M (amplitudeOracleLift k U) c sigma ≤
        ENNReal.ofReal Q) :
    (((3/4:ℝ)-1/4)/8 < 3/32) ∧ (3/32 < ((3/4:ℝ)-1/4)/4) ∧
      (2/9:ℝ) ≤ Q ∧ 0 < Q := by
  have h := instrument_machine_expected_full_range_lower Pi hPi h0 h1
    (1/4) (3/4) (3/32) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) v hv k p M hM c sigma hsigma decode Q hQ0 hsuccess hQ
  have hp : ((1-(3/4:ℝ))/(12*(3/32))) ≤ Q := (le_max_left _ _).trans h
  norm_num at hp
  refine ⟨by norm_num, by norm_num, hp, ?_⟩
  exact lt_of_lt_of_le (by norm_num : (0:ℝ) < 2/9) hp

-- Positive full-range dimension coefficient rules out zero averaged native
-- query cost without using the separate precision term.
example {d r : ℕ} {C : Type*}
    (Pi : Operator d) (hPi : IsOrthogonalProjector Pi) (h0 : Pi ≠ 0) (h1 : Pi ≠ 1)
    (alpha beta epsilon : ℝ) (ha : 0 < alpha) (hab : alpha < beta) (hb : beta < 1)
    (he : 0 < epsilon) (hew : epsilon < (beta-alpha)/4)
    (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (hv : Qatlib.Foundations.PureStateMath.Normalized v) (k : ℕ)
    (p : FinDist (Fin r)) (M : Fin r → InstrumentMachine (d*k) C)
    (hM : ∀ j, instrumentMachineWellFormed (M j)) (c : Fin r → C)
    (sigma : Fin r → Operator (d*k)) (hsigma : ∀ j, IsDensityOperator (sigma j))
    (decode : Fin r → C → Bool → List (ℕ×ℕ) → ℝ)
    (hsuccess : ∀ U : Operator d, U ∈ Matrix.unitaryGroup (Fin d) ℂ →
      alpha ≤ poissonBlockAmplitude Pi v U → poissonBlockAmplitude Pi v U ≤ beta →
      ENNReal.ofReal (2/3:ℝ) ≤ instrumentMachineSeedInfiniteHaltMass p M
        (amplitudeOracleLift k U) c sigma
        (fun j e z rec => decide (|decode j e z rec-poissonBlockAmplitude Pi v U| ≤ epsilon))) :
    ¬ (∀ U : Operator d, U ∈ Matrix.unitaryGroup (Fin d) ℂ →
      alpha ≤ poissonBlockAmplitude Pi v U → poissonBlockAmplitude Pi v U ≤ beta →
      instrumentMachineSeedInfiniteExpectedQueries p M (amplitudeOracleLift k U) c sigma ≤ 0) := by
  intro hzero
  have h := instrument_machine_expected_full_range_lower Pi hPi h0 h1 alpha beta epsilon
    ha hab hb he hew v hv k p M hM c sigma hsigma decode 0 (by norm_num) hsuccess (by
      intro U hU hlo hhi
      simpa only [ENNReal.ofReal_zero] using hzero U hU hlo hhi)
  have hd : 0 < d := by
    by_contra hnot
    have hd0 : d = 0 := by omega
    subst d
    exact h0 (Subsingleton.elim _ _)
  have hconstant : 0 < min (poissonAllRankLowerConstant alpha beta)
      ((1-beta)*(beta-alpha)) :=
    lt_min (poisson_allRank_constant_pos alpha beta ha hab hb)
      (mul_pos (sub_pos.mpr hb) (sub_pos.mpr hab))
  have hmin : 0 < min (d:ℝ) (1/epsilon^2) :=
    lt_min (Nat.cast_pos.mpr hd) (by positivity)
  have hpositive : 0 <
      (min (poissonAllRankLowerConstant alpha beta) ((1-beta)*(beta-alpha))/96)*
        min (d:ℝ) (1/epsilon^2) :=
    mul_pos (div_pos hconstant (by norm_num)) hmin
  exact (not_le_of_gt hpositive) ((le_max_right _ _).trans h)

end Qatlib.Tests.InstrumentMachineFullRangeLowerRegression
