import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.WorkspaceMachineLower
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.WorkspaceMachineFullRangeLower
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

/-! Dynamic-space lower contracts preserve original native seed averages and promises. -/
set_option autoImplicit false
namespace Qatlib.Tests.WorkspaceMachineLowerRegression
open Matrix
open QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open scoped Classical ComplexOrder ENNReal Matrix.Norms.L2Operator

-- The physical finite compiler and every report witness are fixed before arbitrary raw U.
example {d r : ℕ} {C : ℕ → Type*}
    (k : Fin r → ℕ) (M : Fin r → WorkspaceMachine d C)
    (hM : ∀ j, workspaceMachineWellFormed (M j)) (T : ℕ)
    (c : (j : Fin r) → C (k j)) (sigma : (j : Fin r) → Operator (d*k j))
    (hsigma : ∀ j, IsDensityOperator (sigma j))
    (decode : Fin r → (l : ℕ) → C l → Bool → List (ℕ×ℕ) → ℝ) :
    ∃ (l : ℕ) (R : Fin r → ObservedCircuit (Fin (d*l)))
      (tau : Fin r → Operator (d*l)) (out : Fin r → List (ℕ×ℕ) → ℝ),
      (∀ j, observedWellFormed (R j)) ∧ (∀ j, IsDensityOperator (tau j)) ∧
      ∀ U : Operator d,
        (∀ j a epsilon, workspaceMachineHaltMass (M j) U T (c j) (sigma j)
          (fun l e z rec => decide (|decode j l e z rec-a| ≤ epsilon)) ≤
          mixedObservedEventMass (amplitudeOracleLift l U) (R j) (tau j)
            (fun _ rec => decide (|out j rec-a| ≤ epsilon))) ∧
        (∀ j, mixedExpectedQueries (amplitudeOracleLift l U) (R j) (tau j) =
          workspaceMachineExpectedQueries (M j) U T (c j) (sigma j)) :=
  workspace_machine_finite_observed k M hM T c sigma hsigma decode

example {d r : ℕ} {C : ℕ → Type*}
    (Pi : Operator d) (hPi : IsOrthogonalProjector Pi) (h0 : Pi ≠ 0) (h1 : Pi ≠ 1)
    (alpha beta epsilon rho : ℝ) (ha : 0 < alpha) (hab : alpha < beta) (hb : beta < 1)
    (he : 0 < epsilon) (hr : 0 < rho) (hr1 : rho ≤ 1)
    (hsep : 2*epsilon ≤ (1-(alpha+beta)/2)*rho)
    (hwidth : 5*((1-(alpha+beta)/2)*rho) ≤ 2*(beta-alpha))
    (hsize : 384 ≤ ((d-Matrix.rank Pi : ℕ):ℝ)*rho^2)
    (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (hv : Qatlib.Foundations.PureStateMath.Normalized v) (k : Fin r → ℕ)
    (p : FinDist (Fin r)) (M : Fin r → WorkspaceMachine d C)
    (hM : ∀ j, workspaceMachineWellFormed (M j)) (c : (j : Fin r) → C (k j))
    (sigma : (j : Fin r) → Operator (d*k j)) (hsigma : ∀ j, IsDensityOperator (sigma j))
    (decode : Fin r → (l : ℕ) → C l → Bool → List (ℕ×ℕ) → ℝ) (Q : ℝ) (hQ0 : 0 ≤ Q)
    (hsuccess : ∀ U : Operator d, U ∈ Matrix.unitaryGroup (Fin d) ℂ →
      alpha ≤ poissonBlockAmplitude Pi v U → poissonBlockAmplitude Pi v U ≤ beta →
      ENNReal.ofReal (2/3:ℝ) ≤ workspaceMachineSeedInfiniteHaltMass p M U k c sigma
        (fun j l e b rec => decide (|decode j l e b rec-poissonBlockAmplitude Pi v U| ≤ epsilon)))
    (hQ : ∀ U : Operator d, U ∈ Matrix.unitaryGroup (Fin d) ℂ →
      alpha ≤ poissonBlockAmplitude Pi v U → poissonBlockAmplitude Pi v U ≤ beta →
      workspaceMachineSeedInfiniteExpectedQueries p M U k c sigma ≤ ENNReal.ofReal Q) :
    (2*(5/8:ℝ)*(23/24)-1)^2/(96*rho^2) ≤ Q :=
  workspace_machine_expected_poisson_lower Pi hPi h0 h1 alpha beta epsilon rho
    ha hab hb he hr hr1 hsep hwidth hsize v hv k p M hM c sigma hsigma decode
    Q hQ0 hsuccess hQ

example {d r : ℕ} {C : ℕ → Type*}
    (k : Fin r → ℕ) (p : FinDist (Fin r)) (M : Fin r → WorkspaceMachine d C)
    (hM : ∀ j, workspaceMachineWellFormed (M j)) (c : (j : Fin r) → C (k j))
    (sigma : (j : Fin r) → Operator (d*k j)) (hsigma : ∀ j, IsDensityOperator (sigma j))
    (decode : Fin r → (l : ℕ) → C l → Bool → List (ℕ×ℕ) → ℝ)
    (U V : Operator d) (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (a b epsilon Q : ℝ) (hsep : 2*epsilon < b-a) (hQ0 : 0 ≤ Q)
    (hsuccess : ∀ s : Bool, ENNReal.ofReal (2/3:ℝ) ≤
      workspaceMachineSeedInfiniteHaltMass p M (if s then V else U) k c sigma
        (fun j l e z rec => decide (|decode j l e z rec-(if s then b else a)| ≤ epsilon)))
    (hQ : ∀ s : Bool, workspaceMachineSeedInfiniteExpectedQueries p M
      (if s then V else U) k c sigma ≤ ENNReal.ofReal Q) :
    (1/3:ℝ) ≤ ‖U-V‖*Q :=
  workspace_machine_two_point_expected_lower k p M hM c sigma hsigma decode
    U V hU hV a b epsilon Q hsep hQ0 hsuccess hQ

example {d r : ℕ} {C : ℕ → Type*}
    (Pi : Operator d) (hPi : IsOrthogonalProjector Pi) (h0 : Pi ≠ 0) (h1 : Pi ≠ 1)
    (alpha beta epsilon : ℝ) (ha : 0 < alpha) (hab : alpha < beta) (hb : beta < 1)
    (he : 0 < epsilon) (hew : epsilon ≤ (beta-alpha)/8)
    (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (hv : Qatlib.Foundations.PureStateMath.Normalized v) (k : Fin r → ℕ)
    (p : FinDist (Fin r)) (M : Fin r → WorkspaceMachine d C)
    (hM : ∀ j, workspaceMachineWellFormed (M j)) (c : (j : Fin r) → C (k j))
    (sigma : (j : Fin r) → Operator (d*k j)) (hsigma : ∀ j, IsDensityOperator (sigma j))
    (decode : Fin r → (l : ℕ) → C l → Bool → List (ℕ×ℕ) → ℝ) (Q : ℝ) (hQ0 : 0 ≤ Q)
    (hsuccess : ∀ U : Operator d, U ∈ Matrix.unitaryGroup (Fin d) ℂ →
      alpha ≤ poissonBlockAmplitude Pi v U → poissonBlockAmplitude Pi v U ≤ beta →
      ENNReal.ofReal (2/3:ℝ) ≤ workspaceMachineSeedInfiniteHaltMass p M U k c sigma
        (fun j l e z rec => decide (|decode j l e z rec-poissonBlockAmplitude Pi v U| ≤ epsilon)))
    (hQ : ∀ U : Operator d, U ∈ Matrix.unitaryGroup (Fin d) ℂ →
      alpha ≤ poissonBlockAmplitude Pi v U → poissonBlockAmplitude Pi v U ≤ beta →
      workspaceMachineSeedInfiniteExpectedQueries p M U k c sigma ≤ ENNReal.ofReal Q) :
    max ((1-beta)/(12*epsilon)) (1/6:ℝ) ≤ Q :=
  workspace_machine_expected_precision_lower Pi hPi h0 h1 alpha beta epsilon
    ha hab hb he hew v hv k p M hM c sigma hsigma decode Q hQ0 hsuccess hQ

example {d r : ℕ} {C : ℕ → Type*}
    (Pi : Operator d) (hPi : IsOrthogonalProjector Pi) (h0 : Pi ≠ 0) (h1 : Pi ≠ 1)
    (alpha beta epsilon : ℝ) (ha : 0 < alpha) (hab : alpha < beta) (hb : beta < 1)
    (he : 0 < epsilon) (hew : epsilon < (beta-alpha)/4)
    (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (hv : Qatlib.Foundations.PureStateMath.Normalized v) (k : Fin r → ℕ)
    (p : FinDist (Fin r)) (M : Fin r → WorkspaceMachine d C)
    (hM : ∀ j, workspaceMachineWellFormed (M j)) (c : (j : Fin r) → C (k j))
    (sigma : (j : Fin r) → Operator (d*k j)) (hsigma : ∀ j, IsDensityOperator (sigma j))
    (decode : Fin r → (l : ℕ) → C l → Bool → List (ℕ×ℕ) → ℝ) (Q : ℝ) (hQ0 : 0 ≤ Q)
    (hsuccess : ∀ U : Operator d, U ∈ Matrix.unitaryGroup (Fin d) ℂ →
      alpha ≤ poissonBlockAmplitude Pi v U → poissonBlockAmplitude Pi v U ≤ beta →
      ENNReal.ofReal (2/3:ℝ) ≤ workspaceMachineSeedInfiniteHaltMass p M U k c sigma
        (fun j l e z rec => decide (|decode j l e z rec-poissonBlockAmplitude Pi v U| ≤ epsilon)))
    (hQ : ∀ U : Operator d, U ∈ Matrix.unitaryGroup (Fin d) ℂ →
      alpha ≤ poissonBlockAmplitude Pi v U → poissonBlockAmplitude Pi v U ≤ beta →
      workspaceMachineSeedInfiniteExpectedQueries p M U k c sigma ≤ ENNReal.ofReal Q) :
    max ((1-beta)/(12*epsilon))
      ((min (poissonAllRankLowerConstant alpha beta) ((1-beta)*(beta-alpha))/96)*
        min (d:ℝ) (1/epsilon^2)) ≤ Q :=
  workspace_machine_expected_full_range_lower Pi hPi h0 h1 alpha beta epsilon
    ha hab hb he hew v hv k p M hM c sigma hsigma decode Q hQ0 hsuccess hQ

-- This native source succeeds at 3/32 itself, outside the former width/8 domain.
example {d r : ℕ} {C : ℕ → Type*}
    (Pi : Operator d) (hPi : IsOrthogonalProjector Pi) (h0 : Pi ≠ 0) (h1 : Pi ≠ 1)
    (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (hv : Qatlib.Foundations.PureStateMath.Normalized v) (k : Fin r → ℕ)
    (p : FinDist (Fin r)) (M : Fin r → WorkspaceMachine d C)
    (hM : ∀ j, workspaceMachineWellFormed (M j)) (c : (j : Fin r) → C (k j))
    (sigma : (j : Fin r) → Operator (d*k j)) (hsigma : ∀ j, IsDensityOperator (sigma j))
    (decode : Fin r → (l : ℕ) → C l → Bool → List (ℕ×ℕ) → ℝ) (Q : ℝ) (hQ0 : 0 ≤ Q)
    (hsuccess : ∀ U : Operator d, U ∈ Matrix.unitaryGroup (Fin d) ℂ →
      (1/4:ℝ) ≤ poissonBlockAmplitude Pi v U → poissonBlockAmplitude Pi v U ≤ (3/4:ℝ) →
      ENNReal.ofReal (2/3:ℝ) ≤ workspaceMachineSeedInfiniteHaltMass p M U k c sigma
        (fun j l e z rec => decide (|decode j l e z rec-poissonBlockAmplitude Pi v U| ≤ (3/32:ℝ))))
    (hQ : ∀ U : Operator d, U ∈ Matrix.unitaryGroup (Fin d) ℂ →
      (1/4:ℝ) ≤ poissonBlockAmplitude Pi v U → poissonBlockAmplitude Pi v U ≤ (3/4:ℝ) →
      workspaceMachineSeedInfiniteExpectedQueries p M U k c sigma ≤ ENNReal.ofReal Q) :
    (((3/4:ℝ)-1/4)/8 < 3/32) ∧ (3/32 < ((3/4:ℝ)-1/4)/4) ∧
      (2/9:ℝ) ≤ Q ∧ 0 < Q := by
  have h := workspace_machine_expected_full_range_lower Pi hPi h0 h1
    (1/4) (3/4) (3/32) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) v hv k p M hM c sigma hsigma decode Q hQ0 hsuccess hQ
  have hp : ((1-(3/4:ℝ))/(12*(3/32))) ≤ Q := (le_max_left _ _).trans h
  norm_num at hp
  exact ⟨by norm_num, by norm_num, hp, lt_of_lt_of_le (by norm_num) hp⟩

-- Zero native average cost is contradicted solely by the dimension coefficient.
example {d r : ℕ} {C : ℕ → Type*}
    (Pi : Operator d) (hPi : IsOrthogonalProjector Pi) (h0 : Pi ≠ 0) (h1 : Pi ≠ 1)
    (alpha beta epsilon : ℝ) (ha : 0 < alpha) (hab : alpha < beta) (hb : beta < 1)
    (he : 0 < epsilon) (hew : epsilon < (beta-alpha)/4)
    (v : Qatlib.Foundations.PureStateMath.QState (Fin d)) (hv : Qatlib.Foundations.PureStateMath.Normalized v) (k : Fin r → ℕ)
    (p : FinDist (Fin r)) (M : Fin r → WorkspaceMachine d C)
    (hM : ∀ j, workspaceMachineWellFormed (M j)) (c : (j : Fin r) → C (k j))
    (sigma : (j : Fin r) → Operator (d*k j)) (hsigma : ∀ j, IsDensityOperator (sigma j))
    (decode : Fin r → (l : ℕ) → C l → Bool → List (ℕ×ℕ) → ℝ)
    (hsuccess : ∀ U : Operator d, U ∈ Matrix.unitaryGroup (Fin d) ℂ →
      alpha ≤ poissonBlockAmplitude Pi v U → poissonBlockAmplitude Pi v U ≤ beta →
      ENNReal.ofReal (2/3:ℝ) ≤ workspaceMachineSeedInfiniteHaltMass p M U k c sigma
        (fun j l e z rec => decide (|decode j l e z rec-poissonBlockAmplitude Pi v U| ≤ epsilon))) :
    ¬ (∀ U : Operator d, U ∈ Matrix.unitaryGroup (Fin d) ℂ →
      alpha ≤ poissonBlockAmplitude Pi v U → poissonBlockAmplitude Pi v U ≤ beta →
      workspaceMachineSeedInfiniteExpectedQueries p M U k c sigma ≤ 0) := by
  intro hzero
  have h := workspace_machine_expected_full_range_lower Pi hPi h0 h1 alpha beta epsilon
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

-- The physical compiler's actual output has zero query cost at the zero clock,
-- for every raw oracle, with the same produced witnesses preceding that oracle.
example {d r : ℕ} {C : ℕ → Type*}
    (k : Fin r → ℕ) (M : Fin r → WorkspaceMachine d C)
    (hM : ∀ j, workspaceMachineWellFormed (M j))
    (c : (j : Fin r) → C (k j)) (sigma : (j : Fin r) → Operator (d*k j))
    (hsigma : ∀ j, IsDensityOperator (sigma j))
    (decode : Fin r → (l : ℕ) → C l → Bool → List (ℕ×ℕ) → ℝ) :
    ∃ (l : ℕ) (R : Fin r → ObservedCircuit (Fin (d*l)))
      (tau : Fin r → Operator (d*l)) (out : Fin r → List (ℕ×ℕ) → ℝ),
      (∀ j, observedWellFormed (R j)) ∧ (∀ j, IsDensityOperator (tau j)) ∧
      (∀ U : Operator d, ∀ j,
        mixedExpectedQueries (amplitudeOracleLift l U) (R j) (tau j) = 0) ∧
      (∀ U : Operator d, ∀ j a epsilon,
        workspaceMachineHaltMass (M j) U 0 (c j) (sigma j)
          (fun l e z rec => decide (|decode j l e z rec-a| ≤ epsilon)) ≤
          mixedObservedEventMass (amplitudeOracleLift l U) (R j) (tau j)
            (fun _ rec => decide (|out j rec-a| ≤ epsilon))) := by
  obtain ⟨l,R,tau,out,hR,htau,hsim⟩ :=
    workspace_machine_finite_observed k M hM 0 c sigma hsigma decode
  refine ⟨l,R,tau,out,hR,htau,?_,fun U => (hsim U).1⟩
  intro U j
  rw [(hsim U).2 j]
  simp [workspaceMachineExpectedQueries, workspaceMachineTraces]

end Qatlib.Tests.WorkspaceMachineLowerRegression
