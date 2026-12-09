import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PoissonOccupation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Foundations.InstrumentCore.Measurement.Basic
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.InstrumentCore.Measurement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality

/-! Independent complete types and actual zero-weight, unequal-depth traces. -/

set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Tests.PoissonOccupationRegression

open Matrix
open QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open scoped BigOperators Classical

example {N n : ℕ} (a : Fin n → Fin (N+2)) :
    poissonOccupation a = ∑ j, (a j).val := rfl

example {N n d : ℕ} (q : ℕ)
    (psi : Qatlib.Foundations.PureStateMath.QState (Fin d × (Fin n → Fin (N+2)))) :
    PoissonSupport q psi ↔
      ∀ i a, q < (∑ j, (a j).val) → psi (i,a) = 0 := Iff.rfl

example {N n d : ℕ} {q r : ℕ} (hqr : q ≤ r)
    {psi : Qatlib.Foundations.PureStateMath.QState (Fin d × (Fin n → Fin (N+2)))}
    (hp : PoissonSupport q psi) : PoissonSupport r psi :=
  poisson_support_mono hqr hp

example {N n d : ℕ} (psi : Qatlib.Foundations.PureStateMath.QState (Fin d)) :
    PoissonSupport (N := N) 0
      (TensorState psi (Qatlib.Foundations.PureStateMath.Ket (fun _ : Fin n => (0 : Fin (N+2))))) :=
  poisson_support_initial psi

example {N n d : ℕ} (q : ℕ) (G : Operator d)
    (psi : Qatlib.Foundations.PureStateMath.QState (Fin d × (Fin n → Fin (N+2))))
    (hp : PoissonSupport q psi) :
    PoissonSupport q
      (ApplyGate (TensorGate G
        (1 : Matrix (Fin n → Fin (N+2)) (Fin n → Fin (N+2)) ℂ)) psi) :=
  poisson_support_gate q G psi hp

example {N n d : ℕ} (q : ℕ) (s : ℝ)
    (select : Fin d → Option (Fin n))
    (psi : Qatlib.Foundations.PureStateMath.QState (Fin d × (Fin n → Fin (N+2))))
    (hp : PoissonSupport q psi) :
    PoissonSupport (q+1)
      (ApplyGate (poissonSelectedClock select (poissonClock N s)) psi) :=
  poisson_support_query q s select psi hp

example {N n d : ℕ} (s : ℝ) (select : Fin d → Option (Fin n))
    (P : ObservedCircuit (Fin d)) (q : ℕ)
    (psi : Qatlib.Foundations.PureStateMath.QState (Fin d × (Fin n → Fin (N+2))))
    (hp : PoissonSupport q psi)
    (t : BranchTrace (Fin d × (Fin n → Fin (N+2))))
    (ht : t ∈ observedTraces (poissonSelectedClock select (poissonClock N s))
      (liftObservedEnvironment (E := Fin n → Fin (N+2)) P) psi) :
    PoissonSupport (q+t.queries) t.state :=
  poisson_observed_support s select P q psi hp t ht

example {N n d : ℕ} (q : ℕ)
    (S : Finset (Fin d × (Fin n → Fin (N+2))))
    (psi : Qatlib.Foundations.PureStateMath.QState (Fin d × (Fin n → Fin (N+2))))
    (hp : PoissonSupport q psi) : PoissonSupport q (Collapse psi S) :=
  poisson_support_collapse q S psi hp

example {N n d : ℕ} (q : ℕ) (Q : Operator d) (outcome : Bool)
    (psi : Qatlib.Foundations.PureStateMath.QState (Fin d × (Fin n → Fin (N+2))))
    (hp : PoissonSupport q psi) :
    PoissonSupport q
      (ProjectiveBranch (TensorGate Q
        (1 : Matrix (Fin n → Fin (N+2)) (Fin n → Fin (N+2)) ℂ)) outcome psi) :=
  poisson_support_project q Q outcome psi hp

example {N : ℕ} (s : ℝ) (a b : Fin (N+2))
    (h : poissonClock N s a b ≠ 0) : a.val ≤ b.val + 1 :=
  poisson_clock_entry_successor s a b h

example {N n d : ℕ} (s : ℝ) (select : Fin d → Option (Fin n))
    (x y : Fin d × (Fin n → Fin (N+2)))
    (h : poissonSelectedClock select (poissonClock N s) x y ≠ 0) :
    poissonOccupation x.2 ≤ poissonOccupation y.2 + 1 :=
  poisson_selected_clock_occupation_le s select x y h

-- Two occupied coordinates contribute two, rather than one.
example : poissonOccupation (N := 0) (n := 2) (fun _ => 1) = 2 := by
  norm_num [poissonOccupation, Fin.sum_univ_two]

example {N : ℕ} (a : Fin 0 → Fin (N+2)) : poissonOccupation a = 0 := by
  simp [poissonOccupation]

example {N d : ℕ} (psi : Qatlib.Foundations.PureStateMath.QState (Fin d × (Fin 0 → Fin (N+2)))) :
    PoissonSupport 0 psi := by
  intro i a ha
  simp [poissonOccupation] at ha

example {N n : ℕ} (q : ℕ) (psi : Qatlib.Foundations.PureStateMath.QState (Fin 0 × (Fin n → Fin (N+2)))) :
    PoissonSupport q psi := by
  intro i
  exact Fin.elim0 i

-- The empty tail and both physical parameter endpoints are literal matrices.
example : poissonClock 0 (1 : ℝ) = (!![1, 0; 0, -1] : Operator 2) := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [poissonClock]

example : poissonClock 0 (-1 : ℝ) = (!![-1, 0; 0, 1] : Operator 2) := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [poissonClock]

-- At zero the last input coordinate wraps down to zero.
example : poissonClock 0 (0 : ℝ) (0 : Fin 2) (1 : Fin 2) = 1 := by
  norm_num [poissonClock]

-- Algebraic propagation has no validity or finite-horizon premises.
example {d n : ℕ} (select : Fin d → Option (Fin n))
    (psi : Qatlib.Foundations.PureStateMath.QState (Fin d × (Fin n → Fin 2))) (hp : PoissonSupport (N := 0) 17 psi) :
    PoissonSupport (N := 0) 18
      (ApplyGate (poissonSelectedClock select (poissonClock 0 (3 : ℝ))) psi) :=
  poisson_support_query 17 3 select psi hp

private noncomputable def fixtureInput : Qatlib.Foundations.PureStateMath.QState (Fin 2 × (Fin 1 → Fin 2)) :=
  TensorState (Qatlib.Foundations.PureStateMath.Ket (0 : Fin 2)) (Qatlib.Foundations.PureStateMath.Ket (fun _ : Fin 1 => (0 : Fin 2)))

private def fixtureSelect : Fin 2 → Option (Fin 1) := fun _ => some 0

private noncomputable def fixtureProgram : ObservedCircuit (Fin 2) :=
  .measure 2 (fun i => i) (fun o =>
    if o = 0 then .halt true else .step .query (.step .query (.halt false)))

private theorem fixture_collapse_zero :
    Collapse fixtureInput
      (Finset.univ.filter (fun x : Fin 2 × (Fin 1 → Fin 2) => x.1 = 0)) =
        fixtureInput := by
  funext x
  rcases x with ⟨i,a⟩
  by_cases hi : i = 0 <;>
    simp [collapse_apply, fixtureInput, TensorState, Qatlib.Foundations.PureStateMath.Ket, hi]

private theorem fixture_collapse_one :
    Collapse fixtureInput
      (Finset.univ.filter (fun x : Fin 2 × (Fin 1 → Fin 2) => x.1 = 1)) = 0 := by
  funext x
  rcases x with ⟨i,a⟩
  by_cases hi : i = 0 <;>
    simp [collapse_apply, fixtureInput, TensorState, Qatlib.Foundations.PureStateMath.Ket, hi]

private theorem fixture_apply_zero
    (O : Matrix (Fin 2 × (Fin 1 → Fin 2)) (Fin 2 × (Fin 1 → Fin 2)) ℂ) :
    ApplyGate O (0 : Qatlib.Foundations.PureStateMath.QState (Fin 2 × (Fin 1 → Fin 2))) = 0 :=
  Matrix.mulVec_zero O

private noncomputable def fixtureTraces : List (BranchTrace (Fin 2 × (Fin 1 → Fin 2))) :=
  observedTraces (poissonSelectedClock fixtureSelect (poissonClock 0 0))
    (liftObservedEnvironment (E := Fin 1 → Fin 2) fixtureProgram) fixtureInput

private theorem fixture_traces : fixtureTraces =
    [{ state := fixtureInput, accepted := true, queries := 0, gates := 0,
       measurements := 1, outcomes := [(2,0)] },
     { state := 0, accepted := false, queries := 2, gates := 0,
       measurements := 1, outcomes := [(2,1)] }] := by
  simp [fixtureTraces, fixtureProgram, liftObservedEnvironment, observedTraces,
    List.ofFn_succ, List.ofFn_zero, fixture_collapse_zero, fixture_collapse_one,
    fixture_apply_zero]

example : fixtureTraces.map (fun t => t.queries) = [0,2] := by
  rw [fixture_traces]
  rfl

example : fixtureTraces.map (fun t => t.outcomes) = [[(2,0)],[(2,1)]] := by
  rw [fixture_traces]
  rfl

example : fixtureTraces.map (fun t => branchMass t.state) = [1,0] := by
  have hmass : branchMass fixtureInput = 1 :=
    measureProb_univ (normalized_tensorState (normalized_ket _) (normalized_ket _))
  rw [fixture_traces]
  simp only [List.map_cons, List.map_nil, hmass]
  simp [branchMass, Qatlib.Foundations.PureStateMath.MeasureProb, BornProb]

-- Apply the primary theorem to this actual measured, unequal-depth leaf list.
example (t : BranchTrace (Fin 2 × (Fin 1 → Fin 2))) (ht : t ∈ fixtureTraces) :
    PoissonSupport (N := 0) t.queries t.state := by
  have hp : PoissonSupport (N := 0) 0 fixtureInput := poisson_support_initial (Qatlib.Foundations.PureStateMath.Ket 0)
  simpa only [Nat.zero_add] using
    poisson_observed_support 0 fixtureSelect fixtureProgram 0 fixtureInput hp t ht

-- Arbitrary complex, unnormalized visible input also starts at occupation zero.
example (c : ℂ) : PoissonSupport (N := 0) 0
    (TensorState (fun _ : Fin 1 => c)
      (Qatlib.Foundations.PureStateMath.Ket (fun _ : Fin 0 => (0 : Fin 2)))) :=
  poisson_support_initial (fun _ : Fin 1 => c)

#print axioms poisson_support_mono
#print axioms poisson_support_initial
#print axioms poisson_support_gate
#print axioms poisson_clock_entry_successor
#print axioms poisson_selected_clock_occupation_le
#print axioms poisson_support_query
#print axioms poisson_support_collapse
#print axioms poisson_support_project
#print axioms poisson_observed_support

end Qatlib.Tests.PoissonOccupationRegression
