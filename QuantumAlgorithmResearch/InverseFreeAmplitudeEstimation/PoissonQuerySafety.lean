import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PoissonOccupation
import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PoissonSafeDefect
import Qatlib.Concepts.AdversaryBounds.AdvDuality.ObservedQueryVisits
import Qatlib.Foundations.PureStateMath.Tensor
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality

/-! # No-wrap support at the actual query nodes

The accumulated query counter belongs to the original finite execution tree.
Every query visit, including a zero-mass visit, has support below its actual
prior query count. A structural cap is used only to exclude the last column;
an expected-cost bound alone would not justify that exclusion.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Qatlib Matrix
open scoped Classical
variable {N n d : ℕ}

/-- The environment lift preserves the original structural query budget. -/
theorem poisson_lift_query_budget (P : ObservedCircuit (Fin d)) :
    observedQueryBudget (liftObservedEnvironment (E := Fin n → Fin (N+2)) P) =
      observedQueryBudget P := by
  induction P with
  | halt a => rfl
  | step s next ih => cases s <;> simp [liftObservedEnvironment, observedQueryBudget, ih]
  | measure k label next ih => simp [liftObservedEnvironment, observedQueryBudget, ih]
  | project Q f t ihf iht => simp [liftObservedEnvironment, observedQueryBudget, ihf, iht]

/-- Total occupation below N excludes every last-coordinate input column. -/
theorem poisson_support_noWrap {q : ℕ} (hq : q ≤ N)
    {psi : Qatlib.Foundations.PureStateMath.QState (Fin d × (Fin n → Fin (N+2)))} (hp : PoissonSupport q psi) :
    PoissonNoWrap psi := by
  intro i a j hj
  have hle : (a j).val ≤ poissonOccupation a :=
    Finset.single_le_sum (fun k _ => Nat.zero_le (a k).val) (Finset.mem_univ j)
  exact hp i a (by rw [hj] at hle; simp only [Fin.val_last] at hle; omega)

/-- Every actual pre-query vector obeys the actual prefix counter. -/
theorem poisson_queryVisits_support (s : ℝ) (select : Fin d → Option (Fin n))
    (P : ObservedCircuit (Fin d)) (q : ℕ)
    (psi : Qatlib.Foundations.PureStateMath.QState (Fin d × (Fin n → Fin (N+2)))) (hp : PoissonSupport q psi)
    (v : ℕ × Qatlib.Foundations.PureStateMath.QState (Fin d × (Fin n → Fin (N+2))))
    (hv : v ∈ observedQueryVisits (poissonSelectedClock select (poissonClock N s))
      (liftObservedEnvironment (E := Fin n → Fin (N+2)) P) psi) :
    PoissonSupport (q+v.1) v.2 := by
  induction P generalizing q psi v with
  | halt a => simp [liftObservedEnvironment, observedQueryVisits] at hv
  | step st next ih =>
    cases st with
    | gate G => exact ih q _ (poisson_support_gate q G psi hp) v hv
    | query =>
      rcases (show v = (0,psi) ∨ v ∈
          (observedQueryVisits (poissonSelectedClock select (poissonClock N s))
            (liftObservedEnvironment (E := Fin n → Fin (N+2)) next)
            (ApplyGate (poissonSelectedClock select (poissonClock N s)) psi)).map
            (fun w => (w.1+1,w.2)) from List.mem_cons.mp hv) with h | h
      · subst v; simpa using hp
      · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp h
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
          ih (q+1) _ (poisson_support_query q s select psi hp) w hw
  | measure k label next ih =>
    obtain ⟨xs,hxs,hv⟩ := List.mem_flatten.mp hv
    obtain ⟨o,rfl⟩ := List.mem_ofFn.mp hxs
    exact ih o q _ (poisson_support_collapse q _ psi hp) v hv
  | project Q f t ihf iht =>
    rcases List.mem_append.mp hv with h | h
    · exact ihf q _ (poisson_support_project q Q false psi hp) v h
    · exact iht q _ (poisson_support_project q Q true psi hp) v h

/-- A fixed cap makes every real query node safe, not merely the final leaf. -/
theorem poisson_actual_query_safety (s : ℝ) (select : Fin d → Option (Fin n))
    (P : ObservedCircuit (Fin d)) (hcap : observedQueryBudget P ≤ N+1)
    (psi : Qatlib.Foundations.PureStateMath.QState (Fin d)) (v : ℕ × Qatlib.Foundations.PureStateMath.QState (Fin d × (Fin n → Fin (N+2))))
    (hv : v ∈ observedQueryVisits (poissonSelectedClock select (poissonClock N s))
      (liftObservedEnvironment (E := Fin n → Fin (N+2)) P)
      (TensorState psi (Qatlib.Foundations.PureStateMath.Ket (fun _ : Fin n => (0 : Fin (N+2)))))) :
    v.1 < observedQueryBudget P ∧ PoissonSupport v.1 v.2 ∧ PoissonNoWrap v.2 := by
  have hcount := observedQueryVisits_lt_budget _ _ _ v hv
  rw [poisson_lift_query_budget] at hcount
  have hsupp := poisson_queryVisits_support s select P 0 _ (poisson_support_initial psi) v hv
  simp only [Nat.zero_add] at hsupp
  exact ⟨hcount, hsupp, poisson_support_noWrap (by omega) hsupp⟩

/-- Query-node mass is exactly the original unconditional expected query cost. -/
theorem poisson_actual_visit_cost (s : ℝ) (hs : |s| ≤ 1)
    (select : Fin d → Option (Fin n)) (P : ObservedCircuit (Fin d))
    (hP : observedWellFormed P) (psi : Qatlib.Foundations.PureStateMath.QState (Fin d)) :
    ((observedQueryVisits (poissonSelectedClock select (poissonClock N s))
      (liftObservedEnvironment (E := Fin n → Fin (N+2)) P)
      (TensorState psi (Qatlib.Foundations.PureStateMath.Ket (fun _ : Fin n => (0 : Fin (N+2)))))).map
      (fun v => branchMass v.2)).sum =
    expectedObservedQueries (poissonSelectedClock select (poissonClock N s))
      (liftObservedEnvironment (E := Fin n → Fin (N+2)) P)
      (TensorState psi (Qatlib.Foundations.PureStateMath.Ket (fun _ : Fin n => (0 : Fin (N+2))))) :=
  observedQueryVisits_mass _ (poisson_selected_clock_unitary select _
    (poissonClock_unitary N s hs)) _ (liftObservedEnvironment_wellFormed P hP) _

/-- The one-query defect now consumes actual reachable pre-query vectors. -/
theorem poisson_actual_visit_inner (rho : ℝ) (h0 : 0 ≤ rho) (h1 : rho ≤ 1)
    (select : Fin d → Option (Fin n)) (P : ObservedCircuit (Fin d))
    (hcap : observedQueryBudget P ≤ N+1) (psi : Qatlib.Foundations.PureStateMath.QState (Fin d))
    (u v : ℕ × Qatlib.Foundations.PureStateMath.QState (Fin d × (Fin n → Fin (N+2))))
    (hu : u ∈ observedQueryVisits (poissonSelectedClock select (poissonClock N (-rho)))
      (liftObservedEnvironment (E := Fin n → Fin (N+2)) P)
      (TensorState psi (Qatlib.Foundations.PureStateMath.Ket (fun _ : Fin n => (0 : Fin (N+2))))))
    (hv : v ∈ observedQueryVisits (poissonSelectedClock select (poissonClock N rho))
      (liftObservedEnvironment (E := Fin n → Fin (N+2)) P)
      (TensorState psi (Qatlib.Foundations.PureStateMath.Ket (fun _ : Fin n => (0 : Fin (N+2)))))) :
    Qatlib.Foundations.PureStateMath.Inner (ApplyGate (poissonSelectedClock select (poissonClock N (-rho))) u.2)
      (ApplyGate (poissonSelectedClock select (poissonClock N rho)) v.2) =
    Qatlib.Foundations.PureStateMath.Inner u.2 v.2 - (2*(rho:ℂ)^2)*Qatlib.Foundations.PureStateMath.Inner u.2
      (ApplyGate (poissonEmptySelected (N:=N) select) v.2) :=
  poisson_selected_safe_inner rho h0 h1 select u.2 v.2
    (poisson_actual_query_safety (-rho) select P hcap psi u hu).2.2
    (poisson_actual_query_safety rho select P hcap psi v hv).2.2

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
