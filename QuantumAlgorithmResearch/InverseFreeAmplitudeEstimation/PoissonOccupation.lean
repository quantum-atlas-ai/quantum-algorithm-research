import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PoissonClockExecution
import Qatlib.Concepts.AdversaryBounds.AdvDuality.ObservedEnvironment
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Lean.Elab.Tactic.Omega
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Foundations.InstrumentCore.Measurement.Basic
import Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.QueryComplexity.Amplification

/-! # Literal occupation along actual selected-clock histories

Occupation is the sum of all clock coordinates. A selected query increases it
by at most one, including the last column, which wraps towards smaller values.
Visible gates and unnormalized measurement branches preserve its support.
The bound counts the queries of each actual trace and needs neither physical
validity nor normalization, a restriction on `s`, or a depth restriction.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation

open Qatlib Matrix
open scoped BigOperators Classical

/-- The literal total occupation, rather than a maximum over coordinates. -/
def poissonOccupation {N n : ℕ} (a : Fin n → Fin (N+2)) : ℕ :=
  ∑ j, (a j).val

/-- All amplitudes above the specified total occupation vanish. -/
def PoissonSupport {N n d : ℕ} (q : ℕ)
    (psi : Qatlib.Foundations.PureStateMath.QState (Fin d × (Fin n → Fin (N+2)))) : Prop :=
  ∀ i a, q < poissonOccupation a → psi (i,a) = 0

variable {N n d : ℕ}

theorem poisson_support_mono {q r : ℕ} (hqr : q ≤ r)
    {psi : Qatlib.Foundations.PureStateMath.QState (Fin d × (Fin n → Fin (N+2)))}
    (hp : PoissonSupport q psi) : PoissonSupport r psi := by
  intro i a ha
  exact hp i a (lt_of_le_of_lt hqr ha)

theorem poisson_support_initial (psi : Qatlib.Foundations.PureStateMath.QState (Fin d)) :
    PoissonSupport (N := N) 0
      (TensorState psi (Qatlib.Foundations.PureStateMath.Ket (fun _ : Fin n => (0 : Fin (N+2))))) := by
  intro i a ha
  have hne : a ≠ (fun _ : Fin n => (0 : Fin (N+2))) := by
    intro h
    subst a
    simp [poissonOccupation] at ha
  simp [tensorState_apply, Qatlib.Foundations.PureStateMath.Ket, hne]

theorem poisson_support_gate (q : ℕ) (G : Operator d)
    (psi : Qatlib.Foundations.PureStateMath.QState (Fin d × (Fin n → Fin (N+2))))
    (hp : PoissonSupport q psi) :
    PoissonSupport q
      (ApplyGate (TensorGate G
        (1 : Matrix (Fin n → Fin (N+2)) (Fin n → Fin (N+2)) ℂ)) psi) := by
  intro i a ha
  change (∑ x : Fin d × (Fin n → Fin (N+2)),
    TensorGate G
      (1 : Matrix (Fin n → Fin (N+2)) (Fin n → Fin (N+2)) ℂ)
      (i,a) x * psi x) = 0
  apply Finset.sum_eq_zero
  intro x _
  rcases x with ⟨j,b⟩
  by_cases hab : a = b
  · subst b
    rw [hp j a ha, mul_zero]
  · simp [tensorGate_apply, hab]

/-- Every nonzero literal clock entry raises its coordinate by at most one.
This also covers both exceptional columns and arbitrary real parameters. -/
theorem poisson_clock_entry_successor (s : ℝ) (a b : Fin (N+2))
    (h : poissonClock N s a b ≠ 0) : a.val ≤ b.val + 1 := by
  by_contra hle
  have ha0 : a.val ≠ 0 := by omega
  have ha1 : a.val ≠ 1 := by omega
  have hstep : a.val ≠ b.val + 1 := by omega
  exact h (by simp [poissonClock, ha0, ha1, hstep])

private theorem occupation_single_change_le (j : Fin n)
    (a b : Fin n → Fin (N+2))
    (hoff : ∀ k, k ≠ j → a k = b k)
    (hj : (a j).val ≤ (b j).val + 1) :
    poissonOccupation a ≤ poissonOccupation b + 1 := by
  have he : (∑ k ∈ Finset.univ.erase j, (a k).val) =
      ∑ k ∈ Finset.univ.erase j, (b k).val := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [hoff k (Finset.mem_erase.mp hk).1]
  have ha := Finset.add_sum_erase (Finset.univ : Finset (Fin n))
    (fun k => (a k).val) (Finset.mem_univ j)
  have hb := Finset.add_sum_erase (Finset.univ : Finset (Fin n))
    (fun k => (b k).val) (Finset.mem_univ j)
  change (∑ k, (a k).val) ≤ (∑ k, (b k).val) + 1
  rw [← ha, ← hb, he]
  omega

/-- The actual coherently selected matrix entry has the total-occupation bound.
The off-coordinate equalities are derived from `FactorGate` itself. -/
theorem poisson_selected_clock_occupation_le (s : ℝ)
    (select : Fin d → Option (Fin n))
    (x y : Fin d × (Fin n → Fin (N+2)))
    (h : poissonSelectedClock select (poissonClock N s) x y ≠ 0) :
    poissonOccupation x.2 ≤ poissonOccupation y.2 + 1 := by
  rcases x with ⟨i,a⟩
  rcases y with ⟨j,b⟩
  have hij : i = j := by
    by_contra hij
    exact h (by simp [poissonSelectedClock, hij])
  subst j
  have haction : poissonSelectorAction (poissonClock N s) (select i) a b ≠ 0 := by
    simpa [poissonSelectedClock] using h
  cases hsel : select i with
  | none =>
      have hab : a = b := by
        by_contra hab
        exact haction (by simp [hsel, poissonSelectorAction, hab])
      subst b
      exact Nat.le_succ _
  | some k =>
      have hfactor : FactorGate k (poissonClock N s) a b ≠ 0 := by
        simpa only [hsel, poissonSelectorAction] using haction
      by_cases hoff : ∀ l, l ≠ k → a l = b l
      · have hclock : poissonClock N s (a k) (b k) ≠ 0 := by
          simpa only [FactorGate, Matrix.of_apply, ite_eq_left hoff] using hfactor
        exact occupation_single_change_le k a b hoff
          (poisson_clock_entry_successor s (a k) (b k) hclock)
      · exact False.elim (hfactor (by simp [FactorGate, hoff]))

theorem poisson_support_query (q : ℕ) (s : ℝ)
    (select : Fin d → Option (Fin n))
    (psi : Qatlib.Foundations.PureStateMath.QState (Fin d × (Fin n → Fin (N+2))))
    (hp : PoissonSupport q psi) :
    PoissonSupport (q+1)
      (ApplyGate (poissonSelectedClock select (poissonClock N s)) psi) := by
  intro i a ha
  change (∑ x : Fin d × (Fin n → Fin (N+2)),
    poissonSelectedClock select (poissonClock N s) (i,a) x * psi x) = 0
  apply Finset.sum_eq_zero
  intro x _
  rcases x with ⟨j,b⟩
  by_cases hentry : poissonSelectedClock select (poissonClock N s) (i,a) (j,b) = 0
  · rw [hentry, zero_mul]
  · have hstep := poisson_selected_clock_occupation_le s select (i,a) (j,b) hentry
    dsimp only at hstep
    have hb : q < poissonOccupation b := by omega
    rw [hp j b hb, mul_zero]

/-- Any basis collapse preserves support, even if it depends on the table.
The unnormalized zero branch is retained. -/
theorem poisson_support_collapse (q : ℕ)
    (S : Finset (Fin d × (Fin n → Fin (N+2))))
    (psi : Qatlib.Foundations.PureStateMath.QState (Fin d × (Fin n → Fin (N+2))))
    (hp : PoissonSupport q psi) : PoissonSupport q (Collapse psi S) := by
  intro i a ha
  simp [collapse_apply, hp i a ha]

/-- Either unnormalized branch of a visible-only projective map preserves
support. Algebraic preservation does not require projector validity. -/
theorem poisson_support_project (q : ℕ) (Q : Operator d) (outcome : Bool)
    (psi : Qatlib.Foundations.PureStateMath.QState (Fin d × (Fin n → Fin (N+2))))
    (hp : PoissonSupport q psi) :
    PoissonSupport q
      (ProjectiveBranch (TensorGate Q
        (1 : Matrix (Fin n → Fin (N+2)) (Fin n → Fin (N+2)) ℂ)) outcome psi) := by
  have hg := poisson_support_gate q Q psi hp
  cases outcome with
  | false =>
      intro i a ha
      change ((1 - TensorGate Q
        (1 : Matrix (Fin n → Fin (N+2)) (Fin n → Fin (N+2)) ℂ)) *ᵥ psi) (i,a) = 0
      rw [Matrix.sub_mulVec, Matrix.one_mulVec]
      change psi (i,a) - ApplyGate (TensorGate Q
        (1 : Matrix (Fin n → Fin (N+2)) (Fin n → Fin (N+2)) ℂ)) psi (i,a) = 0
      rw [hp i a ha, hg i a ha, sub_self]
  | true => exact hg

/-- Support follows each actual enumerated trace's own query count, including
zero-weight histories and histories of different depths. -/
theorem poisson_observed_support (s : ℝ)
    (select : Fin d → Option (Fin n)) (P : ObservedCircuit (Fin d))
    (q : ℕ) (psi : Qatlib.Foundations.PureStateMath.QState (Fin d × (Fin n → Fin (N+2))))
    (hp : PoissonSupport q psi)
    (t : BranchTrace (Fin d × (Fin n → Fin (N+2))))
    (ht : t ∈ observedTraces (poissonSelectedClock select (poissonClock N s))
      (liftObservedEnvironment (E := Fin n → Fin (N+2)) P) psi) :
    PoissonSupport (q+t.queries) t.state := by
  induction P generalizing q psi t with
  | halt accepted =>
      simp only [liftObservedEnvironment, observedTraces, List.mem_singleton] at ht
      subst t
      simpa only [Nat.add_zero] using hp
  | step op next ih =>
      cases op with
      | gate G =>
          simp only [liftObservedEnvironment, observedTraces] at ht
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
          exact ih q _ (poisson_support_gate q G psi hp) u hu
      | query =>
          simp only [liftObservedEnvironment, observedTraces] at ht
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
          have h := ih (q+1) _ (poisson_support_query q s select psi hp) u hu
          simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
  | measure outcomes label next ih =>
      simp only [liftObservedEnvironment, observedTraces] at ht
      obtain ⟨xs, hxs, ht⟩ := List.mem_flatten.mp ht
      obtain ⟨o, rfl⟩ := List.mem_ofFn.mp hxs
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
      exact ih o q _ (poisson_support_collapse q _ psi hp) u hu
  | project Q onFalse onTrue ihFalse ihTrue =>
      simp only [liftObservedEnvironment, observedTraces] at ht
      rcases List.mem_append.mp ht with ht | ht
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
        exact ihFalse q _ (poisson_support_project q Q false psi hp) u hu
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
        exact ihTrue q _ (poisson_support_project q Q true psi hp) u hu

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
