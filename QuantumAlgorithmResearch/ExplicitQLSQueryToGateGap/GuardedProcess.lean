module

public import QuantumAlgorithmResearch.ExplicitQLSQueryToGateGap.AdaptiveReadout
import Mathlib.Tactic.Linarith

/-!

The conditional law records the two decoded vectors of each round. The
terminal event runs the guarded iteration on exactly those recorded vectors.
-/

@[expose] public section

open scoped Classical

set_option autoImplicit false
set_option warningAsError true

namespace ExplicitQLS.GuardedProcess

variable {E Ω : Type} [NormedAddCommGroup E] [Fintype Ω]

/-- Decoded outputs of the matrix and adjoint multiplication at each round. -/
abbrev History (E : Type) := ℕ → E × E

/-- The trajectory whose current argument determines the next sampled readout. -/
def iterate (rhsApprox : E) (h : History E) (k : ℕ) : E :=
  richardsonIterate rhsApprox (fun j _ => (h j).1) (fun j _ => (h j).2) k

/-- A prefix of recorded outcomes determines its iterate. -/
theorem iterate_congr (rhsApprox : E) (h h' : History E) (k : ℕ)
    (he : ∀ j < k, h j = h' j) : iterate rhsApprox h k = iterate rhsApprox h' k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change iterate rhsApprox h k + (h k).2 = iterate rhsApprox h' k + (h' k).2
    rw [ih (fun j hj => he j (by omega)), he k (Nat.lt_succ_self k)]

/-- The two errors are tested at the current actual iterate and its actual residual. -/
def Accurate (act adj : E →+ E) (rhsApprox : E) (η : ℝ) (h : History E)
    (k : ℕ) (sample : E × E) : Prop :=
  ‖sample.1 - act (iterate rhsApprox h k)‖ ≤ η ∧
    ‖sample.2 - adj (rhsApprox - sample.1)‖ ≤ η

/-- Run the guarded controller with the same output vectors as the sampled history. -/
noncomputable def guarded (R : ℝ) (rhsApprox : E) (h : History E) (k : ℕ) : Option E :=
  GuardedRichardson.guardedRun R rhsApprox (fun j _ => (h j).1) (fun j _ => (h j).2) k

/-- The mass of successful and accurate guarded runs on the joint readout law.
Each round is sampled conditional on the exact earlier decoded vectors. -/
theorem guarded_joint_accuracy (act adj : E →+ E) (rhs rhsApprox target : E)
    (hsolution : act target = rhs) (hact : ∀ v, ‖act v‖ ≤ ‖v‖) (hadj : ∀ v, ‖adj v‖ ≤ ‖v‖)
    (law : ℕ → History E → Ω → ℝ) (decode : ℕ → History E → Ω → E × E)
    (rounds : ℕ) {c η R δ ε : ℝ}
    (hc : 0 < c) (hc1 : c ≤ 1) (hη : 0 ≤ η) (hrhs : ‖rhs‖ = 1)
    (hround : ‖rhsApprox - rhs‖ ≤ η) (hprob : δ ≤ 1) (hbudget : (rounds : ℝ) * δ ≤ 1 / 3)
    (hR : 1 + 2 * ‖target‖ + 3 * η / c + 2 * η ≤ R)
    (hcontract : ∀ v, ‖v - adj (act v)‖ ≤ (1 - c) * ‖v‖)
    (herr : (1 - c) ^ rounds * ‖target‖ + 3 * η / c ≤ ε * ‖target‖)
    (hlaw : ∀ k h o, 0 ≤ law k h o) (hnorm : ∀ k h, ∑ o, law k h o = 1)
    (hgood : ∀ k h, (∀ j < k, Accurate act adj rhsApprox η h j (h j)) →
      1 - δ ≤ ∑ o, if Accurate act adj rhsApprox η h k (decode k h o) then law k h o else 0) :
    let next := fun k h o => Function.update h k (decode k h o)
    let event := fun h => if ∃ result, guarded R rhsApprox h rounds = some result ∧
      ‖result - target‖ ≤ ε * ‖target‖ then (1 : ℝ) else 0
    AdaptiveReadout.mass law next event rounds 0 (fun _ => (0, 0)) ∈ Set.Icc (2 / 3 : ℝ) 1 := by
  let good k h o := decide (Accurate act adj rhsApprox η h k (decode k h o))
  let ok k (h : History E) := ∀ j < k, Accurate act adj rhsApprox η h j (h j)
  let next k h o := Function.update h k (decode k h o)
  let succeeds h := decide (∃ result, guarded R rhsApprox h rounds = some result ∧
    ‖result - target‖ ≤ ε * ‖target‖)
  have hnext (k : ℕ) (h : History E) (o : Ω) (hh : ok k h) (ho : good k h o = true) :
      ok (k + 1) (next k h o) := by
    intro j hj
    have he : iterate rhsApprox (next k h o) j = iterate rhsApprox h j :=
      iterate_congr _ _ _ _ (fun i hi => Function.update_of_ne (by omega) _ _)
    unfold Accurate
    rw [he]
    by_cases hj' : j = k
    · subst j
      simpa only [Accurate, next, Function.update_self] using (of_decide_eq_true ho :
        Accurate act adj rhsApprox η h k (decode k h o))
    · simpa only [Accurate, next, Function.update_of_ne hj'] using hh j (by omega)
  have hterm (h : History E) (hh : ok rounds h) : succeeds h = true := by
    apply decide_eq_true
    have hA (j : ℕ) (hj : j < rounds) := (hh j hj).1
    have hAdj (j : ℕ) (hj : j < rounds) := (hh j hj).2
    refine ⟨iterate rhsApprox h rounds, ?_, ?_⟩
    · exact GuardedRichardson.guardedRun_on_good_history act adj rhs rhsApprox target hsolution
        hact hadj (fun j _ => (h j).1) (fun j _ => (h j).2) rounds hc hc1 hη hrhs hround hR
        hcontract hA hAdj
    · exact (richardsonPath_error act adj rhs rhsApprox target hsolution hadj
        (fun j _ => (h j).1) (fun j _ => (h j).2) rounds hc hc1 hη hround hcontract hA hAdj).trans herr
  have h := AdaptiveReadout.adaptive_success_mass law next good ok succeeds hprob hlaw
    (fun k h hh => by simpa only [AdaptiveReadout.goodLaw, good, decide_eq_true_eq] using hgood k h hh)
    hnext rounds 0 (fun _ => (0, 0)) (fun j hj => False.elim (Nat.not_lt_zero _ hj))
    (fun h hh => hterm h (by simpa only [Nat.zero_add] using hh))
  refine ⟨(show (2 / 3 : ℝ) ≤ 1 - rounds * δ by linarith).trans (by
    simpa only [next, succeeds, decide_eq_true_eq] using h), ?_⟩
  have htop := AdaptiveReadout.mass_mono law law next (fun h => if succeeds h then 1 else 0)
    (fun _ => 1) hlaw (fun _ _ _ => le_rfl) (fun _ => by norm_num)
    (fun h => by split <;> norm_num) rounds 0 (fun _ => (0, 0))
  rw [AdaptiveReadout.mass_total law next hnorm] at htop
  simpa only [next, succeeds, decide_eq_true_eq] using htop

end ExplicitQLS.GuardedProcess
