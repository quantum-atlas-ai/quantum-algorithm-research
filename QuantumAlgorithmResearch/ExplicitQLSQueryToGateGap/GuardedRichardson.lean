module

public import QuantumAlgorithmResearch.ExplicitQLSQueryToGateGap.BatchedLookupRichardson
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!

Both input checks are evaluated before invoking the corresponding multiplier.
The result of a rejected check is a failed execution.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace ExplicitQLS.GuardedRichardson

variable {E : Type*} [NormedAddCommGroup E]

/-- Execute the two guarded multiplications, aborting before either out-of-range call. -/
noncomputable def guardedStep (R : ℝ) (rhs : E) (applyA applyAdj : E → E) (x : E) :
    Option E :=
  if ‖x‖ ≤ R then
    let r := rhs - applyA x
    if ‖r‖ ≤ R then some (x + applyAdj r) else none
  else none

/-- Run the guarded solver from zero; a previous failure skips all later calls. -/
noncomputable def guardedRun (R : ℝ) (rhs : E) (applyA applyAdj : ℕ → E → E) :
    ℕ → Option E
  | 0 => some 0
  | k + 1 => (guardedRun R rhs applyA applyAdj k).bind
    (guardedStep R rhs (applyA k) (applyAdj k))

/-- The exact guarded execution agrees with the unguarded trajectory on the good
history and uses the same intermediate vectors. -/
theorem guardedRun_on_good_history (act adj : E →+ E)
    (rhs rhsApprox target : E) (hsolution : act target = rhs)
    (hact : ∀ v, ‖act v‖ ≤ ‖v‖) (hadj : ∀ v, ‖adj v‖ ≤ ‖v‖)
    (applyA applyAdj : ℕ → E → E) (rounds : ℕ) {c η R : ℝ}
    (hc : 0 < c) (hc1 : c ≤ 1) (hη : 0 ≤ η) (hrhs : ‖rhs‖ = 1)
    (hround : ‖rhsApprox - rhs‖ ≤ η)
    (hR : 1 + 2 * ‖target‖ + 3 * η / c + 2 * η ≤ R)
    (hcontract : ∀ v, ‖v - adj (act v)‖ ≤ (1 - c) * ‖v‖)
    (hA : ∀ k < rounds, ‖applyA k (richardsonIterate rhsApprox applyA applyAdj k) -
      act (richardsonIterate rhsApprox applyA applyAdj k)‖ ≤ η)
    (hAdj : ∀ k < rounds,
      let r := rhsApprox - applyA k (richardsonIterate rhsApprox applyA applyAdj k)
      ‖applyAdj k r - adj r‖ ≤ η) :
    guardedRun R rhsApprox applyA applyAdj rounds =
      some (richardsonIterate rhsApprox applyA applyAdj rounds) := by
  let x := richardsonIterate rhsApprox applyA applyAdj
  have hfirst (k : ℕ) (hk : k < rounds) :
      ‖x k‖ ≤ 2 * ‖target‖ + 3 * η / c := by
    have hpath := richardsonPath_error act adj rhs rhsApprox target hsolution hadj applyA applyAdj
      k hc hc1 hη hround hcontract (fun j hj => hA j (hj.trans hk))
      (fun j hj => hAdj j (hj.trans hk))
    have hpow : (1 - c) ^ k ≤ 1 := by
      simpa using (pow_le_pow_left₀ (sub_nonneg.mpr hc1) (by linarith : 1 - c ≤ 1) k)
    have hterm := mul_le_mul_of_nonneg_right hpow (norm_nonneg target)
    have htri : ‖x k‖ ≤ ‖x k - target‖ + ‖target‖ :=
      (norm_add_le (x k - target) target) |>.trans' (by simp)
    linarith
  have hb : ‖rhsApprox‖ ≤ 1 + η := by
    have htri := norm_add_le (rhsApprox - rhs) rhs
    rw [sub_add_cancel, hrhs] at htri
    linarith
  have hsecond (k : ℕ) (hk : k < rounds) :
      ‖rhsApprox - applyA k (x k)‖ ≤ 1 + (2 * ‖target‖ + 3 * η / c) + 2 * η := by
    have htri := norm_add_le (applyA k (x k) - act (x k)) (act (x k))
    rw [sub_add_cancel] at htri
    linarith [norm_sub_le rhsApprox (applyA k (x k)), hA k hk, hact (x k), hfirst k hk]
  have hfirstR (k : ℕ) (hk : k < rounds) : ‖x k‖ ≤ R := by
    linarith [hfirst k hk]
  have hsecondR (k : ℕ) (hk : k < rounds) : ‖rhsApprox - applyA k (x k)‖ ≤ R := by
    linarith [hsecond k hk]
  have run_eq (k : ℕ) (hk : k ≤ rounds) :
      guardedRun R rhsApprox applyA applyAdj k = some (x k) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have hlt := Nat.lt_of_succ_le hk
      rw [guardedRun, ih hlt.le]
      change guardedStep R rhsApprox (applyA k) (applyAdj k) (x k) = _
      rw [guardedStep, ite_eq_left (hfirstR k hlt), ite_eq_left (hsecondR k hlt)]
      rfl
  exact run_eq rounds le_rfl

end ExplicitQLS.GuardedRichardson
