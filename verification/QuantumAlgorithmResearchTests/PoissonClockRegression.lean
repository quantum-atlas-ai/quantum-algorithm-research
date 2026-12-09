import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PoissonClock
import Mathlib.Tactic.NormNum
/-! Independent G64 types and finite-clock endpoint consumers. -/

set_option autoImplicit false

namespace Qatlib.Tests.PoissonClockRegression

open QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation

-- Independent literal definition: completion and column order are contractual.
private noncomputable def literalClock (N : ℕ) (s : ℝ) :
    Matrix (Fin (N+2)) (Fin (N+2)) ℂ :=
  fun i j =>
    if j.val=0 then
      if i.val=0 then (s:ℂ) else if i.val=1 then (Real.sqrt (1-s^2):ℂ) else 0
    else if j.val=N+1 then
      if i.val=0 then (Real.sqrt (1-s^2):ℂ) else if i.val=1 then -(s:ℂ) else 0
    else if i.val=j.val+1 then 1 else 0

example (N : ℕ) (s : ℝ) : poissonClock N s = literalClock N s := rfl

-- Complete frozen types, with each binder and premise written independently.
example : ∀ (N : ℕ) (s : ℝ) (i : Fin (N+2)) (j : Fin (N+1)),
    poissonClock N s i j.castSucc = poissonForwardShift N s i j :=
  poissonClock_restrict

example : ∀ (N : ℕ) (s : ℝ), |s| ≤ 1 →
    poissonClock N s ∈ Matrix.unitaryGroup (Fin (N+2)) ℂ :=
  poissonClock_unitary

example : ∀ (N : ℕ) (s : ℝ) (t : ℕ), t ≤ N+1 →
    (poissonClock N s ^ t) 0 0 = (s:ℂ)^t :=
  poissonClock_return

-- Empty shift tail, including unrestricted parameters for the moment identity.
example (s : ℝ) (hs : |s| ≤ 1) :
    poissonClock 0 s ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
  poissonClock_unitary 0 s hs

example (s : ℝ) : poissonClock 0 s 0 (0 : Fin 1).castSucc =
    poissonForwardShift 0 s 0 0 :=
  poissonClock_restrict 0 s 0 0

example (s : ℝ) : (poissonClock 0 s ^ 1) 0 0 = (s : ℂ) := by
  simpa using poissonClock_return 0 s 1 (by omega)

example (N : ℕ) (s : ℝ) : (poissonClock N s ^ 0) 0 0 = (1 : ℂ) := by
  exact (poissonClock_return N s 0 (by omega)).trans (pow_zero (s:ℂ))

example (N : ℕ) (s : ℝ) :
    (poissonClock N s ^ (N+1)) 0 0 = (s : ℂ) ^ (N+1) :=
  poissonClock_return N s (N+1) (by omega)

-- Both parameter endpoints and a negative interior parameter are retained.
example (N : ℕ) : poissonClock N 1 ∈ Matrix.unitaryGroup (Fin (N+2)) ℂ :=
  poissonClock_unitary N 1 (by norm_num)

example (N : ℕ) : poissonClock N (-1) ∈ Matrix.unitaryGroup (Fin (N+2)) ℂ :=
  poissonClock_unitary N (-1) (by norm_num)

example (N : ℕ) : poissonClock N (-3/5) ∈ Matrix.unitaryGroup (Fin (N+2)) ℂ :=
  poissonClock_unitary N (-3/5) (by norm_num)

example (N : ℕ) : (poissonClock N 1 ^ (N+1)) 0 0 = (1 : ℂ) := by
  simpa using poissonClock_return N 1 (N+1) (by omega)

example (N : ℕ) : (poissonClock N (-1) ^ (N+1)) 0 0 = (-1 : ℂ) ^ (N+1) := by
  simpa using poissonClock_return N (-1) (N+1) (by omega)

example (N : ℕ) :
    (poissonClock N (-3/5) ^ (N+1)) 0 0 = (((-3/5 : ℝ) : ℂ)) ^ (N+1) :=
  poissonClock_return N (-3/5) (N+1) (by omega)

-- The moment theorem is algebraic even outside the unitary parameter promise.
example : (poissonClock 2 7 ^ 3) 0 0 = (7 : ℂ) ^ 3 := by
  simpa using poissonClock_return 2 7 3 (by omega)

/-- Exact wraparound at the first step beyond the `N=0` horizon. -/
theorem zero_clock_square : (poissonClock 0 0 ^ 2) 0 0 = (1 : ℂ) := by
  rw [pow_two]
  norm_num [Matrix.mul_apply, Fin.sum_univ_succ, poissonClock]

/-- The frozen moments cannot be extended to all powers. -/
theorem zero_clock_second_moment_counterexample :
    (poissonClock 0 0 ^ 2) 0 0 ≠ (0 : ℂ) ^ 2 := by
  rw [zero_clock_square]
  norm_num

#print axioms QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.poissonClock_restrict
#print axioms QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.poissonClock_unitary
#print axioms QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.poissonClock_return
#print axioms zero_clock_square
#print axioms zero_clock_second_moment_counterexample

end Qatlib.Tests.PoissonClockRegression
