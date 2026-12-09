import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PoissonShift
import Mathlib.LinearAlgebra.UnitaryGroup
import Qatlib.Foundations.PureStateMath.MixedState
open Qatlib.Foundations.PureStateMath
/-!
# A finite unitary completion of the Poisson shift

The last column completes the existing rectangular shift. The empty-coordinate
return moments hold only through the stated finite horizon: the last column can
return escaped amplitude afterwards. This is a finite exact matrix construction,
not a probability-law assumption or an algorithmic oracle-access statement.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation

open scoped BigOperators

-- This is the matrix underlying `Qatlib.Foundations.PureStateMath.Operator`, written locally
-- to avoid importing density operators and functional calculus for an alias.
local notation "Operator" => (fun d : ℕ => Matrix (Fin d) (Fin d) ℂ)

/-- The literal finite clock, including its explicit last-column completion. -/
noncomputable def poissonClock (N : ℕ) (s : ℝ) : Operator (N+2) :=
  fun i j =>
    if j.val=0 then
      if i.val=0 then (s:ℂ) else if i.val=1 then (Real.sqrt (1-s^2):ℂ) else 0
    else if j.val=N+1 then
      if i.val=0 then (Real.sqrt (1-s^2):ℂ) else if i.val=1 then -(s:ℂ) else 0
    else if i.val=j.val+1 then 1 else 0

/-- Removing the last input column recovers the original G6 shift exactly. -/
theorem poissonClock_restrict (N : ℕ) (s : ℝ)
    (i : Fin (N+2)) (j : Fin (N+1)) :
    poissonClock N s i j.castSucc = poissonForwardShift N s i j := by
  have hj : j.val ≠ N + 1 := by omega
  simp only [poissonClock, poissonForwardShift, Fin.val_castSucc, ite_eq_right hj]

private theorem clock_last_row_zero (N : ℕ) (s : ℝ) :
    poissonClock N s 0 (Fin.last (N+1)) = (Real.sqrt (1-s^2) : ℂ) := by
  simp [poissonClock]

private theorem clock_last_row_one (N : ℕ) (s : ℝ) :
    poissonClock N s 1 (Fin.last (N+1)) = -(s : ℂ) := by
  simp [poissonClock]

private theorem clock_gram_last_right (N : ℕ) (s : ℝ)
    (j : Fin (N+2)) :
    ((poissonClock N s).conjTranspose * poissonClock N s) j (Fin.last (N+1)) =
      star (poissonClock N s 0 j) * (Real.sqrt (1-s^2) : ℂ) -
        star (poissonClock N s 1 j) * (s : ℂ) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  have htail (i : Fin N) :
      star (poissonClock N s i.succ.succ j) *
        poissonClock N s i.succ.succ (Fin.last (N+1)) = 0 := by
    have hentry : poissonClock N s i.succ.succ (Fin.last (N+1)) = 0 := by
      simp [poissonClock]
    rw [hentry, mul_zero]
  simp only [htail, Finset.sum_const_zero, add_zero, Fin.succ_zero_eq_one,
    clock_last_row_zero, clock_last_row_one, mul_neg, sub_eq_add_neg]

private theorem clock_gram_castSucc_last (N : ℕ) (s : ℝ)
    (j : Fin (N+1)) :
    ((poissonClock N s).conjTranspose * poissonClock N s)
      j.castSucc (Fin.last (N+1)) = 0 := by
  rw [clock_gram_last_right]
  by_cases hj : j.val = 0
  · have hj0 : j = 0 := Fin.ext hj
    subst j
    simp [poissonClock]
    ring
  · have hlast : j.val ≠ N + 1 := by omega
    simp [poissonClock, hj, hlast]

/-- All columns are orthonormal, also when the tail is empty or the root is zero. -/
theorem poissonClock_unitary (N : ℕ) (s : ℝ) (hs : |s| ≤ 1) :
    poissonClock N s ∈ Matrix.unitaryGroup (Fin (N+2)) ℂ := by
  have hn : 0 ≤ 1 - s ^ 2 := by
    rcases abs_le.mp hs with ⟨hs0, hs1⟩
    nlinarith
  have hsqrt : (Real.sqrt (1-s^2) : ℂ) ^ 2 = 1 - (s : ℂ) ^ 2 := by
    exact_mod_cast Real.sq_sqrt hn
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext j k
  rcases Fin.eq_castSucc_or_eq_last j with ⟨j, rfl⟩ | rfl
  · rcases Fin.eq_castSucc_or_eq_last k with ⟨k, rfl⟩ | rfl
    · have hgram := congrArg (fun A : Matrix (Fin (N+1)) (Fin (N+1)) ℂ => A j k)
        (poissonForwardShift_isometry N s hs)
      simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply,
        poissonClock_restrict, Matrix.one_apply, Fin.castSucc_inj] using hgram
    · rw [clock_gram_castSucc_last]
      simp
  · rcases Fin.eq_castSucc_or_eq_last k with ⟨k, rfl⟩ | rfl
    · have hgram :
          ((poissonClock N s).conjTranspose * poissonClock N s)
            (Fin.last (N+1)) k.castSucc = 0 := by
        simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_sum,
          star_mul, star_star, star_zero] using
          congrArg star (clock_gram_castSucc_last N s k)
      rw [hgram]
      simp [Fin.castSucc_ne_last, ne_comm]
    · rw [Matrix.one_apply, ite_eq_left rfl]
      calc
        ((poissonClock N s).conjTranspose * poissonClock N s)
            (Fin.last (N+1)) (Fin.last (N+1)) =
            (Real.sqrt (1-s^2) : ℂ) ^ 2 + (s : ℂ) ^ 2 := by
          rw [clock_gram_last_right, clock_last_row_zero, clock_last_row_one]
          simp
          ring
        _ = 1 := by rw [hsqrt]; ring

private theorem clock_entry_zero_above_successor (N : ℕ) (s : ℝ)
    (i j : Fin (N+2)) (hij : j.val + 1 < i.val) :
    poissonClock N s i j = 0 := by
  have hi0 : i.val ≠ 0 := by omega
  have hi1 : i.val ≠ 1 := by omega
  have hlast : j.val ≠ N + 1 := by omega
  have hstep : i.val ≠ j.val + 1 := by omega
  by_cases hj : j.val = 0
  · simp [poissonClock, hj, hi0, hi1]
  · simp [poissonClock, hj, hlast, hstep]

/-- Starting at zero, no entry above the number of steps is reached. Once the
step count exceeds the dimension this statement has an empty premise. -/
theorem poissonClock_power_support (N : ℕ) (s : ℝ) (t : ℕ)
    (i : Fin (N+2)) (hi : t < i.val) :
    (poissonClock N s ^ t) i 0 = 0 := by
  induction t generalizing i with
  | zero =>
      have hi0 : i ≠ 0 := by
        intro h
        subst i
        simp at hi
      simp [hi0]
  | succ t ih =>
      rw [pow_succ', Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro j _
      by_cases hj : t < j.val
      · rw [ih j hj, mul_zero]
      · have hij : j.val + 1 < i.val := by omega
        rw [clock_entry_zero_above_successor N s i j hij, zero_mul]

private theorem clock_mul_row_zero (N : ℕ) (s : ℝ)
    (A : Matrix (Fin (N+2)) (Fin (N+2)) ℂ) (k : Fin (N+2)) :
    (poissonClock N s * A) 0 k =
      (s : ℂ) * A 0 k + (Real.sqrt (1-s^2) : ℂ) * A (Fin.last (N+1)) k := by
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  have htail (j : Fin N) :
      poissonClock N s 0 j.succ.castSucc * A j.succ.castSucc k = 0 := by
    rw [poissonClock_restrict]
    simp [poissonForwardShift]
  simp only [htail, Finset.sum_const_zero, add_zero, clock_last_row_zero]
  simp [poissonClock]

/-- The exact empty-coordinate return moment up to the frozen finite horizon.
No bound on `s` is needed for this algebraic identity. -/
theorem poissonClock_return (N : ℕ) (s : ℝ) (t : ℕ) (ht : t ≤ N+1) :
    (poissonClock N s ^ t) 0 0 = (s:ℂ)^t := by
  revert ht
  induction t with
  | zero =>
      intro _
      simp
  | succ t ih =>
      intro ht
      have ht0 : t ≤ N + 1 := by omega
      have hlast : (poissonClock N s ^ t) (Fin.last (N+1)) 0 = 0 :=
        poissonClock_power_support N s t (Fin.last (N+1)) (by
          simp only [Fin.val_last]
          omega)
      calc
        (poissonClock N s ^ (t+1)) 0 0 =
            (poissonClock N s * poissonClock N s ^ t) 0 0 := by rw [pow_succ']
        _ = (s : ℂ) * (poissonClock N s ^ t) 0 0 +
            (Real.sqrt (1-s^2) : ℂ) * (poissonClock N s ^ t) (Fin.last (N+1)) 0 :=
          clock_mul_row_zero N s (poissonClock N s ^ t) 0
        _ = (s : ℂ) * (s : ℂ) ^ t := by rw [hlast, ih ht0, mul_zero, add_zero]
        _ = (s : ℂ) ^ (t+1) := (pow_succ' (s : ℂ) t).symm

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
