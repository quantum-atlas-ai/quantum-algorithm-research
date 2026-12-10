module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! # Sharp lazy adjoint installation cost at matched success mass -/

public section

set_option autoImplicit false

namespace QuantumAlgorithmResearch.LCHSNormalizedPreparation.PointwiseCachedBootComparison

open scoped BigOperators

/-- A stationary per-trial continuation probability contributes one power
for each possible visited trial. -/
@[expose] def visitSum (continuation : ℝ) (cap : ℕ) : ℝ :=
  ∑ j ∈ Finset.range cap, continuation ^ j

/-- Success mass for independent trials with single-trial success probability
`p`, stopped at the first success or the given cap. -/
@[expose] def successMass (p : ℝ) (cap : ℕ) : ℝ :=
  p * visitSum (1 - p) cap

/-- Probability of a first adjoint request before stopping. Here `q` is the
probability of a trial that both fails and does not use the adjoint, and
`b` is the probability of a trial that requests the adjoint. -/
@[expose] def adjointUseMass (b q : ℝ) (cap : ℕ) : ℝ :=
  b * visitSum q cap

private theorem visitSum_succ (r : ℝ) (k : ℕ) :
    visitSum r (k + 1) = visitSum r k + r ^ k := by
  unfold visitSum
  exact Finset.sum_range_succ (fun j => r ^ j) k

/-- Success matching under a deterministic cap agrees with the usual
geometric failure probability, including the zero-trial policy. -/
theorem successMass_eq (p : ℝ) (cap : ℕ) :
    successMass p cap = 1 - (1 - p) ^ cap := by
  induction cap with
  | zero => simp [successMass, visitSum]
  | succ k ih =>
    change p * visitSum (1 - p) (k + 1) = 1 - (1 - p) ^ (k + 1)
    rw [visitSum_succ, mul_add, show p * visitSum (1 - p) k = successMass p k from rfl,
      ih, pow_succ]
    ring

private theorem cross_pow {a q : ℝ} (hq : 0 ≤ q) (hqa : q ≤ a)
    {i j : ℕ} (hij : i ≤ j) : a ^ i * q ^ j ≤ q ^ i * a ^ j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [pow_add q i d, pow_add a i d]
  calc
    a ^ i * (q ^ i * q ^ d) = (q ^ i * a ^ i) * q ^ d := by ring
    _ ≤ (q ^ i * a ^ i) * a ^ d :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq hqa d)
        (mul_nonneg (pow_nonneg hq _) (pow_nonneg (hq.trans hqa) _))
    _ = q ^ i * (a ^ i * a ^ d) := by ring

private theorem visitSum_times_pow {a q : ℝ} (hq : 0 ≤ q) (hqa : q ≤ a)
    (n j : ℕ) (hnj : n ≤ j) :
    visitSum a n * q ^ j ≤ visitSum q n * a ^ j := by
  unfold visitSum
  rw [Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_le_sum fun _ hi =>
    cross_pow hq hqa ((Finset.mem_range.mp hi).le.trans hnj)

private theorem visitSum_cross {a q : ℝ} (hq : 0 ≤ q) (hqa : q ≤ a)
    {n m : ℕ} (hnm : n ≤ m) :
    visitSum a n * visitSum q m ≤ visitSum q n * visitSum a m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
  induction k with
  | zero => simp [mul_comm]
  | succ k ih =>
    rw [Nat.add_succ, visitSum_succ q, visitSum_succ a, mul_add, mul_add]
    have hnk := Nat.le_add_right n k
    exact add_le_add (ih hnk) (visitSum_times_pow hq hqa n (n + k) hnk)

/-- At smaller fixed caps a trial policy can require more first-use installations
per unit of accepted mass. The comparison uses the joint failure-without-adjoint
probability, allowing success and the adjoint request to be correlated. -/
theorem adjointUseMass_cross {p b q : ℝ} (hp : 0 ≤ p) (hb : 0 ≤ b)
    (hq : 0 ≤ q) (hqa : q ≤ 1 - p) {n m : ℕ} (hnm : n ≤ m) :
    successMass p n * adjointUseMass b q m ≤ successMass p m * adjointUseMass b q n := by
  calc
    successMass p n * adjointUseMass b q m =
        (p * b) * (visitSum (1 - p) n * visitSum q m) := by
      unfold successMass adjointUseMass
      ring
    _ ≤ (p * b) * (visitSum q n * visitSum (1 - p) m) :=
      mul_le_mul_of_nonneg_left (visitSum_cross hq hqa hnm) (mul_nonneg hp hb)
    _ = successMass p m * adjointUseMass b q n := by
      unfold successMass adjointUseMass
      ring

/-- Every cap distribution supported up to `maxCap` obeys the same sharp
lower bound on expected lazy adjoint installation fees at its accepted mass. -/
theorem expectedAdjointInstall_lower {p b q price : ℝ}
    (hp : 0 ≤ p) (hb : 0 ≤ b) (hq : 0 ≤ q) (hqa : q ≤ 1 - p) (hprice : 0 ≤ price)
    (maxCap : ℕ) (weight : Fin (maxCap + 1) → ℝ) (hweight : ∀ n, 0 ≤ weight n) :
    (∑ n, weight n * successMass p n.val) * (price * adjointUseMass b q maxCap) ≤
      successMass p maxCap * ∑ n, weight n * (price * adjointUseMass b q n.val) := by
  rw [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n _
  calc
    (weight n * successMass p n.val) * (price * adjointUseMass b q maxCap) =
        (weight n * price) * (successMass p n.val * adjointUseMass b q maxCap) := by ring
    _ ≤ (weight n * price) * (successMass p maxCap * adjointUseMass b q n.val) :=
      mul_le_mul_of_nonneg_left (adjointUseMass_cross hp hb hq hqa (Nat.le_of_lt_succ n.isLt))
        (mul_nonneg (hweight n) hprice)
    _ = successMass p maxCap * (weight n * (price * adjointUseMass b q n.val)) := by ring

/-- If the controller may return failure before its first trial, choosing the
full cap with probability `target / successMass p maxCap` attains the bound. -/
theorem zeroOrFull_attains (p b q price target : ℝ) (maxCap : ℕ)
    (hcap : 0 < successMass p maxCap) (htarget : 0 ≤ target)
    (htarget' : target ≤ successMass p maxCap) :
    let w := target / successMass p maxCap
    0 ≤ w ∧ w ≤ 1 ∧
      (1 - w) * successMass p 0 + w * successMass p maxCap = target ∧
      successMass p maxCap *
          ((1 - w) * (price * adjointUseMass b q 0) +
            w * (price * adjointUseMass b q maxCap)) =
        target * (price * adjointUseMass b q maxCap) := by
  dsimp only
  have hw := div_mul_cancel₀ target hcap.ne'
  refine ⟨div_nonneg htarget hcap.le, (div_le_one hcap).mpr htarget', ?_, ?_⟩
  · simpa only [successMass_eq p 0, pow_zero, sub_self, mul_zero, zero_add] using hw
  · have hz : adjointUseMass b q 0 = 0 := by simp [adjointUseMass, visitSum]
    simp only [hz, mul_zero, zero_add]
    calc
      _ = (target / successMass p maxCap * successMass p maxCap) *
          (price * adjointUseMass b q maxCap) := by ring
      _ = _ := by rw [hw]

/-- For the actual amplified fixture, successful masses at caps zero, one and
two are `0`, `25 / 32` and `975 / 1024`. After clearing the common denominator,
every matched finite sampler has exactly the integer weights below. -/
theorem matchedAmplifiedCapCounts_iff (N n₀ n₁ n₂ : ℕ) :
    (n₀ + n₁ + n₂ = N ∧ 32 * n₁ + 39 * n₂ = 32 * N) ↔
      ∃ j ≤ N / 39, n₀ = 7 * j ∧ n₁ = N - 39 * j ∧ n₂ = 32 * j := by
  constructor
  · rintro ⟨htot, hmass⟩
    have hd : 32 ∣ 39 * n₂ := ⟨N - n₁, by omega⟩
    obtain ⟨j, hj⟩ := (show Nat.Coprime 32 39 from by decide).dvd_of_dvd_mul_left hd
    have hbudget : j * 39 ≤ N := by omega
    exact ⟨j, (Nat.le_div_iff_mul_le (by decide : 0 < 39)).mpr hbudget,
      by omega, by omega, hj⟩
  · rintro ⟨j, hj, h₀, h₁, h₂⟩
    have hbudget := (Nat.le_div_iff_mul_le (by decide : 0 < 39)).mp hj
    rw [h₀, h₁, h₂]
    omega

/-- In this fixture every started run installs the adjoint once. Among finite
samplers matching the target, the maximum admissible number of skipped runs
gives the sharp lower bound on the number of inverse installations. -/
theorem matchedAmplifiedCapCounts_min_starts (N n₀ n₁ n₂ : ℕ)
    (htot : n₀ + n₁ + n₂ = N) (hmass : 32 * n₁ + 39 * n₂ = 32 * N) :
    N - 7 * (N / 39) ≤ N - n₀ := by
  obtain ⟨j, hj, h₀, _, _⟩ := (matchedAmplifiedCapCounts_iff N n₀ n₁ n₂).mp ⟨htot, hmass⟩
  have hh := Nat.mul_le_mul_left 7 hj
  omega

end QuantumAlgorithmResearch.LCHSNormalizedPreparation.PointwiseCachedBootComparison
