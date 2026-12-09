module

public import Qatlib.Foundations.IntervalArith.IntervalOps.RationalIntervalArithmeticDefs
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Exponential

@[expose] public section

/-! Rational alternating Taylor enclosures for a nonnegative negative
exponential, with no supplied membership or remainder certificate. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace TrotterLongRangeResearch
open scoped BigOperators
open Filter Qatlib.Foundations.IntervalArith.IntervalOps

def expNegPartial (x : ℚ) (n : ℕ) : ℚ :=
  ∑ i ∈ Finset.range n, (-x)^i / (i.factorial : ℚ)

def expNegSmallInterval (x : ℚ) (N : ℕ) : Interval :=
  ⟨max 0 (expNegPartial x (2*N+2)), min 1 (expNegPartial x (2*N+1))⟩

private theorem term_antitone (x : ℝ) (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    Antitone (fun i : ℕ => x^i / (i.factorial : ℝ)) := by
  apply antitone_nat_of_succ_le
  intro n
  apply div_le_div₀ (by positivity)
  · rw [pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg hx _) hx1
  · positivity
  · exact_mod_cast Nat.factorial_le (Nat.le_succ n)

private theorem partial_cast (x : ℚ) (n : ℕ) :
    (expNegPartial x n : ℝ) =
      ∑ i ∈ Finset.range n, (-1 : ℝ)^i * ((x : ℝ)^i / (i.factorial : ℝ)) := by
  simp only [expNegPartial, Rat.cast_sum, Rat.cast_div, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_natCast]
  apply Finset.sum_congr rfl
  intro i _
  rw [neg_pow]
  ring

private theorem partial_bounds (x : ℚ) (hx : 0 ≤ x) (hx1 : x ≤ 1) (N : ℕ) :
    (expNegPartial x (2*N+2) : ℝ) ≤ Real.exp (-(x : ℝ)) ∧
      Real.exp (-(x : ℝ)) ≤ (expNegPartial x (2*N+1) : ℝ) := by
  have h : HasSum (fun i : ℕ => (-(x : ℝ))^i / (i.factorial : ℝ))
      (Real.exp (-(x : ℝ))) := by
    simpa only [Real.exp_eq_exp_ℝ] using
      (NormedSpace.expSeries_div_hasSum_exp (-(x : ℝ)))
  have ht : Tendsto (fun n : ℕ =>
      ∑ i ∈ Finset.range n, (-1 : ℝ)^i * ((x : ℝ)^i / (i.factorial : ℝ)))
      atTop (nhds (Real.exp (-(x : ℝ)))) := by
    convert h.tendsto_sum_nat using 1
    funext n
    apply Finset.sum_congr rfl
    intro i _
    rw [neg_pow]
    ring
  have ha := term_antitone (x : ℝ) (by exact_mod_cast hx) (by exact_mod_cast hx1)
  rw [partial_cast, partial_cast]
  constructor
  · simpa only [show 2*(N+1) = 2*N+2 by omega] using
      ha.alternating_series_le_tendsto ht (N+1)
  · exact ha.tendsto_le_alternating_series ht N

theorem expNegSmallInterval_contains (x : ℚ) (N : ℕ)
    (hx : 0 ≤ x) (hxhalf : x ≤ 1/2) :
    Contains (expNegSmallInterval x N) (Real.exp (-(x : ℝ))) := by
  have h := partial_bounds x hx (by linarith) N
  constructor
  · change ((max 0 (expNegPartial x (2*N+2)) : ℚ) : ℝ) ≤ _
    rw [Rat.cast_max, Rat.cast_zero]
    exact max_le (Real.exp_nonneg _) h.1
  · change _ ≤ ((min 1 (expNegPartial x (2*N+1)) : ℚ) : ℝ)
    rw [Rat.cast_min, Rat.cast_one]
    exact le_min (Real.exp_le_one_iff.mpr (by exact_mod_cast (neg_nonpos.mpr hx))) h.2

theorem expNegSmallInterval_unit (x : ℚ) (N : ℕ)
    (hx : 0 ≤ x) (hxhalf : x ≤ 1/2) :
    0 ≤ (expNegSmallInterval x N).lo ∧
      Valid (expNegSmallInterval x N) ∧ (expNegSmallInterval x N).hi ≤ 1 := by
  have h := expNegSmallInterval_contains x N hx hxhalf
  refine ⟨le_max_left _ _, ?_, min_le_left _ _⟩
  exact_mod_cast h.1.trans h.2

theorem expNegSmallInterval_width (x : ℚ) (N : ℕ)
    (hx : 0 ≤ x) (hxhalf : x ≤ 1/2) :
    width (expNegSmallInterval x N) ≤ (1/2 : ℚ)^(2*N+1) := by
  have heq : expNegPartial x (2*N+1) - expNegPartial x (2*N+2) =
      x^(2*N+1) / ((2*N+1).factorial : ℚ) := by
    have hp : (-x)^(2*N+1) = -x^(2*N+1) :=
      (show Odd (2*N+1) from ⟨N, by omega⟩).neg_pow x
    change expNegPartial x (2*N+1) -
      (∑ i ∈ Finset.range ((2*N+1)+1), (-x)^i / (i.factorial : ℚ)) = _
    rw [Finset.sum_range_succ, hp]
    change expNegPartial x (2*N+1) -
      (expNegPartial x (2*N+1) + -x^(2*N+1) / ((2*N+1).factorial : ℚ)) = _
    ring
  calc
    _ ≤ expNegPartial x (2*N+1) - expNegPartial x (2*N+2) := by
      exact sub_le_sub (min_le_right _ _) (le_max_right _ _)
    _ = _ := heq
    _ ≤ x^(2*N+1) := by
      apply div_le_self (by positivity)
      exact_mod_cast Nat.factorial_pos (2*N+1)
    _ ≤ (1/2 : ℚ)^(2*N+1) := pow_le_pow_left₀ hx hxhalf _

/-- Powering the actual nonnegative endpoints preserves their ordering. -/
def expIntervalPow (a : Interval) (q : ℕ) : Interval := ⟨a.lo^q, a.hi^q⟩

theorem expIntervalPow_contains (a : Interval) (q : ℕ) (v : ℝ)
    (ha : 0 ≤ a.lo) (hv : Contains a v) :
    Contains (expIntervalPow a q) (v^q) := by
  constructor
  · change ((a.lo^q : ℚ) : ℝ) ≤ v^q
    rw [Rat.cast_pow]
    exact pow_le_pow_left₀ (by exact_mod_cast ha) hv.1 q
  · change v^q ≤ ((a.hi^q : ℚ) : ℝ)
    rw [Rat.cast_pow]
    exact pow_le_pow_left₀ ((by exact_mod_cast ha : (0 : ℝ) ≤ a.lo).trans hv.1) hv.2 q

theorem expIntervalPow_unit (a : Interval) (q : ℕ)
    (ha : 0 ≤ a.lo) (hab : Valid a) (hb : a.hi ≤ 1) :
    0 ≤ (expIntervalPow a q).lo ∧
      Valid (expIntervalPow a q) ∧ (expIntervalPow a q).hi ≤ 1 := by
  exact ⟨pow_nonneg ha q, pow_le_pow_left₀ ha hab q,
    pow_le_one₀ (ha.trans hab) hb⟩

theorem expIntervalPow_width (a : Interval) (q : ℕ)
    (ha : 0 ≤ a.lo) (hab : Valid a) (hb : a.hi ≤ 1) :
    width (expIntervalPow a q) ≤ (q : ℚ) * width a := by
  have hdiff : 0 ≤ a.hi - a.lo := sub_nonneg.mpr hab
  have hm : max |a.hi| |a.lo| ≤ 1 := by
    rw [abs_of_nonneg (ha.trans hab), abs_of_nonneg ha]
    exact max_le hb (hab.trans hb)
  calc
    _ ≤ |a.hi^q - a.lo^q| := le_abs_self _
    _ ≤ |a.hi-a.lo| * (q : ℚ) * max |a.hi| |a.lo| ^ (q-1) := abs_pow_sub_pow_le ..
    _ ≤ (a.hi-a.lo) * (q : ℚ) * 1 := by
      rw [abs_of_nonneg hdiff]
      exact mul_le_mul_of_nonneg_left (pow_le_one₀ (by positivity) hm) (by positivity)
    _ = (q : ℚ) * width a := by simp only [width]; ring

#print axioms expNegPartial
#print axioms expNegSmallInterval
#print axioms expNegSmallInterval_contains
#print axioms expNegSmallInterval_unit
#print axioms expNegSmallInterval_width
#print axioms expIntervalPow
#print axioms expIntervalPow_contains
#print axioms expIntervalPow_unit
#print axioms expIntervalPow_width
end TrotterLongRangeResearch
