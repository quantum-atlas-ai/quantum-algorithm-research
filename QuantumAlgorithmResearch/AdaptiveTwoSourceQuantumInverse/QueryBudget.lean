module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!

# Query budgets and record extrapolation

Finite stopped-query charges, one-sided hybrid inequalities,
and the final scalar bounds in the hard-budget extrapolation argument.
-/

public section

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearch.AdaptiveTwoSourceQuantumInverse

open scoped BigOperators
open Finset

/-- A terminal branch of cost at most the horizon contributes once per reached slot. -/
private theorem sumSingleReach (cost horizon : ℕ) (h : cost ≤ horizon) (mass : ℝ) :
    (∑ i ∈ range horizon, if i < cost then mass else 0) = (cost : ℝ) * mass := by
  calc
    _ = ∑ i ∈ range cost, if i < cost then mass else 0 := by
      symm
      apply sum_subset (range_mono h)
      intro i _ hi
      rw [ite_eq_right (fun hlt => hi (mem_range.mpr hlt))]
    _ = ∑ _i ∈ range cost, mass := by
      apply sum_congr rfl
      intro i hi
      exact ite_eq_left (mem_range.mp hi)
    _ = _ := by simp [nsmul_eq_mul]

/-- The sum of reached-slot masses is the expected count of a finite readout. -/
theorem sumReach_eq_expected {Y : Type} (records : Finset Y) (cost : Y → ℕ) (mass : Y → ℝ)
    (horizon : ℕ) (bound : ∀ y ∈ records, cost y ≤ horizon) :
    (∑ i ∈ range horizon, ∑ y ∈ records, if i < cost y then mass y else 0) =
      ∑ y ∈ records, (cost y : ℝ) * mass y := by
  rw [sum_comm]
  exact sum_congr rfl (fun y hy => sumSingleReach (cost y) horizon (bound y hy) (mass y))

/-- A one-sided finite hybrid charges each slot by the mass that reaches it. -/
theorem weightedHybrid (dist reach : ℕ → ℝ) (gap : ℝ)
    (start : dist 0 ≤ 0)
    (step : ∀ n, dist (n + 1) ≤ dist n + gap * reach n)
    (n : ℕ) : dist n ≤ gap * ∑ i ∈ range n, reach i := by
  induction n with
  | zero => simpa using start
  | succ n ih =>
    rw [sum_range_succ, mul_add]
    exact (step n).trans (add_le_add ih le_rfl)

/-- The same estimate holds for any finite prefix with a common budget bound. -/
theorem prefixHybrid (dist reach : ℕ → ℝ) (gap budget : ℝ)
    (gapNonneg : 0 ≤ gap) (start : dist 0 ≤ 0)
    (step : ∀ n, dist (n + 1) ≤ dist n + gap * reach n)
    (budgetBound : ∀ n, (∑ i ∈ range n, reach i) ≤ budget)
    (n : ℕ) : dist n ≤ gap * budget :=
  (weightedHybrid dist reach gap start step n).trans
    (mul_le_mul_of_nonneg_left (budgetBound n) gapNonneg)

/-- A cubic oracle gap and linear output separation force the inverse square budget. -/
theorem expectedStateRate (d C k budget dist : ℝ)
    (dPos : 0 < d) (CPos : 0 < C)
    (separation : k * d ≤ dist) (hybrid : dist ≤ (C * d ^ 3) * budget) :
    k / C ≤ d ^ 2 * budget := by
  apply (div_le_iff₀ CPos).2
  have h : k * d ≤ (d ^ 2 * budget * C) * d := by
    calc
      k * d ≤ dist := separation
      _ ≤ (C * d ^ 3) * budget := hybrid
      _ = (d ^ 2 * budget * C) * d := by ring
  exact (mul_le_mul_iff_left₀ dPos).mp h

/-- The inverse-square lower bound on the actual expected charge of a finite output. -/
theorem finiteExpectedLower {Y : Type} (records : Finset Y) (cost : Y → ℕ) (mass : Y → ℝ)
    (horizon : ℕ) (bound : ∀ y ∈ records, cost y ≤ horizon)
    (d C k : ℝ) (dPos : 0 < d) (CPos : 0 < C) (dist : ℕ → ℝ)
    (start : dist 0 ≤ 0)
    (step : ∀ i, dist (i + 1) ≤ dist i +
      (C * d ^ 3) * (∑ y ∈ records, if i < cost y then mass y else 0))
    (separation : k * d ≤ dist horizon) :
    k / C ≤ d ^ 2 * (∑ y ∈ records, (cost y : ℝ) * mass y) := by
  have hybrid := weightedHybrid dist
    (fun i => ∑ y ∈ records, if i < cost y then mass y else 0) (C * d ^ 3)
    start step horizon
  rw [sumReach_eq_expected records cost mass horizon bound] at hybrid
  exact expectedStateRate d C k _ (dist horizon) dPos CPos separation hybrid

/-- A small overflow at one input and a hybrid bound preserve fine-record accuracy mass. -/
theorem fineOverflowTransfer (reference overflow valid hybridBudget : ℝ)
    (hRef : reference ≤ 1 / 24) (hHybrid : hybridBudget ≤ 1 / 48)
    (hOverflow : overflow ≤ reference + hybridBudget)
    (hValid : 2 / 3 - overflow ≤ valid) : 29 / 48 ≤ valid := by
  linarith

/-- An arbitrary record may use its own interpolation nodes and extrapolation weights. -/
theorem extrapolateRecord {I : Type} (nodes : Finset I) (weight value : I → ℝ)
    (score cap nodeBound tail : ℝ) (hNodeBound : 0 ≤ nodeBound)
    (hAtNodes : ∀ i ∈ nodes, |value i| ≤ nodeBound)
    (hWeights : (∑ i ∈ nodes, |weight i|) ≤ cap)
    (hTail : |score - ∑ i ∈ nodes, weight i * value i| ≤ tail) :
    score ≤ cap * nodeBound + tail := by
  let interp := ∑ i ∈ nodes, weight i * value i
  have hInterp : |interp| ≤ cap * nodeBound := by
    calc
      |interp| ≤ ∑ i ∈ nodes, |weight i * value i| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ nodes, |weight i| * nodeBound := by
        apply sum_le_sum
        intro i hi
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hAtNodes i hi) (abs_nonneg _)
      _ = (∑ i ∈ nodes, |weight i|) * nodeBound := by rw [sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hWeights hNodeBound
  calc
    score = interp + (score - interp) := by ring
    _ ≤ |interp| + |score - interp| := add_le_add (le_abs_self _) (le_abs_self _)
    _ ≤ _ := add_le_add hInterp hTail

/-- An endpoint signal separated from its extrapolation error forces a hard-budget contradiction. -/
theorem extrapolationContradiction {Y : Type} (good : Finset Y)
    (mass signal weight remainder : Y → ℝ) (alpha beta cap W E : ℝ)
    (hMass : 1 / 12 ≤ ∑ y ∈ good, mass y)
    (hBeta : 0 ≤ beta) (hAlpha : 0 ≤ alpha) (hCap : 0 ≤ cap)
    (hLower : ∀ y ∈ good, beta * mass y ≤ signal y)
    (hUpper : ∀ y ∈ good, signal y ≤ cap * alpha * weight y + (cap + 1) * remainder y)
    (hW : (∑ y ∈ good, weight y) ≤ W)
    (hE : (∑ y ∈ good, remainder y) ≤ E)
    (hStrict : cap * alpha * W + (cap + 1) * E < beta / 12) : False := by
  have h₁ : beta * (1 / 12) ≤ ∑ y ∈ good, signal y := by
    calc
      beta * (1 / 12) ≤ beta * (∑ y ∈ good, mass y) :=
        mul_le_mul_of_nonneg_left hMass hBeta
      _ = ∑ y ∈ good, beta * mass y := by rw [mul_sum]
      _ ≤ ∑ y ∈ good, signal y := sum_le_sum hLower
  have h₂ : (∑ y ∈ good, signal y) ≤ cap * alpha * W + (cap + 1) * E := by
    calc
      (∑ y ∈ good, signal y) ≤
          ∑ y ∈ good, (cap * alpha * weight y + (cap + 1) * remainder y) :=
        sum_le_sum hUpper
      _ = cap * alpha * (∑ y ∈ good, weight y) +
          (cap + 1) * (∑ y ∈ good, remainder y) := by
        rw [sum_add_distrib, mul_sum, mul_sum]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hW (mul_nonneg hCap hAlpha))
        (mul_le_mul_of_nonneg_left hE (by positivity))
  linarith

end QuantumAlgorithmResearch.AdaptiveTwoSourceQuantumInverse
