module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Real.Sqrt
public import Qatlib.Concepts.QueryComplexity.PrepQueries.NativeQueries

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!

# Normalized path populations and rare-event query lower bounds

An amplitude floor and energy cap on good paths give a population floor
under the original path weights. A projection compares the square roots
of the two event probabilities in the preparation-query hybrid.
-/

namespace QuantumAlgorithmResearch.NsdeWiener

open scoped BigOperators

/-- The original weight of the good paths gives a lower bound on the
mixed-state population of one physical coordinate after pathwise normalization. -/
public theorem normalized_axis_population_lower
    {I : Type*} [Fintype I] [DecidableEq I]
    (p x H : I → ℝ) (good : Finset I) (mass floor cap : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hH : ∀ i, 0 < H i)
    (hfloor : 0 ≤ floor) (hcap : 0 < cap)
    (hmass : mass ≤ ∑ i, if i ∈ good then p i else 0)
    (hGood : ∀ i ∈ good, floor ≤ x i ^ 2 ∧ H i ≤ cap) :
    mass * (floor / cap) ≤ ∑ i, p i * (x i ^ 2 / H i) := by
  have hPoint (i : I) : (if i ∈ good then p i else 0) * (floor / cap) ≤
      p i * (x i ^ 2 / H i) := by
    by_cases hi : i ∈ good
    · rw [if_pos hi]
      have hDenom : floor / cap ≤ floor / H i :=
        div_le_div_of_nonneg_left hfloor (hH i) (hGood i hi).2
      have hNumer : floor / H i ≤ x i ^ 2 / H i :=
        div_le_div_of_nonneg_right (hGood i hi).1 (hH i).le
      exact mul_le_mul_of_nonneg_left (hDenom.trans hNumer) (hp i)
    · rw [if_neg hi, zero_mul]
      exact mul_nonneg (hp i) (div_nonneg (sq_nonneg _) (hH i).le)
  calc
    _ ≤ (∑ i, if i ∈ good then p i else 0) * (floor / cap) :=
      mul_le_mul_of_nonneg_right hmass (div_nonneg hfloor hcap.le)
    _ = ∑ i, (if i ∈ good then p i else 0) * (floor / cap) := Finset.sum_mul _ _ _
    _ ≤ _ := Finset.sum_le_sum (fun i _ => hPoint i)

open Qatlib.Concepts.QueryComplexity.PrepQueries

/-- The square-root probability of a coordinate event is Lipschitz
in the pure state vector. If one run has event weight at least
`sigma` and the other at most `sigma / 4`, their query budget must
account for half the square root of the guaranteed event weight. -/
public theorem rare_projection_query_lower
    {J : Type*} [Fintype J] [DecidableEq J]
    (U Q R : ℕ → EuclideanSpace ℂ J →L[ℂ] EuclideanSpace ℂ J)
    (hU : ∀ i z, ‖U i z‖ = ‖z‖) (hQ : ∀ i z, ‖Q i z‖ = ‖z‖)
    (hR : ∀ i z, ‖R i z‖ = ‖z‖)
    (eta : ℝ) (hgap : ∀ i, ‖Q i - R i‖ ≤ 2 * eta)
    (q : ℕ) (z : EuclideanSpace ℂ J) (hz : ‖z‖ = 1)
    (event : Finset J) (sigma : ℝ) (hSigma : 0 ≤ sigma)
    (hYes : sigma ≤ born event (queryRun U Q q z))
    (hNo : born event (queryRun U R q z) ≤ sigma / 4) :
    Real.sqrt sigma ≤ 4 * (q : ℝ) * eta := by
  let x := queryRun U Q q z
  let y := queryRun U R q z
  change sigma ≤ born event x at hYes
  change born event y ≤ sigma / 4 at hNo
  have hRootBorn (v : EuclideanSpace ℂ J) :
      Real.sqrt (born event v) = ‖eventProjector event v‖ := by
    rw [born, Real.sqrt_sq (norm_nonneg _)]
  have hRootFour : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  have hRootQuarter : Real.sqrt (sigma / 4) = Real.sqrt sigma / 2 := by
    rw [Real.sqrt_div hSigma, hRootFour]
  have hl := Real.sqrt_le_sqrt hYes
  rw [hRootBorn] at hl
  have hu := Real.sqrt_le_sqrt hNo
  rw [hRootBorn, hRootQuarter] at hu
  have hDist := queryRun_distance U Q R hU hQ hR (2 * eta) hgap q z
  rw [hz, mul_one] at hDist
  change ‖x - y‖ ≤ (q : ℝ) * (2 * eta) at hDist
  have hProjected : ‖eventProjector event x‖ - ‖eventProjector event y‖ ≤
      (q : ℝ) * (2 * eta) := by
    calc
      _ ≤ ‖eventProjector event x - eventProjector event y‖ := norm_sub_norm_le _ _
      _ = ‖eventProjector event (x - y)‖ := by rw [map_sub]
      _ ≤ ‖x - y‖ := eventProjector_apply_norm event _
      _ ≤ _ := hDist
  linarith only [hl, hu, hProjected]

end QuantumAlgorithmResearch.NsdeWiener
