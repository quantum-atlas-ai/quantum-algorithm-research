module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Function.Floor
public import Qatlib.Papers.CommutLCHS26.MainResults.CommutatorProfile
public import Qatlib.Papers.CommutLCHS26.MainResults.MPFLongTime

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

@[expose] public section

/-!

# Exact integer depth budgets for the measured MPF schedule
-/

open scoped BigOperators Classical
open Qatlib.Papers.CommutLCHS26.MainResults

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.MeasuredMPFDepthBudget

/-- Each root coefficient for the two-term frequency list is continuous,
as a nonnegative real power of sums of products of absolute-frequency polynomials. -/
private theorem continuous_rootCoefficient {I : Type} [Fintype I] [DecidableEq I]
    (H L : Matrix I I ℂ) (j l : ℕ) :
    Continuous (fun k : ℝ => MPFRootProfile.rootCoefficient [H, k • L] j l) := by
  unfold MPFRootProfile.rootCoefficient
  refine (Real.continuous_rpow_const
    (show 0 ≤ (((j + l : ℕ) : ℝ)⁻¹) by positivity)).comp ?_
  unfold CommutatorProducts.positiveProduct
  refine continuous_finsetSum _ (fun q _ => continuous_finsetProd _ fun i _ => ?_)
  simp_rw [CommutatorProfile.profile_polynomial H L]
  exact continuous_finsetSum _ fun ell _ =>
    (continuous_abs.pow ell).mul continuous_const

/-- The actual Public commutator root profile is Borel in frequency. -/
theorem measurable_frequency_root_profile {I : Type} [Fintype I] [DecidableEq I]
    (H L : Matrix I I ℂ) (m : ℕ) :
    Measurable (fun k : ℝ => MPFRootProfile.mu [H, k • L] m) := by
  let S := {q : ℕ × ℕ // Even q.1 ∧ 2 * m ≤ q.1 ∧ 1 ≤ q.2 ∧ q.2 ≤ m}
  let f : S → ℝ → ℝ := fun i k => MPFRootProfile.rootCoefficient [H, k • L] i.1.1 i.1.2
  have hset (k : ℝ) : MPFRootProfile.rootSet [H, k • L] m = Set.range (fun i => f i k) := by
    ext y
    constructor
    · rintro ⟨j, l, hj, hjm, hl, hlm, rfl⟩
      exact ⟨⟨(j, l), hj, hjm, hl, hlm⟩, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i.1.1, i.1.2, i.2.1, i.2.2.1, i.2.2.2.1, i.2.2.2.2, rfl⟩
  have heq : (fun k : ℝ => MPFRootProfile.mu [H, k • L] m) = fun k => ⨆ i, f i k := by
    funext k
    change sSup (MPFRootProfile.rootSet [H, k • L] m) = sSup (Set.range fun i => f i k)
    rw [hset k]
  rw [heq]
  exact Measurable.iSup fun i => (continuous_rootCoefficient H L i.1.1 i.1.2).measurable

/-- The actual Chebyshev segment count is Borel for a Borel frequency tolerance. -/
theorem measurable_frequency_segments {I : Type} [Fintype I] [DecidableEq I]
    (H L : Matrix I I ℂ) (m : ℕ) (T : ℝ) (ε : ℝ → ℝ) (hε : Measurable ε) :
    Measurable (fun k : ℝ =>
      MPFLongTime.segments [H, k • L] (ChebyshevNodes.weight m) m T (ε k)) := by
  let z : ℝ → ℝ := fun k => MPFRootProfile.mu [H, k • L] m * |T|
  let A := ∑ i, |ChebyshevNodes.weight m i|
  let p : ℝ := (((2 * m : ℕ) : ℝ)⁻¹)
  have hz : Measurable z := (measurable_frequency_root_profile H L m).mul_const _
  have hb : Measurable (fun k => 1 + 8 * Real.pi * z k * A / ε k) :=
    measurable_const.add (((measurable_const.mul hz).mul_const A).div hε)
  have hp : 0 ≤ p := by
    dsimp [p]
    positivity
  have hroot : Measurable (fun k => (1 + 8 * Real.pi * z k * A / ε k) ^ p) :=
    (Real.continuous_rpow_const hp).measurable.comp hb
  have hceil : Measurable (fun k =>
      Nat.ceil (2 * z k * (1 + 8 * Real.pi * z k * A / ε k) ^ p)) :=
    ((measurable_const.mul hz).mul hroot).nat_ceil
  exact measurable_const.max hceil

/-- The positive denominator available for a nonzero row under an integer
segment cap. -/
noncomputable def depthGap (z : ℝ) (m R : ℕ) : ℝ :=
  ((R : ℝ) / (2 * z)) ^ (2 * m) - 1

/-- The least positive tolerance allowed by a feasible segment cap. -/
noncomputable def toleranceFloor (z A : ℝ) (m R : ℕ) : ℝ :=
  (8 * Real.pi * z * A) / depthGap z m R

/-- Inverting the actual Public ceiling count gives a multiplicative
criterion for a nonzero row to fit a given integer cap. -/
theorem count_le_iff_tolerance_mul_gap {z A ε : ℝ} {m R : ℕ}
    (hz : 0 < z) (hA : 0 ≤ A) (hε : 0 < ε) (hm : 0 < m) (hR : 1 ≤ R) :
    MPFSegments.count z A ε m ≤ R ↔
      8 * Real.pi * z * A ≤ depthGap z m R * ε := by
  have h2z : 0 < 2 * z := by positivity
  have hroot : 0 ≤ MPFSegments.rootFactor z A ε m :=
    (MPFSegments.rootFactor_one_le z A ε m hz.le hA hε).trans' zero_le_one
  have hratio : 0 ≤ (R : ℝ) / (2 * z) := by positivity
  have hp : 2 * m ≠ 0 := mul_ne_zero (by decide) hm.ne'
  have hmul : 2 * z * MPFSegments.rootFactor z A ε m ≤ (R : ℝ) ↔
      MPFSegments.rootFactor z A ε m ≤ (R : ℝ) / (2 * z) := by
    rw [le_div_iff₀ h2z, mul_comm (MPFSegments.rootFactor z A ε m)]
  rw [MPFSegments.count, max_le_iff, and_iff_right hR, Nat.ceil_le, hmul,
    ← pow_le_pow_iff_left₀ hroot hratio hp, MPFSegments.rootFactor_pow z A ε m hm hz.le hA hε]
  unfold depthGap
  constructor
  · intro h
    exact (div_le_iff₀ hε).mp (by linarith only [h])
  · intro h
    have h' := (div_le_iff₀ hε).mpr h
    linarith only [h']

/-- Under a feasible integer cap, the admissible tolerance interval starts
at the explicit tolerance floor. -/
theorem count_le_iff_toleranceFloor_le {z A ε : ℝ} {m R : ℕ}
    (hz : 0 < z) (hA : 0 ≤ A) (hε : 0 < ε) (hm : 0 < m) (hR : 1 ≤ R)
    (hgap : 0 < depthGap z m R) :
    MPFSegments.count z A ε m ≤ R ↔ toleranceFloor z A m R ≤ ε := by
  rw [count_le_iff_tolerance_mul_gap hz hA hε hm hR, toleranceFloor, div_le_iff₀ hgap]
  rw [mul_comm ε]

/-- A padded segment cap fits a finite positive-profile family exactly when
each row's tolerance floor is at most one and the weighted sum of the floors
fits the unscaled tolerance budget. The floors attain every feasible cap. -/
theorem exists_tolerance_of_count_cap_iff {J : Type*} [Fintype J]
    (z w : J → ℝ) (A β : ℝ) (m R : ℕ) (hz : ∀ i, 0 < z i)
    (hw : ∀ i, 0 ≤ w i) (hA : 0 < A) (hm : 0 < m) (hR : 1 ≤ R)
    (hgap : ∀ i, 0 < depthGap (z i) m R) :
    (∃ ε : J → ℝ,
      (∀ i, 0 < ε i ∧ ε i ≤ 1 ∧ MPFSegments.count (z i) A (ε i) m ≤ R) ∧
      (∑ i, w i * ε i) ≤ β) ↔
    (∀ i, toleranceFloor (z i) A m R ≤ 1) ∧
      (∑ i, w i * toleranceFloor (z i) A m R) ≤ β := by
  constructor
  · rintro ⟨ε, hε, hβ⟩
    have hfloor (i : J) : toleranceFloor (z i) A m R ≤ ε i :=
      (count_le_iff_toleranceFloor_le (hz i) hA.le (hε i).1 hm hR (hgap i)).mp (hε i).2.2
    exact ⟨fun i => (hfloor i).trans (hε i).2.1,
      (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hfloor i) (hw i)).trans hβ⟩
  · rintro ⟨hcap, hβ⟩
    have hpos (i : J) : 0 < toleranceFloor (z i) A m R := by
      unfold toleranceFloor
      exact div_pos (mul_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) (hz i)) hA) (hgap i)
    exact ⟨fun i => toleranceFloor (z i) A m R,
      fun i => ⟨hpos i, hcap i,
        (count_le_iff_toleranceFloor_le (hz i) hA.le (hpos i) hm hR (hgap i)).mpr le_rfl⟩,
      hβ⟩

end QuantumAlgorithmResearch.LCHSCommutatorScaling.MeasuredMPFDepthBudget
