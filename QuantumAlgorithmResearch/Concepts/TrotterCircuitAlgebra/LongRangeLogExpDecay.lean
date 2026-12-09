module

public import QuantumAlgorithmResearch.Concepts.TrotterCircuitAlgebra.LongRangeLogExpBudget
public import QuantumAlgorithmResearch.Concepts.TrotterCircuitAlgebra.LongRangeScaledExpInterval
public import Qatlib.Foundations.IntervalArith.IntervalOps.RationalIntervalArithmetic

@[expose] public section

/-! The actual finite log/exp decay enclosure, including the exact-one and
integer underflow branches. No membership or real-error certificate is supplied
by its caller. This does not assert Python/Lean trace identity or machine cost. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
noncomputable section
namespace TrotterLongRangeResearch
open Qatlib.Foundations.IntervalArith.IntervalOps

def decayExponentInput (base a b w : ℕ) : ℚ :=
  (a : ℚ)/(b : ℚ)*(naturalLogInterval base (decayLogTerms base w)).lo

def decayRawExp (base a b w : ℕ) : Interval :=
  expNegScaledInterval (decayExponentInput base a b w) (decayScaleBits base w) (w+4)

def logExpDecayInterval (base a b w : ℕ) : Interval :=
  if base ≤ 1 ∨ a = 0 then ⟨1, 1⟩ else
  if b*(w+2) ≤ a then ⟨0, unit (w+2)⟩ else
    let raw := decayRawExp base a b w
    ⟨max 0 (roundDown (max 0 (raw.lo-unit (w+4))) (w+2)),
      min 1 (-roundDown (-raw.hi) (w+2))⟩

def logExpDecayUpper (base a b w : ℕ) : ℚ :=
  (logExpDecayInterval base a b w).hi

private theorem roundDown_bounds (q : ℚ) (k : ℕ) :
    roundDown q k ≤ q ∧ q ≤ roundDown q k + unit k := by
  have h := (g1.1 q k).2.1
  constructor
  · exact_mod_cast h.1
  · exact_mod_cast h.2

private theorem unit_nonneg (k : ℕ) : 0 ≤ unit k := by unfold unit; positivity

private theorem unit_le_one (k : ℕ) : unit k ≤ 1 := by
  unfold unit
  exact (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))

private theorem guard_mesh (w : ℕ) :
    2*unit (w+4) + 2*unit (w+2) = (5/8 : ℚ)*unit w := by
  simp only [unit, pow_add]
  norm_num
  ring

private theorem rounded_interval_spec (raw : Interval) (w : ℕ) (z : ℝ)
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (hlo : (raw.lo : ℝ)-(unit (w+4) : ℝ) ≤ z) (hhi : z ≤ (raw.hi : ℝ))
    (hw : width raw ≤ unit (w+4)) :
    let out : Interval :=
      ⟨max 0 (roundDown (max 0 (raw.lo-unit (w+4))) (w+2)),
        min 1 (-roundDown (-raw.hi) (w+2))⟩
    0 ≤ out.lo ∧ Valid out ∧ out.hi ≤ 1 ∧ Contains out z ∧
      width out ≤ (5/8 : ℚ)*unit w := by
  let l := roundDown (max 0 (raw.lo-unit (w+4))) (w+2)
  let u := -roundDown (-raw.hi) (w+2)
  have hl := roundDown_bounds (max 0 (raw.lo-unit (w+4))) (w+2)
  have hu := roundDown_bounds (-raw.hi) (w+2)
  have hll : raw.lo-unit (w+4)-unit (w+2) ≤ max 0 l := by
    have hh : raw.lo-unit (w+4) ≤ max 0 (raw.lo-unit (w+4)) := le_max_right _ _
    have hm : l ≤ max 0 l := le_max_right _ _
    try dsimp only [l] at hm ⊢
    linarith only [hl.2, hh, hm]
  have huu : min 1 u ≤ raw.hi+unit (w+2) := by
    have hm : min 1 u ≤ u := min_le_right _ _
    try dsimp only [u] at hm ⊢
    linarith only [hu.2, hm]
  have hloR : ((max 0 l : ℚ) : ℝ) ≤ z := by
    rw [Rat.cast_max, Rat.cast_zero]
    apply max_le hz0
    have hh : (l : ℝ) ≤ ((max 0 (raw.lo-unit (w+4)) : ℚ) : ℝ) := by
      exact_mod_cast hl.1
    rw [Rat.cast_max, Rat.cast_zero, Rat.cast_sub] at hh
    exact hh.trans (max_le hz0 hlo)
  have hhiR : z ≤ ((min 1 u : ℚ) : ℝ) := by
    rw [Rat.cast_min, Rat.cast_one]
    apply le_min hz1
    have hh : (raw.hi : ℝ) ≤ (u : ℝ) := by
      have hh : raw.hi ≤ u := by try dsimp only [u]; linarith only [hu.1]
      exact_mod_cast hh
    exact hhi.trans hh
  refine ⟨le_max_left _ _, ?_, min_le_left _ _, ⟨hloR, hhiR⟩, ?_⟩
  · exact_mod_cast hloR.trans hhiR
  · change min 1 u - max 0 l ≤ _
    rw [← guard_mesh]
    try dsimp only [width] at hw
    linarith only [hll, huu, hw]

private theorem rationalDecay_eq_exp (base a b : ℕ) (hbase : 0 < base) :
    rationalDecay base a b = Real.exp (-((a : ℝ)/(b : ℝ)*Real.log (base : ℝ))) := by
  rw [rationalDecay, Real.rpow_def_of_pos (by exact_mod_cast hbase)]
  congr 1
  ring

theorem logExpDecayInterval_spec (base a b w : ℕ) (hbase : 0 < base) (hb : 0 < b) :
    0 ≤ (logExpDecayInterval base a b w).lo ∧
      Valid (logExpDecayInterval base a b w) ∧
      (logExpDecayInterval base a b w).hi ≤ 1 ∧
      Contains (logExpDecayInterval base a b w) (rationalDecay base a b) ∧
      width (logExpDecayInterval base a b w) ≤ (5/8 : ℚ)*unit w := by
  unfold logExpDecayInterval
  split_ifs with hone hunder
  · have he : rationalDecay base a b = 1 := by
      rcases hone with h | h
      · have he : base = 1 := by omega
        simp [rationalDecay, he]
      · simp [rationalDecay, h]
    simp only [he, Valid, Contains, width, Rat.cast_one, le_refl, and_self,
      sub_self, zero_le_one, true_and]
    exact mul_nonneg (by norm_num) (unit_nonneg w)
  · have hb2 : 2 ≤ base := by omega
    have hu := decay_underflow base a b w hb2 hb hunder
    have hz : 0 ≤ rationalDecay base a b := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hm : unit (w+2) ≤ (5/8 : ℚ)*unit w := by
      have he := guard_mesh w
      have h₀ := unit_nonneg (w+4)
      have h₁ := unit_nonneg (w+2)
      linarith
    exact ⟨le_refl _, unit_nonneg _, unit_le_one _, ⟨by simpa using! hz, hu⟩,
      by simpa only [width, sub_zero] using! hm⟩
  · have hb2 : 2 ≤ base := by omega
    have ha : a < b*(w+2) := by omega
    have hbudget := decayLogExpBudget base a b w hb2 hb ha
    change 0 ≤ decayExponentInput base a b w ∧
      2*decayExponentInput base a b w ≤ (2 : ℚ)^decayScaleBits base w ∧ _ at hbudget
    have hraw := expNegScaledInterval_spec (decayExponentInput base a b w)
      (decayScaleBits base w) (w+4) hbudget.1 hbudget.2.1
    let T := (a : ℝ)/(b : ℝ)*Real.log (base : ℝ)
    let x := decayExponentInput base a b w
    have hx : 0 ≤ (x : ℝ) := by exact_mod_cast hbudget.1
    have hxT : (x : ℝ) ≤ T := by
      have hlow := hbudget.2.2.1
      change 0 ≤ T-(x : ℝ) at hlow
      linarith only [hlow]
    have hgap := exp_neg_one_sided_lipschitz (x : ℝ) T hx hxT
    have hT : 0 ≤ T := hx.trans hxT
    rw [rationalDecay_eq_exp base a b hbase]
    apply rounded_interval_spec (decayRawExp base a b w) w (Real.exp (-T))
    · exact Real.exp_nonneg _
    · exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hT)
    · have hh := hraw.2.2.2.1.1
      have hb' := hbudget.2.2.2
      change ((decayRawExp base a b w).lo : ℝ) ≤ Real.exp (-(x : ℝ)) at hh
      change T-(x : ℝ) ≤ (unit (w+4) : ℝ) at hb'
      linarith only [hh, hgap.2, hb']
    · exact (sub_nonneg.mp hgap.1).trans hraw.2.2.2.1.2
    · exact hraw.2.2.2.2

theorem logExpDecayUpper_sound (base a b w : ℕ) (hbase : 0 < base) (hb : 0 < b) :
    rationalDecay base a b ≤ (logExpDecayUpper base a b w : ℝ) :=
  (logExpDecayInterval_spec base a b w hbase hb).2.2.2.1.2

theorem logExpDecayUpper_nonneg (base a b w : ℕ) (hbase : 0 < base) (hb : 0 < b) :
    0 ≤ logExpDecayUpper base a b w :=
  (logExpDecayInterval_spec base a b w hbase hb).1.trans
    (logExpDecayInterval_spec base a b w hbase hb).2.1

theorem logExpDecayUpper_excess (base a b w : ℕ) (hbase : 0 < base) (hb : 0 < b) :
    (logExpDecayUpper base a b w : ℝ)-rationalDecay base a b ≤ (unit w : ℝ) := by
  have h := logExpDecayInterval_spec base a b w hbase hb
  have hh : ((logExpDecayInterval base a b w).hi : ℝ)-
      ((logExpDecayInterval base a b w).lo : ℝ) ≤ ((5/8 : ℚ)*unit w : ℚ) := by
    exact_mod_cast h.2.2.2.2
  have hu : (0 : ℝ) ≤ (unit w : ℚ) := by exact_mod_cast unit_nonneg w
  push_cast at hh
  have hl := h.2.2.2.1.1
  change ((logExpDecayInterval base a b w).hi : ℝ)-rationalDecay base a b ≤ _
  linarith

#print axioms decayExponentInput
#print axioms decayRawExp
#print axioms logExpDecayInterval
#print axioms logExpDecayUpper
#print axioms logExpDecayInterval_spec
#print axioms logExpDecayUpper_sound
#print axioms logExpDecayUpper_nonneg
#print axioms logExpDecayUpper_excess
end TrotterLongRangeResearch
