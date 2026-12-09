module

public import QuantumAlgorithmResearch.Concepts.TrotterCircuitAlgebra.LongRangeSuzukiTimeEnclosure
public import Mathlib.Algebra.Order.Round
public import Mathlib.Algebra.Group.Int.Even

@[expose] public section
open Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Foundations.IntervalArith.IntervalOps

/-! Exact ties-to-even rounding of the generated rational time midpoint.
The sign-symmetric implementation makes inverse-word times literally odd.
Only an explicit scalar work-precision inequality is an input to accuracy. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
namespace TrotterLongRangeResearch
open Qatlib.Foundations.IntervalArith.IntervalOps

/-- Round a magnitude to the nearest integer, choosing the even integer at a tie. -/
def nearestEvenMagnitude (x : ℚ) : ℤ :=
  if 2*Int.fract x=1 ∧ ⌊x⌋%2=0 then ⌊x⌋ else round x

def nearestEven (x : ℚ) : ℤ :=
  if x < 0 then -nearestEvenMagnitude |x| else nearestEvenMagnitude |x|

private theorem magnitude_error (x : ℚ) :
    |(nearestEvenMagnitude x : ℚ)-x| ≤ 1/2 := by
  unfold nearestEvenMagnitude
  split_ifs with h
  · have hf : x-(⌊x⌋ : ℚ)=1/2 := by
      rw [Int.self_sub_floor]
      linarith [h.1]
    rw [abs_sub_comm,hf]
    norm_num
  · simpa only [abs_sub_comm] using! (abs_sub_round x)

theorem nearestEven_error (x : ℚ) : |(nearestEven x : ℚ)-x| ≤ 1/2 := by
  have hm := magnitude_error |x|
  by_cases hx : x < 0
  · have he : (nearestEven x : ℚ)-x = -((nearestEvenMagnitude |x| : ℚ)-|x|) := by
      simp only [nearestEven,if_pos hx,Int.cast_neg,abs_of_neg hx]
      ring
    rw [he,abs_neg]
    exact hm
  · simpa only [nearestEven,if_neg hx,abs_of_nonneg (le_of_not_gt hx)] using! hm

theorem nearestEven_zero : nearestEven 0 = 0 := by
  norm_num [nearestEven,nearestEvenMagnitude,Int.fract]

theorem nearestEven_neg (x : ℚ) : nearestEven (-x) = -nearestEven x := by
  by_cases hz : x = 0
  · subst x
    simp only [neg_zero,nearestEven_zero]
  · by_cases hx : x < 0
    · have hn : ¬ -x < 0 := by linarith
      simp only [nearestEven,if_pos hx,if_neg hn,abs_neg,neg_neg]
    · have hp : -x < 0 := by
        have hle := le_of_not_gt hx
        exact neg_neg_of_pos (lt_of_le_of_ne hle (Ne.symm hz))
      simp only [nearestEven,if_pos hp,if_neg hx,abs_neg]

/-- At either sign of a half-integer, the selected integer is even. -/
theorem nearestEven_tie_even (x : ℚ) (htie : 2*Int.fract |x|=1) : Even (nearestEven x) := by
  have hm : Even (nearestEvenMagnitude |x|) := by
    by_cases hmod : ⌊|x|⌋%2=0
    · rw [nearestEvenMagnitude,if_pos ⟨htie,hmod⟩]
      exact Int.even_iff.mpr hmod
    · have he : |x|=(⌊|x|⌋ : ℚ)+1/2 := by
        have hf : |x|-(⌊|x|⌋ : ℚ)=1/2 := by
          rw [Int.self_sub_floor]
          linarith
        linarith
      have hround : round |x| = ⌊|x|⌋+1 := by
        conv_lhs => rw [he,round_intCast_add]
        norm_num
      rw [nearestEvenMagnitude,if_neg (by tauto),hround]
      apply Int.even_iff.mpr
      omega
  unfold nearestEven
  split_ifs
  · exact hm.neg
  · exact hm

def suzukiTimeMidpoint (path : List (Fin 5)) (work : ℕ) (t : ℚ) (r : ℕ) : ℚ :=
  ((suzukiTimeInterval path work t r).lo+(suzukiTimeInterval path work t r).hi)/2

def roundedSuzukiTime (path : List (Fin 5)) (work : ℕ) (t : ℚ) (r P : ℕ) : ℚ :=
  unit P * (nearestEven (suzukiTimeMidpoint path work t r / unit P) : ℚ)

private theorem time_interval_neg (path : List (Fin 5)) (work : ℕ) (t : ℚ) (r : ℕ) :
    suzukiTimeInterval path work (-t) r =
      ⟨-(suzukiTimeInterval path work t r).hi,-(suzukiTimeInterval path work t r).lo⟩ := by
  apply congrArg₂ Interval.mk <;>
    simp [suzukiTimeInterval,mul,neg_div,neg_mul,min_neg_neg,max_neg_neg]

theorem suzukiTimeMidpoint_neg (path : List (Fin 5)) (work : ℕ) (t : ℚ) (r : ℕ) :
    suzukiTimeMidpoint path work (-t) r = -suzukiTimeMidpoint path work t r := by
  rw [suzukiTimeMidpoint,time_interval_neg]
  try dsimp only [suzukiTimeMidpoint]
  ring

theorem roundedSuzukiTime_neg (path : List (Fin 5)) (work : ℕ) (t : ℚ) (r P : ℕ) :
    roundedSuzukiTime path work (-t) r P = -roundedSuzukiTime path work t r P := by
  simp only [roundedSuzukiTime,suzukiTimeMidpoint_neg,neg_div,nearestEven_neg,Int.cast_neg,mul_neg]

theorem roundedSuzukiTime_zero (path : List (Fin 5)) (work r P : ℕ) :
    roundedSuzukiTime path work 0 r P = 0 := by
  simp [roundedSuzukiTime,suzukiTimeMidpoint,suzukiTimeInterval,mul,nearestEven_zero]

private theorem scaled_round_error (x : ℚ) (P : ℕ) :
    |unit P*(nearestEven (x/unit P) : ℚ)-x| ≤ unit P/2 := by
  have hs : 0 < unit P := by dsimp [unit]; positivity
  have he : unit P*(nearestEven (x/unit P) : ℚ)-x =
      unit P*((nearestEven (x/unit P) : ℚ)-x/unit P) := by
    field_simp
  rw [he,abs_mul,abs_of_pos hs]
  have h := mul_le_mul_of_nonneg_left (nearestEven_error (x/unit P)) hs.le
  exact h.trans_eq (by ring)

/-- The generated enclosure supplies true membership and width. Work is
constrained only by this explicit rational scalar sufficient condition. -/
theorem roundedSuzukiTime_error (path : List (Fin 5)) (work : ℕ) (t : ℚ) (r P : ℕ)
    (hprecision : (|t/(2*r)| * (path.length : ℚ))*unit work ≤ unit P/4) :
    |(roundedSuzukiTime path work t r P : ℝ)-
      (((t/(2*r) : ℚ) : ℝ)*truePathCoefficient path)| ≤ (5/8 : ℝ)*(unit P : ℝ) := by
  let a := suzukiTimeInterval path work t r
  let mid := suzukiTimeMidpoint path work t r
  let target : ℝ := (((t/(2*r) : ℚ) : ℝ)*truePathCoefficient path)
  obtain ⟨_,hc,hw⟩ := suzukiTimeInterval_spec path work t r
  have hwidth : width a ≤ unit P/4 := hw.trans (by simpa only [mul_assoc] using! hprecision)
  have hround : |(roundedSuzukiTime path work t r P : ℝ)-(mid : ℝ)| ≤ (unit P : ℝ)/2 := by
    have h := scaled_round_error mid P
    exact_mod_cast h
  have hmid : |(mid : ℝ)-target| ≤ (unit P : ℝ)/8 := by
    rcases hc with ⟨hl,hu⟩
    have hwR : (a.hi : ℝ)-(a.lo : ℝ) ≤ (unit P : ℝ)/4 := by
      exact_mod_cast hwidth
    change |((((a.lo+a.hi)/2 : ℚ) : ℝ))-target| ≤ _
    push_cast
    apply abs_le.mpr
    constructor <;> linarith
  calc
    _ ≤ |(roundedSuzukiTime path work t r P : ℝ)-(mid : ℝ)|+|(mid : ℝ)-target| :=
      abs_sub_le _ _ _
    _ ≤ (unit P : ℝ)/2+(unit P : ℝ)/8 := add_le_add hround hmid
    _ = _ := by ring

#print axioms nearestEven
#print axioms nearestEven_error
#print axioms nearestEven_zero
#print axioms nearestEven_neg
#print axioms nearestEven_tie_even
#print axioms suzukiTimeMidpoint
#print axioms roundedSuzukiTime
#print axioms suzukiTimeMidpoint_neg
#print axioms roundedSuzukiTime_neg
#print axioms roundedSuzukiTime_zero
#print axioms roundedSuzukiTime_error
end TrotterLongRangeResearch
