module

public import Qatlib.Foundations.IntervalArith.IntervalOps.RationalIntervalArithmetic
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic

@[expose] public section
open Qatlib.Foundations.IntervalArith.IntervalOps
/-! Explicit finite precision for every original request. Both the output
mesh and the work mesh are selected by integer ceiling logarithms. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
namespace TrotterLongRangeResearch


def ceilLog2AtLeastOne (x : ℚ) : ℕ := Nat.clog 2 (max 1 ⌈x⌉₊)

theorem ceilLog2AtLeastOne_sound (x : ℚ) : x ≤ (2 : ℚ)^ceilLog2AtLeastOne x := by
  have h := Nat.le_pow_clog (by decide : 1 < (2 : ℕ)) (max 1 ⌈x⌉₊)
  exact (Nat.le_ceil x).trans (by exact_mod_cast (Nat.le_max_right 1 ⌈x⌉₊).trans h)

theorem ceilLog2AtLeastOne_minimal (x : ℚ) (n : ℕ) (h : x ≤ (2 : ℚ)^n) :
    ceilLog2AtLeastOne x ≤ n := by
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < (2 : ℕ))).mpr
  apply max_le (by
    have hp : 0 < (2 : ℕ)^n := by positivity
    omega)
  exact Nat.ceil_le.mpr (by exact_mod_cast h)

def requestTimeBits (c eta : ℚ) : ℕ := ceilLog2AtLeastOne (2*max 1 c/eta)

def requestTimeWorkBits (k P r : ℕ) (t : ℚ) : ℕ :=
  P+2+ceilLog2AtLeastOne ((k : ℚ)*|t|/(2*r))

theorem requestTimeBits_safe (c eta : ℚ) (heta : 0 < eta) :
    max 1 c*unit (requestTimeBits c eta) ≤ eta/2 := by
  have h := (div_le_iff₀ heta).mp (ceilLog2AtLeastOne_sound (2*max 1 c/eta))
  change 2*max 1 c ≤ (2 : ℚ)^requestTimeBits c eta*eta at h
  rw [unit,mul_one_div]
  apply (div_le_iff₀ (by positivity : 0 < (2 : ℚ)^requestTimeBits c eta)).mpr
  nlinarith

theorem requestTimeWorkBits_safe (k P r : ℕ) (t : ℚ) :
    |t/(2*r)| *(k : ℚ)*unit (requestTimeWorkBits k P r t) ≤ unit P/4 := by
  let x : ℚ := (k : ℚ)*|t|/(2*r)
  let n := ceilLog2AtLeastOne x
  have h : x ≤ (2 : ℚ)^n := ceilLog2AtLeastOne_sound x
  have hd : |(2 : ℚ)*(r : ℚ)| = (2 : ℚ)*r := abs_of_nonneg (by positivity)
  calc
    _ = x/(2 : ℚ)^(P+2+n) := by
      try dsimp only [requestTimeWorkBits,unit,n,x]
      rw [abs_div,hd]
      ring
    _ ≤ (2 : ℚ)^n/(2 : ℚ)^(P+2+n) := div_le_div_of_nonneg_right h (by positivity)
    _ = _ := by
      rw [pow_add,pow_add]
      norm_num [unit]
      field_simp

/-- Rounding plus a half-eta provider consumes only 13/16 of the per-position allowance. -/
theorem request_implementation_allowance (c eta : ℚ) (heta : 0 < eta) :
    c*(5/8 : ℚ)*unit (requestTimeBits c eta)+eta/2 ≤ 13*eta/16 := by
  have h := requestTimeBits_safe c eta heta
  have hcunit : c*unit (requestTimeBits c eta) ≤ max 1 c*unit (requestTimeBits c eta) :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (by unfold unit; positivity)
  nlinarith

#print axioms ceilLog2AtLeastOne
#print axioms ceilLog2AtLeastOne_sound
#print axioms ceilLog2AtLeastOne_minimal
#print axioms requestTimeBits
#print axioms requestTimeWorkBits
#print axioms requestTimeBits_safe
#print axioms requestTimeWorkBits_safe
#print axioms request_implementation_allowance
end TrotterLongRangeResearch
