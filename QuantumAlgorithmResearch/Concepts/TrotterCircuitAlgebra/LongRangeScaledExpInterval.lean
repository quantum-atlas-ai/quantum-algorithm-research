module

public import QuantumAlgorithmResearch.Concepts.TrotterCircuitAlgebra.LongRangeExpInterval

@[expose] public section

/-! Full-range rational negative-exponential enclosures from a certified
power-of-two range reduction. The scaling hypothesis is a rational inequality,
not a supplied approximation or membership certificate. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace TrotterLongRangeResearch
open Qatlib.Foundations.IntervalArith.IntervalOps

def expNegScaledInterval (x : ℚ) (s P : ℕ) : Interval :=
  expIntervalPow (expNegSmallInterval (x/(2 : ℚ)^s) (P+s)) (2^s)

theorem expNegScaledInterval_spec (x : ℚ) (s P : ℕ)
    (hx : 0 ≤ x) (hscale : 2*x ≤ (2 : ℚ)^s) :
    0 ≤ (expNegScaledInterval x s P).lo ∧
      Valid (expNegScaledInterval x s P) ∧
      (expNegScaledInterval x s P).hi ≤ 1 ∧
      Contains (expNegScaledInterval x s P) (Real.exp (-(x : ℝ))) ∧
      width (expNegScaledInterval x s P) ≤ unit P := by
  have hq : (0 : ℚ) < 2^s := by positivity
  have hn : 0 ≤ x/(2 : ℚ)^s := div_nonneg hx hq.le
  have hh : x/(2 : ℚ)^s ≤ 1/2 := (div_le_iff₀ hq).mpr (by linarith)
  have hu := expNegSmallInterval_unit (x/(2 : ℚ)^s) (P+s) hn hh
  have hp := expIntervalPow_unit (expNegSmallInterval (x/(2 : ℚ)^s) (P+s))
    (2^s) hu.1 hu.2.1 hu.2.2
  refine ⟨hp.1, hp.2.1, hp.2.2, ?_, ?_⟩
  · have hmem := expIntervalPow_contains
      (expNegSmallInterval (x/(2 : ℚ)^s) (P+s)) (2^s)
      (Real.exp (-((x/(2 : ℚ)^s : ℚ) : ℝ))) hu.1
      (expNegSmallInterval_contains (x/(2 : ℚ)^s) (P+s) hn hh)
    have heq : Real.exp (-((x/(2 : ℚ)^s : ℚ) : ℝ))^(2^s) =
        Real.exp (-(x : ℝ)) := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      field_simp
    simpa only [heq, expNegScaledInterval] using hmem
  · have hw := expIntervalPow_width
      (expNegSmallInterval (x/(2 : ℚ)^s) (P+s)) (2^s) hu.1 hu.2.1 hu.2.2
    have hb := expNegSmallInterval_width (x/(2 : ℚ)^s) (P+s) hn hh
    have hpow : (2 : ℚ)^(s+P) ≤ 2^(2*(P+s)+1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    calc
      _ ≤ ((2^s : ℕ) : ℚ) * width (expNegSmallInterval (x/(2 : ℚ)^s) (P+s)) := hw
      _ ≤ (2 : ℚ)^s * (1/2 : ℚ)^(2*(P+s)+1) := by
        simpa only [Nat.cast_pow, Nat.cast_ofNat] using
          mul_le_mul_of_nonneg_left hb (by positivity : (0 : ℚ) ≤ (2^s : ℕ))
      _ = (2 : ℚ)^s / 2^(2*(P+s)+1) := by rw [one_div_pow]; ring
      _ ≤ 1/(2 : ℚ)^P := by
        apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
        simpa only [← pow_add, one_mul] using hpow
      _ = unit P := rfl

/-- A one-sided unit Lipschitz bound on the entire nonnegative domain. -/
theorem exp_neg_one_sided_lipschitz (x T : ℝ) (hx : 0 ≤ x) (hxT : x ≤ T) :
    0 ≤ Real.exp (-x) - Real.exp (-T) ∧
      Real.exp (-x) - Real.exp (-T) ≤ T-x := by
  have ht : 0 ≤ T-x := sub_nonneg.mpr hxT
  have he : Real.exp (-(T-x)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  have he0 : 0 ≤ 1-Real.exp (-(T-x)) := sub_nonneg.mpr he
  have hsmall : 1-Real.exp (-(T-x)) ≤ T-x := by
    have h := Real.add_one_le_exp (-(T-x))
    linarith
  have hfactor : Real.exp (-x) - Real.exp (-T) =
      Real.exp (-x) * (1-Real.exp (-(T-x))) := by
    have hprod : Real.exp (-x) * Real.exp (-(T-x)) = Real.exp (-T) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [mul_sub, mul_one, hprod]
  constructor
  · exact sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))
  · rw [hfactor]
    exact (mul_le_of_le_one_left he0 (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx))).trans hsmall

#print axioms expNegScaledInterval
#print axioms expNegScaledInterval_spec
#print axioms exp_neg_one_sided_lipschitz
end TrotterLongRangeResearch
