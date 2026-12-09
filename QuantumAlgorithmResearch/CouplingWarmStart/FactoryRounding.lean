import QuantumAlgorithmResearch.CouplingWarmStart.FactorySource
import Mathlib.Data.Nat.Sqrt
set_option backward.isDefEq.respectTransparency false
/-! Exact integer-sqrt thresholds used by the bounded controller. -/
namespace QuantumAlgorithmResearch.CouplingWarmStart
open Matrix
open scoped BigOperators ComplexOrder
set_option autoImplicit false

/-- Literal integer arithmetic: square the power-of-two precision, divide,
then take the natural square root. No real sqrt or logarithm is executed. -/
def factoryAmplitudeThreshold (a d h : ℕ) : ℕ :=
  Nat.sqrt ((2 ^ h) ^ 2 * a / d)

/-- The computable integer threshold is exactly the lower sqrt rounding. -/
theorem factoryAmplitudeThreshold_spec (a d h : ℕ) (hd : 0 < d) :
    (factoryAmplitudeThreshold a d h : ℝ) ≤ (2 ^ h : ℝ) * Real.sqrt ((a : ℝ) / d) ∧
    (2 ^ h : ℝ) * Real.sqrt ((a : ℝ) / d) < (factoryAmplitudeThreshold a d h : ℝ) + 1 := by
  let k := factoryAmplitudeThreshold a d h
  have hlo : k ^ 2 * d ≤ (2 ^ h) ^ 2 * a :=
    (Nat.le_div_iff_mul_le hd).mp (Nat.sqrt_le' _)
  have hhi : (2 ^ h) ^ 2 * a < (k + 1) ^ 2 * d :=
    (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_sqrt' _)
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hloR : (k : ℝ) ^ 2 ≤ (2 ^ h : ℝ) ^ 2 * ((a : ℝ) / d) := by
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hdR).mpr
    exact_mod_cast hlo
  have hhiR : (2 ^ h : ℝ) ^ 2 * ((a : ℝ) / d) < ((k : ℝ) + 1) ^ 2 := by
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ hdR).mpr
    exact_mod_cast hhi
  have hs : ((2 ^ h : ℝ) * Real.sqrt ((a : ℝ) / d)) ^ 2 =
      (2 ^ h : ℝ) ^ 2 * ((a : ℝ) / d) := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hk : (0 : ℝ) ≤ k := by positivity
  have hr : 0 ≤ (2 ^ h : ℝ) * Real.sqrt ((a : ℝ) / d) := by positivity
  change (k : ℝ) ≤ _ ∧ _ < (k : ℝ) + 1
  constructor <;> nlinarith

/-- Threshold endpoints fit the reference width, including the full threshold. -/
theorem factoryAmplitudeThreshold_le (a d h : ℕ) (hd : 0 < d) (ha : a ≤ d) :
    factoryAmplitudeThreshold a d h ≤ 2 ^ h := by
  have hp : (a : ℝ) / d ≤ 1 := (div_le_one (by exact_mod_cast hd)).mpr (by exact_mod_cast ha)
  have hs : Real.sqrt ((a : ℝ) / d) ≤ 1 := by
    rw [Real.sqrt_le_one]
    exact hp
  have hbound := (factoryAmplitudeThreshold_spec a d h hd).1
  have hm : (0 : ℝ) ≤ 2 ^ h := by positivity
  have hb : (2 ^ h : ℝ) * Real.sqrt ((a : ℝ) / d) ≤ (2 ^ h : ℝ) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hs hm
  have hreal : (factoryAmplitudeThreshold a d h : ℝ) ≤ (2 ^ h : ℝ) := hbound.trans hb
  exact_mod_cast hreal

@[simp] theorem factoryAmplitudeThreshold_zero (d h : ℕ) :
    factoryAmplitudeThreshold 0 d h = 0 := by simp [factoryAmplitudeThreshold]

@[simp] theorem factoryAmplitudeThreshold_full (d h : ℕ) (hd : 0 < d) :
    factoryAmplitudeThreshold d d h = 2 ^ h := by
  simp [factoryAmplitudeThreshold, Nat.ne_of_gt hd]

end QuantumAlgorithmResearch.CouplingWarmStart
