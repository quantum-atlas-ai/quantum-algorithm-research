module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

@[expose] public section

/-! Integer certificates for the exact real power-law envelope used by the
finite rational selector. No floating root or real-oracle premise is used. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
noncomputable section
namespace TrotterLongRangeResearch

def rationalDecay (base a b : ℕ) : ℝ :=
  (base : ℝ) ^ (-(a : ℝ)/(b : ℝ))

theorem rationalDecay_pow (base a b : ℕ) (hbase : 0 < base) (hb : 0 < b) :
    (rationalDecay base a b)^b = ((base : ℝ)^a)⁻¹ := by
  have hbr : (b : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hb)
  have hexp : (-(a : ℝ)/(b : ℝ))*(b : ℝ) = -(a : ℝ) := by field_simp
  rw [rationalDecay, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), hexp,
    Real.rpow_neg (by positivity), Real.rpow_natCast]

/-- The selector's integral-exponent branch is exact and need not be dyadic. -/
theorem rationalDecay_one (base a : ℕ) (hbase : 0 < base) :
    rationalDecay base a 1 = 1/(base : ℝ)^a := by
  simpa only [pow_one, one_div] using! rationalDecay_pow base a 1 hbase (by decide)

/-- The selector's integer upper-endpoint test implies the true real decay bound. -/
theorem dyadic_decay_upper (base a b w z : ℕ) (hbase : 0 < base) (hb : 0 < b)
    (hcert : (2^w)^b ≤ z^b*base^a) :
    rationalDecay base a b ≤ (z : ℝ)/(2^w : ℕ) := by
  have hp : 0 < (base : ℝ)^a := pow_pos (by positivity) _
  have hc : ((2 : ℝ)^w)^b ≤ (z : ℝ)^b*(base : ℝ)^a := by exact_mod_cast hcert
  have hpow : ((2 : ℝ)^w*rationalDecay base a b)^b ≤ (z : ℝ)^b := by
    rw [mul_pow, rationalDecay_pow base a b hbase hb]
    exact (mul_inv_le_iff₀ hp).2 hc
  have h := le_of_pow_le_pow_left₀ (Nat.ne_of_gt hb) (by positivity : (0 : ℝ) ≤ z) hpow
  rw [le_div_iff₀ (by positivity)]
  simpa only [Nat.cast_pow, Nat.cast_ofNat, mul_comm] using! h

/-- Lower endpoints are also certified; equality needs no unbounded refinement. -/
theorem dyadic_decay_lower (base a b w z : ℕ) (hbase : 0 < base) (hb : 0 < b)
    (hcert : z^b*base^a ≤ (2^w)^b) :
    (z : ℝ)/(2^w : ℕ) ≤ rationalDecay base a b := by
  have hp : 0 < (base : ℝ)^a := pow_pos (by positivity) _
  have hc : (z : ℝ)^b*(base : ℝ)^a ≤ ((2 : ℝ)^w)^b := by exact_mod_cast hcert
  have hpow : (z : ℝ)^b ≤ ((2 : ℝ)^w*rationalDecay base a b)^b := by
    rw [mul_pow, rationalDecay_pow base a b hbase hb]
    exact (le_mul_inv_iff₀ hp).2 hc
  have h := le_of_pow_le_pow_left₀ (Nat.ne_of_gt hb)
    (mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _)) hpow
  rw [div_le_iff₀ (by positivity)]
  simpa only [Nat.cast_pow, Nat.cast_ofNat, rationalDecay, mul_comm] using! h

/-- A floor-root witness gives a closed width-2^-w enclosure of the real weight. -/
theorem dyadic_decay_enclosure (base a b w z : ℕ) (hbase : 0 < base) (hb : 0 < b)
    (hlo : z^b*base^a ≤ (2^w)^b) (hhi : (2^w)^b ≤ (z+1)^b*base^a) :
    (z : ℝ)/(2^w : ℕ) ≤ rationalDecay base a b ∧
      rationalDecay base a b ≤ ((z : ℝ)+1)/(2^w : ℕ) ∧
      ((z : ℝ)+1)/(2^w : ℕ)-(z : ℝ)/(2^w : ℕ) = (2 : ℝ)^(-(w : ℝ)) := by
  refine ⟨dyadic_decay_lower base a b w z hbase hb hlo,?_,?_⟩
  · simpa only [Nat.cast_add, Nat.cast_one] using!
      dyadic_decay_upper base a b w (z+1) hbase hb hhi
  · rw [Real.rpow_neg (by norm_num),Real.rpow_natCast]
    push_cast
    ring

#print axioms rationalDecay
#print axioms rationalDecay_pow
#print axioms rationalDecay_one
#print axioms dyadic_decay_upper
#print axioms dyadic_decay_lower
#print axioms dyadic_decay_enclosure
end TrotterLongRangeResearch
