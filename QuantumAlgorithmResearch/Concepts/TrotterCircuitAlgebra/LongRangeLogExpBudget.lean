module

public import QuantumAlgorithmResearch.Concepts.TrotterCircuitAlgebra.LongRangeLogInterval
public import QuantumAlgorithmResearch.Concepts.TrotterCircuitAlgebra.LongRangeRequestPrecision
public import QuantumAlgorithmResearch.Concepts.TrotterCircuitAlgebra.LongRangeDecayCertificate

@[expose] public section

/-! The logarithm and exponential scale are computed from the integer base
and requested accuracy. Large decay exponents use a certified underflow test. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
noncomputable section
namespace TrotterLongRangeResearch
open Qatlib.Foundations.IntervalArith.IntervalOps

def decayScaleBound (base w : ℕ) : ℕ := (w+2)*(Nat.log2 base+1)

def decayLogTerms (base w : ℕ) : ℕ :=
  w+4+ceilLog2AtLeastOne ((decayScaleBound base w : ℕ) : ℚ)

def decayScaleBits (base w : ℕ) : ℕ :=
  ceilLog2AtLeastOne ((2*decayScaleBound base w : ℕ) : ℚ)

private theorem log_base_le_binary (base : ℕ) (hbase : 0 < base) :
    Real.log (base : ℝ) ≤ (Nat.log2 base : ℝ)+1 := by
  have hb : base ≤ 2^(Nat.log2 base+1) := by
    rw [Nat.log2_eq_log_two]
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ)) base).le
  have hh := Real.log_le_log (show 0 < (base : ℝ) by exact_mod_cast hbase)
    (show (base : ℝ) ≤ (2 : ℝ)^(Nat.log2 base+1) by exact_mod_cast hb)
  rw [Real.log_pow] at hh
  have ht : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hm : 0 ≤ (Nat.log2 base : ℝ)+1 := by positivity
  push_cast at hh
  nlinarith

private theorem log_lower_bound (base terms : ℕ) (hbase : 0 < base) :
    (naturalLogInterval base terms).lo ≤ ((Nat.log2 base : ℕ)+1 : ℚ) := by
  have h := ((naturalLogInterval_spec base terms hbase).2.1.1).trans
    (log_base_le_binary base hbase)
  exact_mod_cast h

private theorem log_width_budget (base w : ℕ) (hbase : 0 < base) :
    ((w+2 : ℕ) : ℚ)*width (naturalLogInterval base (decayLogTerms base w)) ≤ unit (w+4) := by
  let Z := decayScaleBound base w
  let ell := ceilLog2AtLeastOne ((Z : ℕ) : ℚ)
  let N := decayLogTerms base w
  have hw := (naturalLogInterval_spec base N hbase).2.2
  have hZ : 0 ≤ (Z : ℚ) := Nat.cast_nonneg _
  have hp : (2 : ℚ)^N ≤ (9 : ℚ)^N := by gcongr; norm_num
  have hs : (Z : ℚ) ≤ (2 : ℚ)^ell := ceilLog2AtLeastOne_sound _
  calc
    _ ≤ ((w+2 : ℕ) : ℚ)*(((Nat.log2 base : ℚ)+1)*(3/4 : ℚ)/(9 : ℚ)^N) :=
      mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg _)
    _ = (Z : ℚ)*(3/4 : ℚ)/(9 : ℚ)^N := by try dsimp only [Z,decayScaleBound]; push_cast; ring
    _ ≤ (Z : ℚ)/(2 : ℚ)^N := by
      apply div_le_div₀ hZ (by nlinarith) (by positivity) hp
    _ ≤ (2 : ℚ)^ell/(2 : ℚ)^N := div_le_div_of_nonneg_right hs (by positivity)
    _ = unit (w+4) := by
      try dsimp only [N,decayLogTerms,ell,Z]
      rw [pow_add]
      try dsimp only [unit]
      field_simp

/-- The actual rational exponent input and its two explicit integer budgets. -/
theorem decayLogExpBudget (base a b w : ℕ) (hbase : 2 ≤ base) (hb : 0 < b)
    (ha : a < b*(w+2)) :
    let x : ℚ := ((a : ℚ)/(b : ℚ))*(naturalLogInterval base (decayLogTerms base w)).lo
    0 ≤ x ∧ 2*x ≤ (2 : ℚ)^decayScaleBits base w ∧
    0 ≤ ((a : ℝ)/(b : ℝ))*Real.log (base : ℝ)-(x : ℝ) ∧
      ((a : ℝ)/(b : ℝ))*Real.log (base : ℝ)-(x : ℝ) ≤ (unit (w+4) : ℝ) := by
  let N := decayLogTerms base w
  let I := naturalLogInterval base N
  let alpha : ℚ := (a : ℚ)/(b : ℚ)
  let x : ℚ := alpha*I.lo
  have hbasepos : 0 < base := by omega
  have hbQ : (0 : ℚ) < b := by exact_mod_cast hb
  have ha0 : 0 ≤ alpha := by try dsimp only [alpha]; positivity
  have haW : alpha ≤ ((w+2 : ℕ) : ℚ) := by
    apply (div_le_iff₀ hbQ).mpr
    exact_mod_cast (by nlinarith [ha.le] : a ≤ (w+2)*b)
  have hlo0 : 0 ≤ I.lo := naturalLogInterval_nonneg base N hbasepos
  have hlo : I.lo ≤ ((Nat.log2 base+1 : ℕ) : ℚ) := by
    simpa only [Nat.cast_add,Nat.cast_one] using! log_lower_bound base N hbasepos
  have hx0 : 0 ≤ x := mul_nonneg ha0 hlo0
  have hxZ : x ≤ (decayScaleBound base w : ℚ) := by
    calc
      _ ≤ ((w+2 : ℕ) : ℚ)*((Nat.log2 base+1 : ℕ) : ℚ) :=
        mul_le_mul haW hlo hlo0 (Nat.cast_nonneg _)
      _ = _ := by simp only [decayScaleBound,Nat.cast_mul]
  have hscale := ceilLog2AtLeastOne_sound ((2*decayScaleBound base w : ℕ) : ℚ)
  change ((2*decayScaleBound base w : ℕ) : ℚ) ≤ (2 : ℚ)^decayScaleBits base w at hscale
  have hxscale : 2*x ≤ (2 : ℚ)^decayScaleBits base w := by
    exact (mul_le_mul_of_nonneg_left hxZ (by norm_num : (0 : ℚ) ≤ 2)).trans
      (by simpa only [Nat.cast_mul,Nat.cast_ofNat] using! hscale)
  have hi := (naturalLogInterval_spec base N hbasepos).2.1
  have haR : 0 ≤ (alpha : ℝ) := by exact_mod_cast ha0
  have hlow := mul_le_mul_of_nonneg_left hi.1 haR
  have hupp := mul_le_mul_of_nonneg_left hi.2 haR
  have hwidth : alpha*width I ≤ unit (w+4) := by
    have hv : 0 ≤ width I := sub_nonneg.mpr (naturalLogInterval_spec base N hbasepos).1
    exact (mul_le_mul_of_nonneg_right haW hv).trans (log_width_budget base w hbasepos)
  have hwR : (alpha : ℝ)*((I.hi : ℝ)-(I.lo : ℝ)) ≤ (unit (w+4) : ℝ) := by
    exact_mod_cast hwidth
  change 0 ≤ x ∧ 2*x ≤ (2 : ℚ)^decayScaleBits base w ∧ _
  refine ⟨hx0,hxscale,?_,?_⟩
  · change 0 ≤ ((a : ℝ)/(b : ℝ))*Real.log (base : ℝ)-((alpha*I.lo : ℚ) : ℝ)
    have he : (alpha : ℝ)=(a : ℝ)/(b : ℝ) := by simp only [alpha,Rat.cast_div,Rat.cast_natCast]
    rw [Rat.cast_mul,← he]
    linarith
  · change ((a : ℝ)/(b : ℝ))*Real.log (base : ℝ)-((alpha*I.lo : ℚ) : ℝ) ≤ _
    have he : (alpha : ℝ)=(a : ℝ)/(b : ℝ) := by simp only [alpha,Rat.cast_div,Rat.cast_natCast]
    rw [Rat.cast_mul,← he]
    nlinarith only [hupp,hwR]

/-- The scaling power is polynomial in w and the bit length of the base. -/
theorem decayScaleBits_bound (base w : ℕ) :
    (2 : ℕ)^decayScaleBits base w ≤ 4*decayScaleBound base w := by
  let Z := decayScaleBound base w
  have hZ : 1 < 2*Z := by try dsimp only [Z,decayScaleBound]; nlinarith
  have hs : decayScaleBits base w=Nat.clog 2 (2*Z) := by
    simp only [decayScaleBits,ceilLog2AtLeastOne,Nat.ceil_natCast]
    rw [max_eq_right (by omega : 1 ≤ 2*Z)]
  rw [hs]
  have hp := Nat.clog_pos (by decide : 1 < (2 : ℕ)) hZ
  have hpred : 2^(Nat.clog 2 (2*Z)-1) < 2*Z := by
    simpa only [Nat.pred_eq_sub_one] using!
      Nat.pow_pred_clog_lt_self (by decide : 1 < (2 : ℕ)) hZ
  have he : Nat.clog 2 (2*Z)=(Nat.clog 2 (2*Z)-1)+1 := by omega
  calc
    _ = (2 : ℕ)^((Nat.clog 2 (2*Z)-1)+1) := congrArg (fun n => (2 : ℕ)^n) he
    _ = 2*(2 : ℕ)^(Nat.clog 2 (2*Z)-1) := by rw [pow_succ]; ring
    _ ≤ 4*Z := by omega

/-- A large exponent is discarded by an integer comparison, with no need
for the executing algorithm to form base^a or a huge root certificate. -/
theorem decay_underflow (base a b w : ℕ) (hbase : 2 ≤ base) (hb : 0 < b)
    (ha : b*(w+2) ≤ a) : rationalDecay base a b ≤ (unit (w+2) : ℝ) := by
  have hcert : ((2 : ℕ)^(w+2))^b ≤ (1 : ℕ)^b*base^a := by
    rw [one_pow,one_mul,← pow_mul]
    calc
      _ ≤ base^((w+2)*b) := by gcongr
      _ ≤ base^a := Nat.pow_le_pow_right (by omega : 1 ≤ base) (by nlinarith [ha])
  have h := dyadic_decay_upper base a b (w+2) 1 (by omega) hb hcert
  simpa only [unit,Rat.cast_div,Rat.cast_one,Rat.cast_pow,Rat.cast_ofNat,
    Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] using! h

#print axioms decayScaleBound
#print axioms decayLogTerms
#print axioms decayScaleBits
#print axioms decayLogExpBudget
#print axioms decayScaleBits_bound
#print axioms decay_underflow
end TrotterLongRangeResearch
