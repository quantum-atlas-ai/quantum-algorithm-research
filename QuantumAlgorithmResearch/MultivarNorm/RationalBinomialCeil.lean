module

public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialCeilData
public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialFloorDivision
public import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Arithmetic
public import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Data
public import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Division
/-! # Exact Boolean ceilings, including the remainder test and grid increment -/

@[expose] public section

namespace QuantumAlgorithmResearch.MultivarNorm

/-- The nonzero flag is computed by scanning all stored remainder bits. -/
theorem binomial_bit_any (xs : List Bool) :
    ((Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitAny xs).1 = true ↔ Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue xs ≠ 0) ∧
    (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitAny xs).2 = xs.length := by
  induction xs with
  | nil => simp [Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitAny,Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue]
  | cons b bs ih =>
    cases b <;> simp [Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitAny,Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue,ih.1,ih.2,Nat.add_comm]

private theorem ceil_ratio (a d : ℕ) (hd : 0 < d) :
    ⌈(a : ℚ)/(d : ℚ)⌉₊ = a/d+(if a%d = 0 then 0 else 1) := by
  have hdq : (0 : ℚ) < d := by exact_mod_cast hd
  by_cases hz : a%d = 0
  · have he : (a : ℚ)/(d : ℚ) = (a/d : ℕ) := by
      apply (div_eq_iff hdq.ne').2
      exact_mod_cast (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hz)).symm
    simp [hz,he]
  · rw [if_neg hz]
    apply (Nat.ceil_eq_iff (Nat.succ_ne_zero (a/d))).2
    have he := Nat.mod_add_div a d
    have hr := Nat.mod_lt a hd
    have hp : 0 < a%d := Nat.pos_of_ne_zero hz
    constructor
    · apply (lt_div_iff₀ hdq).2
      exact_mod_cast (by nlinarith : a/d*d < a)
    · apply (div_le_iff₀ hdq).2
      exact_mod_cast (by nlinarith : a ≤ (a/d+1)*d)

/-- Canonical rational height controls every numerator and denominator bit. -/
private theorem height_widths (q : ℚ) :
    1 ≤ (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight q).size ∧ q.num.natAbs.size ≤ (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight q).size ∧
    q.den.size ≤ (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight q).size := by
  refine ⟨?_,Nat.size_le_size (le_max_left _ _),Nat.size_le_size (le_max_right _ _)⟩
  have h : 1 ≤ Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight q := q.den_pos.trans_le (le_max_right _ _)
  simpa using Nat.size_le_size h

/-- Rounding up uses the actual remainder flag and retains the full-adder carry. -/
theorem binomial_rat_ceil_bits (q : ℚ) :
    let H := (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight q).size
    let r := binomialRatCeilBits q
    Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue r.1 = ⌈q⌉₊ ∧ r.1.length ≤ H+1 ∧ r.2 ≤ 22*H^2+7*H := by
  by_cases hn : q.num ≤ 0
  · have hq : q ≤ 0 := by
      rw [← q.num_div_den]
      exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hn) (by positivity)
    simp [binomialRatCeilBits,hn,Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue,Nat.ceil_eq_zero.mpr hq]
  · let r := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitDivmod q.den.bits q.num.natAbs.bits
    let nz := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitAny r.remainder
    let k := max r.quotient.length 1
    let add := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitAdd k r.quotient [nz.1] false
    obtain ⟨hv,hm,hl,hrl,_,hg⟩ := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_bit_divmod q.den.bits q.num.natAbs.bits
      (by simpa only [Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_bit_value_bits] using q.den_pos)
    simp only [Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_bit_value_bits,Nat.size_eq_bits_len] at hv hm hl hrl hg
    change Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue r.quotient = _ at hv
    change Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue r.remainder = _ at hm
    change r.quotient.length = _ at hl
    change r.remainder.length ≤ _ at hrl
    change r.gates ≤ _ at hg
    obtain ⟨hnz,hnzg⟩ := binomial_bit_any r.remainder
    change (nz.1 = true ↔ _) at hnz
    change nz.2 = _ at hnzg
    have he : q = (q.num.natAbs : ℚ)/(q.den : ℚ) := by
      have hi := Int.natAbs_of_nonneg (by omega : 0 ≤ q.num)
      have hiq : (q.num.natAbs : ℚ) = (q.num : ℚ) := by
        simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z : ℚ)) hi
      rw [hiq,q.num_div_den]
    have hf : nz.1.toNat = if q.num.natAbs%q.den = 0 then 0 else 1 := by
      rw [hm] at hnz
      by_cases hz : q.num.natAbs%q.den = 0
      · have hb : nz.1 = false := by
          cases h : nz.1
          · rfl
          · exact False.elim (hnz.mp h hz)
        simp [hz,hb]
      · simp [hz,hnz.mpr hz]
    obtain ⟨hav,hal,hag⟩ := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_bit_add k r.quotient [nz.1] false
      (le_max_left _ _) (by simp [k])
    change Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue add.1 = _ at hav
    change add.1.length = _ at hal
    change add.2 = _ at hag
    obtain ⟨hp,ha,hb⟩ := height_widths q
    have hk : k ≤ (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight q).size := by dsimp [k]; omega
    have hmulg := Nat.mul_le_mul ha (Nat.add_le_add ha hb)
    simp only [binomialRatCeilBits,if_neg hn]
    change Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue add.1 = _ ∧ add.1.length ≤ _ ∧ r.gates+nz.2+add.2 ≤ _
    refine ⟨?_,by omega,?_⟩
    · rw [hav]
      simp only [Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue,Bool.toNat_false,mul_zero,add_zero,hv,hf]
      have hceil : ⌈q⌉₊ = q.num.natAbs/q.den+(if q.num.natAbs%q.den = 0 then 0 else 1) :=
        (congrArg Nat.ceil he).trans (ceil_ratio _ _ q.den_pos)
      exact hceil.symm
    · have hdiv : r.gates ≤ 22*(Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight q).size^2 := by nlinarith
      have hor : nz.2 ≤ 2*(Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight q).size := by omega
      have hadd : add.2 ≤ 5*(Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight q).size := by omega
      omega

/-- Both the remainder rounding and the grid's final +1 are supplied by Boolean full adders. -/
theorem binomial_rat_grid_ceil (q : ℚ) :
    let H := (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight q).size
    let r := binomialRatGridCeil q
    r.1 = ⌈q⌉₊+1 ∧ 0 < r.1 ∧ r.2 ≤ 22*H^2+12*H+5 := by
  let c := binomialRatCeilBits q
  let k := max c.1.length 1
  let a := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitAdd k c.1 [true] false
  obtain ⟨hv,hl,hg⟩ := binomial_rat_ceil_bits q
  change Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue c.1 = ⌈q⌉₊ at hv
  obtain ⟨av,_,ag⟩ := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_bit_add k c.1 [true] false
    (le_max_left _ _) (by simp [k])
  have hk : k ≤ (Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialRatHeight q).size+1 := by dsimp [k,c]; omega
  have he : Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue a.1 = ⌈q⌉₊+1 := by
    simpa only [Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue,Bool.toNat_true,Bool.toNat_false,mul_zero,add_zero,hv] using av
  change Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue a.1 = _ ∧ 0 < Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomialBitValue a.1 ∧ c.2+a.2 ≤ _
  refine ⟨he,by rw [he]; omega,?_⟩
  change a.2 = 5*k at ag
  change c.2 ≤ _ at hg
  omega

end QuantumAlgorithmResearch.MultivarNorm
