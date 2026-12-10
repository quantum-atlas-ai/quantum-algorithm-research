module

public import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Division
public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialRegisterRoot
public import Mathlib.Data.Rat.Floor
public import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.Arithmetic
public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialDivisionData
public import QuantumAlgorithmResearch.MultivarNorm.RationalBinomialPacketData
/-! # Actual Boolean division at the rational-floor / root boundary

The signed numerator cutoff and boundary conversions are separate from the gate bill.
The root receives the computed quotient, not a second application of Nat.floor.
-/

@[expose] public section

namespace QuantumAlgorithmResearch.MultivarNorm

/-- Positive canonical denominators discharge the divisor premise; negative rationals map to zero. -/
theorem binomial_rat_floor_divided (q : ℚ) :
    (binomialRatFloorDivided q).1 = ⌊q⌋₊ ∧
    (binomialRatFloorDivided q).1.size ≤ q.num.natAbs.size ∧
    (binomialRatFloorDivided q).2 ≤ 11*q.num.natAbs.size*(q.num.natAbs.size+q.den.size) := by
  by_cases hn : q.num < 0
  · have hq : q ≤ 0 := (Rat.num_neg.mp hn).le
    simp [binomialRatFloorDivided,hn,Nat.floor_of_nonpos hq]
  · have hp : 0 ≤ q.num := by omega
    have he : (q.num.natAbs : ℚ) = (q.num : ℚ) := by
      simpa only [Int.cast_natCast] using
        congrArg (fun z : ℤ => (z : ℚ)) (Int.natAbs_of_nonneg hp)
    have hq : q = (q.num.natAbs : ℚ)/(q.den : ℚ) := by rw [he,q.num_div_den]
    have hf : ⌊q⌋₊ = q.num.natAbs/q.den := by
      calc
        ⌊q⌋₊ = ⌊(q.num.natAbs : ℚ)/(q.den : ℚ)⌋₊ := congrArg Nat.floor hq
        _ = q.num.natAbs/q.den := Rat.natFloor_natCast_div_natCast _ _
    obtain ⟨hv,_,_,_,_,hg⟩ := Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_bit_divmod q.den.bits q.num.natAbs.bits
      (by simpa only [Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_bit_value_bits] using q.den_pos)
    simp only [Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.binomial_bit_value_bits] at hv
    simp only [Nat.size_eq_bits_len] at hg
    simp only [binomialRatFloorDivided,if_neg hn,hv]
    exact ⟨hf.symm,Nat.size_le_size (Nat.div_le_self _ _),hg⟩

private theorem cap_mono {a b : ℕ} (h : a ≤ b) :
    binomialRegisterGateCap a ≤ binomialRegisterGateCap b := by
  have h1 : 2*a+1 ≤ 2*b+1 := by omega
  have h2 := Nat.mul_self_le_mul_self h1
  unfold binomialRegisterGateCap
  nlinarith

/-- The quotient feeds the actual root; the two component gate bills stay distinct. -/
theorem binomial_sqrt_down_divided (q : ℚ) (N : ℕ) :
    let p := q*(N : ℚ)^2
    let a := p.num.natAbs.size
    let b := p.den.size
    let r := binomialSqrtDownDivided q N
    r.1 = binomialSqrtDownTraced q N ∧
    r.2.1+r.2.2 ≤ 11*a*(a+b)+a*binomialRegisterGateCap a := by
  let p := q*(N : ℚ)^2
  let f := binomialRatFloorDivided p
  have hf := binomial_rat_floor_divided p
  have hr := binomial_register_root f.1
  have hw : f.1.size ≤ p.num.natAbs.size := hf.2.1
  have hg := Nat.mul_le_mul hw (cap_mono hw)
  constructor
  · simp only [binomialSqrtDownDivided,binomialSqrtDownTraced]
    rw [hr.1,hf.1]
  · change f.2+(binomialRegisterRoot f.1).2 ≤ _
    exact Nat.add_le_add hf.2.2 (hr.2.trans hg)

/-- The new route preserves the original rational lower-root value, without extra approximation. -/
theorem binomial_sqrt_down_divided_value (q : ℚ) (N : ℕ) :
    (binomialSqrtDownDivided q N).1.1 = rationalBinomialSqrtDown q N := by
  rw [(binomial_sqrt_down_divided q N).1]
  change ((binomialBinarySqrt ⌊q*(N : ℚ)^2⌋₊).1 : ℚ)/N = _
  rw [(binomial_binary_sqrt _).1]
  rfl

end QuantumAlgorithmResearch.MultivarNorm
