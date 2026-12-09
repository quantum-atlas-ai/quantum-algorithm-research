module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicBinaryArithmeticModel
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicDivisionCost

@[expose] public section

set_option backward.isDefEq.respectTransparency false
/-! Correctness and scan bounds for the explicit numerical primitives. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

private theorem natural_mul_bit (x y : ℕ) (bit : Bool) (hb : x = 0 → bit = true) :
    gaussianNaturalMul (Nat.bit bit x) y =
      let r := gaussianNaturalMul x y
      ⟨r.value + r.value + (if bit then y else 0), r.rounds + 1,
        r.charge + gaussianMulStepCharge y x bit r⟩ := by
  unfold gaussianNaturalMul
  rw [Nat.binaryRec_eq bit x (.inr hb)]

/-- The actual radix output, before adding a cost interpretation. -/
theorem gaussian_natural_mul_value (x y : ℕ) :
    (gaussianNaturalMul x y).value = x * y ∧ (gaussianNaturalMul x y).rounds = x.size := by
  induction x using Nat.binaryRec' with
  | zero => simp [gaussianNaturalMul]
  | bit bit x hb ih =>
    rw [natural_mul_bit x y bit hb]
    dsimp only
    rw [ih.1, ih.2, Nat.size_bit (Nat.bit_ne_zero_iff.mpr hb)]
    constructor
    · cases bit <;> simp [Nat.bit] <;> ring
    · rfl

private theorem natural_mul_bits (x y : ℕ) : (x * y).size ≤ x.size + y.size := by
  have h := gaussian_integer_mul_bits (x : ℤ) (y : ℤ) x.size y.size
    (by simp) (by simp)
  simpa only [← Nat.cast_mul, Int.natAbs_natCast] using h

private theorem mul_step_charge_bound (x y : ℕ) (bit : Bool) (hb : x = 0 → bit = true) :
    gaussianMulStepCharge y x bit (gaussianNaturalMul x y) ≤
      16 * ((Nat.bit bit x).size + y.size + 2) := by
  have hc := gaussian_natural_mul_value x y
  have hp : (gaussianNaturalMul x y).value.size ≤ x.size + y.size := by
    rw [hc.1]; exact natural_mul_bits x y
  have hs := gaussian_integer_add_bits ((gaussianNaturalMul x y).value : ℤ)
    ((gaussianNaturalMul x y).value : ℤ) (x.size + y.size) (x.size + y.size)
    (by simpa only [Int.natAbs_natCast] using hp) (by simpa only [Int.natAbs_natCast] using hp)
  have hsum : ((gaussianNaturalMul x y).value + (gaussianNaturalMul x y).value).size ≤
      x.size + y.size + 1 := by
    simpa only [← Nat.cast_add, Int.natAbs_natCast, max_self] using hs
  have hr : (gaussianNaturalMul x y).rounds.size ≤ x.size := by
    rw [hc.2]; exact Nat.size_le.mpr Nat.lt_two_pow_self
  have hn : (Nat.bit bit x).size = x.size + 1 := Nat.size_bit (Nat.bit_ne_zero_iff.mpr hb)
  dsimp only [gaussianMulStepCharge]
  split_ifs <;> omega

private theorem natural_mul_charge_bound (x y : ℕ) :
    (gaussianNaturalMul x y).charge ≤ y.size + 1 + 16 * x.size * (x.size + y.size + 2) := by
  induction x using Nat.binaryRec' with
  | zero => simp [gaussianNaturalMul]
  | bit bit x hb ih =>
    rw [natural_mul_bit x y bit hb]
    dsimp only
    have hs := mul_step_charge_bound x y bit hb
    have hn : (Nat.bit bit x).size = x.size + 1 := Nat.size_bit (Nat.bit_ne_zero_iff.mpr hb)
    rw [hn] at hs ⊢
    nlinarith only [ih, hs]

/-- G216: signed binary multiplication computes the true product and exposes
its radix length and a quadratic fee, without evaluating a product oracle. -/
theorem gaussian_signed_mul_certificate (x y : ℤ) :
    let r := gaussianSignedMul x y
    r.value = x * y ∧ r.rounds = x.natAbs.size ∧
      r.charge ≤ 64 * (x.natAbs.size + y.natAbs.size + 2) ^ 2 := by
  have hc := gaussian_natural_mul_value x.natAbs y.natAbs
  refine ⟨?_, hc.2, ?_⟩
  · dsimp only [gaussianSignedMul]
    rw [hc.1]
    push_cast
    split_ifs with hx hy hy
    · rw [abs_of_neg hx, abs_of_neg hy]; ring
    · rw [abs_of_neg hx, abs_of_nonneg (le_of_not_gt hy)]; ring
    · rw [abs_of_nonneg (le_of_not_gt hx), abs_of_neg hy]; ring
    · rw [abs_of_nonneg (le_of_not_gt hx), abs_of_nonneg (le_of_not_gt hy)]
  · let W := x.natAbs.size + y.natAbs.size + 2
    have hW : 1 ≤ W := by dsimp only [W]; omega
    have hm : x.natAbs.size * W ≤ W ^ 2 := by
      have h := Nat.mul_le_mul_right W (show x.natAbs.size ≤ W by dsimp only [W]; omega)
      nlinarith only [h]
    have hs : W ≤ W ^ 2 := by simpa only [pow_one] using pow_le_pow_right₀ hW (by decide : 1 ≤ 2)
    have hy : y.natAbs.size + 1 ≤ W := by dsimp only [W]; omega
    have hh := natural_mul_charge_bound x.natAbs y.natAbs
    change (gaussianNaturalMul x.natAbs y.natAbs).charge ≤ y.natAbs.size + 1 + 16 * x.natAbs.size * W at hh
    change (gaussianNaturalMul x.natAbs y.natAbs).charge + 6 * W ≤ 64 * W ^ 2
    nlinarith only [hh, hm, hs, hy]

/-- Operand-sensitive fee, useful for a long shift factor and a short source.
Unlike the symmetric quadratic envelope this does not square the factor size. -/
theorem gaussian_signed_mul_operand_charge (x y : ℤ) :
    (gaussianSignedMul x y).charge ≤ y.natAbs.size + 1 +
      16 * x.natAbs.size * (x.natAbs.size + y.natAbs.size + 2) +
      6 * (x.natAbs.size + y.natAbs.size + 2) := by
  exact Nat.add_le_add_right (natural_mul_charge_bound x.natAbs y.natAbs) _

/-- The binary complex primitive has precisely the old total downward semantics. -/
theorem gaussian_binary_complex_value (D : ℕ) (x y : GaussianDyadicScalar) :
    (gaussianBinaryComplexMul D x y).value = gaussianScalarMulShared (D : ℤ) x y := by
  dsimp only [gaussianBinaryComplexMul, gaussianScalarMulShared]
  simp only [(gaussian_signed_mul_certificate _ _).1,
    (gaussian_charged_signed_certificate _ _).1, (gaussian_signed_division_correct _ _).1]

/-- G217: all local premise operands are the same multiply work of the FFT. -/
theorem gaussian_binary_complex_certificate (D : ℕ) (x y : GaussianDyadicScalar) :
    (gaussianBinaryComplexMul D x y).value = gaussianScalarMulShared (D : ℤ) x y ∧
    (∀ W : ℕ, (∀ z ∈ gaussianMulWork (D : ℤ) x y, z.natAbs.size ≤ W) →
      (gaussianBinaryComplexMul D x y).charge ≤ 2048 * (W + 1) ^ 2) := by
  refine ⟨gaussian_binary_complex_value D x y, ?_⟩
  intro W hw
  have get (z : ℤ) (hz : z ∈ gaussianMulWork (D : ℤ) x y) : z.natAbs.size ≤ W := hw z hz
  have hd : D.size ≤ W := by
    simpa only [Int.natAbs_natCast] using get (D : ℤ) (by simp [gaussianMulWork])
  have mulCost (a b : ℤ) (ha : a.natAbs.size ≤ W) (hb : b.natAbs.size ≤ W) :
      (gaussianSignedMul a b).charge ≤ 256 * (W + 1) ^ 2 := by
    apply (gaussian_signed_mul_certificate a b).2.2.trans
    have h := Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left (show a.natAbs.size + b.natAbs.size + 2 ≤ 2 * (W + 1) by omega) 2)
    nlinarith only [h]
  have divCost (a : ℤ) (ha : a.natAbs.size ≤ W) :
      (gaussianChargedSignedDivision a D).charge ≤ 256 * (W + 1) ^ 2 := by
    apply (gaussian_charged_signed_certificate a D).2.trans
    have h := Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left (show a.natAbs.size + D.size + 2 ≤ 2 * (W + 1) by omega) 2)
    nlinarith only [h]
  have h1 := mulCost x.1 y.1 (get _ (by simp [gaussianMulWork])) (get _ (by simp [gaussianMulWork]))
  have h2 := mulCost x.2 y.2 (get _ (by simp [gaussianMulWork])) (get _ (by simp [gaussianMulWork]))
  have h3 := mulCost x.1 y.2 (get _ (by simp [gaussianMulWork])) (get _ (by simp [gaussianMulWork]))
  have h4 := mulCost x.2 y.1 (get _ (by simp [gaussianMulWork])) (get _ (by simp [gaussianMulWork]))
  have h5 := divCost (x.1 * y.1 - x.2 * y.2) (get _ (by simp [gaussianMulWork]))
  have h6 := divCost (x.1 * y.2 + x.2 * y.1) (get _ (by simp [gaussianMulWork]))
  have p1 := get (x.1 * y.1) (by simp [gaussianMulWork])
  have p2 := get (x.2 * y.2) (by simp [gaussianMulWork])
  have p3 := get (x.1 * y.2) (by simp [gaussianMulWork])
  have p4 := get (x.2 * y.1) (by simp [gaussianMulWork])
  have hadd : 2 * (max (x.1 * y.1).natAbs.size (x.2 * y.2).natAbs.size + 1) +
      2 * (max (x.1 * y.2).natAbs.size (x.2 * y.1).natAbs.size + 1) ≤ 4 * (W + 1) := by omega
  dsimp only [gaussianBinaryComplexMul]
  simp only [(gaussian_signed_mul_certificate _ _).1]
  nlinarith only [h1, h2, h3, h4, h5, h6, hadd, sq_nonneg (W : ℤ)]

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
