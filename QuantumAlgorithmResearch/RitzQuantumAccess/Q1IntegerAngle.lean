import QuantumAlgorithmResearch.RitzQuantumAccess.Q1IntegerAngleData
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicBinaryArithmetic
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicReduction
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
set_option backward.isDefEq.respectTransparency false
/-!
# Finite integer alias angles and signed cosine data

The only fees proved here are the frozen two-multiply/one-divide classical
scan core. Pi preprocessing, shift construction, the phase backend and
reversible compilation are outside that ledger.
-/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open QuantumAlgorithmResearch.QSPZeroMarginDeflation

/-- Literal values of the three executed integer primitives, even at zero divisors. -/
theorem q1_angle_scan_value (r : GaussianLogFraction) (N k a : ℕ) :
    (q1AngleScan r N k a).numerator = r.numerator*(k : ℤ) ∧
    (q1AngleScan r N k a).denominator = (r.denominator : ℤ)*(N : ℤ) ∧
    (q1AngleScan r N k a).quotient =
      ((2 : ℤ)^a*(r.numerator*(k : ℤ))) /
        ((((r.denominator : ℤ)*(N : ℤ)).natAbs : ℕ) : ℤ) := by
  simp only [q1AngleScan, (gaussian_signed_mul_certificate _ _).1,
    (gaussian_charged_signed_certificate _ _).1,
    (gaussian_signed_division_correct _ _).1, and_self]

/-- The actual integer Machin denominator and positive grid size remain positive. -/
theorem q1_angle_scan_positive_denominator
    (N : ℕ) [NeZero N] (k : Fin N) (a p : ℕ) :
    0 < (q1AngleScan (gaussianIntegerPi p) N k.val a).denominator := by
  rw [(q1_angle_scan_value _ _ _ _).2.1]
  exact mul_pos (by exact_mod_cast (gaussian_integer_pi_correct p).1)
    (by exact_mod_cast NeZero.pos N)

private theorem q1_angle_raw_words
    (N : ℕ) [NeZero N] (k : Fin N) (p : ℕ) :
    ((gaussianIntegerPi p).numerator * (k.val : ℤ)).natAbs.size ≤
      16*(p+8)^2+N.size ∧
    (((gaussianIntegerPi p).denominator : ℤ) * (N : ℤ)).natAbs.size ≤
      16*(p+8)^2+N.size := by
  have hpi := gaussian_integer_pi_bits p
  have hn := hpi.1.trans hpi.2.2.2
  have hd := hpi.2.1.trans hpi.2.2.2
  have hk : (k.val : ℤ).natAbs.size ≤ N.size := by
    simpa only [Int.natAbs_natCast] using Nat.size_le_size k.isLt.le
  constructor
  · exact gaussian_integer_mul_bits _ _ _ _ hn hk
  · exact gaussian_integer_mul_bits _ _ _ _ (by simpa using hd) (by simp)

/-- Returned words have the stated polynomial precision/grid envelope. -/
theorem q1_angle_scan_words
    (N : ℕ) [NeZero N] (k : Fin N) (a p : ℕ) :
    let r := q1AngleScan (gaussianIntegerPi p) N k.val a
    let W := 16*(p+8)^2+N.size
    r.numerator.natAbs.size ≤ W ∧ r.denominator.natAbs.size ≤ W ∧
      r.quotient.natAbs.size ≤ a+W+1 := by
  dsimp only
  have hw := q1_angle_raw_words N k p
  have hv := q1_angle_scan_value (gaussianIntegerPi p) N k.val a
  refine ⟨by rw [hv.1]; exact hw.1, by rw [hv.2.1]; exact hw.2, ?_⟩
  rw [hv.2.2]
  have hD : 0 < (((gaussianIntegerPi p).denominator : ℤ)*(N : ℤ)).natAbs := by
    apply Int.natAbs_pos.mpr
    have hp := q1_angle_scan_positive_denominator N k a p
    rw [hv.2.1] at hp
    exact ne_of_gt hp
  apply gaussian_integer_div_bits _ _ _ hD
  have hpow : ((2 : ℤ)^a).natAbs.size ≤ a+1 := by
    norm_num [Int.natAbs_pow, Nat.size_pow]
  have hm := gaussian_integer_mul_bits _ _ _ _ hpow hw.1
  omega

/-- Core charge is the sum of exactly two binary multiply runs and one divide run. -/
theorem q1_angle_scan_core_charge
    (N : ℕ) [NeZero N] (k : Fin N) (a p : ℕ) :
    (q1AngleScan (gaussianIntegerPi p) N k.val a).coreCharge ≤
      192*(a+32*(p+8)^2+2*N.size+8)^2 := by
  let P := 16*(p+8)^2
  let W := a+32*(p+8)^2+2*N.size+8
  have hpi := gaussian_integer_pi_bits p
  have hn : (gaussianIntegerPi p).numerator.natAbs.size ≤ P := hpi.1.trans hpi.2.2.2
  have hd : (gaussianIntegerPi p).denominator.size ≤ P := hpi.2.1.trans hpi.2.2.2
  have hk : (k.val : ℤ).natAbs.size ≤ N.size := by
    simpa only [Int.natAbs_natCast] using Nat.size_le_size k.isLt.le
  have hc₁ := (gaussian_signed_mul_certificate (gaussianIntegerPi p).numerator (k.val : ℤ)).2.2
  have hc₂ := (gaussian_signed_mul_certificate ((gaussianIntegerPi p).denominator : ℤ) (N : ℤ)).2.2
  have hw := q1_angle_raw_words N k p
  have hpow : ((2 : ℤ)^a).natAbs.size ≤ a+1 := by
    norm_num [Int.natAbs_pow, Nat.size_pow]
  have hshift := gaussian_integer_mul_bits _ _ _ _ hpow hw.1
  have hc₃ := (gaussian_charged_signed_certificate
    ((2 : ℤ)^a*((gaussianIntegerPi p).numerator*(k.val : ℤ)))
    (((gaussianIntegerPi p).denominator : ℤ)*(N : ℤ)).natAbs).2
  have hwidth₁ : (gaussianIntegerPi p).numerator.natAbs.size + (k.val : ℤ).natAbs.size + 2 ≤ W := by
    dsimp [P,W] at *
    omega
  have hwidth₂ : ((gaussianIntegerPi p).denominator : ℤ).natAbs.size + (N : ℤ).natAbs.size + 2 ≤ W := by
    simp only [Int.natAbs_natCast]
    dsimp [P,W] at *
    omega
  have hwidth₃ : (((2 : ℤ)^a*((gaussianIntegerPi p).numerator*(k.val : ℤ))).natAbs.size) +
      ((((gaussianIntegerPi p).denominator : ℤ)*(N : ℤ)).natAbs).size + 2 ≤ W := by
    dsimp [P,W] at *
    omega
  have hcost₁ := hc₁.trans (Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left hwidth₁ 2))
  have hcost₂ := hc₂.trans (Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left hwidth₂ 2))
  have hcost₃ := hc₃.trans (Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left hwidth₃ 2))
  simp only [q1AngleScan, (gaussian_signed_mul_certificate _ _).1]
  change _ ≤ 192*W^2
  nlinarith only [hcost₁,hcost₂,hcost₃]

/-- Rounding one executed integer fraction plus the actual Machin approximation error. -/
theorem q1_angle_scan_error
    (N : ℕ) [NeZero N] (k : Fin N) (a p : ℕ) :
    |((q1AngleScan (gaussianIntegerPi p) N k.val a).quotient : ℝ)/(2 : ℝ)^a-
      Real.pi*(k.val : ℝ)/(N : ℝ)| ≤
      1/(2 : ℝ)^a+1/(2 : ℝ)^(p+2) := by
  let r := gaussianIntegerPi p
  let f : ℚ := ((r.numerator * (k.val : ℤ) : ℤ) : ℚ) / (r.denominator*N : ℕ)
  have hpi := gaussian_integer_pi_correct p
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hD : (0 : ℝ) < r.denominator := by exact_mod_cast hpi.1
  have hq : (q1AngleScan r N k.val a).quotient = gaussianRationalRound a f := by
    rw [(q1_angle_scan_value _ _ _ _).2.2]
    simp only [Int.natAbs_mul,Int.natAbs_natCast]
    exact gaussian_unreduced_round_eq _ _ _
  have hr := gaussian_rational_round_error a f
  rw [← hq] at hr
  have hratio : 0 ≤ (k.val : ℝ)/(N : ℝ) := div_nonneg (by positivity) hN.le
  have hratio₁ : (k.val : ℝ)/(N : ℝ) ≤ 1 := by
    apply (div_le_iff₀ hN).mpr
    rw [one_mul]
    exact_mod_cast k.isLt.le
  have hf : (f : ℝ) - Real.pi*(k.val : ℝ)/(N : ℝ) =
      ((r.numerator : ℝ)/(r.denominator : ℝ)-Real.pi)*((k.val : ℝ)/(N : ℝ)) := by
    dsimp only [f]
    push_cast
    field_simp [ne_of_gt hD,ne_of_gt hN]
  have hp : |(f : ℝ) - Real.pi*(k.val : ℝ)/(N : ℝ)| ≤ 1/(2 : ℝ)^(p+2) := by
    rw [hf,abs_mul,abs_of_nonneg hratio]
    calc
      _ ≤ (1/(2 : ℝ)^(p+2))*1 :=
        mul_le_mul hpi.2.2.2.2 hratio₁ hratio (by positivity)
      _ = _ := mul_one _
  exact (abs_sub_le _ (f : ℝ) _).trans (add_le_add hr hp)

/-- Exact integer zero is preserved by the actual multiply/divide core. -/
theorem q1_angle_scan_zero (N : ℕ) [NeZero N] (a p : ℕ) :
    (q1AngleScan (gaussianIntegerPi p) N 0 a).quotient = 0 := by
  rw [(q1_angle_scan_value _ _ _ _).2.2]
  simp

/-- The constant cosine branch is exact at every precision, even output width zero. -/
theorem q1_angle_cosine_zero (N : ℕ) [NeZero N] (a p b : ℕ) :
    q1AngleCosineNumerator N (0 : Fin N) a p b = (2 : ℤ)^b := by
  simp [q1AngleCosineNumerator]

/-- Actual bounded phase data retain the closed signed unit interval. -/
theorem q1_angle_cosine_bounds
    (N : ℕ) [NeZero N] (k : Fin N) (a p b : ℕ) :
    -1 ≤ (q1AngleCosineNumerator N k a p b : ℝ)/(2 : ℝ)^b ∧
      (q1AngleCosineNumerator N k a p b : ℝ)/(2 : ℝ)^b ≤ 1 := by
  by_cases hk : k = 0
  · subst k
    rw [q1_angle_cosine_zero]
    norm_num
  · rw [q1AngleCosineNumerator,if_neg hk]
    have h := (gaussian_reduced_phase_error a b
      (q1AngleScan (gaussianIntegerPi p) N k.val a).quotient).2.1
    have hr : |(((gaussianReducedPhase a
        (q1AngleScan (gaussianIntegerPi p) N k.val a).quotient b).1 : ℤ) : ℝ)| ≤
        (2 : ℝ)^b := by
      have hi : |(gaussianReducedPhase a
          (q1AngleScan (gaussianIntegerPi p) N k.val a).quotient b).1| ≤ (2 : ℤ)^b := by
        simpa only [Int.natCast_natAbs, Nat.cast_pow, Nat.cast_ofNat] using
          (show ((gaussianReducedPhase a
            (q1AngleScan (gaussianIntegerPi p) N k.val a).quotient b).1.natAbs : ℤ) ≤
            ((2^b : ℕ) : ℤ) by exact_mod_cast h)
      exact_mod_cast hi
    have hd : (0 : ℝ) < (2 : ℝ)^b := by positivity
    have hab := abs_le.mp hr
    constructor
    · apply (le_div_iff₀ hd).mpr
      nlinarith only [hab.1]
    · apply (div_le_iff₀ hd).mpr
      simpa using hab.2

/-- Actual phase error and bounded-angle transport give the signed alias cosine error. -/
theorem q1_angle_cosine_error
    (N : ℕ) [NeZero N] (k : Fin N) (a p b : ℕ) :
    |(q1AngleCosineNumerator N k a p b : ℝ)/(2 : ℝ)^b-q1AliasCos N k| ≤
      2/(2 : ℝ)^b+1/(2 : ℝ)^a+1/(2 : ℝ)^(p+2) := by
  by_cases hk : k = 0
  · subst k
    rw [q1_angle_cosine_zero]
    simp [q1AliasCos]
    positivity
  · let y := (q1AngleScan (gaussianIntegerPi p) N k.val a).quotient
    let θ := (y : ℝ)/(2 : ℝ)^a
    have he := (gaussian_reduced_phase_error a b y).1
    have hr := (Complex.abs_re_le_norm
      (gaussianScalarDecode b (gaussianReducedPhase a y b) - Complex.exp ((θ : ℂ)*Complex.I))).trans he
    have hcos : |((gaussianReducedPhase a y b).1 : ℝ)/(2 : ℝ)^b - Real.cos θ| ≤
        2/(2 : ℝ)^b := by
      simpa only [gaussianScalarDecode,Complex.sub_re,Complex.exp_ofReal_mul_I_re] using hr
    have ha := (Real.abs_cos_sub_cos_le θ (Real.pi*(k.val : ℝ)/(N : ℝ))).trans
      (q1_angle_scan_error N k a p)
    rw [q1AngleCosineNumerator,if_neg hk,q1AliasCos]
    exact (abs_sub_le _ (Real.cos θ) _).trans (by
      simpa only [add_assoc] using add_le_add hcos ha)

end QuantumAlgorithmResearch.RitzQuantumAccess
