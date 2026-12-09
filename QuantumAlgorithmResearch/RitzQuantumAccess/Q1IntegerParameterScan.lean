import QuantumAlgorithmResearch.RitzQuantumAccess.Q1IntegerParameterScanData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1IntegerSchurInverse
import Mathlib.Tactic
import Qatlib.Concepts.GramQueryCore.GramRealization.MatrixFactors.SchurTensorBlock
set_option backward.isDefEq.respectTransparency false
/-!
# Paid scalar `t`/`s` scan wrappers and unified scalar-to-inverse pipeline ledger

The wrappers `q1DyadicTScan` and `q1DyadicSScan` evaluate to the exact same
integers as the frozen `q1DyadicTNumerator` and `q1DyadicSNumerator` while
charging all power-of-two shifts, casts, binary squares, constant products,
numerator/denominator additions/subtractions, divisor magnitude scans, and
signed divisions. Combining them with `q1DyadicRScan`, `q1IntegerSchurMatrixScan`,
and `q1IntegerSchurInverseScan` yields a single retained pipeline run.
-/
namespace QuantumAlgorithmResearch.RitzQuantumAccess
open Matrix QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators Matrix.Norms.L2Operator
set_option autoImplicit false

theorem q1_dyadic_t_scan_value (z : ℤ) (b d : ℕ) :
    (q1DyadicTScan z b d).value = q1DyadicTNumerator z b d := by
  rw [q1_dyadic_t_value]
  simp only [q1DyadicTScan, gaussianScanNatAdd, gaussianScanNatCast,
    gaussianScanIntSub, gaussianScanIntAdd, gaussian_scan_pow2_value,
    gaussian_scan_int_mul_value, gaussian_scan_int_div_value,
    Nat.cast_pow, Nat.cast_ofNat]
  rw [show b + b = 2 * b by omega]

theorem q1_dyadic_s_scan_value (z : ℤ) (b d : ℕ) :
    (q1DyadicSScan z b d).value = q1DyadicSNumerator z b d := by
  rw [q1_dyadic_s_value]
  simp only [q1DyadicSScan, gaussianScanNatAdd, gaussianScanNatCast,
    gaussianScanIntAdd, gaussianScanIntSub, gaussian_scan_pow2_value,
    gaussian_scan_int_mul_value, gaussian_scan_int_div_value,
    Nat.cast_pow, Nat.cast_ofNat]
  rw [show b + b = 2 * b by omega]

private theorem scalar_int_word {x : ℤ} (e : ℕ) (hx : |x| < (2 : ℤ) ^ e) :
    x.natAbs.size ≤ e := by
  apply Nat.size_le.mpr
  rw [← Int.natCast_natAbs] at hx
  exact_mod_cast hx

private theorem t_word_bound (z : ℤ) (b d : ℕ) (hz : z.natAbs ≤ 2 ^ b) :
    (q1DyadicTNumerator z b d).natAbs.size ≤ d + 2 := by
  have hlo := q1_dyadic_t_nonneg z b d hz
  have hhi := q1_dyadic_t_upper z b d hz
  apply scalar_int_word (d + 2)
  rw [abs_of_nonneg hlo, pow_add]
  norm_num
  have hD : (0 : ℤ) < (2 : ℤ) ^ d := by positivity
  nlinarith only [hhi, hD]

private theorem s_word_bound (z : ℤ) (b d : ℕ) (hz : z.natAbs ≤ 2 ^ b) :
    (q1DyadicSNumerator z b d).natAbs.size ≤ d + 4 := by
  obtain ⟨hlo, hhi⟩ := q1_dyadic_s_bounds z b d hz
  have hD : (0 : ℤ) < (2 : ℤ) ^ d := by positivity
  apply scalar_int_word (d + 4)
  rw [abs_of_nonneg (by nlinarith only [hlo, hD]), pow_add]
  norm_num
  nlinarith only [hhi, hD]

private theorem charge_mul_bound (x y : ℤ) (c W : ℕ)
    (hs : x.natAbs.size + y.natAbs.size + 2 ≤ c * W) :
    (gaussianScanIntMul x y).charge ≤ (128 * c ^ 2) * W ^ 2 := by
  calc
    (gaussianScanIntMul x y).charge ≤ 128 * (c * W) ^ 2 :=
      (gaussian_scan_int_mul_charge x y).trans
        (Nat.mul_le_mul_left 128 (Nat.pow_le_pow_left hs 2))
    _ = (128 * c ^ 2) * W ^ 2 := by ring

private theorem charge_div_bound (x : ℤ) (y c W : ℕ)
    (hs : x.natAbs.size + y.size + 2 ≤ c * W) :
    (gaussianScanIntDiv x y).charge ≤ (128 * c ^ 2) * W ^ 2 := by
  calc
    (gaussianScanIntDiv x y).charge ≤ 128 * (c * W) ^ 2 :=
      (gaussian_scan_int_div_charge x y).trans
        (Nat.mul_le_mul_left 128 (Nat.pow_le_pow_left hs 2))
    _ = (128 * c ^ 2) * W ^ 2 := by ring

theorem q1_dyadic_t_scan_word_and_charge (z : ℤ) (b d : ℕ) (hz : z.natAbs ≤ 2 ^ b) :
    (q1DyadicTScan z b d).value.natAbs.size ≤ d + 2 ∧
      (q1DyadicTScan z b d).charge ≤ 262144 * (b + d + 8) ^ 2 := by
  refine ⟨by rw [q1_dyadic_t_scan_value]; exact t_word_bound z b d hz, ?_⟩
  let W := b + d + 8
  have hW1 : 1 ≤ W := by dsimp [W]; omega
  have hW2 : W ≤ W ^ 2 := by
    simpa only [mul_one, pow_two] using Nat.mul_le_mul_left W hW1
  have hz_bits : z.natAbs.size ≤ b + 1 := by
    apply Nat.size_le.mpr
    have hp : (2 : ℕ) ^ b < 2 ^ (b + 1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self b)
    exact hz.trans_lt hp
  have hb_size : b.size ≤ b := Nat.size_le.mpr Nat.lt_two_pow_self
  have hd_size : d.size ≤ d := Nat.size_le.mpr Nat.lt_two_pow_self
  let inputCopy := z.natAbs.size + 1
  let exponent := gaussianScanNatAdd b b
  let powQ := gaussianScanNatPow2 exponent.value
  let Q := gaussianScanNatCast powQ.value
  let square := gaussianScanIntMul z z
  let diff := gaussianScanIntSub Q.value square.value
  let num := gaussianScanIntMul 3 diff.value
  let twoSq := gaussianScanIntMul 2 square.value
  let den := gaussianScanIntAdd Q.value twoSq.value
  let denCopy := den.value.natAbs.size + 1
  let powD := gaussianScanNatPow2 d
  let scale := gaussianScanNatCast powD.value
  let dividend := gaussianScanIntMul scale.value num.value
  let div := gaussianScanIntDiv dividend.value den.value.natAbs
  have hexp_val : exponent.value = 2 * b := by dsimp [exponent, gaussianScanNatAdd]; omega
  have hpowQ_bits : powQ.value.size = 2 * b + 1 := by
    dsimp [powQ]; rw [gaussian_scan_pow2_value, hexp_val, Nat.size_pow]
  have hQ_bits : Q.value.natAbs.size ≤ 2 * b + 1 := by
    dsimp [Q, gaussianScanNatCast]; omega
  have hsq_bits : square.value.natAbs.size ≤ 2 * b + 2 := by
    dsimp [square]; rw [gaussian_scan_int_mul_value]
    exact (gaussian_integer_mul_bits z z (b + 1) (b + 1) hz_bits hz_bits).trans (by omega)
  have hdiff_bits : diff.value.natAbs.size ≤ 2 * b + 3 := by
    dsimp [diff, gaussianScanIntSub]; rw [sub_eq_add_neg]
    have h := gaussian_integer_add_bits Q.value (-square.value) (2 * b + 1) (2 * b + 2) hQ_bits
      (by simpa only [Int.natAbs_neg] using hsq_bits)
    omega
  have h3_bits : (3 : ℤ).natAbs.size ≤ 2 := by decide
  have h3_nat : (3 : ℕ).size ≤ 2 := by decide
  have h2_bits : (2 : ℤ).natAbs.size ≤ 2 := by decide
  have h2_nat : (2 : ℕ).size ≤ 2 := by decide
  have hnum_bits : num.value.natAbs.size ≤ 2 * b + 5 := by
    dsimp [num]; rw [gaussian_scan_int_mul_value]
    have h := gaussian_integer_mul_bits 3 diff.value 2 (2 * b + 3) h3_bits hdiff_bits
    omega
  have htwoSq_bits : twoSq.value.natAbs.size ≤ 2 * b + 4 := by
    dsimp [twoSq]; rw [gaussian_scan_int_mul_value]
    have h := gaussian_integer_mul_bits 2 square.value 2 (2 * b + 2) h2_bits hsq_bits
    omega
  have hden_bits : den.value.natAbs.size ≤ 2 * b + 5 := by
    dsimp [den, gaussianScanIntAdd]
    have h := gaussian_integer_add_bits Q.value twoSq.value (2 * b + 1) (2 * b + 4) hQ_bits htwoSq_bits
    omega
  have hpowD_bits : powD.value.size = d + 1 := by
    dsimp [powD]; rw [gaussian_scan_pow2_value, Nat.size_pow]
  have hscale_bits : scale.value.natAbs.size ≤ d + 1 := by
    dsimp [scale, gaussianScanNatCast]; omega
  have hdiv_bits : dividend.value.natAbs.size ≤ 2 * b + d + 6 := by
    dsimp [dividend]; rw [gaussian_scan_int_mul_value]
    have h := gaussian_integer_mul_bits scale.value num.value (d + 1) (2 * b + 5) hscale_bits hnum_bits
    omega
  have hfee_sq : square.charge ≤ (128 * 2 ^ 2) * W ^ 2 :=
    charge_mul_bound z z 2 W (by dsimp [W]; omega)
  have hfee_num : num.charge ≤ (128 * 3 ^ 2) * W ^ 2 :=
    charge_mul_bound 3 diff.value 3 W (by dsimp [W]; omega)
  have hfee_twoSq : twoSq.charge ≤ (128 * 3 ^ 2) * W ^ 2 :=
    charge_mul_bound 2 square.value 3 W (by dsimp [W]; omega)
  have hfee_dividend : dividend.charge ≤ (128 * 3 ^ 2) * W ^ 2 :=
    charge_mul_bound scale.value num.value 3 W (by dsimp [W]; omega)
  have hfee_div : div.charge ≤ (128 * 5 ^ 2) * W ^ 2 :=
    charge_div_bound dividend.value den.value.natAbs 5 W (by dsimp [W]; omega)
  have hexp_size : (2 * b).size ≤ 2 * b := Nat.size_le.mpr Nat.lt_two_pow_self
  have hlinear : inputCopy + exponent.charge + powQ.charge + Q.charge +
      diff.charge + den.charge + denCopy + powD.charge + scale.charge ≤ 128 * W := by
    have c_Q : Q.charge = powQ.value.size + 1 := rfl
    have c_scale : scale.charge = powD.value.size + 1 := rfl
    have c_diff : diff.charge = 4 * (Q.value.natAbs.size + square.value.natAbs.size + 2) := rfl
    have c_den : den.charge = 4 * (Q.value.natAbs.size + twoSq.value.natAbs.size + 2) := rfl
    rw [c_Q, c_scale, c_diff, c_den, hpowQ_bits, hpowD_bits]
    dsimp only [inputCopy, denCopy, powQ, powD, gaussianScanNatPow2, W]
    have c_exp : exponent.charge = 4 * (b.size + b.size + 2) := rfl
    rw [c_exp, hexp_val]
    omega
  have hlinear2 : inputCopy + exponent.charge + powQ.charge + Q.charge +
      diff.charge + den.charge + denCopy + powD.charge + scale.charge ≤ 128 * W ^ 2 :=
    hlinear.trans (Nat.mul_le_mul_left 128 hW2)
  change inputCopy + exponent.charge + powQ.charge + Q.charge +
    square.charge + diff.charge + num.charge + twoSq.charge + den.charge +
    denCopy + powD.charge + scale.charge + dividend.charge + div.charge ≤ 262144 * W ^ 2
  omega

theorem q1_dyadic_s_scan_word_and_charge (z : ℤ) (b d : ℕ) (hz : z.natAbs ≤ 2 ^ b) :
    (q1DyadicSScan z b d).value.natAbs.size ≤ d + 4 ∧
      (q1DyadicSScan z b d).charge ≤ 262144 * (b + d + 8) ^ 2 := by
  refine ⟨by rw [q1_dyadic_s_scan_value]; exact s_word_bound z b d hz, ?_⟩
  let W := b + d + 8
  have hW1 : 1 ≤ W := by dsimp [W]; omega
  have hW2 : W ≤ W ^ 2 := by
    simpa only [mul_one, pow_two] using Nat.mul_le_mul_left W hW1
  have hz_bits : z.natAbs.size ≤ b + 1 := by
    apply Nat.size_le.mpr
    have hp : (2 : ℕ) ^ b < 2 ^ (b + 1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self b)
    exact hz.trans_lt hp
  have hb_size : b.size ≤ b := Nat.size_le.mpr Nat.lt_two_pow_self
  have hd_size : d.size ≤ d := Nat.size_le.mpr Nat.lt_two_pow_self
  let inputCopy := z.natAbs.size + 1
  let exponent := gaussianScanNatAdd b b
  let powQ := gaussianScanNatPow2 exponent.value
  let Q := gaussianScanNatCast powQ.value
  let square := gaussianScanIntMul z z
  let twoSq := gaussianScanIntMul 2 square.value
  let sum := gaussianScanIntAdd Q.value twoSq.value
  let num := gaussianScanIntMul 12 sum.value
  let fourQ := gaussianScanIntMul 4 Q.value
  let den := gaussianScanIntSub fourQ.value square.value
  let denCopy := den.value.natAbs.size + 1
  let powD := gaussianScanNatPow2 d
  let scale := gaussianScanNatCast powD.value
  let dividend := gaussianScanIntMul scale.value num.value
  let div := gaussianScanIntDiv dividend.value den.value.natAbs
  have hexp_val : exponent.value = 2 * b := by dsimp [exponent, gaussianScanNatAdd]; omega
  have hpowQ_bits : powQ.value.size = 2 * b + 1 := by
    dsimp [powQ]; rw [gaussian_scan_pow2_value, hexp_val, Nat.size_pow]
  have hQ_bits : Q.value.natAbs.size ≤ 2 * b + 1 := by
    dsimp [Q, gaussianScanNatCast]; omega
  have hsq_bits : square.value.natAbs.size ≤ 2 * b + 2 := by
    dsimp [square]; rw [gaussian_scan_int_mul_value]
    exact (gaussian_integer_mul_bits z z (b + 1) (b + 1) hz_bits hz_bits).trans (by omega)
  have h2_bits : (2 : ℤ).natAbs.size ≤ 2 := by decide
  have h2_nat : (2 : ℕ).size ≤ 2 := by decide
  have h4_bits : (4 : ℤ).natAbs.size ≤ 3 := by decide
  have h4_nat : (4 : ℕ).size ≤ 3 := by decide
  have h12_bits : (12 : ℤ).natAbs.size ≤ 4 := by decide
  have h12_nat : (12 : ℕ).size ≤ 4 := by decide
  have htwoSq_bits : twoSq.value.natAbs.size ≤ 2 * b + 4 := by
    dsimp [twoSq]; rw [gaussian_scan_int_mul_value]
    have h := gaussian_integer_mul_bits 2 square.value 2 (2 * b + 2) h2_bits hsq_bits
    omega
  have hsum_bits : sum.value.natAbs.size ≤ 2 * b + 5 := by
    dsimp [sum, gaussianScanIntAdd]
    have h := gaussian_integer_add_bits Q.value twoSq.value (2 * b + 1) (2 * b + 4) hQ_bits htwoSq_bits
    omega
  have hnum_bits : num.value.natAbs.size ≤ 2 * b + 9 := by
    dsimp [num]; rw [gaussian_scan_int_mul_value]
    have h := gaussian_integer_mul_bits 12 sum.value 4 (2 * b + 5) h12_bits hsum_bits
    omega
  have hfourQ_bits : fourQ.value.natAbs.size ≤ 2 * b + 4 := by
    dsimp [fourQ]; rw [gaussian_scan_int_mul_value]
    have h := gaussian_integer_mul_bits 4 Q.value 3 (2 * b + 1) h4_bits hQ_bits
    omega
  have hden_bits : den.value.natAbs.size ≤ 2 * b + 5 := by
    dsimp [den, gaussianScanIntSub]; rw [sub_eq_add_neg]
    have h := gaussian_integer_add_bits fourQ.value (-square.value) (2 * b + 4) (2 * b + 2) hfourQ_bits
      (by simpa only [Int.natAbs_neg] using hsq_bits)
    omega
  have hpowD_bits : powD.value.size = d + 1 := by
    dsimp [powD]; rw [gaussian_scan_pow2_value, Nat.size_pow]
  have hscale_bits : scale.value.natAbs.size ≤ d + 1 := by
    dsimp [scale, gaussianScanNatCast]; omega
  have hdiv_bits : dividend.value.natAbs.size ≤ 2 * b + d + 10 := by
    dsimp [dividend]; rw [gaussian_scan_int_mul_value]
    have h := gaussian_integer_mul_bits scale.value num.value (d + 1) (2 * b + 9) hscale_bits hnum_bits
    omega
  have hfee_sq : square.charge ≤ (128 * 2 ^ 2) * W ^ 2 :=
    charge_mul_bound z z 2 W (by dsimp [W]; omega)
  have hfee_twoSq : twoSq.charge ≤ (128 * 3 ^ 2) * W ^ 2 :=
    charge_mul_bound 2 square.value 3 W (by dsimp [W]; omega)
  have hfee_num : num.charge ≤ (128 * 3 ^ 2) * W ^ 2 :=
    charge_mul_bound 12 sum.value 3 W (by dsimp [W]; omega)
  have hfee_fourQ : fourQ.charge ≤ (128 * 3 ^ 2) * W ^ 2 :=
    charge_mul_bound 4 Q.value 3 W (by dsimp [W]; omega)
  have hfee_dividend : dividend.charge ≤ (128 * 4 ^ 2) * W ^ 2 :=
    charge_mul_bound scale.value num.value 4 W (by dsimp [W]; omega)
  have hfee_div : div.charge ≤ (128 * 6 ^ 2) * W ^ 2 :=
    charge_div_bound dividend.value den.value.natAbs 6 W (by dsimp [W]; omega)
  have hexp_size : (2 * b).size ≤ 2 * b := Nat.size_le.mpr Nat.lt_two_pow_self
  have hlinear : inputCopy + exponent.charge + powQ.charge + Q.charge +
      sum.charge + den.charge + denCopy + powD.charge + scale.charge ≤ 128 * W := by
    have c_Q : Q.charge = powQ.value.size + 1 := rfl
    have c_scale : scale.charge = powD.value.size + 1 := rfl
    have c_sum : sum.charge = 4 * (Q.value.natAbs.size + twoSq.value.natAbs.size + 2) := rfl
    have c_den : den.charge = 4 * (fourQ.value.natAbs.size + square.value.natAbs.size + 2) := rfl
    rw [c_Q, c_scale, c_sum, c_den, hpowQ_bits, hpowD_bits]
    dsimp only [inputCopy, denCopy, powQ, powD, gaussianScanNatPow2, W]
    have c_exp : exponent.charge = 4 * (b.size + b.size + 2) := rfl
    rw [c_exp, hexp_val]
    omega
  have hlinear2 : inputCopy + exponent.charge + powQ.charge + Q.charge +
      sum.charge + den.charge + denCopy + powD.charge + scale.charge ≤ 128 * W ^ 2 :=
    hlinear.trans (Nat.mul_le_mul_left 128 hW2)
  change inputCopy + exponent.charge + powQ.charge + Q.charge +
    square.charge + twoSq.charge + sum.charge + num.charge + fourQ.charge +
    den.charge + denCopy + powD.charge + scale.charge + dividend.charge + div.charge ≤ 262144 * W ^ 2
  omega

private theorem actual_cosine_natAbs_le (N : ℕ) [NeZero N] (j : Fin N) (a p b : ℕ) :
    (q1AngleCosineNumerator N j a p b).natAbs ≤ 2 ^ b := by
  by_cases hj : j = 0
  · subst j
    rw [q1_angle_cosine_zero]
    simp [Int.natAbs_pow]
  · rw [q1AngleCosineNumerator, if_neg hj]
    exact (gaussian_reduced_phase_error a b
      (q1AngleScan (gaussianIntegerPi p) N j.val a).quotient).2.1

private theorem q1_angle_t_scan_eq (N : ℕ) [NeZero N] (j : Fin N) (a p b d : ℕ) :
    (q1AngleTScan N j a p b d).value = q1AngleTNumerator N j a p b d :=
  q1_dyadic_t_scan_value _ b d

private theorem q1_angle_s_scan_eq (N : ℕ) [NeZero N] (j : Fin N) (a p b d : ℕ) :
    (q1AngleSScan N j a p b d).value = q1AngleSNumerator N j a p b d :=
  q1_dyadic_s_scan_value _ b d

private theorem q1_angle_r_scan_eq (N : ℕ) [NeZero N] (j : Fin N) (a p b k d : ℕ) :
    (q1AngleRScan N j a p b k d).value = q1AngleRNumerator N j a p b k d := rfl

private theorem q1_angle_t_scan_charge (N : ℕ) [NeZero N] (j : Fin N) (a p b d : ℕ) :
    (q1AngleTScan N j a p b d).charge ≤ 262144 * (b + d + 8) ^ 2 :=
  (q1_dyadic_t_scan_word_and_charge _ b d (actual_cosine_natAbs_le N j a p b)).2

private theorem q1_angle_s_scan_charge (N : ℕ) [NeZero N] (j : Fin N) (a p b d : ℕ) :
    (q1AngleSScan N j a p b d).charge ≤ 262144 * (b + d + 8) ^ 2 :=
  (q1_dyadic_s_scan_word_and_charge _ b d (actual_cosine_natAbs_le N j a p b)).2

private theorem q1_angle_r_scan_charge (N : ℕ) [NeZero N] (j : Fin N) (a p b k d : ℕ) :
    (q1AngleRScan N j a p b k d).charge ≤ 1048576 * (b + k + d + 8) ^ 3 :=
  q1_dyadic_r_charge _ b k d (actual_cosine_natAbs_le N j a p b)

section
attribute [local irreducible] q1AngleTNumerator q1AngleRNumerator q1AngleSNumerator
  q1AngleTScan q1AngleRScan q1AngleSScan
  q1IntegerSchurMatrixScan q1IntegerSchurInverseScan

/-- Unified scalar-to-inverse pipeline certificate over actual non-zero frequency pairs. -/
theorem q1_angle_pipeline_inverse_scan (N : ℕ) [NeZero N] (j l : Fin N)
    (hne : (j, l) ≠ (0, 0)) (B d : ℕ) :
    let q := 2 * N.size + B + 7
    let Q := (2 : ℝ) ^ q
    let t₁ := (q1AngleTNumerator N j q q q q : ℝ) / Q
    let t₂ := (q1AngleTNumerator N l q q q q : ℝ) / Q
    let r₁ := (q1AngleRNumerator N j q q q q q : ℝ) / Q
    let r₂ := (q1AngleRNumerator N l q q q q q : ℝ) / Q
    let s₁ := (q1AngleSNumerator N j q q q q : ℝ) / Q
    let s₂ := (q1AngleSNumerator N l q q q q : ℝ) / Q
    let S := Qatlib.Concepts.GramQueryCore.GramRealization.SchurTensorBlock.q1SchurBlock t₁ t₂ r₁ r₂ s₁ s₂
    let P := q1AnglePipelineInverseScan N j l B d
    let S_inv : Matrix (Fin 3) (Fin 3) ℂ :=
      fun i k => (((P.entries i k : ℝ) / (2 : ℝ) ^ d : ℝ) : ℂ)
    P.determinant = (q1AngleSchurInverseScan N j l B d).determinant ∧
      P.entries = (q1AngleSchurInverseScan N j l B d).entries ∧
      P.determinant ≠ 0 ∧
      (∀ i k, -(2 : ℤ) ^ d ≤ P.entries i k ∧ P.entries i k ≤ (2 : ℤ) ^ d) ∧
      (∀ i k, (P.entries i k).natAbs.size ≤ d + 1) ∧
      (∀ i k, ‖S_inv i k - S⁻¹ i k‖ ≤ 1 / (2 : ℝ) ^ d) ∧
      ‖S_inv - S⁻¹‖ ≤ 3 / (2 : ℝ) ^ d ∧
      ‖S_inv‖ ≤ (1 / 3 : ℝ) + 3 / (2 : ℝ) ^ d ∧
      P.charge ≤ 134217728 * (q + d + 8) ^ 3 := by
  let q := 2 * N.size + B + 7
  have ht₁_val : (q1AngleTScan N j q q q q).value = q1AngleTNumerator N j q q q q :=
    q1_angle_t_scan_eq N _ q q q q
  have ht₂_val : (q1AngleTScan N l q q q q).value = q1AngleTNumerator N l q q q q :=
    q1_angle_t_scan_eq N _ q q q q
  have hr₁_val := q1_angle_r_scan_eq N j q q q q q
  have hr₂_val := q1_angle_r_scan_eq N l q q q q q
  have hs₁_val : (q1AngleSScan N j q q q q).value = q1AngleSNumerator N j q q q q :=
    q1_angle_s_scan_eq N _ q q q q
  have hs₂_val : (q1AngleSScan N l q q q q).value = q1AngleSNumerator N l q q q q :=
    q1_angle_s_scan_eq N _ q q q q
  have hM_eq : q1IntegerSchurMatrixScan
      (q1AngleTScan N j q q q q).value (q1AngleTScan N l q q q q).value
      (q1AngleRScan N j q q q q q).value (q1AngleRScan N l q q q q q).value
      (q1AngleSScan N j q q q q).value (q1AngleSScan N l q q q q).value q =
      q1AngleSchurMatrixScan N j l B := by
    dsimp only [q1AngleSchurMatrixScan]
    rw [ht₁_val, ht₂_val, hr₁_val, hr₂_val, hs₁_val, hs₂_val]
  have hdet_eq : (q1AnglePipelineInverseScan N j l B d).determinant =
      (q1AngleSchurInverseScan N j l B d).determinant := by
    dsimp only [q1AnglePipelineInverseScan, q1AngleSchurInverseScan]
    rw [hM_eq]
  have hentries_eq : (q1AnglePipelineInverseScan N j l B d).entries =
      (q1AngleSchurInverseScan N j l B d).entries := by
    dsimp only [q1AnglePipelineInverseScan, q1AngleSchurInverseScan]
    rw [hM_eq]
  obtain ⟨hInv_det, hInv_bnd, hInv_words, hInv_eerr, hInv_merr, hInv_norm, hInv_fee⟩ :=
    q1_angle_schur_inverse_scan N j l hne B d
  obtain ⟨_, _, _, _, hM_fee, _, _, _⟩ := q1_angle_schur_matrix N j l hne B
  have hft₁ := q1_angle_t_scan_charge N j q q q q
  have hft₂ := q1_angle_t_scan_charge N l q q q q
  have hfs₁ := q1_angle_s_scan_charge N j q q q q
  have hfs₂ := q1_angle_s_scan_charge N l q q q q
  have hfr₁ := q1_angle_r_scan_charge N j q q q q q
  have hfr₂ := q1_angle_r_scan_charge N l q q q q q
  let K := q + d + 8
  have hK1 : 1 ≤ K := by dsimp [K]; omega
  have hK_23 : K ^ 2 ≤ K ^ 3 := pow_le_pow_right₀ hK1 (by decide : 2 ≤ 3)
  have hft₁' : (q1AngleTScan N j q q q q).charge ≤ 1048576 * K ^ 3 := by
    have hstep : q + q + 8 ≤ 2 * K := by dsimp [K]; omega
    have h1 := hft₁.trans (Nat.mul_le_mul_left 262144 (Nat.pow_le_pow_left hstep 2))
    have h2 : 262144 * (2 * K) ^ 2 = 1048576 * K ^ 2 := by ring
    rw [h2] at h1
    exact h1.trans (Nat.mul_le_mul_left 1048576 hK_23)
  have hft₂' : (q1AngleTScan N l q q q q).charge ≤ 1048576 * K ^ 3 := by
    have hstep : q + q + 8 ≤ 2 * K := by dsimp [K]; omega
    have h1 := hft₂.trans (Nat.mul_le_mul_left 262144 (Nat.pow_le_pow_left hstep 2))
    have h2 : 262144 * (2 * K) ^ 2 = 1048576 * K ^ 2 := by ring
    rw [h2] at h1
    exact h1.trans (Nat.mul_le_mul_left 1048576 hK_23)
  have hfs₁' : (q1AngleSScan N j q q q q).charge ≤ 1048576 * K ^ 3 := by
    have hstep : q + q + 8 ≤ 2 * K := by dsimp [K]; omega
    have h1 := hfs₁.trans (Nat.mul_le_mul_left 262144 (Nat.pow_le_pow_left hstep 2))
    have h2 : 262144 * (2 * K) ^ 2 = 1048576 * K ^ 2 := by ring
    rw [h2] at h1
    exact h1.trans (Nat.mul_le_mul_left 1048576 hK_23)
  have hfs₂' : (q1AngleSScan N l q q q q).charge ≤ 1048576 * K ^ 3 := by
    have hstep : q + q + 8 ≤ 2 * K := by dsimp [K]; omega
    have h1 := hfs₂.trans (Nat.mul_le_mul_left 262144 (Nat.pow_le_pow_left hstep 2))
    have h2 : 262144 * (2 * K) ^ 2 = 1048576 * K ^ 2 := by ring
    rw [h2] at h1
    exact h1.trans (Nat.mul_le_mul_left 1048576 hK_23)
  have hfr₁' : (q1AngleRScan N j q q q q q).charge ≤ 28311552 * K ^ 3 := by
    have hstep : q + q + q + 8 ≤ 3 * K := by dsimp [K]; omega
    have h1 := hfr₁.trans (Nat.mul_le_mul_left 1048576 (Nat.pow_le_pow_left hstep 3))
    convert h1 using 1; ring
  have hfr₂' : (q1AngleRScan N l q q q q q).charge ≤ 28311552 * K ^ 3 := by
    have hstep : q + q + q + 8 ≤ 3 * K := by dsimp [K]; omega
    have h1 := hfr₂.trans (Nat.mul_le_mul_left 1048576 (Nat.pow_le_pow_left hstep 3))
    convert h1 using 1; ring
  have hfM' : (q1AngleSchurMatrixScan N j l B).charge ≤ 1048576 * K ^ 3 := by
    have hstep : q + 8 ≤ K := by dsimp [K]; omega
    have h1 := hM_fee.trans (Nat.mul_le_mul_left 1048576 (Nat.pow_le_pow_left hstep 2))
    exact h1.trans (Nat.mul_le_mul_left 1048576 hK_23)
  have hfI' : (q1AngleSchurInverseScan N j l B d).charge ≤ 67108864 * K ^ 3 := by
    exact hInv_fee.trans (Nat.mul_le_mul_left 67108864 hK_23)
  have hcharge : (q1AnglePipelineInverseScan N j l B d).charge ≤ 134217728 * K ^ 3 := by
    dsimp only [q1AnglePipelineInverseScan, q1AngleSchurInverseScan] at hfI' ⊢
    rw [hM_eq]
    dsimp only [q] at hft₁' hft₂' hfr₁' hfr₂' hfs₁' hfs₂'
    omega
  refine ⟨hdet_eq, hentries_eq, ?_, ?_, ?_, ?_, ?_, ?_, hcharge⟩
  · rw [hdet_eq]; exact hInv_det
  · intro i k; rw [hentries_eq]; exact hInv_bnd i k
  · intro i k; rw [hentries_eq]; exact hInv_words i k
  · intro i k; dsimp only; rw [hentries_eq]; exact hInv_eerr i k
  · rw [hentries_eq]; exact hInv_merr
  · rw [hentries_eq]; exact hInv_norm

end

end QuantumAlgorithmResearch.RitzQuantumAccess
