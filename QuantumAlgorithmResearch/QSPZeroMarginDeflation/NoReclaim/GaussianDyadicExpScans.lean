import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim.GaussianDyadicExpScanModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicOptimizedArithmetic
set_option backward.isDefEq.respectTransparency false
/-! Exact erasure and a word-sensitive fee bound for the actual Taylor loop.
The work list occurs only in proof hypotheses, never in production execution. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim

/-- G244: all numerical fields and both original counters are preserved. -/
theorem gaussian_scan_exp_loop_value (x : GaussianDyadicScalar) (D : ℕ) (n : ℕ) :
    (gaussianScanExpLoop x D n).value = gaussianExpIntegerRun x D n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [gaussianScanExpLoop, ih, gaussian_scan_int_mul_value,
      gaussian_scan_nat_mul_value, gaussianScanNatAdd, gaussianScanNatCast,
      gaussianScanIntAdd, gaussianScanIntSub, gaussianExpIntegerRun,
      gaussianIntegerMul, gaussianIntegerScale, gaussianScalarAdd]

private theorem exp_counters (x : GaussianDyadicScalar) (D n : ℕ) :
    (gaussianExpIntegerRun x D n).multiplications = 8 * n ∧
    (gaussianExpIntegerRun x D n).additions = 4 * n := by
  induction n with
  | zero => simp [gaussianExpIntegerRun]
  | succ n ih =>
    change (gaussianExpIntegerRun x D n).multiplications + 8 = 8 * (n + 1) ∧
      (gaussianExpIntegerRun x D n).additions + 4 = 4 * (n + 1)
    rw [ih.1, ih.2]
    constructor <;> omega

private theorem exp_nat_product_bits (x y : ℕ) : (x * y).size ≤ x.size + y.size := by
  have h := gaussian_integer_mul_bits (x : ℤ) (y : ℤ) x.size y.size (by simp) (by simp)
  simpa only [← Nat.cast_mul, Int.natAbs_natCast] using h

private theorem exp_step_charge (x : GaussianDyadicScalar) (D n W : ℕ)
    (h : ∀ z ∈ gaussianExpIntegerWork x D n, z.natAbs.size ≤ W) :
    (gaussianScanExpLoop x D (n + 1)).charge ≤
      (gaussianScanExpLoop x D n).charge + 65536 * (W + 16)^2 := by
  let r := gaussianExpIntegerRun x D n
  let out := gaussianExpIntegerRun x D (n + 1)
  let scale := (n + 1) * D
  have hx1 : x.1.natAbs.size ≤ W := h _ (by simp [gaussianExpIntegerWork])
  have hx2 : x.2.natAbs.size ≤ W := h _ (by simp [gaussianExpIntegerWork])
  have hD : D.size ≤ W := by
    simpa only [Int.natAbs_natCast] using h (D : ℤ) (by simp [gaussianExpIntegerWork])
  have hj : (n + 1).size ≤ W := by
    simpa only [Int.natAbs_natCast] using h (n + 1 : ℕ) (by simp [gaussianExpIntegerWork])
  have hn : n.size ≤ W := (Nat.size_le_size (Nat.le_succ n)).trans hj
  have hp1 : r.power.1.natAbs.size ≤ W := h _ (by simp [gaussianExpIntegerWork, r])
  have hp2 : r.power.2.natAbs.size ≤ W := h _ (by simp [gaussianExpIntegerWork, r])
  have hn1 : r.numerator.1.natAbs.size ≤ W := h _ (by simp [gaussianExpIntegerWork, r])
  have hn2 : r.numerator.2.natAbs.size ≤ W := h _ (by simp [gaussianExpIntegerWork, r])
  have hd : r.denominator.size ≤ W := by
    simpa only [Int.natAbs_natCast] using h (r.denominator : ℤ) (by simp [gaussianExpIntegerWork, r])
  have hac : (r.power.1 * x.1).natAbs.size ≤ W := h _ (by simp [gaussianExpIntegerWork, r])
  have hbd : (r.power.2 * x.2).natAbs.size ≤ W := h _ (by simp [gaussianExpIntegerWork, r])
  have had : (r.power.1 * x.2).natAbs.size ≤ W := h _ (by simp [gaussianExpIntegerWork, r])
  have hbc : (r.power.2 * x.1).natAbs.size ≤ W := h _ (by simp [gaussianExpIntegerWork, r])
  have hsr : (r.numerator.1 + r.power.1).natAbs.size ≤ W :=
    h _ (by simp [gaussianExpIntegerWork, gaussianScalarAdd, r])
  have hsi : (r.numerator.2 + r.power.2).natAbs.size ≤ W :=
    h _ (by simp [gaussianExpIntegerWork, gaussianScalarAdd, r])
  have hscale : scale.size ≤ W := by
    simpa only [Int.natAbs_natCast] using h (scale : ℤ) (by simp [gaussianExpIntegerWork, scale])
  have hop1 : out.power.1.natAbs.size ≤ W :=
    h _ (by simp [gaussianExpIntegerWork, out, gaussianExpIntegerRun])
  have hop2 : out.power.2.natAbs.size ≤ W :=
    h _ (by simp [gaussianExpIntegerWork, out, gaussianExpIntegerRun])
  have hon1 : out.numerator.1.natAbs.size ≤ W :=
    h _ (by simp [gaussianExpIntegerWork, out, gaussianExpIntegerRun])
  have hon2 : out.numerator.2.natAbs.size ≤ W :=
    h _ (by simp [gaussianExpIntegerWork, out, gaussianExpIntegerRun])
  have hod : out.denominator.size ≤ W := by
    simpa only [Int.natAbs_natCast] using h (out.denominator : ℤ)
      (by simp [gaussianExpIntegerWork, out, gaussianExpIntegerRun])
  -- Neither production counter is part of the old numerical work list.
  have hm : r.multiplications.size ≤ W + 4 := by
    rw [show r.multiplications = 8 * n from (exp_counters x D n).1]
    have hh := exp_nat_product_bits 8 n
    rw [show (8 : ℕ).size = 4 by decide] at hh
    omega
  have ha : r.additions.size ≤ W + 3 := by
    rw [show r.additions = 4 * n from (exp_counters x D n).2]
    have hh := exp_nat_product_bits 4 n
    rw [show (4 : ℕ).size = 3 by decide] at hh
    omega
  have hom : out.multiplications.size ≤ W + 4 := by
    rw [show out.multiplications = 8 * (n + 1) from (exp_counters x D (n + 1)).1]
    have hh := exp_nat_product_bits 8 (n + 1)
    rw [show (8 : ℕ).size = 4 by decide] at hh
    omega
  have hoa : out.additions.size ≤ W + 3 := by
    rw [show out.additions = 4 * (n + 1) from (exp_counters x D (n + 1)).2]
    have hh := exp_nat_product_bits 4 (n + 1)
    rw [show (4 : ℕ).size = 3 by decide] at hh
    omega
  have hcopy : gaussianScanExpStepCopy x D (n + 1) r out ≤ 256 * (W + 16) := by
    dsimp only [gaussianScanExpStepCopy]
    omega
  have intmul (a b : ℤ) (ha : a.natAbs.size ≤ W) (hb : b.natAbs.size ≤ W) :
      (gaussianScanIntMul a b).charge ≤ 512 * (W + 1)^2 := by
    calc
      _ ≤ 128 * (a.natAbs.size + b.natAbs.size + 2)^2 := gaussian_scan_int_mul_charge a b
      _ ≤ 128 * (2 * W + 2)^2 := by gcongr; omega
      _ = _ := by ring
  have natmul (a b : ℕ) (ha : a.size ≤ W) (hb : b.size ≤ W) :
      (gaussianScanNatMul a b).charge ≤ 512 * (W + 1)^2 := by
    calc
      _ ≤ 128 * (a.size + b.size + 2)^2 := gaussian_scan_nat_mul_charge a b
      _ ≤ 128 * (2 * W + 2)^2 := by gcongr; omega
      _ = _ := by ring
  have m1 := intmul r.power.1 x.1 hp1 hx1
  have m2 := intmul r.power.2 x.2 hp2 hx2
  have m3 := intmul r.power.1 x.2 hp1 hx2
  have m4 := intmul r.power.2 x.1 hp2 hx1
  have m5 := natmul (n + 1) D hj hD
  have m6 := intmul (scale : ℤ) (r.numerator.1 + r.power.1) (by simpa) hsr
  have m7 := intmul (scale : ℤ) (r.numerator.2 + r.power.2) (by simpa) hsi
  have m8 := natmul scale r.denominator hscale hd
  have hlinear :
      (gaussianScanNatAdd n 1).charge +
      (gaussianScanIntSub (r.power.1 * x.1) (r.power.2 * x.2)).charge +
      (gaussianScanIntAdd (r.power.1 * x.2) (r.power.2 * x.1)).charge +
      (gaussianScanIntAdd r.numerator.1 r.power.1).charge +
      (gaussianScanIntAdd r.numerator.2 r.power.2).charge +
      (gaussianScanNatCast scale).charge +
      (gaussianScanNatAdd r.multiplications 8).charge +
      (gaussianScanNatAdd r.additions 4).charge ≤ 128 * (W + 16) := by
    dsimp only [gaussianScanNatAdd, gaussianScanIntAdd, gaussianScanIntSub, gaussianScanNatCast]
    rw [show (1 : ℕ).size = 1 by decide, show (8 : ℕ).size = 4 by decide,
      show (4 : ℕ).size = 3 by decide]
    omega
  have hsq : (W + 1)^2 ≤ (W + 16)^2 := by gcongr; omega
  have hlin : W + 16 ≤ (W + 16)^2 := by
    simpa only [pow_one] using pow_le_pow_right₀ (show 1 ≤ W + 16 by omega) (by decide : 1 ≤ 2)
  simp only [gaussianScanExpLoop, gaussian_scan_exp_loop_value, gaussian_scan_int_mul_value,
    gaussian_scan_nat_mul_value, gaussianScanNatAdd, gaussianScanNatCast,
    gaussianScanIntAdd, gaussianScanIntSub]
  change (gaussianScanExpLoop x D n).charge +
    4 * (n.size + (1 : ℕ).size + 2) +
    (gaussianScanIntMul r.power.1 x.1).charge + (gaussianScanIntMul r.power.2 x.2).charge +
    (gaussianScanIntMul r.power.1 x.2).charge + (gaussianScanIntMul r.power.2 x.1).charge +
    4 * ((r.power.1 * x.1).natAbs.size + (r.power.2 * x.2).natAbs.size + 2) +
    4 * ((r.power.1 * x.2).natAbs.size + (r.power.2 * x.1).natAbs.size + 2) +
    4 * (r.numerator.1.natAbs.size + r.power.1.natAbs.size + 2) +
    4 * (r.numerator.2.natAbs.size + r.power.2.natAbs.size + 2) +
    (gaussianScanNatMul (n + 1) D).charge + (scale.size + 1) +
    (gaussianScanIntMul (scale : ℤ) (r.numerator.1 + r.power.1)).charge +
    (gaussianScanIntMul (scale : ℤ) (r.numerator.2 + r.power.2)).charge +
    (gaussianScanNatMul scale r.denominator).charge +
    4 * (r.multiplications.size + (8 : ℕ).size + 2) +
    4 * (r.additions.size + (4 : ℕ).size + 2) +
    gaussianScanExpStepCopy x D (n + 1) r out ≤ _
  dsimp only [gaussianScanNatAdd, gaussianScanIntAdd, gaussianScanIntSub, gaussianScanNatCast] at hlinear
  nlinarith only [m1, m2, m3, m4, m5, m6, m7, m8, hlinear, hcopy, hsq, hlin]

/-- G245: inclusive old work audits suffice, with no unaudited counter premise. -/
theorem gaussian_scan_exp_loop_charge (x : GaussianDyadicScalar) (D : ℕ) (n : ℕ) (W : ℕ)
    (h : ∀ i : ℕ, i ≤ n → ∀ z ∈ gaussianExpIntegerWork x D i, z.natAbs.size ≤ W) :
    (gaussianScanExpLoop x D n).charge ≤ 65536 * (n + 1) * (W + 16)^2 := by
  induction n with
  | zero =>
    have hx1 : x.1.natAbs.size ≤ W := h 0 (by omega) _ (by simp [gaussianExpIntegerWork])
    have hx2 : x.2.natAbs.size ≤ W := h 0 (by omega) _ (by simp [gaussianExpIntegerWork])
    have hD : D.size ≤ W := by
      simpa only [Int.natAbs_natCast] using h 0 (by omega) (D : ℤ) (by simp [gaussianExpIntegerWork])
    have hlin : W + 16 ≤ (W + 16)^2 := by
      simpa only [pow_one] using pow_le_pow_right₀ (show 1 ≤ W + 16 by omega) (by decide : 1 ≤ 2)
    simp only [gaussianScanExpLoop, Nat.zero_add, mul_one]
    nlinarith only [hx1, hx2, hD, hlin]
  | succ n ih =>
    have hh := ih (fun i hi => h i (by omega))
    have hs := exp_step_charge x D n W (h n (by omega))
    nlinarith only [hh, hs]

end QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim
