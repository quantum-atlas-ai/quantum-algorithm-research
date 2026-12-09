import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicFullExpScanModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicExpScanIntegration
set_option backward.isDefEq.respectTransparency false
/-! Complete scalar exp scans with the original numerical work predicate.
The interpreter charges setup, both loops and its actual binary finish;
it does not certify host runtime, split assembly or peak storage. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

theorem gaussian_scan_exp_setup_value (a B b : ℕ) :
    (gaussianScanExpSetup a B b).value =
      ⟨gaussianExpTerms B (b + 2), gaussianExpScale B, 2 ^ (a + gaussianExpScale B)⟩ := by
  simp only [gaussianScanExpSetup, gaussianScanNatAdd, gaussianScanNatSize,
    gaussian_scan_pow2_value, gaussianExpTerms, gaussianExpScale, two_mul]

/-- G254: every original numerical field and production counter is retained. -/
theorem gaussian_scan_integer_exp_value (a B b : ℕ) (x : GaussianDyadicScalar) :
    (gaussianScanIntegerExp a x B b).value = gaussianCountedIntegerExp a x B b := by
  simp only [gaussianScanIntegerExp, gaussian_scan_exp_setup_value,
    gaussian_scan_exp_loop_value, gaussian_scan_square_loop_value,
    gaussianScanExpFinish, gaussian_scan_pow2_value, gaussianScanNatCast,
    gaussian_scan_int_mul_value, gaussian_scan_int_div_value, gaussianScanNatAdd,
    gaussianCountedIntegerExp, Nat.cast_pow, Nat.cast_ofNat]

private theorem full_exp_counts (x : GaussianDyadicScalar) (D n : ℕ) :
    (gaussianExpIntegerRun x D n).multiplications = 8 * n ∧
    (gaussianExpIntegerRun x D n).additions = 4 * n := by
  induction n with
  | zero => simp [gaussianExpIntegerRun]
  | succ n ih => simp only [gaussianExpIntegerRun]; constructor <;> omega

private theorem full_square_counts (x : GaussianIntegerFraction) (h : ℕ) :
    (gaussianIntegerSquareRun x h).multiplications = 5 * h ∧
    (gaussianIntegerSquareRun x h).additions = 2 * h := by
  induction h with
  | zero => simp [gaussianIntegerSquareRun]
  | succ h ih => simp only [gaussianIntegerSquareRun]; constructor <;> omega

private theorem full_counter_bits (c n W : ℕ) (hc : c.size ≤ 4) (hn : n.size ≤ W) :
    (c * n).size ≤ W + 4 := by
  have h := gaussian_integer_mul_bits (c : ℤ) (n : ℤ) 4 W
    (by simpa only [Int.natAbs_natCast] using hc)
    (by simpa only [Int.natAbs_natCast] using hn)
  simpa only [← Nat.cast_mul, Int.natAbs_natCast, Nat.add_comm] using h

/-- Parameter lengths follow from actual power writing and a real Taylor
step. B itself can be huge; only its binary length is bounded here. -/
private theorem full_exp_parameters (a B b W : ℕ) (x : GaussianDyadicScalar)
    (hw : GaussianExpWorkBounded a x B b W) :
    let h := gaussianExpScale B
    let n := gaussianExpTerms B (b + 2)
    a + h + 1 ≤ W ∧ b + 1 ≤ W ∧ n.size ≤ W ∧ B.size ≤ W := by
  let h := gaussianExpScale B
  let n := gaussianExpTerms B (b + 2)
  have hn : 0 < n := by dsimp only [n, gaussianExpTerms]; omega
  have ht := hw.1 0 hn
  have hD : (2 ^ (a + h)).size ≤ W := by
    simpa only [Int.natAbs_natCast] using ht ((2 ^ (a + h) : ℕ) : ℤ)
      (by simp [gaussianExpIntegerWork, h])
  have ha : a + h + 1 ≤ W := by simpa only [Nat.size_pow] using hD
  have hf := hw.2.2
  have hb : b + 1 ≤ W := by
    have hh := hf ((2 : ℤ) ^ b) (by simp [gaussianIntegerExpWork])
    simpa only [Int.natAbs_pow, show (2 : ℤ).natAbs = 2 by rfl, Nat.size_pow] using hh
  have hn1 : n - 1 + 1 = n := by omega
  have hnw : n.size ≤ W := by
    have hh := hw.1 (n - 1) (by change n - 1 < n; omega) ((n - 1 + 1 : ℕ) : ℤ)
      (by simp [gaussianExpIntegerWork])
    simpa only [hn1, Int.natAbs_natCast] using hh
  have hB : B.size ≤ W := by
    have hh := Nat.size_le_size (show B ≤ B + 1 by omega)
    dsimp only [h, gaussianExpScale] at ha
    omega
  exact ⟨ha, hb, hnw, hB⟩

private def full_setup_fee (a B b : ℕ) : ℕ :=
  let h := gaussianExpScale B
  let p := 2 ^ h
  let n0 := b + 2 + (p + p)
  let n1 := n0 + h
  (gaussianScanNatAdd B 1).charge + (gaussianScanNatSize (B + 1)).charge +
    (gaussianScanNatAdd (B + 1).size 1).charge + (gaussianScanNatPow2 h).charge +
    (gaussianScanNatAdd p p).charge + (gaussianScanNatAdd b 2).charge +
    (gaussianScanNatAdd (b + 2) (p + p)).charge + (gaussianScanNatAdd n0 h).charge +
    (gaussianScanNatAdd n1 3).charge + (gaussianScanNatAdd a h).charge +
    (gaussianScanNatPow2 (a + h)).charge +
    8 * (a.size + B.size + b.size + (n1 + 3).size + h.size + (2 ^ (a + h)).size + 8)

private theorem full_setup_fee_eq (a B b : ℕ) :
    (gaussianScanExpSetup a B b).charge = full_setup_fee a B b := by
  simp only [gaussianScanExpSetup, full_setup_fee, gaussianScanNatAdd,
    gaussianScanNatSize, gaussian_scan_pow2_value, gaussianExpScale]

private theorem full_exp_setup_charge (a B b W : ℕ)
    (ha : a + gaussianExpScale B + 1 ≤ W) (hb : b + 1 ≤ W)
    (hn : (gaussianExpTerms B (b + 2)).size ≤ W) (hB : B.size ≤ W) :
    (gaussianScanExpSetup a B b).charge ≤ 4096 * (W + 16) ^ 2 := by
  let h := gaussianExpScale B
  let n := gaussianExpTerms B (b + 2)
  change a + h + 1 ≤ W at ha
  change n.size ≤ W at hn
  have hhs : h.size ≤ W := (Nat.size_le.mpr Nat.lt_two_pow_self).trans (by omega)
  have has : a.size ≤ W := (Nat.size_le.mpr Nat.lt_two_pow_self).trans (by omega)
  have hbs : b.size ≤ W := (Nat.size_le.mpr Nat.lt_two_pow_self).trans (by omega)
  have hB1 : (B + 1).size ≤ W := by dsimp only [h, gaussianExpScale] at ha; omega
  have hbits : ((B + 1).size).size ≤ W := (Nat.size_le.mpr Nat.lt_two_pow_self).trans hB1
  have hpow : (2 ^ h).size ≤ W := by simp only [Nat.size_pow]; omega
  have hn_eq : n = b + 2 + (2 ^ h + 2 ^ h) + h + 3 := by
    simp only [n, h, gaussianExpTerms, two_mul]
  have hn1 : (b + 2 + (2 ^ h + 2 ^ h) + h).size ≤ W := by
    apply (Nat.size_le_size (Nat.le_add_right _ 3)).trans
    simpa only [hn_eq] using hn
  have hn0 : (b + 2 + (2 ^ h + 2 ^ h)).size ≤ W :=
    (Nat.size_le_size (Nat.le_add_right _ h)).trans hn1
  have hp : (b + 2).size ≤ W :=
    (Nat.size_le_size (Nat.le_add_right _ (2 ^ h + 2 ^ h))).trans hn0
  have ht : (2 ^ h + 2 ^ h).size ≤ W :=
    (Nat.size_le_size (Nat.le_add_left _ (b + 2))).trans hn0
  have hah : (a + h).size ≤ W := (Nat.size_le.mpr Nat.lt_two_pow_self).trans (by omega)
  have hden : (2 ^ (a + h)).size ≤ W := by simp only [Nat.size_pow]; omega
  have hlin : W + 16 ≤ (W + 16) ^ 2 := by
    simpa only [pow_one] using pow_le_pow_right₀ (by omega : 1 ≤ W + 16) (by decide : 1 ≤ 2)
  rw [full_setup_fee_eq]
  dsimp only [full_setup_fee, gaussianScanNatAdd, gaussianScanNatSize]
  simp only [gaussianScanNatPow2, show (1 : ℕ).size = 1 by decide,
    show (2 : ℕ).size = 2 by decide, show (3 : ℕ).size = 2 by decide]
  simp only [n, gaussianExpTerms, two_mul] at hn
  dsimp only [h] at hhs hpow hn1 hn0 ht hah hden
  omega

private theorem full_nat_add_bits (x y W : ℕ) (hx : x.size ≤ W) (hy : y.size ≤ W) :
    (x + y).size ≤ W + 1 := by
  have h := gaussian_integer_add_bits (x : ℤ) (y : ℤ) W W
    (by simpa only [Int.natAbs_natCast] using hx) (by simpa only [Int.natAbs_natCast] using hy)
  simpa only [← Nat.cast_add, Int.natAbs_natCast, max_self] using h

private def full_finish_fee (b n h : ℕ) (r : GaussianExpIntegerState)
    (q : GaussianIntegerSquareResult) : ℕ :=
  let scale := (2 : ℤ) ^ b
  let re := scale * q.value.numerator.1
  let im := scale * q.value.numerator.2
  let qr := re / (q.value.denominator : ℤ)
  let qi := im / (q.value.denominator : ℤ)
  (gaussianScanNatPow2 b).charge + (gaussianScanNatCast (2 ^ b)).charge +
    (gaussianScanIntMul scale q.value.numerator.1).charge +
    (gaussianScanIntMul scale q.value.numerator.2).charge +
    (gaussianScanIntDiv re q.value.denominator).charge + (gaussianScanIntDiv im q.value.denominator).charge +
    (gaussianScanNatAdd r.multiplications q.multiplications).charge +
    (gaussianScanNatAdd (r.multiplications + q.multiplications) 2).charge +
    (gaussianScanNatAdd r.additions q.additions).charge +
    8 * (b.size + n.size + h.size + q.value.numerator.1.natAbs.size + q.value.numerator.2.natAbs.size +
      q.value.denominator.size + r.multiplications.size + r.additions.size + q.multiplications.size +
      q.additions.size + qr.natAbs.size + qi.natAbs.size +
      (r.multiplications + q.multiplications + 2).size + (r.additions + q.additions).size + 16)

private theorem full_finish_fee_eq (b n h : ℕ) (r : GaussianExpIntegerState) (q : GaussianIntegerSquareResult) :
    (gaussianScanExpFinish b n h r q).charge = full_finish_fee b n h r q := by
  simp only [gaussianScanExpFinish, full_finish_fee, gaussian_scan_pow2_value, gaussianScanNatCast,
    gaussian_scan_int_mul_value, gaussian_scan_int_div_value, gaussianScanNatAdd, Nat.cast_pow, Nat.cast_ofNat]

private theorem full_finish_charge (b n h W : ℕ) (r : GaussianExpIntegerState)
    (q : GaussianIntegerSquareResult)
    (hb : b + 1 ≤ W) (hn : n.size ≤ W) (hh : h.size ≤ W)
    (hrm : r.multiplications.size ≤ W + 4) (hra : r.additions.size ≤ W + 4)
    (hqm : q.multiplications.size ≤ W + 4) (hqa : q.additions.size ≤ W + 4)
    (hw : ∀ z ∈ [q.value.numerator.1, q.value.numerator.2, (q.value.denominator : ℤ),
      (2 : ℤ) ^ b, (2 : ℤ) ^ b * q.value.numerator.1, (2 : ℤ) ^ b * q.value.numerator.2,
      ((2 : ℤ) ^ b * q.value.numerator.1) / (q.value.denominator : ℤ),
      ((2 : ℤ) ^ b * q.value.numerator.2) / (q.value.denominator : ℤ)], z.natAbs.size ≤ W) :
    (gaussianScanExpFinish b n h r q).charge ≤ 65536 * (W + 16) ^ 2 := by
  simp only [List.forall_mem_cons] at hw
  rcases hw with ⟨h1, h2, hD', hs, hp1, hp2, ho1, ho2'⟩
  have hD : q.value.denominator.size ≤ W := by
    simpa only [Int.natAbs_natCast] using hD'
  have ho2 := ho2'.1

  have hm0 := full_nat_add_bits r.multiplications q.multiplications (W + 4) hrm hqm
  have hmul := full_nat_add_bits (r.multiplications + q.multiplications) 2 (W + 5) hm0
    (by rw [show (2 : ℕ).size = 2 by decide]; omega)
  have hadd := full_nat_add_bits r.additions q.additions (W + 4) hra hqa
  have hbs : b.size ≤ W := (Nat.size_le.mpr Nat.lt_two_pow_self).trans (by omega)
  have imul (x y : ℤ) (hx : x.natAbs.size ≤ W) (hy : y.natAbs.size ≤ W) :
      (gaussianScanIntMul x y).charge ≤ 512 * (W + 1) ^ 2 := by
    calc
      _ ≤ 128 * (x.natAbs.size + y.natAbs.size + 2) ^ 2 := gaussian_scan_int_mul_charge x y
      _ ≤ 128 * (2 * W + 2) ^ 2 := by gcongr; omega
      _ = _ := by ring
  have idiv (x : ℤ) (hx : x.natAbs.size ≤ W) :
      (gaussianScanIntDiv x q.value.denominator).charge ≤ 512 * (W + 1) ^ 2 := by
    calc
      _ ≤ 128 * (x.natAbs.size + q.value.denominator.size + 2) ^ 2 := gaussian_scan_int_div_charge x _
      _ ≤ 128 * (2 * W + 2) ^ 2 := by gcongr; omega
      _ = _ := by ring
  have hm1 := imul ((2 : ℤ) ^ b) q.value.numerator.1 hs h1
  have hm2 := imul ((2 : ℤ) ^ b) q.value.numerator.2 hs h2
  have hd1 := idiv ((2 : ℤ) ^ b * q.value.numerator.1) hp1
  have hd2 := idiv ((2 : ℤ) ^ b * q.value.numerator.2) hp2
  have hpow : (2 ^ b).size ≤ W := by simp only [Nat.size_pow]; omega
  have hlin : W + 16 ≤ (W + 16) ^ 2 := by
    simpa only [pow_one] using pow_le_pow_right₀ (by omega : 1 ≤ W + 16) (by decide : 1 ≤ 2)
  have hsq : (W + 1) ^ 2 ≤ (W + 16) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  rw [full_finish_fee_eq]
  dsimp only [full_finish_fee, gaussianScanNatCast, gaussianScanNatAdd]
  simp only [gaussianScanNatPow2, show (2 : ℕ).size = 2 by decide]
  omega

/-- G255: all executed scalar exp calls are covered, using only the
original numerical-work predicate to derive parameter and counter widths. -/
theorem gaussian_scan_integer_exp_charge (a B b W : ℕ) (x : GaussianDyadicScalar)
    (hw : GaussianExpWorkBounded a x B b W) :
    let n := gaussianExpTerms B (b + 2)
    let h := gaussianExpScale B
    (gaussianScanIntegerExp a x B b).charge ≤ 4194304 * (n + h + 2) * (W + 16) ^ 2 := by
  let n := gaussianExpTerms B (b + 2)
  let h := gaussianExpScale B
  let D := 2 ^ (a + h)
  let r := gaussianExpIntegerRun x D n
  let q := gaussianIntegerSquareRun ⟨r.numerator, r.denominator⟩ h
  have hparam := full_exp_parameters a B b W x hw
  change a + h + 1 ≤ W ∧ b + 1 ≤ W ∧ n.size ≤ W ∧ B.size ≤ W at hparam
  obtain ⟨ha, hb, hn, hB⟩ := hparam
  have hh : h.size ≤ W := (Nat.size_le.mpr Nat.lt_two_pow_self).trans (by omega)
  have hrm : r.multiplications.size ≤ W + 4 := by
    rw [show r.multiplications = 8 * n from (full_exp_counts x D n).1]
    exact full_counter_bits 8 n W (by decide) hn
  have hra : r.additions.size ≤ W + 4 := by
    rw [show r.additions = 4 * n from (full_exp_counts x D n).2]
    exact full_counter_bits 4 n W (by decide) hn
  have hqm : q.multiplications.size ≤ W + 4 := by
    rw [show q.multiplications = 5 * h from (full_square_counts ⟨r.numerator, r.denominator⟩ h).1]
    exact full_counter_bits 5 h W (by decide) hh
  have hqa : q.additions.size ≤ W + 4 := by
    rw [show q.additions = 2 * h from (full_square_counts ⟨r.numerator, r.denominator⟩ h).2]
    exact full_counter_bits 2 h W (by decide) hh

  have hf := full_finish_charge b n h W r q hb hn hh hrm hra hqm hqa
    (by simpa only [gaussianIntegerExpWork, gaussianIntegerExpFraction] using hw.2.2)
  have hs := full_exp_setup_charge a B b W ha hb hn hB
  have hl := (gaussian_loop_scan_integer_exp_certificate a B b x).2 W hw
  have hl' : (gaussianLoopScanIntegerExp a x B b).charge ≤
      294912 * (n + h + 2) * (W + 16) ^ 2 := by
    calc
      _ ≤ 32768 * (n + h + 2) * (W + n.size + h.size + 8) ^ 2 := hl
      _ ≤ 32768 * (n + h + 2) * (3 * (W + 16)) ^ 2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
      _ = _ := by ring
  have heq : (gaussianScanIntegerExp a x B b).charge =
      (gaussianScanExpSetup a B b).charge + (gaussianLoopScanIntegerExp a x B b).charge +
        (gaussianScanExpFinish b n h r q).charge := by
    simp only [gaussianScanIntegerExp, gaussian_scan_exp_setup_value, gaussianLoopScanIntegerExp,
      gaussian_scan_exp_loop_value, gaussian_scan_square_loop_value, n, h, D, r, q, Nat.add_assoc]
  have hunit : (W + 16) ^ 2 ≤ (n + h + 2) * (W + 16) ^ 2 :=
    Nat.le_mul_of_pos_left _ (by omega)
  dsimp only
  rw [heq]
  change (gaussianScanExpSetup a B b).charge + (gaussianLoopScanIntegerExp a x B b).charge +
    (gaussianScanExpFinish b n h r q).charge ≤ 4194304 * (n + h + 2) * (W + 16) ^ 2
  nlinarith only [hs, hf, hl', hunit, Nat.zero_le ((n + h + 2) * (W + 16) ^ 2)]

/-- G256: the original input norm supplies accuracy; all word premises
come from the existing proved work bound of this same integer execution. -/
theorem gaussian_scan_integer_exp_certificate (a B b : ℕ) (x : GaussianDyadicScalar)
    (hx : ‖gaussianScalarDecode a x‖ ≤ (B : ℝ)) :
    let r := gaussianScanIntegerExp a x B b
    let n := gaussianExpTerms B (b + 2)
    let h := gaussianExpScale B
    let W := gaussianIntegerExpBits a x B b
    ‖gaussianScalarDecode b r.value.value - Complex.exp (gaussianScalarDecode a x)‖ ≤ 2 / (2 : ℝ) ^ b ∧
    r.charge ≤ 4194304 * (n + h + 2) * (W + 16) ^ 2 := by
  dsimp only
  constructor
  · rw [gaussian_scan_integer_exp_value]
    change ‖gaussianScalarDecode b (gaussianIntegerDyadicExp a x B b) -
      Complex.exp (gaussianScalarDecode a x)‖ ≤ _
    exact gaussian_integer_dyadic_exp_error a B b x hx
  · exact gaussian_scan_integer_exp_charge a B b (gaussianIntegerExpBits a x B b) x
      (gaussian_integer_exp_work_bits a x B b)

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
