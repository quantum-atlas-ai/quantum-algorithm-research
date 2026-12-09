import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim.GaussianDyadicSquareScanModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicOptimizedArithmetic
set_option backward.isDefEq.respectTransparency false
/-! Erasure and a numerical-work/structural-index bound for square restoration. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim

theorem gaussian_scan_square_step_value (i : ℕ) (r : GaussianIntegerSquareResult) :
    (gaussianScanSquareStep i r).value =
      ⟨⟨gaussianIntegerMul r.value.numerator r.value.numerator,
        r.value.denominator * r.value.denominator⟩,
        r.multiplications + 5, r.additions + 2⟩ := by
  simp only [gaussianScanSquareStep, gaussian_scan_int_mul_value, gaussian_scan_nat_mul_value,
    gaussianScanIntSub, gaussianScanIntAdd, gaussianScanNatAdd, gaussianIntegerMul]

/-- G246: all fraction and counter fields agree, with no validity premise. -/
theorem gaussian_scan_square_loop_value (x : GaussianIntegerFraction) (h : ℕ) :
    (gaussianScanSquareLoop x h).value = gaussianIntegerSquareRun x h := by
  induction h with
  | zero => rfl
  | succ i ih =>
    simp only [gaussianScanSquareLoop, gaussian_scan_square_step_value, ih, gaussianIntegerSquareRun]

/-- Structural counters are not numerical words in the work predicate. -/
theorem gaussian_square_run_counters (x : GaussianIntegerFraction) (i : ℕ) :
    (gaussianIntegerSquareRun x i).multiplications = 5 * i ∧
    (gaussianIntegerSquareRun x i).additions = 2 * i := by
  induction i with
  | zero => simp [gaussianIntegerSquareRun]
  | succ i ih =>
    simp only [gaussianIntegerSquareRun, ih.1, ih.2]
    constructor <;> omega

private theorem square_counter_bits (c i H : ℕ) (hc : c ≤ 5) (hi : i ≤ H) :
    (c * i).size ≤ H.size + 3 := by
  have h := gaussian_integer_mul_bits (c : ℤ) (i : ℤ) 3 H.size
    (by simp only [Int.natAbs_natCast]; exact Nat.size_le_size hc |>.trans (by decide))
    (by simpa only [Int.natAbs_natCast] using Nat.size_le_size hi)
  simpa only [← Nat.cast_mul, Int.natAbs_natCast, Nat.add_comm] using h

private theorem square_int_mul_charge (a b : ℤ) (W T : ℕ)
    (ha : a.natAbs.size ≤ W) (hb : b.natAbs.size ≤ W) (hT : W + 1 ≤ T) :
    (gaussianScanIntMul a b).charge ≤ 512 * T ^ 2 := by
  apply (gaussian_scan_int_mul_charge a b).trans
  have h : a.natAbs.size + b.natAbs.size + 2 ≤ 2 * T := by omega
  have hp := Nat.pow_le_pow_left h 2
  nlinarith only [hp]

private theorem square_nat_mul_charge (a : ℕ) (W T : ℕ)
    (ha : a.size ≤ W) (hT : W + 1 ≤ T) :
    (gaussianScanNatMul a a).charge ≤ 512 * T ^ 2 := by
  apply (gaussian_scan_nat_mul_charge a a).trans
  have h : a.size + a.size + 2 ≤ 2 * T := by omega
  have hp := Nat.pow_le_pow_left h 2
  nlinarith only [hp]

private theorem square_step_charge (x : GaussianIntegerFraction) (i H W : ℕ)
    (hi : i + 1 ≤ H)
    (hw : ∀ z ∈ gaussianIntegerSquareWork x i, z.natAbs.size ≤ W) :
    (gaussianScanSquareStep i (gaussianIntegerSquareRun x i)).charge ≤
      32768 * (W + H.size + 16) ^ 2 := by
  let r := gaussianIntegerSquareRun x i
  let s := (gaussianScanSquareStep i r).value
  let T := W + H.size + 16
  have hT : W + 1 ≤ T := by dsimp [T]; omega
  have h16 : 16 ≤ T := by dsimp [T]; omega
  have hsq : T ≤ T ^ 2 := by nlinarith only [h16]
  simp only [gaussianIntegerSquareWork, List.forall_mem_cons,
    Int.natAbs_natCast] at hw
  rcases hw with ⟨ha, hb, hd, haa, hbb, hab, hba, hre, him, hdd, _⟩
  change r.value.numerator.1.natAbs.size ≤ W at ha
  change r.value.numerator.2.natAbs.size ≤ W at hb
  change r.value.denominator.size ≤ W at hd
  have caa := square_int_mul_charge _ _ W T ha ha hT
  have cbb := square_int_mul_charge _ _ W T hb hb hT
  have cab := square_int_mul_charge _ _ W T ha hb hT
  have cba := square_int_mul_charge _ _ W T hb ha hT
  have cdd := square_nat_mul_charge _ W T hd hT
  have cre : (gaussianScanIntSub
      (gaussianScanIntMul r.value.numerator.1 r.value.numerator.1).value
      (gaussianScanIntMul r.value.numerator.2 r.value.numerator.2).value).charge ≤ 8 * T := by
    simp only [gaussianScanIntSub, gaussian_scan_int_mul_value]
    dsimp only [r, T]
    omega
  have cim : (gaussianScanIntAdd
      (gaussianScanIntMul r.value.numerator.1 r.value.numerator.2).value
      (gaussianScanIntMul r.value.numerator.2 r.value.numerator.1).value).charge ≤ 8 * T := by
    simp only [gaussianScanIntAdd, gaussian_scan_int_mul_value]
    dsimp only [r, T]
    omega
  have hrm : r.multiplications.size ≤ H.size + 3 := by
    rw [show r.multiplications = 5 * i from (gaussian_square_run_counters x i).1]
    exact square_counter_bits 5 i H (by omega) (by omega)
  have hra : r.additions.size ≤ H.size + 3 := by
    rw [show r.additions = 2 * i from (gaussian_square_run_counters x i).2]
    exact square_counter_bits 2 i H (by omega) (by omega)
  have hsm : s.multiplications.size ≤ H.size + 3 := by
    have hs : s = gaussianIntegerSquareRun x (i + 1) := by
      rw [show s = (gaussianScanSquareStep i r).value from rfl, gaussian_scan_square_step_value]
      rfl
    rw [hs, (gaussian_square_run_counters x (i + 1)).1]
    exact square_counter_bits 5 (i + 1) H (by omega) hi
  have hsa : s.additions.size ≤ H.size + 3 := by
    have hs : s = gaussianIntegerSquareRun x (i + 1) := by
      rw [show s = (gaussianScanSquareStep i r).value from rfl, gaussian_scan_square_step_value]
      rfl
    rw [hs, (gaussian_square_run_counters x (i + 1)).2]
    exact square_counter_bits 2 (i + 1) H (by omega) hi
  have cm : (gaussianScanNatAdd r.multiplications 5).charge ≤ 8 * T := by
    change 4 * (r.multiplications.size + 3 + 2) ≤ 8 * T
    dsimp [T]; omega
  have ca : (gaussianScanNatAdd r.additions 2).charge ≤ 8 * T := by
    change 4 * (r.additions.size + 2 + 2) ≤ 8 * T
    dsimp [T]; omega
  have hi0 : i.size ≤ H.size := Nat.size_le_size (by omega)
  have hi1 : (i + 1).size ≤ H.size := Nat.size_le_size hi
  have hsre : s.value.numerator.1.natAbs.size ≤ W := by
    simpa only [s, gaussian_scan_square_step_value] using hre
  have hsim : s.value.numerator.2.natAbs.size ≤ W := by
    simpa only [s, gaussian_scan_square_step_value] using him
  have hsden : s.value.denominator.size ≤ W := by
    simpa only [s, gaussian_scan_square_step_value] using hdd
  have cmove : gaussianScanSquareMoveCharge i r s ≤ 128 * T := by
    dsimp only [gaussianScanSquareMoveCharge, T]
    omega
  change _ ≤ 32768 * T ^ 2
  change (gaussianScanIntMul r.value.numerator.1 r.value.numerator.1).charge +
    (gaussianScanIntMul r.value.numerator.2 r.value.numerator.2).charge +
    (gaussianScanIntMul r.value.numerator.1 r.value.numerator.2).charge +
    (gaussianScanIntMul r.value.numerator.2 r.value.numerator.1).charge +
    (gaussianScanIntSub (gaussianScanIntMul r.value.numerator.1 r.value.numerator.1).value
      (gaussianScanIntMul r.value.numerator.2 r.value.numerator.2).value).charge +
    (gaussianScanIntAdd (gaussianScanIntMul r.value.numerator.1 r.value.numerator.2).value
      (gaussianScanIntMul r.value.numerator.2 r.value.numerator.1).value).charge +
    (gaussianScanNatMul r.value.denominator r.value.denominator).charge +
    (gaussianScanNatAdd r.multiplications 5).charge +
    (gaussianScanNatAdd r.additions 2).charge + gaussianScanSquareMoveCharge i r s ≤ _
  nlinarith only [caa, cbb, cab, cba, cdd, cre, cim, cm, ca, cmove, hsq,
    Nat.zero_le (T ^ 2)]

private theorem square_loop_charge_aux (x : GaussianIntegerFraction) (h H W : ℕ)
    (hh : h ≤ H)
    (hw : ∀ i : ℕ, i ≤ h → ∀ z ∈ gaussianIntegerSquareWork x i, z.natAbs.size ≤ W) :
    (gaussianScanSquareLoop x h).charge ≤ 32768 * (h + 1) * (W + (H + 1).size + 16) ^ 2 := by
  let T := W + (H + 1).size + 16
  induction h with
  | zero =>
    have ha := hw 0 (by omega) x.numerator.1 (by simp [gaussianIntegerSquareWork, gaussianIntegerSquareRun])
    have hb := hw 0 (by omega) x.numerator.2 (by simp [gaussianIntegerSquareWork, gaussianIntegerSquareRun])
    have hd := hw 0 (by omega) (x.denominator : ℤ) (by simp [gaussianIntegerSquareWork, gaussianIntegerSquareRun])
    simp only [Int.natAbs_natCast] at hd
    have h16 : 16 ≤ T := by dsimp [T]; omega
    have hs : T ≤ T ^ 2 := by nlinarith only [h16]
    change 8 * (x.numerator.1.natAbs.size + x.numerator.2.natAbs.size + x.denominator.size + 16) ≤
      32768 * (0 + 1) * T ^ 2
    have hin : 8 * (x.numerator.1.natAbs.size + x.numerator.2.natAbs.size + x.denominator.size + 16) ≤
        32 * T := by dsimp [T]; omega
    nlinarith only [hin, hs, Nat.zero_le (T ^ 2)]
  | succ i ih =>
    have hp := ih (by omega) (fun j hj => hw j (by omega))
    have hs := square_step_charge x i (H + 1) W (by omega) (hw i (by omega))
    change (gaussianScanSquareLoop x i).charge +
      (gaussianScanSquareStep i (gaussianScanSquareLoop x i).value).charge ≤ _
    rw [gaussian_scan_square_loop_value]
    change (gaussianScanSquareLoop x i).charge ≤ 32768 * (i + 1) * T ^ 2 at hp
    change (gaussianScanSquareStep i (gaussianIntegerSquareRun x i)).charge ≤ 32768 * T ^ 2 at hs
    change _ ≤ 32768 * (i + 1 + 1) * T ^ 2
    nlinarith only [hp, hs]

/-- G247: numerical work bounds plus an explicit structural-index width.
The work predicate pays for current and next data but carries no index word. -/
theorem gaussian_scan_square_loop_charge (x : GaussianIntegerFraction) (h W : ℕ)
    (hw : ∀ i : ℕ, i ≤ h → ∀ z ∈ gaussianIntegerSquareWork x i, z.natAbs.size ≤ W) :
    (gaussianScanSquareLoop x h).charge ≤
      32768 * (h + 1) * (W + (h + 1).size + 16)^2 :=
  square_loop_charge_aux x h h W (le_refl h) hw

end QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim
