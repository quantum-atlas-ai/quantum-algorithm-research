import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim.GaussianDyadicSplitScanModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicOptimizedArithmetic
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicSplitResources
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim.GaussianDyadicExpCalls
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim.GaussianDyadicPhaseScans
import Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.FiniteSelection
open Qatlib.Concepts.FinitePrecision.ComputableInput.BitRational.FiniteSelection
set_option backward.isDefEq.respectTransparency false
/-! Erasure and declared scan bounds for the complete split exponential. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim

theorem gaussian_scan_split_phase_finish_value (b : ℕ) (x : GaussianDyadicScalar) :
    (gaussianScanSplitPhaseFinish b x).value = gaussianClampPair b
      (gaussianShiftScalar (b + 3) b x.1, gaussianShiftScalar (b + 3) b x.2) := by
  simp only [gaussianScanSplitPhaseFinish, gaussian_scan_int_div_value,
    gaussian_scan_pow2_value, gaussianScanNatCast, gaussianScanIntNeg,
    gaussianClampPair, gaussianClampScalar, gaussianShiftScalar,
    show ¬ b + 3 ≤ b by omega, ↓reduceIte, show b + 3 - b = 3 by omega,
    Nat.cast_pow, Nat.cast_ofNat]
  rfl

theorem gaussian_scan_split_product_value (p b : ℕ) (x y : GaussianDyadicScalar)
    (hb : b ≤ p + p) :
    (gaussianScanSplitProduct p b x y).value =
      (gaussianShiftScalar (p + p) b (gaussianIntegerMul x y).1,
       gaussianShiftScalar (p + p) b (gaussianIntegerMul x y).2) := by
  by_cases he : p + p = b
  · simp only [gaussianScanSplitProduct, gaussian_scan_int_mul_value, gaussianScanIntSub,
      gaussianScanIntAdd, gaussianScanNatAdd, gaussianScanNatSub, gaussian_scan_pow2_value,
      gaussian_scan_int_div_value, gaussianIntegerMul, gaussianShiftScalar, he,
      le_refl, ↓reduceIte, Nat.sub_self, pow_zero, Nat.cast_one, Int.ediv_one, mul_one]
  · simp only [gaussianScanSplitProduct, gaussian_scan_int_mul_value, gaussianScanIntSub,
      gaussianScanIntAdd, gaussianScanNatAdd, gaussianScanNatSub, gaussian_scan_pow2_value,
      gaussian_scan_int_div_value, gaussianIntegerMul, gaussianShiftScalar,
      show ¬ p + p ≤ b by omega, ↓reduceIte, Nat.cast_pow, Nat.cast_ofNat]

private theorem split_size_le (n : ℕ) : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self

theorem gaussian_scan_split_phase_finish_charge (b W : ℕ) (x : GaussianDyadicScalar)
    (hx : GaussianScalarBits x W) :
    (gaussianScanSplitPhaseFinish b x).charge ≤ 16384 * (W + b + 16) ^ 2 := by
  let S := W + b + 16
  have hS : 16 ≤ S := by dsimp [S]; omega
  have hlin : S ≤ S ^ 2 := by nlinarith only [hS]
  have hx1 := hx.1
  have hx2 := hx.2
  have hb : b.size ≤ b := split_size_le b
  have hr : (x.1 / (8 : ℤ)).natAbs.size ≤ W :=
    gaussian_integer_div_bits x.1 8 W (by decide) hx.1
  have hi : (x.2 / (8 : ℤ)).natAbs.size ≤ W :=
    gaussian_integer_div_bits x.2 8 W (by decide) hx.2
  have ht : ((2 : ℤ) ^ b).natAbs.size ≤ b + 1 := by
    norm_num [Int.natAbs_pow, Nat.size_pow]
  have hl : (max (-(2 : ℤ) ^ b) (min ((2 : ℤ) ^ b) (x.1 / 8))).natAbs.size ≤ W + b + 1 := by
    simp only [max_def, min_def]
    split_ifs <;> (try simp only [Int.natAbs_neg]) <;> omega
  have hh : (max (-(2 : ℤ) ^ b) (min ((2 : ℤ) ^ b) (x.2 / 8))).natAbs.size ≤ W + b + 1 := by
    simp only [max_def, min_def]
    split_ifs <;> (try simp only [Int.natAbs_neg]) <;> omega
  have dr := gaussian_scan_int_div_charge x.1 8
  have di := gaussian_scan_int_div_charge x.2 8
  have dr' : (gaussianScanIntDiv x.1 8).charge ≤ 128 * S ^ 2 :=
    dr.trans (Nat.mul_le_mul_left 128 (Nat.pow_le_pow_left (by
      norm_num only [show (8 : ℕ).size = 4 by decide]; dsimp [S]; omega) 2))
  have di' : (gaussianScanIntDiv x.2 8).charge ≤ 128 * S ^ 2 :=
    di.trans (Nat.mul_le_mul_left 128 (Nat.pow_le_pow_left (by
      norm_num only [show (8 : ℕ).size = 4 by decide]; dsimp [S]; omega) 2))
  change (gaussianScanSplitPhaseFinish b x).charge ≤ 16384 * S ^ 2
  simp only [gaussianScanSplitPhaseFinish, gaussian_scan_int_div_value,
    gaussianScanNatCast, gaussianScanIntNeg, gaussianScanNatPow2]
  rw [show Nat.shiftLeft 1 b = 2 ^ b from gaussian_scan_pow2_value b]
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  have hcopy : b + b.size + 3 + ((2 ^ b : ℕ).size + 1) +
      2 * (((2 : ℤ) ^ b).natAbs.size + 1) +
      16 * (b.size + x.1.natAbs.size + x.2.natAbs.size + ((2 : ℤ) ^ b).natAbs.size +
        (x.1 / 8).natAbs.size + (x.2 / 8).natAbs.size +
        (max (-(2 : ℤ) ^ b) (min ((2 : ℤ) ^ b) (x.1 / 8))).natAbs.size +
        (max (-(2 : ℤ) ^ b) (min ((2 : ℤ) ^ b) (x.2 / 8))).natAbs.size + 16) ≤ 256 * S := by
    rw [Nat.size_pow]
    dsimp only [S]
    obtain ⟨h1, h2⟩ := hx
    omega
  nlinarith only [dr', di', hcopy, hlin]

theorem gaussian_scan_split_product_charge (p b W : ℕ) (x y : GaussianDyadicScalar)
    (hx : GaussianScalarBits x W) (hy : GaussianScalarBits y W) :
    (gaussianScanSplitProduct p b x y).charge ≤ 65536 * (W + p + b + 16) ^ 2 := by
  let S := W + p + b + 16
  let z := gaussianIntegerMul x y
  have hS : 16 ≤ S := by dsimp [S]; omega
  have hlin : S ≤ S ^ 2 := by nlinarith only [hS]
  have hx1 := hx.1
  have hx2 := hx.2
  have hy1 := hy.1
  have hy2 := hy.2
  have hac := gaussian_integer_mul_bits x.1 y.1 W W hx.1 hy.1
  have hbd := gaussian_integer_mul_bits x.2 y.2 W W hx.2 hy.2
  have had := gaussian_integer_mul_bits x.1 y.2 W W hx.1 hy.2
  have hbc := gaussian_integer_mul_bits x.2 y.1 W W hx.2 hy.1
  have hz : GaussianScalarBits z (W + W + 1) := gaussian_integer_pair_mul_bits x y W W hx hy
  have hz1 := hz.1
  have hz2 := hz.2
  have hl : (z.1 / (2 ^ (p + p - b) : ℕ)).natAbs.size ≤ W + W + 1 :=
    gaussian_integer_div_bits _ _ _ (by positivity) hz.1
  have hr : (z.2 / (2 ^ (p + p - b) : ℕ)).natAbs.size ≤ W + W + 1 :=
    gaussian_integer_div_bits _ _ _ (by positivity) hz.2
  have hp : p.size ≤ p := split_size_le p
  have hb : b.size ≤ b := split_size_le b
  have hpp : (p + p).size ≤ p + p := split_size_le _
  have hdelta : (p + p - b).size ≤ p + p := (split_size_le _).trans (Nat.sub_le _ _)
  have hpow : (2 ^ (p + p - b) : ℕ).size ≤ p + p + 1 := by rw [Nat.size_pow]; omega
  have m1 := gaussian_scan_int_mul_charge x.1 y.1
  have m2 := gaussian_scan_int_mul_charge x.2 y.2
  have m3 := gaussian_scan_int_mul_charge x.1 y.2
  have m4 := gaussian_scan_int_mul_charge x.2 y.1
  have mm1 : (gaussianScanIntMul x.1 y.1).charge ≤ 512 * S ^ 2 := by
    have h : x.1.natAbs.size + y.1.natAbs.size + 2 ≤ 2 * S := by dsimp [S]; omega
    have hh := Nat.mul_le_mul_left 128 (Nat.pow_le_pow_left h 2)
    nlinarith only [m1, hh]
  have mm2 : (gaussianScanIntMul x.2 y.2).charge ≤ 512 * S ^ 2 := by
    have h : x.2.natAbs.size + y.2.natAbs.size + 2 ≤ 2 * S := by dsimp [S]; omega
    have hh := Nat.mul_le_mul_left 128 (Nat.pow_le_pow_left h 2)
    nlinarith only [m2, hh]
  have mm3 : (gaussianScanIntMul x.1 y.2).charge ≤ 512 * S ^ 2 := by
    have h : x.1.natAbs.size + y.2.natAbs.size + 2 ≤ 2 * S := by dsimp [S]; omega
    have hh := Nat.mul_le_mul_left 128 (Nat.pow_le_pow_left h 2)
    nlinarith only [m3, hh]
  have mm4 : (gaussianScanIntMul x.2 y.1).charge ≤ 512 * S ^ 2 := by
    have h : x.2.natAbs.size + y.1.natAbs.size + 2 ≤ 2 * S := by dsimp [S]; omega
    have hh := Nat.mul_le_mul_left 128 (Nat.pow_le_pow_left h 2)
    nlinarith only [m4, hh]
  have d1 := gaussian_scan_int_div_charge z.1 (2 ^ (p + p - b))
  have d2 := gaussian_scan_int_div_charge z.2 (2 ^ (p + p - b))
  have dd1 : (gaussianScanIntDiv z.1 (2 ^ (p + p - b))).charge ≤ 512 * S ^ 2 := by
    have h : z.1.natAbs.size + (2 ^ (p + p - b) : ℕ).size + 2 ≤ 2 * S := by dsimp [S]; omega
    have hh := Nat.mul_le_mul_left 128 (Nat.pow_le_pow_left h 2)
    nlinarith only [d1, hh]
  have dd2 : (gaussianScanIntDiv z.2 (2 ^ (p + p - b))).charge ≤ 512 * S ^ 2 := by
    have h : z.2.natAbs.size + (2 ^ (p + p - b) : ℕ).size + 2 ≤ 2 * S := by dsimp [S]; omega
    have hh := Nat.mul_le_mul_left 128 (Nat.pow_le_pow_left h 2)
    nlinarith only [d2, hh]
  change (gaussianScanSplitProduct p b x y).charge ≤ 65536 * S ^ 2
  simp only [gaussianScanSplitProduct, gaussian_scan_int_mul_value, gaussianScanIntSub,
    gaussianScanIntAdd, gaussianScanNatAdd, gaussianScanNatSub,
    gaussian_scan_int_div_value, gaussianScanNatPow2]
  rw [show Nat.shiftLeft 1 (p + p - b) = 2 ^ (p + p - b) from gaussian_scan_pow2_value _]
  have hcopy : 4 * ((x.1 * y.1).natAbs.size + (x.2 * y.2).natAbs.size + 2) +
      4 * ((x.1 * y.2).natAbs.size + (x.2 * y.1).natAbs.size + 2) +
      4 * (p.size + p.size + 2) + 4 * ((p + p).size + b.size + 2) +
      (p + p - b + (p + p - b).size + 3) +
      8 * (p.size + b.size + x.1.natAbs.size + x.2.natAbs.size + y.1.natAbs.size + y.2.natAbs.size +
        z.1.natAbs.size + z.2.natAbs.size +
        (z.1 / (2 ^ (p + p - b) : ℕ)).natAbs.size +
        (z.2 / (2 ^ (p + p - b) : ℕ)).natAbs.size + 16) ≤ 512 * S := by
    dsimp only [S]
    obtain ⟨h1, h2⟩ := hx
    obtain ⟨h3, h4⟩ := hy
    omega
  change (gaussianScanIntMul x.1 y.1).charge + (gaussianScanIntMul x.2 y.2).charge +
    (gaussianScanIntMul x.1 y.2).charge + (gaussianScanIntMul x.2 y.1).charge +
    4 * ((x.1 * y.1).natAbs.size + (x.2 * y.2).natAbs.size + 2) +
    4 * ((x.1 * y.2).natAbs.size + (x.2 * y.1).natAbs.size + 2) +
    4 * (p.size + p.size + 2) + 4 * ((p + p).size + b.size + 2) +
    (p + p - b + (p + p - b).size + 3) +
    (gaussianScanIntDiv z.1 (2 ^ (p + p - b))).charge +
    (gaussianScanIntDiv z.2 (2 ^ (p + p - b))).charge +
    8 * (p.size + b.size + x.1.natAbs.size + x.2.natAbs.size + y.1.natAbs.size + y.2.natAbs.size +
      z.1.natAbs.size + z.2.natAbs.size +
      (z.1 / (2 ^ (p + p - b) : ℕ)).natAbs.size +
      (z.2 / (2 ^ (p + p - b) : ℕ)).natAbs.size + 16) ≤ _
  nlinarith only [mm1, mm2, mm3, mm4, dd1, dd2, hcopy, hlin]

private theorem split_work_words (a : ℕ) (x : GaussianDyadicScalar) (B b W : ℕ)
    (hw : GaussianSplitAllWorkBounded a x B b W) :
    let p := gaussianSplitPrecision B b
    x.1.natAbs.size ≤ W ∧
    GaussianScalarBits (gaussianIntegerDyadicExp (p + 3) (0, gaussianReducedAngle a x.2 p) 8 (p + 3)) W ∧
    GaussianScalarBits (gaussianIntegerDyadicExp a (x.1, 0) B p) W ∧
    GaussianScalarBits (gaussianReducedPhase a x.2 p) W ∧
    GaussianScalarBits (gaussianSplitExp a x B b) W := by
  let p := gaussianSplitPrecision B b
  obtain ⟨hr, _, _, _, _, _, _, hf, hp⟩ := hw
  have hn : 0 < gaussianExpTerms B (p + 2) := by unfold gaussianExpTerms; omega
  have hx : x.1.natAbs.size ≤ W := hr.1 0 hn _ (by simp [gaussianExpIntegerWork])
  refine ⟨hx, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact hf _ (by simp [gaussianPhaseFinishWork, gaussianShiftWork])
  · exact hf _ (by simp [gaussianPhaseFinishWork, gaussianShiftWork])
  · exact hp _ (by simp [gaussianSplitProductWork])
  · exact hp _ (by simp [gaussianSplitProductWork])
  · exact hp _ (by simp [gaussianSplitProductWork])
  · exact hp _ (by simp [gaussianSplitProductWork])
  · exact hp _ (by simp [gaussianSplitProductWork, gaussianShiftWork, gaussianSplitExp])
  · exact hp _ (by simp [gaussianSplitProductWork, gaussianShiftWork, gaussianSplitExp])

private theorem split_parameter_bounds (a B b m : ℕ) :
    let U := a + b + B + m + 128
    let p := gaussianSplitPrecision B b
    let n := gaussianExpTerms B (p + 2)
    let h := gaussianExpScale B
    let t := gaussianExpTerms 8 (p + 3 + 2)
    let k := gaussianExpScale 8
    n + h + 1 ≤ 32 * U ∧ a + B + p + n + h + 32 ≤ 32 * U ∧
    t + k + 1 ≤ 32 * U ∧ (p + 3) + 8 + (p + 3) + t + k + 32 ≤ 32 * U := by
  have hn := (gaussian_exp_parameter_bounds B (gaussianSplitPrecision B b)).2
  have ht := (gaussian_exp_parameter_bounds 8 (gaussianSplitPrecision B b + 3)).2
  have hsize : (B + 1).size ≤ B + 1 := split_size_le _
  have hh : gaussianExpScale B ≤ B + 2 := by unfold gaussianExpScale; omega
  norm_num only [show (8 + 1 : ℕ).size = 4 by decide] at ht
  have hk : gaussianExpScale 8 = 5 := by decide
  dsimp only
  rw [hk]
  dsimp only [gaussianSplitPrecision] at hn ht ⊢
  omega

private theorem split_public_budget (a B b : ℕ) (x : GaussianDyadicScalar) :
    let U := a + b + B + x.2.natAbs.size + 128
    2 ^ 48 * U * (65536 * (gaussianSplitSize a B b x) ^ 3 + U) ^ 2 ≤
      2 ^ 84 * U ^ 7 := by
  let U := a + b + B + x.2.natAbs.size + 128
  have hU : 128 ≤ U := by dsimp [U]; omega
  have hS : gaussianSplitSize a B b x ≤ U := by dsimp [gaussianSplitSize, U]; omega
  have hcube : U ≤ U ^ 3 := by
    simpa only [pow_one] using pow_le_pow_right₀ (show 1 ≤ U by omega) (by decide : 1 ≤ 3)
  have hW : 65536 * (gaussianSplitSize a B b x) ^ 3 + U ≤ 131072 * U ^ 3 := by
    have hh := Nat.mul_le_mul_left 65536 (Nat.pow_le_pow_left hS 3)
    omega
  change 2 ^ 48 * U * (65536 * (gaussianSplitSize a B b x) ^ 3 + U) ^ 2 ≤ _
  calc
    _ ≤ 2 ^ 48 * U * (131072 * U ^ 3) ^ 2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hW 2)
    _ = 2 ^ 82 * U ^ 7 := by ring
    _ ≤ 2 ^ 84 * U ^ 7 := Nat.mul_le_mul_right _ (by norm_num)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
/-- G263: erase the complete scanned split producer. -/
theorem gaussian_scan_split_exp_value (a : ℕ) (x : GaussianDyadicScalar) (B b : ℕ) :
    (gaussianScanSplitExp a x B b).value = gaussianSplitExp a x B b := by
  have hp : b + (B + B) + 4 = gaussianSplitPrecision B b := by
    unfold gaussianSplitPrecision
    omega
  have exp_value (aa : ℕ) (xx : GaussianDyadicScalar) (BB bb : ℕ) :
      (gaussianScanIntegerExp aa xx BB bb).value.value = gaussianIntegerDyadicExp aa xx BB bb := by
    rw [gaussian_scan_integer_exp_value, gaussian_counted_integer_exp_value, gaussian_integer_dyadic_exp_eq]
  simp only [gaussianScanSplitExp, gaussianScanNatAdd, hp,
    exp_value, gaussian_scan_reduced_angle_value, gaussian_scan_split_phase_finish_value]
  exact gaussian_scan_split_product_value (gaussianSplitPrecision B b) b
    (gaussianIntegerDyadicExp a (x.1, 0) B (gaussianSplitPrecision B b))
    (gaussianReducedPhase a x.2 (gaussianSplitPrecision B b)) (by unfold gaussianSplitPrecision; omega)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
/-- G264: all nine original work scopes pay for the complete executed scan. -/
theorem gaussian_scan_split_exp_charge (a : ℕ) (x : GaussianDyadicScalar) (B b W : ℕ)
    (hw : GaussianSplitAllWorkBounded a x B b W) :
    let U := a + b + B + x.2.natAbs.size + 128
    (gaussianScanSplitExp a x B b).charge ≤ 2 ^ 48 * U * (W + U) ^ 2 := by
  let U := a + b + B + x.2.natAbs.size + 128
  let T := W + U
  let p := gaussianSplitPrecision B b
  let r := gaussianIntegerDyadicExp a (x.1, 0) B p
  let e := gaussianIntegerDyadicExp (p + 3) (0, gaussianReducedAngle a x.2 p) 8 (p + 3)
  let q := gaussianReducedPhase a x.2 p
  have hU : 128 ≤ U := by dsimp [U]; omega
  have hT : 128 ≤ T := by dsimp [T]; omega
  have hTT : T ≤ T ^ 2 := by nlinarith only [hT]
  have hUT : T ^ 2 ≤ U * T ^ 2 := Nat.le_mul_of_pos_left _ (by omega)
  have hp : p + 16 ≤ 2 * U := by dsimp [p, gaussianSplitPrecision, U]; omega
  have hpb : p + b + 16 ≤ 3 * U := by dsimp [p, gaussianSplitPrecision, U]; omega
  have hpraw : b + (B + B) + 4 = p := by dsimp [p, gaussianSplitPrecision]; omega
  obtain ⟨hx, he, hr, hq, hout⟩ := split_work_words a x B b W hw
  obtain ⟨hreal, h5, h239, hpi, hred, hang, hphase, _, _⟩ := hw
  obtain ⟨hn, hsum, hpn, hpsum⟩ := split_parameter_bounds a B b x.2.natAbs.size
  change gaussianExpTerms B (p + 2) + gaussianExpScale B + 1 ≤ 32 * U at hn
  change a + B + p + gaussianExpTerms B (p + 2) + gaussianExpScale B + 32 ≤ 32 * U at hsum
  change gaussianExpTerms 8 (p + 3 + 2) + gaussianExpScale 8 + 1 ≤ 32 * U at hpn
  change (p + 3) + 8 + (p + 3) + gaussianExpTerms 8 (p + 3 + 2) + gaussianExpScale 8 + 32 ≤ 32 * U at hpsum
  have exp_value (aa : ℕ) (xx : GaussianDyadicScalar) (BB bb : ℕ) :
      (gaussianScanIntegerExp aa xx BB bb).value.value = gaussianIntegerDyadicExp aa xx BB bb := by
    rw [gaussian_scan_integer_exp_value, gaussian_counted_integer_exp_value, gaussian_integer_dyadic_exp_eq]
  have phase_value : (gaussianScanSplitPhaseFinish p e).value = q :=
    gaussian_scan_split_phase_finish_value p e
  have product_value : (gaussianScanSplitProduct p b r q).value = gaussianSplitExp a x B b :=
    gaussian_scan_split_product_value p b r q (by dsimp [p, gaussianSplitPrecision]; omega)
  have real_fee := gaussian_scan_integer_exp_certificate a (x.1, 0) B p W hreal
  have real_fee' : (gaussianScanIntegerExp a (x.1, 0) B p).charge ≤
      2 ^ 43 * U * T ^ 2 := by
    apply real_fee.trans
    calc
      _ ≤ 268435456 * (32 * U) * (32 * T) ^ 2 := by
        apply Nat.mul_le_mul (Nat.mul_le_mul_left 268435456 hn)
        apply Nat.pow_le_pow_left
        dsimp only [T]
        omega
      _ = _ := by ring
  have phase_fee := gaussian_scan_integer_exp_certificate (p + 3)
    (0, gaussianReducedAngle a x.2 p) 8 (p + 3) W hphase
  have phase_fee' :
      (gaussianScanIntegerExp (p + 3) (0, gaussianReducedAngle a x.2 p) 8 (p + 3)).charge ≤
      2 ^ 43 * U * T ^ 2 := by
    apply phase_fee.trans
    calc
      _ ≤ 268435456 * (32 * U) * (32 * T) ^ 2 := by
        apply Nat.mul_le_mul (Nat.mul_le_mul_left 268435456 hpn)
        apply Nat.pow_le_pow_left
        dsimp only [T]
        omega
      _ = _ := by ring
  have angle_fee := gaussian_scan_reduced_angle_charge a x.2 p W h5 h239 hpi hred hang
  have angle_fee' : (gaussianScanReducedAngle a x.2 p).charge ≤ 2 ^ 30 * U * T ^ 2 := by
    apply angle_fee.trans
    calc
      _ ≤ 1048576 * (2 * U) * (8 * T) ^ 2 := by
        apply Nat.mul_le_mul
        · apply Nat.mul_le_mul_left
          dsimp only [p, gaussianSplitPrecision, U]
          omega
        · apply Nat.pow_le_pow_left
          dsimp only [p, gaussianSplitPrecision, U, T]
          omega
      _ ≤ 2 ^ 30 * U * T ^ 2 := by nlinarith only [Nat.zero_le (U * T ^ 2)]
  have finish_fee := gaussian_scan_split_phase_finish_charge p W e he
  have finish_fee' : (gaussianScanSplitPhaseFinish p e).charge ≤ 2 ^ 20 * U * T ^ 2 := by
    apply finish_fee.trans
    calc
      _ ≤ 16384 * (2 * T) ^ 2 := by
        apply Nat.mul_le_mul_left
        apply Nat.pow_le_pow_left
        dsimp only [T]
        omega
      _ ≤ 2 ^ 20 * U * T ^ 2 := by nlinarith only [hUT]
  have product_fee := gaussian_scan_split_product_charge p b W r q hr hq
  have product_fee' : (gaussianScanSplitProduct p b r q).charge ≤ 2 ^ 20 * U * T ^ 2 := by
    apply product_fee.trans
    calc
      _ ≤ 65536 * (3 * T) ^ 2 := by
        apply Nat.mul_le_mul_left
        apply Nat.pow_le_pow_left
        dsimp only [T]
        omega
      _ ≤ 2 ^ 20 * U * T ^ 2 := by nlinarith only [hUT]
  have ha : a.size ≤ U := (split_size_le a).trans (by dsimp [U]; omega)
  have hB : B.size ≤ U := (split_size_le B).trans (by dsimp [U]; omega)
  have hb : b.size ≤ U := (split_size_le b).trans (by dsimp [U]; omega)
  have hBB : (B + B).size ≤ 2 * U := (split_size_le _).trans (by dsimp [U]; omega)
  have hbp : (b + (B + B)).size ≤ 2 * U := (split_size_le _).trans (by dsimp [U]; omega)
  have hps : p.size ≤ 2 * U := (split_size_le _).trans (by omega)
  have hpps : (p + 3).size ≤ 2 * U := (split_size_le _).trans (by omega)
  have him : x.2.natAbs.size ≤ U := by dsimp [U]; omega
  have hl := hout.1
  have hh := hout.2
  have header :
      4 * (B.size + B.size + 2) + 4 * (b.size + (B + B).size + 2) +
      4 * ((b + (B + B)).size + (4 : ℕ).size + 2) +
      4 * (p.size + (3 : ℕ).size + 2) +
      8 * (a.size + B.size + b.size + x.1.natAbs.size + x.2.natAbs.size + p.size +
        (p + 3).size + (gaussianSplitExp a x B b).1.natAbs.size +
        (gaussianSplitExp a x B b).2.natAbs.size + 16) ≤ 1024 * T := by
    norm_num only [show (4 : ℕ).size = 3 by decide, show (3 : ℕ).size = 2 by decide]
    dsimp only [T]
    omega
  have header' : 1024 * T ≤ 1024 * U * T ^ 2 := by nlinarith only [hTT, hUT]
  change (gaussianScanSplitExp a x B b).charge ≤ 2 ^ 48 * U * T ^ 2
  simp only [gaussianScanSplitExp, gaussianScanNatAdd, hpraw,
    gaussian_scan_reduced_angle_value, exp_value]
  change 4 * (B.size + B.size + 2) + 4 * (b.size + (B + B).size + 2) +
    4 * ((b + (B + B)).size + (4 : ℕ).size + 2) +
    (gaussianScanIntegerExp a (x.1, 0) B p).charge +
    (gaussianScanReducedAngle a x.2 p).charge + 4 * (p.size + (3 : ℕ).size + 2) +
    (gaussianScanIntegerExp (p + 3) (0, gaussianReducedAngle a x.2 p) 8 (p + 3)).charge +
    (gaussianScanSplitPhaseFinish p e).charge +
    (gaussianScanSplitProduct p b r (gaussianScanSplitPhaseFinish p e).value).charge +
    8 * (a.size + B.size + b.size + x.1.natAbs.size + x.2.natAbs.size + p.size +
      (p + 3).size +
      (gaussianScanSplitProduct p b r (gaussianScanSplitPhaseFinish p e).value).value.1.natAbs.size +
      (gaussianScanSplitProduct p b r (gaussianScanSplitPhaseFinish p e).value).value.2.natAbs.size + 16) ≤ _
  rw [phase_value, product_value]
  nlinarith only [real_fee', phase_fee', angle_fee', finish_fee', product_fee', header, header']

/-- G265: the real-part promise supplies every data-word bound internally. -/
theorem gaussian_scan_split_exp_certificate (a : ℕ) (x : GaussianDyadicScalar) (B b : ℕ)
    (hx : |(gaussianScalarDecode a x).re| ≤ (B : ℝ)) :
    let r := gaussianScanSplitExp a x B b
    let U := a + b + B + x.2.natAbs.size + 128
    r.value = gaussianSplitExp a x B b ∧
    ‖gaussianScalarDecode b r.value - Complex.exp (gaussianScalarDecode a x)‖ ≤ 2 / (2 : ℝ) ^ b ∧
    GaussianScalarBits r.value (b + 2 * B + 3) ∧ r.charge ≤ 2 ^ 84 * U ^ 7 := by
  have hv := gaussian_scan_split_exp_value a x B b
  refine ⟨hv, ?_, ?_, ?_⟩
  · rw [hv]
    exact gaussian_split_exp_error a B b x hx
  · rw [hv]
    exact gaussian_split_exp_output_bits a B b x hx
  · exact (gaussian_scan_split_exp_charge a x B b _ (gaussian_split_all_work_bits a B b x hx)).trans
      (split_public_budget a B b x)

end QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim
