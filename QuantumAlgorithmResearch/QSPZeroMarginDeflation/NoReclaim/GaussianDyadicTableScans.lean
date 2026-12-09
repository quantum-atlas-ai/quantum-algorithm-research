import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim.GaussianDyadicTableScanModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicOptimizedArithmetic
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicAccuracy
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim.GaussianDyadicPiScans
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim.GaussianDyadicExpCalls
set_option backward.isDefEq.respectTransparency false
/-! Erasure and scan bounds for the materialized direct table. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim
open scoped BigOperators

theorem gaussian_scan_table_angle_value (pi : GaussianLogFraction) (p level j : ℕ) :
    (gaussianScanTableAngle pi p level j).value = gaussianIntegerPhaseAngle pi p level j := by
  simp only [gaussianScanTableAngle, gaussian_scan_pow2_value, gaussianScanNatCast,
    gaussianScanNatAdd, gaussian_scan_nat_mul_value, gaussian_scan_int_mul_value,
    gaussian_scan_int_div_value, gaussianIntegerPhaseAngle, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat]

private theorem table_size_le (x : ℕ) : x.size ≤ x := Nat.size_le.mpr Nat.lt_two_pow_self

set_option maxHeartbeats 1000000 in
theorem gaussian_scan_table_angle_charge (pi : GaussianLogFraction) (p level j W : ℕ)
    (h : ∀ z ∈ gaussianPhaseAngleWork pi p level j, z.natAbs.size ≤ W) :
    (gaussianScanTableAngle pi p level j).charge ≤ 16384 * (W + p + level + 32) ^ 2 := by
  let K := W + p + level + 32
  have hK : 32 ≤ K := by dsimp [K]; omega
  have hsquare : K ≤ K ^ 2 := by nlinarith only [hK]
  have hn : pi.numerator.natAbs.size ≤ W := h _ (by simp [gaussianPhaseAngleWork])
  have hd : pi.denominator.size ≤ W := by
    simpa only [Int.natAbs_natCast] using h (pi.denominator : ℤ) (by simp [gaussianPhaseAngleWork])
  have hj : j.size ≤ W := by
    simpa only [Int.natAbs_natCast] using h (j : ℤ) (by simp [gaussianPhaseAngleWork])
  have hscale : (2 ^ p : ℕ).size ≤ W := by
    simpa only [Int.natAbs_pow, show (2 : ℤ).natAbs = 2 from rfl] using
      h ((2 : ℤ) ^ p) (by simp [gaussianPhaseAngleWork])
  have hpower : (2 ^ (level + 1) : ℕ).size ≤ W := by
    simpa only [Int.natAbs_pow, show (2 : ℤ).natAbs = 2 from rfl] using
      h ((2 : ℤ) ^ (level + 1)) (by simp [gaussianPhaseAngleWork])
  have hden : (pi.denominator * 2 ^ (level + 1)).size ≤ W := by
    simpa only [Int.natAbs_natCast] using
      h ((pi.denominator * 2 ^ (level + 1) : ℕ) : ℤ) (by simp [gaussianPhaseAngleWork])
  have ht : (-2 * pi.numerator).natAbs.size ≤ W := h _ (by simp [gaussianPhaseAngleWork])
  have hnum : (-2 * pi.numerator * j).natAbs.size ≤ W := h _ (by simp [gaussianPhaseAngleWork])
  have hscaled : ((2 : ℤ) ^ p * (-2 * pi.numerator * j)).natAbs.size ≤ W :=
    h _ (by simp [gaussianPhaseAngleWork])
  have hout : (gaussianIntegerPhaseAngle pi p level j).natAbs.size ≤ W :=
    h _ (by simp [gaussianPhaseAngleWork])
  have fden : (gaussianScanNatMul pi.denominator (2 ^ (level + 1))).charge ≤ 512 * K ^ 2 := by
    apply (gaussian_scan_nat_mul_charge _ _).trans
    calc
      _ ≤ 128 * (2 * K) ^ 2 := by gcongr; dsimp [K]; omega
      _ = _ := by ring
  have fmul (x y : ℤ) (hx : x.natAbs.size ≤ W + 2) (hy : y.natAbs.size ≤ W + 2) :
      (gaussianScanIntMul x y).charge ≤ 512 * K ^ 2 := by
    apply (gaussian_scan_int_mul_charge x y).trans
    calc
      _ ≤ 128 * (2 * K) ^ 2 := by gcongr; dsimp [K]; omega
      _ = _ := by ring
  have f1 := fmul (-2) pi.numerator
    (by change (2 : ℕ).size ≤ W + 2; rw [show (2 : ℕ).size = 2 from rfl]; omega) (by omega)
  have f2 := fmul (-2 * pi.numerator) j (by omega)
    (by simpa only [Int.natAbs_natCast] using (by omega : j.size ≤ W + 2))
  have f3 := fmul ((2 : ℤ) ^ p) (-2 * pi.numerator * j)
    (by simpa only [Int.natAbs_pow, show (2 : ℤ).natAbs = 2 from rfl] using
      (by omega : (2 ^ p : ℕ).size ≤ W + 2))
    (by omega)
  have fdiv : (gaussianScanIntDiv ((2 : ℤ) ^ p * (-2 * pi.numerator * j))
      (pi.denominator * 2 ^ (level + 1))).charge ≤ 512 * K ^ 2 := by
    apply (gaussian_scan_int_div_charge _ _).trans
    calc
      _ ≤ 128 * (2 * K) ^ 2 := by gcongr; dsimp [K]; omega
      _ = _ := by ring
  have hp := table_size_le p
  have hl := table_size_le level
  have hl1 := table_size_le (level + 1)
  simp only [gaussianScanTableAngle, gaussian_scan_pow2_value, gaussianScanNatCast,
    gaussianScanNatAdd, gaussian_scan_nat_mul_value, gaussian_scan_int_mul_value,
    gaussian_scan_int_div_value, Nat.cast_pow, Nat.cast_ofNat]
  change (p + p.size + 3) + ((2 ^ p : ℕ).size + 1) +
    4 * (level.size + (1 : ℕ).size + 2) + (level + 1 + (level + 1).size + 3) +
    (gaussianScanNatMul pi.denominator (2 ^ (level + 1))).charge + (j.size + 1) +
    (gaussianScanIntMul (-2) pi.numerator).charge +
    (gaussianScanIntMul (-2 * pi.numerator) j).charge +
    (gaussianScanIntMul ((2 : ℤ) ^ p) (-2 * pi.numerator * j)).charge +
    (gaussianScanIntDiv ((2 : ℤ) ^ p * (-2 * pi.numerator * j))
      (pi.denominator * 2 ^ (level + 1))).charge +
    8 * (p.size + level.size + j.size + pi.numerator.natAbs.size + pi.denominator.size +
      (gaussianIntegerPhaseAngle pi p level j).natAbs.size + 8) ≤ 16384 * K ^ 2
  norm_num only [show (1 : ℕ).size = 1 by decide]
  have hlinear : p + p.size + 3 + ((2 ^ p : ℕ).size + 1) +
      4 * (level.size + 1 + 2) + (level + 1 + (level + 1).size + 3) + (j.size + 1) +
      8 * (p.size + level.size + j.size + pi.numerator.natAbs.size + pi.denominator.size +
        (gaussianIntegerPhaseAngle pi p level j).natAbs.size + 8) ≤ 64 * K := by
    dsimp [K]; omega
  omega

theorem gaussian_scan_table_clamp_bits (b : ℕ) (n : ℤ) :
    (gaussianScanTableClamp (-(2 : ℤ) ^ b) ((2 : ℤ) ^ b) n).value.natAbs.size ≤ b + 1 := by
  have hh : |(gaussianScanTableClamp (-(2 : ℤ) ^ b) ((2 : ℤ) ^ b) n).value| ≤
      (2 : ℤ) ^ b := by
    apply abs_le.mpr
    change -(2 : ℤ) ^ b ≤ max (-(2 : ℤ) ^ b) (min ((2 : ℤ) ^ b) n) ∧
      max (-(2 : ℤ) ^ b) (min ((2 : ℤ) ^ b) n) ≤ (2 : ℤ) ^ b
    have hpos : (0 : ℤ) ≤ 2 ^ b := by positivity
    exact ⟨le_max_left _ _, max_le (by omega) (min_le_left _ _)⟩
  have hc : ((gaussianScanTableClamp (-(2 : ℤ) ^ b) ((2 : ℤ) ^ b) n).value.natAbs : ℤ) ≤
      ((2 ^ b : ℕ) : ℤ) := by
    simpa only [Int.natCast_natAbs, Nat.cast_pow, Nat.cast_ofNat] using hh
  have hn : (gaussianScanTableClamp (-(2 : ℤ) ^ b) ((2 : ℤ) ^ b) n).value.natAbs ≤ 2 ^ b := by
    exact_mod_cast hc
  simpa only [Nat.size_pow] using Nat.size_le_size hn

theorem gaussian_scan_direct_twiddle_bits (pi : GaussianLogFraction) (b level j : ℕ) :
    GaussianScalarBits (gaussianScanDirectTwiddle pi b level j).value (b + 1) := by
  simp only [gaussianScanDirectTwiddle, gaussian_scan_pow2_value, gaussianScanNatCast,
    gaussianScanIntNeg, Nat.cast_pow, Nat.cast_ofNat]
  exact ⟨gaussian_scan_table_clamp_bits b _, gaussian_scan_table_clamp_bits b _⟩

theorem gaussian_scan_direct_row_size (pi : GaussianLogFraction) (b level : ℕ) :
    (gaussianScanDirectRow pi b level).value.size = 2 ^ level := by
  simp [gaussianScanDirectRow, gaussian_scan_pow2_value]

theorem gaussian_scan_direct_storage_shaped (b k : ℕ) :
    GaussianFFTTableShaped (gaussianScanDirectStorage b k).table := by
  intro l
  simp only [gaussianScanDirectStorage, Vector.getElem_map, Vector.getElem_ofFn]
  exact gaussian_scan_direct_row_size _ _ _

/-- Empty tables still perform the single pi computation and its setup. -/
theorem gaussian_scan_direct_storage_zero_charge (b : ℕ) :
    (gaussianScanDirectStorage b 0).charge =
      (gaussianScanNatAdd b 4).charge + (gaussianScanIntegerPi (b + 4)).charge +
        64 * (b.size + 8) := by
  simp only [gaussianScanDirectStorage, gaussianScanNatAdd, Nat.size_zero, add_zero,
    Finset.univ_eq_empty, Finset.sum_empty]

private theorem table_precision_drop (b : ℕ) (z : ℤ) :
    gaussianShiftScalar (b + 4) b z = z / 16 := by
  simp only [gaussianShiftScalar, show ¬ b + 4 ≤ b by omega, ite_false,
    show b + 4 - b = 4 by omega]
  rfl

set_option maxHeartbeats 1500000 in
private theorem table_twiddle_fee_from_exp (b level j W : ℕ)
    (h : GaussianDirectPhaseWorkBounded b level j W)
    (hv : (gaussianScanIntegerExp (b + 4)
      (0, gaussianIntegerPhaseAngle (gaussianIntegerPi (b + 4)) (b + 4) level j) 8 (b + 4)).value.value =
      gaussianIntegerDyadicExp (b + 4)
        (0, gaussianIntegerPhaseAngle (gaussianIntegerPi (b + 4)) (b + 4) level j) 8 (b + 4))
    (heFee : (gaussianScanIntegerExp (b + 4)
      (0, gaussianIntegerPhaseAngle (gaussianIntegerPi (b + 4)) (b + 4) level j) 8 (b + 4)).charge ≤
      268435456 * (b + 84) * (W + 3 * b + 131) ^ 2) :
    (gaussianScanDirectTwiddle (gaussianIntegerPi (b + 4)) b level j).charge ≤
      2 ^ 40 * (b + 128) * (W + b + level + 128) ^ 2 := by
  let pi := gaussianIntegerPi (b + 4)
  let y := gaussianIntegerPhaseAngle pi (b + 4) level j
  let e := gaussianIntegerDyadicExp (b + 4) (0, y) 8 (b + 4)
  let K := W + b + level + 128
  have hK : 128 ≤ K := by dsimp [K]; omega
  have hKsq : K ≤ K ^ 2 := by nlinarith only [hK]
  have ha := h.2.2.2.1
  have hr := h.2.2.2.2.2.2.2.1
  have hi := h.2.2.2.2.2.2.2.2
  have hn : pi.numerator.natAbs.size ≤ W := ha _ (by simp [gaussianPhaseAngleWork, pi])
  have hd : pi.denominator.size ≤ W := by
    simpa only [Int.natAbs_natCast] using ha (pi.denominator : ℤ) (by simp [gaussianPhaseAngleWork, pi])
  have hj : j.size ≤ W := by
    simpa only [Int.natAbs_natCast] using ha (j : ℤ) (by simp [gaussianPhaseAngleWork])
  have he1 : e.1.natAbs.size ≤ W := hr _ (by simp [gaussianShiftWork, e, y, pi])
  have he2 : e.2.natAbs.size ≤ W := hi _ (by simp [gaussianShiftWork, e, y, pi])
  have hd1 : (e.1 / 16).natAbs.size ≤ W := by
    rw [← table_precision_drop b]
    exact hr _ (by simp [gaussianShiftWork, e, y, pi])
  have hd2 : (e.2 / 16).natAbs.size ≤ W := by
    rw [← table_precision_drop b]
    exact hi _ (by simp [gaussianShiftWork, e, y, pi])
  have fangle : (gaussianScanTableAngle pi (b + 4) level j).charge ≤ 16384 * K ^ 2 :=
    (gaussian_scan_table_angle_charge pi (b + 4) level j W ha).trans (by gcongr; dsimp [K]; omega)
  have fdiv (z : ℤ) (hz : z.natAbs.size ≤ W) :
      (gaussianScanIntDiv z 16).charge ≤ 512 * K ^ 2 := by
    apply (gaussian_scan_int_div_charge z 16).trans
    calc
      _ ≤ 128 * (2 * K) ^ 2 := by
        gcongr
        rw [show (16 : ℕ).size = 5 from rfl]
        dsimp [K]; omega
      _ = _ := by ring
  have fre := fdiv e.1 he1
  have fim := fdiv e.2 he2
  have hscale : ((2 : ℤ) ^ b).natAbs.size = b + 1 := by
    norm_num only [Int.natAbs_pow, show (2 : ℤ).natAbs = 2 from rfl, Nat.size_pow]
  have hb := table_size_le b
  have hl := table_size_le level
  have fexp : (gaussianScanIntegerExp (b + 4) (0, y) 8 (b + 4)).charge ≤
      2415919104 * (b + 128) * K ^ 2 := by
    calc
      _ ≤ 268435456 * (b + 84) * (W + 3 * b + 131) ^ 2 := heFee
      _ ≤ 268435456 * (b + 128) * (3 * K) ^ 2 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 268435456 (by omega : b + 84 ≤ b + 128))
          (Nat.pow_le_pow_left (by dsimp [K]; omega : W + 3 * b + 131 ≤ 3 * K) 2)
      _ = _ := by ring
  simp only [gaussianScanDirectTwiddle, gaussianScanNatAdd, gaussian_scan_table_angle_value,
    hv, gaussian_scan_int_div_value, gaussian_scan_pow2_value, gaussianScanNatCast,
    gaussianScanIntNeg]
  change 4 * (b.size + (4 : ℕ).size + 2) +
    (gaussianScanTableAngle pi (b + 4) level j).charge +
    (gaussianScanIntegerExp (b + 4) (0, y) 8 (b + 4)).charge +
    (gaussianScanIntDiv e.1 16).charge + (gaussianScanIntDiv e.2 16).charge +
    (b + b.size + 3) + ((2 ^ b : ℕ).size + 1) + 2 * (((2 : ℤ) ^ b).natAbs.size + 1) +
    8 * ((-((2 : ℤ) ^ b)).natAbs.size + ((2 : ℤ) ^ b).natAbs.size + (e.1 / 16).natAbs.size + 4) +
    8 * ((-((2 : ℤ) ^ b)).natAbs.size + ((2 : ℤ) ^ b).natAbs.size + (e.2 / 16).natAbs.size + 4) +
    8 * (b.size + level.size + j.size + pi.numerator.natAbs.size + pi.denominator.size +
      e.1.natAbs.size + e.2.natAbs.size + (e.1 / 16).natAbs.size + (e.2 / 16).natAbs.size + 8) ≤
      2 ^ 40 * (b + 128) * K ^ 2
  rw [Int.natAbs_neg, hscale, Nat.size_pow, show (4 : ℕ).size = 3 from rfl]
  have hlinear : 4 * (b.size + 3 + 2) + (b + b.size + 3) + (b + 1 + 1) +
      2 * (b + 1 + 1) + 8 * (b + 1 + (b + 1) + (e.1 / 16).natAbs.size + 4) +
      8 * (b + 1 + (b + 1) + (e.2 / 16).natAbs.size + 4) +
      8 * (b.size + level.size + j.size + pi.numerator.natAbs.size + pi.denominator.size +
        e.1.natAbs.size + e.2.natAbs.size + (e.1 / 16).natAbs.size + (e.2 / 16).natAbs.size + 8) ≤
      256 * K := by dsimp [K]; omega
  have hlarge : K ^ 2 ≤ (b + 128) * K ^ 2 := by nlinarith only [Nat.zero_le (b * K ^ 2)]
  norm_num only [show 2 ^ 40 = (1099511627776 : ℕ) from rfl]
  nlinarith only [fangle, fexp, fre, fim, hlinear, hKsq, hlarge]

set_option maxHeartbeats 1000000 in
private theorem table_row_fee_from_entries (pi : GaussianLogFraction) (b level A : ℕ)
    (hA : b + level + 128 ≤ A)
    (hn : pi.numerator.natAbs.size ≤ 16 * A ^ 2)
    (hd : pi.denominator.size ≤ 16 * A ^ 2)
    (hf : ∀ j : Fin (2 ^ level),
      (gaussianScanDirectTwiddle pi b level j.val).charge ≤ 2 ^ 60 * A ^ 5) :
    (gaussianScanDirectRow pi b level).charge ≤ 2 ^ 61 * 2 ^ level * A ^ 5 := by
  have hA1 : 1 ≤ A := by omega
  have hA2 : A ≤ A ^ 2 := by nlinarith only [hA1]
  have hA5 : A ^ 2 ≤ A ^ 5 := pow_le_pow_right₀ hA1 (by decide : 2 ≤ 5)
  let F (j : ℕ) := (gaussianScanDirectTwiddle pi b level j).charge +
      8 * (j.size + level.size + pi.numerator.natAbs.size + pi.denominator.size +
        (gaussianScanDirectTwiddle pi b level j).value.1.natAbs.size +
        (gaussianScanDirectTwiddle pi b level j).value.2.natAbs.size + 8)
  have hb := table_size_le b
  have hl := table_size_le level
  have hpoint (j : Fin (2 ^ level)) :
      (gaussianScanDirectTwiddle pi b level j.val).charge +
        8 * (j.val.size + level.size + pi.numerator.natAbs.size + pi.denominator.size +
          (gaussianScanDirectTwiddle pi b level j.val).value.1.natAbs.size +
          (gaussianScanDirectTwiddle pi b level j.val).value.2.natAbs.size + 8) ≤
      (2 ^ 60 + 512) * A ^ 5 := by
    have hj : j.val.size ≤ level := Nat.size_le.mpr j.isLt
    have hv := gaussian_scan_direct_twiddle_bits pi b level j.val
    have hcopy : 8 * (j.val.size + level.size + pi.numerator.natAbs.size + pi.denominator.size +
        (gaussianScanDirectTwiddle pi b level j.val).value.1.natAbs.size +
        (gaussianScanDirectTwiddle pi b level j.val).value.2.natAbs.size + 8) ≤ 512 * A ^ 2 := by
      have hv1 := hv.1
      have hv2 := hv.2
      omega
    have hfee := hf j
    calc
      _ ≤ 2 ^ 60 * A ^ 5 + 512 * A ^ 5 :=
        Nat.add_le_add hfee (hcopy.trans (Nat.mul_le_mul_left 512 hA5))
      _ = _ := by ring
  have hsum := Finset.sum_le_sum (fun (j : Fin (2 ^ level)) (_ : j ∈ Finset.univ) => hpoint j)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  change (∑ j : Fin (2 ^ level), F j.val) ≤ 2 ^ level * ((2 ^ 60 + 512) * A ^ 5) at hsum
  rw [Fin.sum_univ_eq_sum_range F] at hsum
  have hlength : 1 ≤ 2 ^ level := Nat.one_le_two_pow
  have hheader : level + level.size + 3 + 64 * (b.size + level.size + (level + 1) + 8) ≤
      256 * A ^ 2 := by omega
  have hheader' : level + level.size + 3 + 64 * (b.size + level.size + (level + 1) + 8) ≤
      256 * 2 ^ level * A ^ 5 := by
    calc
      _ ≤ 256 * A ^ 2 := hheader
      _ ≤ 256 * (2 ^ level * A ^ 5) := Nat.mul_le_mul_left 256
        (hA5.trans (by simpa only [one_mul] using Nat.mul_le_mul_right (A ^ 5) hlength))
      _ = _ := by ring
  unfold gaussianScanDirectRow
  simp only [Vector.getElem_ofFn]
  change (gaussianScanNatPow2 level).charge +
    64 * (b.size + level.size + (gaussianScanNatPow2 level).value.size + 8) +
    (∑ j : Fin (gaussianScanNatPow2 level).value, F j.val) ≤ _
  rw [Fin.sum_univ_eq_sum_range F]
  simp only [gaussian_scan_pow2_value]
  change level + level.size + 3 + 64 * (b.size + level.size + (2 ^ level : ℕ).size + 8) +
    (∑ j ∈ Finset.range (2 ^ level), ((gaussianScanDirectTwiddle pi b level j).charge +
      8 * (j.size + level.size + pi.numerator.natAbs.size + pi.denominator.size +
        (gaussianScanDirectTwiddle pi b level j).value.1.natAbs.size +
        (gaussianScanDirectTwiddle pi b level j).value.2.natAbs.size + 8))) ≤ _
  rw [Nat.size_pow]
  calc
    _ ≤ 256 * 2 ^ level * A ^ 5 + 2 ^ level * ((2 ^ 60 + 512) * A ^ 5) :=
      Nat.add_le_add hheader' hsum
    _ = (2 ^ 60 + 768) * 2 ^ level * A ^ 5 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num))

private theorem table_geometric_sum (k : ℕ) :
    (∑ l : Fin k, 2 ^ l.val) + 1 = 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [pow_succ]
    omega

set_option maxHeartbeats 1200000 in
private theorem table_storage_fee_from_rows (b k : ℕ)
    (hr : ∀ l : Fin k,
      (gaussianScanDirectRow (gaussianIntegerPi (b + 4)) b l.val).charge ≤
        2 ^ 61 * 2 ^ l.val * (b + k + 128) ^ 5) :
    (gaussianScanDirectStorage b k).charge ≤ 2 ^ 64 * 2 ^ k * (b + k + 128) ^ 5 := by
  unfold gaussianScanDirectStorage
  dsimp only [gaussianScanNatAdd]
  generalize hp : gaussianScanIntegerPi (b + 4) = pi
  have hvalue : pi.value = gaussianIntegerPi (b + 4) := by
    rw [← hp]
    exact gaussian_scan_integer_pi_value _
  rw [hvalue]
  let A := b + k + 128
  have hA : 128 ≤ A := by dsimp [A]; omega
  have hA1 : 1 ≤ A := by omega
  have hA5 : A ≤ A ^ 5 := by
    simpa only [pow_one] using pow_le_pow_right₀ hA1 (by decide : 1 ≤ 5)
  have hN : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hNA : A ≤ 2 ^ k * A ^ 5 := hA5.trans
    (by simpa only [one_mul] using Nat.mul_le_mul_right (A ^ 5) hN)
  have hb := table_size_le b
  have hk := table_size_le k
  have hpi : (gaussianScanIntegerPi (b + 4)).charge ≤ 2 ^ 40 * A ^ 5 :=
    (gaussian_scan_integer_pi_charge (b + 4)).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp [A]; omega : b + 4 + 16 ≤ A) 5))
  rw [hp] at hpi
  have hpoint (l : Fin k) :
      (gaussianScanDirectRow (gaussianIntegerPi (b + 4)) b l.val).charge +
        8 * (l.val.size + k.size + (2 ^ l.val : ℕ).size + 8) ≤
      (2 ^ 61 + 64) * 2 ^ l.val * A ^ 5 := by
    have hl := table_size_le l.val
    have hentry := hr l
    have hpow : 1 ≤ 2 ^ l.val := Nat.one_le_two_pow
    have hcopy : 8 * (l.val.size + k.size + (2 ^ l.val : ℕ).size + 8) ≤ 64 * A := by
      rw [Nat.size_pow]
      have := l.isLt
      dsimp [A]; omega
    have hmore : A ≤ 2 ^ l.val * A ^ 5 := hA5.trans
      (by simpa only [one_mul] using Nat.mul_le_mul_right (A ^ 5) hpow)
    change (gaussianScanDirectRow (gaussianIntegerPi (b + 4)) b l.val).charge ≤
      2 ^ 61 * 2 ^ l.val * A ^ 5 at hentry
    calc
      _ ≤ 2 ^ 61 * 2 ^ l.val * A ^ 5 + 64 * (2 ^ l.val * A ^ 5) :=
        Nat.add_le_add hentry (hcopy.trans (Nat.mul_le_mul_left 64 hmore))
      _ = _ := by ring
  have hsum := Finset.sum_le_sum (fun (l : Fin k) (_ : l ∈ Finset.univ) => hpoint l)
  have hsum' : (∑ l : Fin k,
      ((gaussianScanDirectRow (gaussianIntegerPi (b + 4)) b l.val).charge +
        8 * (l.val.size + k.size + (2 ^ l.val : ℕ).size + 8))) ≤
      (2 ^ 61 + 64) * 2 ^ k * A ^ 5 := by
    calc
      _ ≤ ∑ l : Fin k, (2 ^ 61 + 64) * 2 ^ l.val * A ^ 5 := hsum
      _ = (2 ^ 61 + 64) * (∑ l : Fin k, 2 ^ l.val) * A ^ 5 := by
        simp only [Finset.sum_mul, Finset.mul_sum]
      _ ≤ _ := by
        apply Nat.mul_le_mul_right
        apply Nat.mul_le_mul_left
        have := table_geometric_sum k
        omega
  have hsetup : 4 * (b.size + (4 : ℕ).size + 2) + 64 * (b.size + k.size + 8) ≤ 128 * A := by
    rw [show (4 : ℕ).size = 3 from rfl]
    dsimp [A]; omega
  simp only [Vector.getElem_ofFn, gaussian_scan_direct_row_size]
  change 4 * (b.size + (4 : ℕ).size + 2) + pi.charge +
    64 * (b.size + k.size + 8) + (∑ l : Fin k,
      ((gaussianScanDirectRow (gaussianIntegerPi (b + 4)) b l.val).charge +
        8 * (l.val.size + k.size + (2 ^ l.val : ℕ).size + 8))) ≤ 2 ^ 64 * 2 ^ k * A ^ 5
  have hpi' : pi.charge ≤ 2 ^ 40 * 2 ^ k * A ^ 5 := by
    apply hpi.trans
    simpa only [mul_assoc, one_mul] using
      Nat.mul_le_mul_left (2 ^ 40) (Nat.mul_le_mul_right (A ^ 5) hN)
  have hsetup' := hsetup.trans (Nat.mul_le_mul_left 128 hNA)
  calc
    _ ≤ 128 * (2 ^ k * A ^ 5) + 2 ^ 40 * 2 ^ k * A ^ 5 +
        (2 ^ 61 + 64) * 2 ^ k * A ^ 5 := by omega
    _ = (128 + 2 ^ 40 + (2 ^ 61 + 64)) * 2 ^ k * A ^ 5 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num))

private theorem table_scanned_exp_value (a : ℕ) (x : GaussianDyadicScalar) (B b : ℕ) :
    (gaussianScanIntegerExp a x B b).value.value = gaussianIntegerDyadicExp a x B b := by
  rw [gaussian_scan_integer_exp_value, gaussian_counted_integer_exp_value,
    gaussian_integer_dyadic_exp_eq]

/-- G259: exact old value for every supplied fraction, including zero denominators. -/
theorem gaussian_scan_direct_twiddle_value (pi : GaussianLogFraction) (b level j : ℕ) :
    (gaussianScanDirectTwiddle pi b level j).value = gaussianDirectTwiddle pi b level j := by
  simp only [gaussianScanDirectTwiddle, gaussianScanNatAdd, gaussian_scan_table_angle_value,
    table_scanned_exp_value, gaussian_scan_int_div_value, gaussian_scan_pow2_value,
    gaussianScanNatCast, gaussianScanIntNeg, gaussianScanTableClamp,
    Nat.cast_pow, Nat.cast_ofNat, gaussianDirectTwiddle, gaussianClampPair,
    gaussianClampScalar, table_precision_drop]

/-- G260: the old phase audit supplies every arithmetic and copy operand. -/
theorem gaussian_scan_direct_twiddle_charge (b level j W : ℕ) (_hj : j < 2 ^ level)
    (h : GaussianDirectPhaseWorkBounded b level j W) :
    (gaussianScanDirectTwiddle (gaussianIntegerPi (b + 4)) b level j).charge ≤
      2 ^ 40 * (b + 128) * (W + b + level + 128) ^ 2 := by
  have he := gaussian_scan_integer_exp_certificate (b + 4)
    (0, gaussianIntegerPhaseAngle (gaussianIntegerPi (b + 4)) (b + 4) level j) 8 (b + 4) W
    ⟨h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩
  have hscale : gaussianExpScale 8 = 5 := by decide
  have hn : gaussianExpTerms 8 (b + 4 + 2) = b + 78 := by
    simp only [gaussianExpTerms, hscale]
    norm_num only [show (2 : ℕ) ^ 5 = 32 from rfl]
  dsimp only at he
  rw [hscale, hn] at he
  rw [show b + 78 + 5 + 1 = b + 84 by omega,
    show W + (b + 4) + 8 + (b + 4) + (b + 78) + 5 + 32 = W + 3 * b + 131 by omega] at he
  exact table_twiddle_fee_from_exp b level j W h (table_scanned_exp_value _ _ _ _) he

theorem gaussian_scan_direct_row_value (pi : GaussianLogFraction) (b level : ℕ) :
    (gaussianScanDirectRow pi b level).value =
      (Vector.ofFn (fun j : Fin (2 ^ level) => gaussianDirectTwiddle pi b level j.val)).toArray := by
  apply Array.ext
  · simp only [gaussian_scan_direct_row_size, Vector.size_toArray]
  · intro i hi hi'
    simp only [gaussianScanDirectRow, Vector.getElem_toArray, Vector.getElem_map, Vector.getElem_ofFn]
    exact gaussian_scan_direct_twiddle_value pi b level i

/-- G261: full stored-array equality, exact row lengths and indexed lookups. -/
theorem gaussian_scan_direct_storage_certificate (b k : ℕ) :
    (gaussianScanDirectStorage b k).table = gaussianFFTDirectStorage b k ∧
    GaussianFFTTableShaped (gaussianScanDirectStorage b k).table ∧
    gaussianFFTTableRead (gaussianScanDirectStorage b k).table = gaussianDirectTwiddles b k := by
  have hv : (gaussianScanDirectStorage b k).table = gaussianFFTDirectStorage b k := by
    change (Vector.ofFn (fun l : Fin k =>
      gaussianScanDirectRow (gaussianScanIntegerPi (b + 4)).value b l.val)).map
        GaussianScanResult.value = gaussianFFTDirectStorage b k
    rw [gaussian_scan_integer_pi_value]
    apply Vector.ext
    intro i hi
    simp only [Vector.getElem_map, Vector.getElem_ofFn, gaussianFFTDirectStorage]
    exact gaussian_scan_direct_row_value _ _ _
  exact ⟨hv, gaussian_scan_direct_storage_shaped b k, by rw [hv]; rfl⟩

set_option maxHeartbeats 1200000 in
private theorem table_direct_row_charge (b level A : ℕ) (hA : b + level + 128 ≤ A) :
    (gaussianScanDirectRow (gaussianIntegerPi (b + 4)) b level).charge ≤
      2 ^ 61 * 2 ^ level * A ^ 5 := by
  have hA1 : 1 ≤ A := by omega
  have hA2 : A ≤ A ^ 2 := by nlinarith only [hA1]
  have hpi := gaussian_integer_pi_bits (b + 4)
  have hp : gaussianPiBits (b + 4) ≤ 16 * A ^ 2 :=
    hpi.2.2.2.trans (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (by omega : b + 4 + 8 ≤ A) 2))
  have hn : (gaussianIntegerPi (b + 4)).numerator.natAbs.size ≤ 16 * A ^ 2 :=
    (hpi.2.2.1 _ (by simp [gaussianPiWork])).trans hp
  have hd : (gaussianIntegerPi (b + 4)).denominator.size ≤ 16 * A ^ 2 := by
    apply le_trans (b := gaussianPiBits (b + 4)) ?_ hp
    simpa only [Int.natAbs_natCast] using
      hpi.2.2.1 ((gaussianIntegerPi (b + 4)).denominator : ℤ) (by simp [gaussianPiWork])
  apply table_row_fee_from_entries _ b level A hA hn hd
  intro j
  have hf := gaussian_scan_direct_twiddle_charge b level j.val (gaussianDirectPhaseBits b level)
    j.isLt (gaussian_direct_phase_work_bits b level j)
  have hW : gaussianDirectPhaseBits b level ≤ 512 * A ^ 2 :=
    Nat.mul_le_mul_left 512 (Nat.pow_le_pow_left (by omega : b + level + 80 ≤ A) 2)
  have hword : gaussianDirectPhaseBits b level + b + level + 128 ≤ 513 * A ^ 2 := by omega
  calc
    _ ≤ 2 ^ 40 * (b + 128) * (gaussianDirectPhaseBits b level + b + level + 128) ^ 2 := hf
    _ ≤ 2 ^ 40 * A * (513 * A ^ 2) ^ 2 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega : b + 128 ≤ A)) (Nat.pow_le_pow_left hword 2)
    _ = (2 ^ 40 * 513 ^ 2) * A ^ 5 := by ring
    _ ≤ 2 ^ 60 * A ^ 5 := Nat.mul_le_mul_right _ (by norm_num)

/-- G262: unconditional scan bound for the same shared-pi table execution. -/
theorem gaussian_scan_direct_storage_charge (b k : ℕ) :
    (gaussianScanDirectStorage b k).charge ≤ 2 ^ 64 * 2 ^ k * (b + k + 128) ^ 5 := by
  apply table_storage_fee_from_rows b k
  intro l
  exact table_direct_row_charge b l.val (b + k + 128) (by have := l.isLt; omega)

end QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoReclaim
