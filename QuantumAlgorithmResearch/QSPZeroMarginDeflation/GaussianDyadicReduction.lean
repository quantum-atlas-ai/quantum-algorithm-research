module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicReductionModel
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicAccuracy
public import Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase

@[expose] public section

open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
set_option backward.isDefEq.respectTransparency false

/-! Stable finite-pi range reduction for arbitrary signed dyadic angles.
The reduction quotient is derived from finite data, not a supplied oracle. -/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

private theorem reduction_pi_lower (K : ℕ) :
    (gaussianIntegerPi K).denominator ≤ (gaussianIntegerPi K).numerator := by
  let pi := gaussianIntegerPi K
  have hp := gaussian_integer_pi_correct K
  have hd : (0 : ℝ) < pi.denominator := by exact_mod_cast hp.1
  have herr := hp.2.2.2.2
  have he : (1 : ℝ) / 2 ^ (K + 2) ≤ 1 :=
    (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
  have hbound : (1 : ℝ) ≤ (pi.numerator : ℝ) / pi.denominator := by
    have h := (abs_le.mp (herr.trans he)).1
    have hpi := Real.pi_gt_three
    change -(1 : ℝ) ≤ (pi.numerator : ℝ) / pi.denominator - Real.pi at h
    linarith
  have h := (le_div_iff₀ hd).mp hbound
  norm_num only [one_mul] at h
  exact_mod_cast h

/-- G156: exact Euclidean decomposition and bounded remainder/quotient. -/
theorem gaussian_phase_reduction_correct (a K : ℕ) (y : ℤ) :
    let pi := gaussianIntegerPi K
    let r := gaussianPhaseReduction a y pi
    0 < r.denominator ∧ 0 ≤ r.remainder ∧ (r.remainder : ℝ) / r.denominator < 8 ∧
    (y : ℝ) / (2 : ℝ) ^ a = (r.remainder : ℝ) / r.denominator +
      2 * (r.quotient : ℝ) * ((pi.numerator : ℝ) / pi.denominator) ∧
    r.quotient.natAbs ≤ y.natAbs := by
  let pi := gaussianIntegerPi K
  let M : ℤ := (2 : ℤ) ^ (a + 1) * pi.numerator
  let r := gaussianPhaseReduction a y pi
  have hp := gaussian_integer_pi_correct K
  have hd : (0 : ℤ) < pi.denominator := by exact_mod_cast hp.1
  have hlo : (pi.denominator : ℤ) ≤ pi.numerator := reduction_pi_lower K
  have hN : (0 : ℤ) < pi.numerator := lt_of_lt_of_le hd hlo
  have hM : 0 < M := by dsimp only [M]; positivity
  have hpow : (1 : ℤ) ≤ 2 ^ (a + 1) := one_le_pow₀ (by norm_num)
  have hDM : (pi.denominator : ℤ) ≤ M := hlo.trans (by dsimp only [M]; nlinarith)
  have hr0 : 0 ≤ r.remainder := Int.emod_nonneg _ (ne_of_gt hM)
  have hrM : r.remainder < M := Int.emod_lt_of_pos _ hM
  have hden : 0 < r.denominator := by change 0 < 2 ^ a * pi.denominator; exact Nat.mul_pos (by positivity) hp.1
  have hdenR : (0 : ℝ) < r.denominator := by exact_mod_cast hden
  have hid : r.remainder + M * r.quotient = y * pi.denominator :=
    Int.emod_add_mul_ediv _ _
  have he : (y : ℝ) / (2 : ℝ) ^ a = (r.remainder : ℝ) / r.denominator +
      2 * (r.quotient : ℝ) * ((pi.numerator : ℝ) / pi.denominator) := by
    have hidR := congrArg (fun z : ℤ => (z : ℝ)) hid
    push_cast at hidR
    dsimp only [M] at hidR
    push_cast at hidR
    change (y : ℝ) / (2 : ℝ) ^ a = (r.remainder : ℝ) / (2 ^ a * pi.denominator : ℕ) + _
    push_cast
    have hdR : (pi.denominator : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hp.1)
    field_simp
    rw [pow_succ] at hidR
    nlinarith only [hidR]
  have hr8 : (r.remainder : ℝ) / r.denominator < 8 := by
    have hupper : (pi.numerator : ℝ) / pi.denominator < 4 := by exact_mod_cast hp.2.2.2.1
    have hdR : (0 : ℝ) < pi.denominator := by exact_mod_cast hp.1
    have hN4 := (div_lt_iff₀ hdR).mp hupper
    have hr := (Int.cast_lt (R := ℝ)).mpr hrM
    dsimp only [M] at hr
    push_cast at hr
    apply (div_lt_iff₀ hdenR).mpr
    change (r.remainder : ℝ) < 8 * ((2 ^ a * pi.denominator : ℕ) : ℝ)
    push_cast
    rw [pow_succ] at hr
    nlinarith [mul_lt_mul_of_pos_left hN4 (by positivity : (0 : ℝ) < 2 ^ a)]
  have hnum : |y * (pi.denominator : ℤ)| ≤ M * (y.natAbs : ℤ) := by
    rw [abs_mul, abs_of_pos hd, Int.natCast_natAbs]
    nlinarith [abs_nonneg y]
  have hqlo : -(y.natAbs : ℤ) ≤ r.quotient :=
    Int.le_ediv_of_mul_le hM (by nlinarith [(abs_le.mp hnum).1])
  have hqhi : r.quotient ≤ (y.natAbs : ℤ) :=
    Int.ediv_le_of_le_mul hM (by nlinarith [(abs_le.mp hnum).2])
  have hq : r.quotient.natAbs ≤ y.natAbs := by
    have h := abs_le.mpr ⟨hqlo, hqhi⟩
    rw [← Int.natCast_natAbs] at h
    exact_mod_cast h
  exact ⟨hden, hr0, hr8, he, hq⟩

/-- G157: the finite-pi error pays for the actual quotient, without requiring
it to equal the quotient that exact pi would produce. -/
theorem gaussian_phase_reduction_error (a b : ℕ) (y : ℤ) :
    let r := gaussianPhaseReduction a y (gaussianIntegerPi (b + y.natAbs.size + 2))
    ‖Complex.exp ((((r.remainder : ℝ) / r.denominator : ℝ) : ℂ) * Complex.I) -
      Complex.exp ((((y : ℝ) / (2 : ℝ) ^ a : ℝ) : ℂ) * Complex.I)‖ ≤
      (1 / 8 : ℝ) / (2 : ℝ) ^ b := by
  let m := y.natAbs.size
  let K := b + m + 2
  let pi := gaussianIntegerPi K
  let r := gaussianPhaseReduction a y pi
  let v : ℝ := r.remainder / r.denominator
  let theta : ℝ := y / (2 : ℝ) ^ a
  let t : ℝ := theta - 2 * (r.quotient : ℝ) * Real.pi
  have hc := gaussian_phase_reduction_correct a K y
  have hp := gaussian_integer_pi_correct K
  have hperiod : Complex.exp ((theta : ℂ) * Complex.I) = Complex.exp ((t : ℂ) * Complex.I) := by
    have he : (theta : ℂ) * Complex.I = (t : ℂ) * Complex.I +
        (r.quotient : ℂ) * (2 * Real.pi * Complex.I) := by
      dsimp only [t]
      push_cast
      ring
    rw [he, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hdiff : v - t = 2 * (r.quotient : ℝ) * (Real.pi - (pi.numerator : ℝ) / pi.denominator) := by
    have he := hc.2.2.2.1
    change theta = v + 2 * (r.quotient : ℝ) * ((pi.numerator : ℝ) / pi.denominator) at he
    dsimp only [t]
    linarith
  have hq : |(r.quotient : ℝ)| ≤ (2 : ℝ) ^ m := by
    have h := hc.2.2.2.2.trans (Nat.lt_size_self y.natAbs).le
    have hi := Int.ofNat_le.mpr h
    rw [Int.natCast_natAbs] at hi
    exact_mod_cast hi
  change ‖Complex.exp ((v : ℂ) * Complex.I) - Complex.exp ((theta : ℂ) * Complex.I)‖ ≤ _
  rw [hperiod]
  calc
    _ ≤ |v - t| := norm_exp_mul_I_sub_le v t
    _ = 2 * |(r.quotient : ℝ)| * |(pi.numerator : ℝ) / pi.denominator - Real.pi| := by
      rw [hdiff, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_sub_comm]
    _ ≤ 2 * (2 : ℝ) ^ m * (1 / (2 : ℝ) ^ (K + 2)) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hq (by norm_num)) hp.2.2.2.2
        (abs_nonneg _) (by positivity)
    _ = _ := by
      dsimp only [K]
      rw [pow_add, pow_add, pow_add]
      norm_num
      field_simp
      ring

/-- G158: final downward rounding keeps a bounded reduced angle and the
phase of the original unbounded signed input. -/
theorem gaussian_reduced_angle_error (a b : ℕ) (y : ℤ) :
    let v := gaussianReducedAngle a y b
    0 ≤ v ∧ (v : ℝ) / (2 : ℝ) ^ (b + 3) ≤ 8 ∧
    ‖Complex.exp ((((v : ℝ) / (2 : ℝ) ^ (b + 3) : ℝ) : ℂ) * Complex.I) -
      Complex.exp ((((y : ℝ) / (2 : ℝ) ^ a : ℝ) : ℂ) * Complex.I)‖ ≤
      (1 / 4 : ℝ) / (2 : ℝ) ^ b := by
  let pi := gaussianIntegerPi (b + y.natAbs.size + 2)
  let r := gaussianPhaseReduction a y pi
  let p := b + 3
  let v := gaussianReducedAngle a y b
  have hc := gaussian_phase_reduction_correct a (b + y.natAbs.size + 2) y
  have hd : (0 : ℤ) < r.denominator := by exact_mod_cast hc.1
  have hv0 : 0 ≤ v := Int.ediv_nonneg (mul_nonneg (by positivity) hc.2.1) hd.le
  have hf : v = Int.floor ((2 : ℝ) ^ p * ((r.remainder : ℝ) / r.denominator)) := by
    change ((2 : ℤ) ^ p * r.remainder) / r.denominator = _
    rw [gaussian_unreduced_round_eq, gaussian_rational_round_eq_floor]
    congr 1
    push_cast
    rfl
  have hround := gaussian_rational_round_error p ((r.remainder : ℚ) / r.denominator)
  rw [← gaussian_unreduced_round_eq] at hround
  push_cast at hround
  change |(v : ℝ) / (2 : ℝ) ^ p - (r.remainder : ℝ) / r.denominator| ≤ 1 / (2 : ℝ) ^ p at hround
  have hv : (v : ℝ) / (2 : ℝ) ^ p ≤ (r.remainder : ℝ) / r.denominator := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ p)).mpr
    rw [hf]
    simpa only [mul_comm] using Int.floor_le ((2 : ℝ) ^ p * ((r.remainder : ℝ) / r.denominator))
  refine ⟨hv0, hv.trans hc.2.2.1.le, ?_⟩
  calc
    _ ≤ ‖Complex.exp ((((v : ℝ) / (2 : ℝ) ^ p : ℝ) : ℂ) * Complex.I) -
          Complex.exp ((((r.remainder : ℝ) / r.denominator : ℝ) : ℂ) * Complex.I)‖ +
        ‖Complex.exp ((((r.remainder : ℝ) / r.denominator : ℝ) : ℂ) * Complex.I) -
          Complex.exp ((((y : ℝ) / (2 : ℝ) ^ a : ℝ) : ℂ) * Complex.I)‖ := by
        simpa only [dist_eq_norm] using dist_triangle
          (Complex.exp ((((v : ℝ) / (2 : ℝ) ^ p : ℝ) : ℂ) * Complex.I))
          (Complex.exp ((((r.remainder : ℝ) / r.denominator : ℝ) : ℂ) * Complex.I))
          (Complex.exp ((((y : ℝ) / (2 : ℝ) ^ a : ℝ) : ℂ) * Complex.I))
    _ ≤ 1 / (2 : ℝ) ^ p + (1 / 8 : ℝ) / (2 : ℝ) ^ b :=
      add_le_add ((norm_exp_mul_I_sub_le _ _).trans hround) (gaussian_phase_reduction_error a b y)
    _ = _ := by dsimp only [p]; rw [pow_add]; norm_num; ring

/-- G159: a real executable bounded-phase backend for every finite signed
angle, with no external magnitude or exact-pi certificate. -/
theorem gaussian_reduced_phase_error (a b : ℕ) (y : ℤ) :
    ‖gaussianScalarDecode b (gaussianReducedPhase a y b) -
      Complex.exp ((((y : ℝ) / (2 : ℝ) ^ a : ℝ) : ℂ) * Complex.I)‖ ≤ 2 / (2 : ℝ) ^ b ∧
    GaussianScalarBound (gaussianReducedPhase a y b) (2 ^ b) := by
  let p := b + 3
  let angle := gaussianReducedAngle a y b
  let e := gaussianIntegerDyadicExp p (0, angle) 8 p
  let v := (gaussianShiftScalar p b e.1, gaussianShiftScalar p b e.2)
  let z := Complex.exp ((((y : ℝ) / (2 : ℝ) ^ a : ℝ) : ℂ) * Complex.I)
  have ha := gaussian_reduced_angle_error a b y
  have hx : ‖gaussianScalarDecode p (0, angle)‖ ≤ (8 : ℕ) := by
    rw [gaussian_scalar_decode_imag, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
    rw [abs_of_nonneg (by exact div_nonneg (by exact_mod_cast ha.1) (by positivity))]
    exact ha.2.1
  have he := gaussian_integer_dyadic_exp_error p 8 p (0, angle) hx
  have hphase : ‖Complex.exp (gaussianScalarDecode p (0, angle)) - z‖ ≤
      (1 / 4 : ℝ) / (2 : ℝ) ^ b := by
    rw [gaussian_scalar_decode_imag]
    exact ha.2.2
  have hround : ‖gaussianScalarDecode b v - gaussianScalarDecode p e‖ ≤ (3 / 2 : ℝ) / (2 : ℝ) ^ b := by
    dsimp only [v]
    rw [gaussian_shift_pair_round]
    exact gaussian_scalar_round_error_sharp b _
  have hz : ‖z‖ ≤ 1 := (Complex.norm_exp_ofReal_mul_I _).le
  have hclip := gaussian_clamp_pair_error b v z hz
  refine ⟨hclip.1.trans ?_, hclip.2⟩
  calc
    _ ≤ ‖gaussianScalarDecode b v - gaussianScalarDecode p e‖ + ‖gaussianScalarDecode p e - z‖ := by
      simpa only [dist_eq_norm] using dist_triangle (gaussianScalarDecode b v) (gaussianScalarDecode p e) z
    _ ≤ (3 / 2 : ℝ) / (2 : ℝ) ^ b + (2 / (2 : ℝ) ^ p + (1 / 4 : ℝ) / (2 : ℝ) ^ b) := by
      apply add_le_add hround
      calc
        _ ≤ ‖gaussianScalarDecode p e - Complex.exp (gaussianScalarDecode p (0, angle))‖ +
            ‖Complex.exp (gaussianScalarDecode p (0, angle)) - z‖ := by
          simpa only [dist_eq_norm] using dist_triangle (gaussianScalarDecode p e)
            (Complex.exp (gaussianScalarDecode p (0, angle))) z
        _ ≤ _ := add_le_add he hphase
    _ = _ := by dsimp only [p]; rw [pow_add]; norm_num; ring

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
