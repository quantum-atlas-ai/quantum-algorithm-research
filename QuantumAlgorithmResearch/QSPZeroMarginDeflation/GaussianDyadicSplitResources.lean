module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicSplitResourcesModel
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicSplitExp

@[expose] public section

set_option backward.isDefEq.respectTransparency false
/-! Full exposed numerical-data audit of the existing split exponential.
The algorithm and its finite values are not changed by these proof-only bounds. -/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

/-- G200: angle rescaling includes its numerator before division. -/
theorem gaussian_reduced_angle_work_bits (a b : ℕ) (y : ℤ) :
    ∀ z ∈ gaussianReducedAngleWork a y b,
      z.natAbs.size ≤ a + b + y.natAbs.size + 16 * (b + y.natAbs.size + 10) ^ 2 + 16 := by
  let K := b + y.natAbs.size + 2
  let pi := gaussianIntegerPi K
  let r := gaussianPhaseReduction a y pi
  let U := a + y.natAbs.size + 16 * (K + 8) ^ 2 + 8
  have hr : r.remainder.natAbs.size ≤ U :=
    gaussian_phase_reduction_work_bits a K y r.remainder (by simp [gaussianPhaseReductionWork, r, pi])
  have hd : (r.denominator : ℤ).natAbs.size ≤ U :=
    gaussian_phase_reduction_work_bits a K y r.denominator (by simp [gaussianPhaseReductionWork, r, pi])
  have hdN : r.denominator.size ≤ U := by simpa only [Int.natAbs_natCast] using hd
  have hs : ((2 : ℤ) ^ (b + 3)).natAbs.size ≤ b + 4 := by
    norm_num [Int.natAbs_pow, Nat.size_pow]
  have hm := gaussian_integer_mul_bits ((2 : ℤ) ^ (b + 3)) r.remainder (b + 4) U hs hr
  have hD : 0 < r.denominator := (gaussian_phase_reduction_correct a K y).1
  have hq : (gaussianReducedAngle a y b).natAbs.size ≤ b + 4 + U :=
    gaussian_integer_div_bits _ r.denominator (b + 4 + U) hD hm
  have hsum : b + 4 + U ≤ a + b + y.natAbs.size + 16 * (b + y.natAbs.size + 10) ^ 2 + 16 := by
    have he : K + 8 = b + y.natAbs.size + 10 := rfl
    dsimp only [U]
    rw [he]
    omega
  intro z hz
  change z ∈ [r.remainder, (r.denominator : ℤ), (2 : ℤ) ^ (b + 3),
    (2 : ℤ) ^ (b + 3) * r.remainder, gaussianReducedAngle a y b] at hz
  apply le_trans (b := b + 4 + U) ?_ hsum
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl <;>
    norm_num only [Int.natAbs_natCast] <;> omega

/-- G201: both phase precision drops and all min/max clamp data are bounded. -/
theorem gaussian_phase_finish_work_bits (a b : ℕ) (y : ℤ) :
    ∀ z ∈ gaussianPhaseFinishWork a y b, z.natAbs.size ≤ 2 * b + 16 := by
  let p := b + 3
  let angle := gaussianReducedAngle a y b
  let e := gaussianIntegerDyadicExp p (0, angle) 8 p
  let v := (gaussianShiftScalar p b e.1, gaussianShiftScalar p b e.2)
  have hp : p = b + 3 := rfl
  have ha := gaussian_reduced_angle_error a b y
  have hx : ‖gaussianScalarDecode p (0, angle)‖ ≤ (8 : ℝ) := by
    rw [gaussian_scalar_decode_imag, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
    rw [abs_of_nonneg (div_nonneg (by exact_mod_cast ha.1) (by positivity))]
    exact ha.2.1
  have he := gaussian_integer_dyadic_exp_error p 8 p (0, angle) hx
  have hn := norm_le_norm_sub_add (gaussianScalarDecode p e)
    (Complex.exp (gaussianScalarDecode p (0, angle)))
  have href : ‖Complex.exp (gaussianScalarDecode p (0, angle))‖ = 1 := by
    rw [gaussian_scalar_decode_imag, Complex.norm_exp_ofReal_mul_I]
  have hE : 2 / (2 : ℝ) ^ p ≤ 2 := div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
  have henorm : ‖gaussianScalarDecode p e‖ ≤ (4 : ℕ) := by
    change ‖gaussianScalarDecode p e - Complex.exp (gaussianScalarDecode p (0, angle))‖ ≤ _ at he
    rw [href] at hn
    norm_num only [Nat.cast_ofNat]
    linarith
  have heB := gaussian_scalar_numerator_bound p 4 e henorm
  have hepow : (2 : ℕ) ^ p * 4 = 2 ^ (p + 2) := by
    simpa only [show (2 : ℕ) ^ 2 = 4 by decide] using (pow_add (2 : ℕ) p 2).symm
  rw [hepow] at heB
  have h1 : e.1.natAbs.size ≤ p + 3 := by simpa only [Nat.size_pow] using Nat.size_le_size heB.1
  have h2 : e.2.natAbs.size ≤ p + 3 := by simpa only [Nat.size_pow] using Nat.size_le_size heB.2
  have hv1 : v.1.natAbs.size ≤ b + 6 :=
    (gaussian_shift_scalar_bits p b e.1).trans (by omega)
  have hv2 : v.2.natAbs.size ≤ b + 6 :=
    (gaussian_shift_scalar_bits p b e.2).trans (by omega)
  have hbound : ((2 : ℤ) ^ b).natAbs.size ≤ b + 1 := by norm_num [Int.natAbs_pow, Nat.size_pow]
  have hboundN : (2 ^ b : ℕ).size ≤ b + 1 := by rw [Nat.size_pow]
  have hmin1 : (min ((2 : ℤ) ^ b) v.1).natAbs.size ≤ b + 6 := by
    simp only [min_def]
    split_ifs <;> omega
  have hmin2 : (min ((2 : ℤ) ^ b) v.2).natAbs.size ≤ b + 6 := by
    simp only [min_def]
    split_ifs <;> omega
  have hc : GaussianScalarBound (gaussianClampPair b v) (2 ^ b) := (gaussian_reduced_phase_error a b y).2
  have hc1 : (gaussianClampPair b v).1.natAbs.size ≤ b + 1 :=
    (Nat.size_le_size hc.1).trans hboundN
  have hc2 : (gaussianClampPair b v).2.natAbs.size ≤ b + 1 :=
    (Nat.size_le_size hc.2).trans hboundN
  intro z hz
  change z ∈ gaussianShiftWork p b e.1 ++ gaussianShiftWork p b e.2 ++
    [-(2 : ℤ) ^ b, (2 : ℤ) ^ b, min ((2 : ℤ) ^ b) v.1, min ((2 : ℤ) ^ b) v.2,
      (gaussianClampPair b v).1, (gaussianClampPair b v).2] at hz
  simp only [List.mem_append] at hz
  rcases hz with (hz | hz) | hz
  · exact (gaussian_shift_work_bits p b e.1 z hz).trans (by omega)
  · exact (gaussian_shift_work_bits p b e.2 z hz).trans (by omega)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num only [Int.natAbs_neg] <;> omega


private theorem split_exp_work_of_budget (a B b W : ℕ) (x : GaussianDyadicScalar)
    (hW : gaussianIntegerExpBits a x B b ≤ W) : GaussianExpWorkBounded a x B b W := by
  obtain ⟨ht, hs, hf⟩ := gaussian_integer_exp_work_bits a x B b
  exact ⟨fun i hi z hz => (ht i hi z hz).trans hW,
    fun i hi z hz => (hs i hi z hz).trans hW, fun z hz => (hf z hz).trans hW⟩

/-- G202: all exposed numerical-data stages have one cubic work bound. -/
theorem gaussian_split_all_work_bits (a B b : ℕ) (x : GaussianDyadicScalar)
    (hx : |(gaussianScalarDecode a x).re| ≤ (B : ℝ)) :
    GaussianSplitAllWorkBounded a x B b (65536 * (gaussianSplitSize a B b x) ^ 3) := by
  let S := gaussianSplitSize a B b x
  let W := 65536 * S ^ 3
  let p := gaussianSplitPrecision B b
  let m := x.2.natAbs.size
  let K := p + m + 2
  have hS : 80 ≤ S := by dsimp only [S, gaussianSplitSize]; omega
  have hp : p ≤ 2 * S := by dsimp only [p, gaussianSplitPrecision, S, gaussianSplitSize]; omega
  have hK : K + 8 ≤ 2 * S := by dsimp only [K, p, m, gaussianSplitPrecision, S, gaussianSplitSize]; omega
  have hpa : p + 80 ≤ 2 * S := by dsimp only [p, gaussianSplitPrecision, S, gaussianSplitSize]; omega
  have hred : a + m + 8 ≤ S := by dsimp only [m, S, gaussianSplitSize]; omega
  have hang : a + p + m + 16 ≤ 2 * S := by
    dsimp only [p, m, gaussianSplitPrecision, S, gaussianSplitSize]; omega
  have hfin : 2 * p + 16 ≤ 4 * S := by
    dsimp only [p, gaussianSplitPrecision, S, gaussianSplitSize]; omega
  have hprod : 4 * p + 2 * B + 8 ≤ 10 * S := by
    dsimp only [p, gaussianSplitPrecision, S, gaussianSplitSize]; omega
  have h13 : S ≤ S ^ 3 := by
    simpa only [pow_one] using pow_le_pow_right₀ (show 1 ≤ S by omega) (show (1 : ℕ) ≤ 3 by decide)
  have h23 : S ^ 2 ≤ S ^ 3 := pow_le_pow_right₀ (show 1 ≤ S by omega) (by decide)
  have hpiSq : 16 * (K + 8) ^ 2 ≤ 64 * S ^ 2 := by
    have hh := Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hK 2)
    nlinarith only [hh]
  have hpi := gaussian_integer_pi_bits K
  have hpiW : gaussianPiBits K ≤ W := hpi.2.2.2.trans (hpiSq.trans (by
    dsimp only [W]; nlinarith only [h23]))
  have hrealW : gaussianIntegerExpBits a (x.1, 0) B p ≤ W := by
    apply (gaussian_split_real_exp_work_bound a B b x hx).trans
    calc
      _ ≤ 8192 * S ^ 3 := Nat.mul_le_mul_left 8192
        (Nat.pow_le_pow_left (by dsimp only [S, gaussianSplitSize]; omega) 3)
      _ ≤ W := Nat.mul_le_mul_right (S ^ 3) (by decide)
  have hphaseW : gaussianIntegerExpBits (p + 3) (0, gaussianReducedAngle a x.2 p) 8 (p + 3) ≤ W := by
    apply (gaussian_reduced_phase_exp_work_bound a p x.2).trans
    have hh := Nat.mul_le_mul_left 512 (Nat.pow_le_pow_left hpa 2)
    dsimp only [W]
    nlinarith only [hh, h23]
  have hredW : a + m + 16 * (K + 8) ^ 2 + 8 ≤ W := by
    dsimp only [W]
    nlinarith only [hred, hpiSq, h13, h23]
  have hangW : a + p + m + 16 * (p + m + 10) ^ 2 + 16 ≤ W := by
    have he : p + m + 10 = K + 8 := rfl
    rw [he]
    dsimp only [W]
    nlinarith only [hang, hpiSq, h13, h23]
  have hfinW : 2 * p + 16 ≤ W := by dsimp only [W]; nlinarith only [hfin, h13]
  have hprodW : 4 * p + 2 * B + 8 ≤ W := by dsimp only [W]; nlinarith only [hprod, h13]
  have h5 : gaussianAtanBits 5 (K + 3) ≤ W :=
    (show gaussianAtanBits 5 (K + 3) ≤ gaussianPiBits K by unfold gaussianPiBits; omega).trans hpiW
  have h239 : gaussianAtanBits 239 (K + 3) ≤ W :=
    (show gaussianAtanBits 239 (K + 3) ≤ gaussianPiBits K by unfold gaussianPiBits; omega).trans hpiW
  dsimp only [GaussianSplitAllWorkBounded]
  exact ⟨split_exp_work_of_budget a B p W (x.1, 0) hrealW,
    fun i hi z hz => ((gaussian_atan_integer_work_bits 5 (K + 3)).2 i hi z hz).trans h5,
    fun i hi z hz => ((gaussian_atan_integer_work_bits 239 (K + 3)).2 i hi z hz).trans h239,
    fun z hz => (hpi.2.2.1 z hz).trans hpiW,
    fun z hz => (gaussian_phase_reduction_work_bits a K x.2 z hz).trans hredW,
    fun z hz => (gaussian_reduced_angle_work_bits a p x.2 z hz).trans hangW,
    split_exp_work_of_budget (p + 3) 8 (p + 3) W (0, gaussianReducedAngle a x.2 p) hphaseW,
    fun z hz => (gaussian_phase_finish_work_bits a p x.2 z hz).trans hfinW,
    fun z hz => (gaussian_split_product_work_bits a B b x hx z hz).trans hprodW⟩

/-- G203: accuracy and every named-data scope belong to the same counted value. -/
theorem gaussian_counted_split_certificate (a B b : ℕ) (x : GaussianDyadicScalar)
    (hx : |(gaussianScalarDecode a x).re| ≤ (B : ℝ)) :
    let r := gaussianCountedSplitExp a x B b
    ‖gaussianScalarDecode b r.value - Complex.exp (gaussianScalarDecode a x)‖ ≤ 2 / (2 : ℝ) ^ b ∧
    GaussianSplitAllWorkBounded a x B b (65536 * (gaussianSplitSize a B b x) ^ 3) ∧
    GaussianScalarBits r.value (b + 2 * B + 3) ∧
    r.realTerms + r.phaseTerms + r.piTerms ≤ 4 * b + 20 * B + 2 * x.2.natAbs.size + 128 := by
  dsimp only
  rw [(gaussian_counted_split_exp_correct a B b x).1]
  exact ⟨gaussian_split_exp_error a B b x hx, gaussian_split_all_work_bits a B b x hx,
    gaussian_split_exp_output_bits a B b x hx, gaussian_split_exp_terms_bound a B b x⟩


private theorem split_exp_work_mono (a B b W U : ℕ) (x : GaussianDyadicScalar)
    (h : GaussianExpWorkBounded a x B b W) (hWU : W ≤ U) : GaussianExpWorkBounded a x B b U := by
  obtain ⟨ht, hs, hf⟩ := h
  exact ⟨fun i hi z hz => (ht i hi z hz).trans hWU,
    fun i hi z hz => (hs i hi z hz).trans hWU, fun z hz => (hf z hz).trans hWU⟩

/-- Enlarge the public budget without changing any executed data. -/
theorem gaussian_split_all_work_mono (a B b W U : ℕ) (x : GaussianDyadicScalar)
    (h : GaussianSplitAllWorkBounded a x B b W) (hWU : W ≤ U) :
    GaussianSplitAllWorkBounded a x B b U := by
  dsimp only [GaussianSplitAllWorkBounded] at h ⊢
  obtain ⟨hr, h5, h239, hpi, hred, hang, hphase, hfin, hprod⟩ := h
  exact ⟨split_exp_work_mono _ _ _ _ _ _ hr hWU,
    fun i hi z hz => (h5 i hi z hz).trans hWU,
    fun i hi z hz => (h239 i hi z hz).trans hWU,
    fun z hz => (hpi z hz).trans hWU,
    fun z hz => (hred z hz).trans hWU,
    fun z hz => (hang z hz).trans hWU,
    split_exp_work_mono _ _ _ _ _ _ hphase hWU,
    fun z hz => (hfin z hz).trans hWU,
    fun z hz => (hprod z hz).trans hWU⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
