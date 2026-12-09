module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicSplitExpModel
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicReduction
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicRealPart

@[expose] public section

set_option backward.isDefEq.respectTransparency false
/-! A finite complex exponential whose magnitude promise concerns only the
real component. The imaginary component is reduced using computed finite pi. -/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

/-- Exact unreduced integer multiplication adds the two precision exponents. -/
theorem gaussian_integer_mul_decode (a b : ℕ) (x y : GaussianDyadicScalar) :
    gaussianScalarDecode (a + b) (gaussianIntegerMul x y) =
      gaussianScalarDecode a x * gaussianScalarDecode b y := by
  apply Complex.ext <;>
    simp only [gaussianScalarDecode, gaussianIntegerMul, Complex.mul_re, Complex.mul_im,
      Int.cast_sub, Int.cast_add, Int.cast_mul, pow_add] <;> ring

/-- A real-only input retains exactly the original real coordinate. -/
theorem gaussian_scalar_decode_real_part (a : ℕ) (x : GaussianDyadicScalar) :
    gaussianScalarDecode a (x.1, 0) = ((gaussianScalarDecode a x).re : ℂ) := by
  apply Complex.ext
  · rfl
  · simp only [Complex.ofReal_im, gaussianScalarDecode, Int.cast_zero, zero_div]

/-- The product error accounts separately for phase and amplitude approximation. -/
private theorem split_product_error (r q R Q : ℂ) (e C : ℝ)
    (hr : ‖r - R‖ ≤ e) (hq : ‖q - Q‖ ≤ e) (hqnorm : ‖q‖ ≤ 2)
    (hR : ‖R‖ ≤ C) (he : 0 ≤ e) :
    ‖r * q - R * Q‖ ≤ 2 * e + C * e := by
  have hid : r * q - R * Q = (r - R) * q + R * (q - Q) := by ring
  rw [hid]
  apply (norm_add_le _ _).trans
  rw [norm_mul, norm_mul]
  apply add_le_add
  · simpa only [mul_comm e 2] using mul_le_mul hr hqnorm (norm_nonneg _) he
  · exact mul_le_mul hR hq (norm_nonneg _) (hR.trans' (norm_nonneg _))

/-- G160: the local integer exponential needs no bound on the imaginary part. -/
theorem gaussian_split_exp_error (a B b : ℕ) (x : GaussianDyadicScalar)
    (hx : |(gaussianScalarDecode a x).re| ≤ (B : ℝ)) :
    ‖gaussianScalarDecode b (gaussianSplitExp a x B b) - Complex.exp (gaussianScalarDecode a x)‖ ≤
      2 / (2 : ℝ) ^ b := by
  let p := gaussianSplitPrecision B b
  let r := gaussianIntegerDyadicExp a (x.1, 0) B p
  let q := gaussianReducedPhase a x.2 p
  let R := Complex.exp ((gaussianScalarDecode a x).re : ℂ)
  let Q := Complex.exp (((gaussianScalarDecode a x).im : ℂ) * Complex.I)
  let e : ℝ := 2 / (2 : ℝ) ^ p
  let C : ℝ := (2 : ℝ) ^ (2 * B)
  have hr : ‖gaussianScalarDecode p r - R‖ ≤ e := by
    have hreal : ‖gaussianScalarDecode a (x.1, 0)‖ ≤ (B : ℝ) := by
      rw [gaussian_scalar_decode_real_part, Complex.norm_real, Real.norm_eq_abs]
      exact hx
    have h := gaussian_integer_dyadic_exp_error a B p (x.1, 0) hreal
    rw [gaussian_scalar_decode_real_part] at h
    exact h
  have hq : ‖gaussianScalarDecode p q - Q‖ ≤ e := (gaussian_reduced_phase_error a p x.2).1
  have hQ : ‖Q‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hC : 1 ≤ C := one_le_pow₀ (by norm_num)
  have hR : ‖R‖ ≤ C := by
    change ‖Complex.exp ((gaussianScalarDecode a x).re : ℂ)‖ ≤ _
    rw [Complex.norm_exp, Complex.ofReal_re]
    exact (Real.exp_le_exp.mpr ((le_abs_self _).trans hx)).trans (gaussian_exp_nat_real_bound B)
  have he : e ≤ 1 := by
    apply (div_le_one (by positivity)).mpr
    have hpow : (2 : ℝ) ^ 1 ≤ 2 ^ p :=
      pow_le_pow_right₀ (by norm_num) (by dsimp only [p, gaussianSplitPrecision]; omega)
    simpa only [pow_one] using hpow
  have hqn : ‖gaussianScalarDecode p q‖ ≤ 2 := by
    have h := norm_le_norm_sub_add (gaussianScalarDecode p q) Q
    rw [hQ] at h
    linarith
  have hid : R * Q = Complex.exp (gaussianScalarDecode a x) := by
    rw [← Complex.exp_add]
    congr 1
    exact Complex.re_add_im _
  have hmul := split_product_error (gaussianScalarDecode p r) (gaussianScalarDecode p q)
    R Q e C hr hq hqn hR (by dsimp only [e]; positivity)
  rw [hid] at hmul
  have hround : ‖gaussianScalarDecode b (gaussianSplitExp a x B b) -
      gaussianScalarDecode p r * gaussianScalarDecode p q‖ ≤ (3 / 2 : ℝ) / 2 ^ b := by
    change ‖gaussianScalarDecode b
      (gaussianShiftScalar (p + p) b (gaussianIntegerMul r q).1,
        gaussianShiftScalar (p + p) b (gaussianIntegerMul r q).2) - _‖ ≤ _
    rw [gaussian_shift_pair_round, ← gaussian_integer_mul_decode]
    exact gaussian_scalar_round_error_sharp b _
  have hbudget : 2 * e + C * e ≤ (3 / 8 : ℝ) / 2 ^ b := by
    calc
      _ ≤ 3 * C * e := by nlinarith [show 0 ≤ e by dsimp only [e]; positivity]
      _ = _ := by
        dsimp only [C, e, p, gaussianSplitPrecision]
        rw [pow_add, pow_add]
        norm_num
        field_simp
        ring
  calc
    _ ≤ ‖gaussianScalarDecode b (gaussianSplitExp a x B b) -
        gaussianScalarDecode p r * gaussianScalarDecode p q‖ +
      ‖gaussianScalarDecode p r * gaussianScalarDecode p q - Complex.exp (gaussianScalarDecode a x)‖ := by
        simpa only [dist_eq_norm] using dist_triangle
          (gaussianScalarDecode b (gaussianSplitExp a x B b))
          (gaussianScalarDecode p r * gaussianScalarDecode p q) (Complex.exp (gaussianScalarDecode a x))
    _ ≤ (3 / 2 : ℝ) / 2 ^ b + (3 / 8 : ℝ) / 2 ^ b := add_le_add hround (hmul.trans hbudget)
    _ = (15 / 8 : ℝ) / 2 ^ b := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (by norm_num) (by positivity)

/-- Both sides of a real-component bound follow from a complex error bound. -/
theorem gaussian_real_abs_transfer (w z : ℂ) (B E : ℝ)
    (hz : |z.re| ≤ B) (he : ‖w - z‖ ≤ E) : |w.re| ≤ B + E := by
  have h := (abs_add_le (w.re - z.re) z.re)
  have hr := (Complex.abs_re_le_norm (w - z)).trans he
  simp only [Complex.sub_re] at hr
  have hid : w.re - z.re + z.re = w.re := by ring
  rw [hid] at h
  linarith

/-- G161: the actual finite third-FFT value has the needed two-sided bound. -/
theorem gaussian_family_exp_real_abs_bound (T : GaussianTableFamily) (hT : GaussianTableFamilyAccurate T)
    (d k s v : ℕ) (input : GaussianDyadicInput d) (hfit : d + 1 ≤ 2 ^ k)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1)
    (j : Fin (2 ^ k)) :
    |(gaussianScalarDecode (gaussianCompactPrecisions k s v).half
      (gaussianFamilyExpInputs T d k s v input)[j.val]).re| ≤ (s : ℝ) + 2 := by
  let P := gaussianCompactPrecisions k s v
  let u := P.last + 2 * (2 ^ k * (s + 1)) + 4
  let ref := (sampleHalfProjectionRun k (generalFloorLogReference k s (gaussianDyadicDecode input))).1 j
  let z := gaussianScalarDecode P.half (gaussianFamilyExpInputs T d k s v input)[j.val]
  have he : ‖z - ref‖ ≤ 1 / (2 : ℝ) ^ u := by
    dsimp only [z]
    rw [gaussian_family_exp_inputs_eq]
    exact general_floor_integer_half_error d k s u (T P.first k) (T P.log k) (T P.half k)
      (gaussianReencode input P.first) (gaussianDyadicDecode input) hfit hP
      (gaussian_reencode_error d P.first input)
      (fun l i => (hT P.first k l i).1) (fun l i => (hT P.log k l i).1)
      (fun l i => (hT P.half k l i).1) j
  have hE : 1 / (2 : ℝ) ^ u ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
  have h := gaussian_real_abs_transfer z ref ((s : ℝ) + 1) _
    (gaussian_floor_half_real_bound d k s (gaussianDyadicDecode input) hP j) he
  change |z.re| ≤ _
  linarith

/-- G162: combine finite exp error with the N-independent perturbation budget. -/
theorem gaussian_split_exp_of_half_approx (d k s a b : ℕ) (p : Fin (d + 1) → ℂ)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput p).eval z‖ ≤ 1)
    (j : Fin (2 ^ k)) (x : GaussianDyadicScalar)
    (hx : ‖gaussianScalarDecode a x - (sampleHalfProjectionRun k (generalFloorLogReference k s p)).1 j‖ ≤
      1 / (2 : ℝ) ^ (b + 2 * (s + 1) + 3)) :
    ‖gaussianScalarDecode b (gaussianSplitExp a x (s + 2) b) -
      Complex.exp ((sampleHalfProjectionRun k (generalFloorLogReference k s p)).1 j)‖ ≤
      3 / (2 : ℝ) ^ b := by
  let z := (sampleHalfProjectionRun k (generalFloorLogReference k s p)).1 j
  have hE : 1 / (2 : ℝ) ^ (b + 2 * (s + 1) + 3) ≤ 1 :=
    (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
  have h := gaussian_real_abs_transfer (gaussianScalarDecode a x) z ((s : ℝ) + 1) _
    (gaussian_floor_half_real_bound d k s p hP j) hx
  have habs : |(gaussianScalarDecode a x).re| ≤ ((s + 2 : ℕ) : ℝ) := by push_cast; linarith
  have hlocal := gaussian_split_exp_error a (s + 2) b x habs
  have htransport := gaussian_floor_exp_local_budget d k s b p hP j (gaussianScalarDecode a x) hx
  calc
    _ ≤ ‖gaussianScalarDecode b (gaussianSplitExp a x (s + 2) b) - Complex.exp (gaussianScalarDecode a x)‖ +
      ‖Complex.exp (gaussianScalarDecode a x) - Complex.exp z‖ := by
        simpa only [dist_eq_norm] using dist_triangle
          (gaussianScalarDecode b (gaussianSplitExp a x (s + 2) b))
          (Complex.exp (gaussianScalarDecode a x)) (Complex.exp z)
    _ ≤ 2 / (2 : ℝ) ^ b + (1 / 4 : ℝ) / 2 ^ b := add_le_add hlocal htransport
    _ = (9 / 4 : ℝ) / 2 ^ b := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (by norm_num) (by positivity)


/-- G163: counters and output come from the very same integer executions. -/
theorem gaussian_counted_split_exp_correct (a B b : ℕ) (x : GaussianDyadicScalar) :
    let p := gaussianSplitPrecision B b
    let r := gaussianCountedSplitExp a x B b
    r.value = gaussianSplitExp a x B b ∧
    r.realTerms = gaussianExpTerms B (p + 2) ∧ r.phaseTerms = p + 77 ∧
    r.piTerms = 2 * (p + x.2.natAbs.size + 5) := by
  let p := gaussianSplitPrecision B b
  have hp (k : ℕ) : (gaussianCountedPi k).value = gaussianIntegerPi k :=
    (gaussian_counted_pi_correct k).1
  refine ⟨?_, rfl, ?_, ?_⟩
  · simp only [gaussianCountedSplitExp, gaussianSplitExp, gaussianReducedPhase,
      gaussianReducedAngle, hp, gaussian_counted_integer_exp_value, gaussian_integer_dyadic_exp_eq]
  · change gaussianExpTerms 8 (p + 3 + 2) = p + 77
    have hscale : gaussianExpScale 8 = 5 := by decide
    simp only [gaussianExpTerms, hscale]
    norm_num
  · change (gaussianCountedPi (p + x.2.natAbs.size + 2)).arithmetic.additions - 1 = _
    rw [(gaussian_counted_pi_correct _).2.2.1]
    omega

/-- G164: the actual total scheduled series length has no magnitude-of-angle factor. -/
theorem gaussian_split_exp_terms_bound (a B b : ℕ) (x : GaussianDyadicScalar) :
    let r := gaussianCountedSplitExp a x B b
    r.realTerms + r.phaseTerms + r.piTerms ≤ 4 * b + 20 * B + 2 * x.2.natAbs.size + 128 := by
  let p := gaussianSplitPrecision B b
  have h := gaussian_counted_split_exp_correct a B b x
  dsimp only
  rw [h.2.1, h.2.2.1, h.2.2.2]
  have hn := (gaussian_exp_parameter_bounds B p).2
  have hs : (B + 1).size ≤ B + 1 := Nat.size_le.mpr Nat.lt_two_pow_self
  dsimp only [p, gaussianSplitPrecision] at hn ⊢
  omega

/-- The output magnitude is controlled by the real amplitude, not the phase. -/
theorem gaussian_split_exp_norm_bound (a B b : ℕ) (x : GaussianDyadicScalar)
    (hx : |(gaussianScalarDecode a x).re| ≤ (B : ℝ)) :
    ‖gaussianScalarDecode b (gaussianSplitExp a x B b)‖ ≤ (2 : ℝ) ^ (2 * B + 2) := by
  have he := gaussian_split_exp_error a B b x hx
  have hr : ‖Complex.exp (gaussianScalarDecode a x)‖ ≤ (2 : ℝ) ^ (2 * B) := by
    rw [Complex.norm_exp]
    exact (Real.exp_le_exp.mpr ((le_abs_self _).trans hx)).trans (gaussian_exp_nat_real_bound B)
  have hn := norm_le_norm_sub_add (gaussianScalarDecode b (gaussianSplitExp a x B b))
    (Complex.exp (gaussianScalarDecode a x))
  have hE : 2 / (2 : ℝ) ^ b ≤ 2 := div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
  have hp : (1 : ℝ) ≤ 2 ^ (2 * B) := one_le_pow₀ (by norm_num)
  rw [pow_add]
  norm_num only [pow_two]
  nlinarith

/-- G165: even an arbitrarily large imaginary numerator produces bounded output words. -/
theorem gaussian_split_exp_output_bits (a B b : ℕ) (x : GaussianDyadicScalar)
    (hx : |(gaussianScalarDecode a x).re| ≤ (B : ℝ)) :
    GaussianScalarBits (gaussianSplitExp a x B b) (b + 2 * B + 3) := by
  have h := gaussian_scalar_numerator_bound b (2 ^ (2 * B + 2)) (gaussianSplitExp a x B b)
    (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using gaussian_split_exp_norm_bound a B b x hx)
  have hp : (2 : ℕ) ^ b * 2 ^ (2 * B + 2) = 2 ^ (b + 2 * B + 2) := by
    rw [← pow_add]
    congr 1
  rw [hp] at h
  exact ⟨by simpa only [Nat.size_pow, Nat.add_assoc] using Nat.size_le_size h.1,
    by simpa only [Nat.size_pow, Nat.add_assoc] using Nat.size_le_size h.2⟩

/-- G166: raw Euclidean reduction operands have a public word bound. -/
theorem gaussian_phase_reduction_work_bits (a K : ℕ) (y : ℤ) :
    ∀ z ∈ gaussianPhaseReductionWork a K y,
      z.natAbs.size ≤ a + y.natAbs.size + 16 * (K + 8) ^ 2 + 8 := by
  let pi := gaussianIntegerPi K
  let r := gaussianPhaseReduction a y pi
  let P := 16 * (K + 8) ^ 2
  let M : ℤ := (2 : ℤ) ^ (a + 1) * pi.numerator
  have hbits := gaussian_integer_pi_bits K
  have hn : pi.numerator.natAbs.size ≤ P := hbits.1.trans hbits.2.2.2
  have hd : pi.denominator.size ≤ P := hbits.2.1.trans hbits.2.2.2
  have hdI : (pi.denominator : ℤ).natAbs.size ≤ P := by simpa only [Int.natAbs_natCast] using hd
  have hp := gaussian_integer_pi_correct K
  have hDq : (0 : ℚ) < pi.denominator := by exact_mod_cast hp.1
  have hNq : (0 : ℚ) < pi.numerator := by
    have h := mul_pos hp.2.2.1 hDq
    change (0 : ℚ) < (pi.numerator : ℚ) / pi.denominator * pi.denominator at h
    simpa only [div_mul_cancel₀ _ (ne_of_gt hDq)] using h
  have hN : (0 : ℤ) < pi.numerator := by exact_mod_cast hNq
  have hMpos : 0 < M := by dsimp only [M]; positivity
  have ha : ((2 : ℤ) ^ a).natAbs.size ≤ a + 1 := by
    norm_num [Int.natAbs_pow, Nat.size_pow]
  have ha1 : ((2 : ℤ) ^ (a + 1)).natAbs.size ≤ a + 2 := by
    norm_num [Int.natAbs_pow, Nat.size_pow]
  have hU := gaussian_integer_mul_bits y (pi.denominator : ℤ) y.natAbs.size P (le_refl _) hdI
  have hM : M.natAbs.size ≤ a + 2 + P :=
    gaussian_integer_mul_bits ((2 : ℤ) ^ (a + 1)) pi.numerator (a + 2) P ha1 hn
  have hV : (r.denominator : ℤ).natAbs.size ≤ a + 1 + P := by
    change (((2 ^ a * pi.denominator : ℕ) : ℤ)).natAbs.size ≤ _
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
      gaussian_integer_mul_bits ((2 : ℤ) ^ a) (pi.denominator : ℤ) (a + 1) P ha hdI
  have hVN : r.denominator.size ≤ a + 1 + P := by simpa only [Int.natAbs_natCast] using hV
  have hc := gaussian_phase_reduction_correct a K y
  have hq : r.quotient.natAbs.size ≤ y.natAbs.size := Nat.size_le_size hc.2.2.2.2
  have hr0 : 0 ≤ r.remainder := hc.2.1
  have hrM : r.remainder < M := Int.emod_lt_of_pos _ hMpos
  have hrabs : r.remainder.natAbs ≤ M.natAbs := by
    have h : |r.remainder| ≤ |M| := by
      rw [abs_of_nonneg hr0, abs_of_pos hMpos]
      exact hrM.le
    rw [← Int.natCast_natAbs, ← Int.natCast_natAbs] at h
    exact_mod_cast h
  have hr := (Nat.size_le_size hrabs).trans hM
  intro z hz
  change z ∈ [y, pi.numerator, (pi.denominator : ℤ), (2 : ℤ) ^ a, (2 : ℤ) ^ (a + 1),
    y * pi.denominator, M, r.quotient, r.remainder, (r.denominator : ℤ)] at hz
  change z.natAbs.size ≤ a + y.natAbs.size + P + 8
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num only [Int.natAbs_natCast] <;> omega

private theorem split_bits_of_norm_pow (p c : ℕ) (x : GaussianDyadicScalar)
    (hx : ‖gaussianScalarDecode p x‖ ≤ (2 : ℝ) ^ c) : GaussianScalarBits x (p + c + 1) := by
  have h := gaussian_scalar_numerator_bound p (2 ^ c) x
    (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hx)
  rw [← pow_add] at h
  exact ⟨by simpa only [Nat.size_pow] using Nat.size_le_size h.1,
    by simpa only [Nat.size_pow] using Nat.size_le_size h.2⟩

/-- G167: final split products and precision conversions do not inherit the
possibly enormous imaginary numerator. Internal exp data are audited separately. -/
theorem gaussian_split_product_work_bits (a B b : ℕ) (x : GaussianDyadicScalar)
    (hx : |(gaussianScalarDecode a x).re| ≤ (B : ℝ)) :
    ∀ z ∈ gaussianSplitProductWork a x B b,
      z.natAbs.size ≤ 4 * gaussianSplitPrecision B b + 2 * B + 8 := by
  let p := gaussianSplitPrecision B b
  let r := gaussianIntegerDyadicExp a (x.1, 0) B p
  let q := gaussianReducedPhase a x.2 p
  let z := gaussianIntegerMul r q
  have hreal : ‖gaussianScalarDecode a (x.1, 0)‖ ≤ (B : ℝ) := by
    rw [gaussian_scalar_decode_real_part, Complex.norm_real, Real.norm_eq_abs]
    exact hx
  have he := gaussian_integer_dyadic_exp_error a B p (x.1, 0) hreal
  rw [gaussian_scalar_decode_real_part] at he
  have hn := norm_le_norm_sub_add (gaussianScalarDecode p r)
    (Complex.exp ((gaussianScalarDecode a x).re : ℂ))
  have hR : ‖Complex.exp ((gaussianScalarDecode a x).re : ℂ)‖ ≤ (2 : ℝ) ^ (2 * B) := by
    rw [Complex.norm_exp, Complex.ofReal_re]
    exact (Real.exp_le_exp.mpr ((le_abs_self _).trans hx)).trans (gaussian_exp_nat_real_bound B)
  have hE : 2 / (2 : ℝ) ^ p ≤ 2 := div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
  have hC : (1 : ℝ) ≤ 2 ^ (2 * B) := one_le_pow₀ (by norm_num)
  have hrnorm : ‖gaussianScalarDecode p r‖ ≤ (2 : ℝ) ^ (2 * B + 2) := by
    change ‖gaussianScalarDecode p r - Complex.exp ((gaussianScalarDecode a x).re : ℂ)‖ ≤ _ at he
    rw [pow_add]
    norm_num only [pow_two]
    nlinarith
  have hr : GaussianScalarBits r (p + 2 * B + 3) := by
    simpa only [Nat.add_assoc] using split_bits_of_norm_pow p (2 * B + 2) r hrnorm
  have hqb := (gaussian_reduced_phase_error a p x.2).2
  have hq : GaussianScalarBits q (p + 1) :=
    ⟨by simpa only [Nat.size_pow] using Nat.size_le_size hqb.1,
      by simpa only [Nat.size_pow] using Nat.size_le_size hqb.2⟩
  have hz := gaussian_integer_pair_mul_bits r q (p + 2 * B + 3) (p + 1) hr hq
  have h11 := gaussian_integer_mul_bits r.1 q.1 (p + 2 * B + 3) (p + 1) hr.1 hq.1
  have h22 := gaussian_integer_mul_bits r.2 q.2 (p + 2 * B + 3) (p + 1) hr.2 hq.2
  have h12 := gaussian_integer_mul_bits r.1 q.2 (p + 2 * B + 3) (p + 1) hr.1 hq.2
  have h21 := gaussian_integer_mul_bits r.2 q.1 (p + 2 * B + 3) (p + 1) hr.2 hq.1
  have hr1 := hr.1; have hr2 := hr.2; have hq1 := hq.1; have hq2 := hq.2
  have hz1 : z.1.natAbs.size ≤ 2 * p + 2 * B + 5 := hz.1.trans (by omega)
  have hz2 : z.2.natAbs.size ≤ 2 * p + 2 * B + 5 := hz.2.trans (by omega)
  have hbp : b ≤ p := by dsimp only [p, gaussianSplitPrecision]; omega
  intro t ht
  change t ∈ [r.1, r.2, q.1, q.2, r.1 * q.1, r.2 * q.2, r.1 * q.2, r.2 * q.1, z.1, z.2] ++
    gaussianShiftWork (p + p) b z.1 ++ gaussianShiftWork (p + p) b z.2 at ht
  change t.natAbs.size ≤ 4 * p + 2 * B + 8
  simp only [List.mem_append] at ht
  rcases ht with (ht | ht) | ht
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · exact (gaussian_shift_work_bits (p + p) b z.1 t ht).trans (by omega)
  · exact (gaussian_shift_work_bits (p + p) b z.2 t ht).trans (by omega)

/-- G168: full real-exp data words have a polynomial parameter envelope. -/
theorem gaussian_split_real_exp_work_bound (a B b : ℕ) (x : GaussianDyadicScalar)
    (hx : |(gaussianScalarDecode a x).re| ≤ (B : ℝ)) :
    gaussianIntegerExpBits a (x.1, 0) B (gaussianSplitPrecision B b) ≤
      8192 * (a + b + B + 16) ^ 3 := by
  let S := a + b + B + 16
  let p := gaussianSplitPrecision B b
  let n := gaussianExpTerms B (p + 2)
  let h := gaussianExpScale B
  have hS : 16 ≤ S := by dsimp only [S]; omega
  have ha : a ≤ S := by dsimp only [S]; omega
  have hB : B + 2 ≤ S := by dsimp only [S]; omega
  have hp : p ≤ 2 * S := by dsimp only [p, gaussianSplitPrecision, S]; omega
  have hreal : ‖gaussianScalarDecode a (x.1, 0)‖ ≤ (B : ℝ) := by
    rw [gaussian_scalar_decode_real_part, Complex.norm_real, Real.norm_eq_abs]
    exact hx
  have hraw := (gaussian_scalar_numerator_bound a B (x.1, 0) hreal).1
  have hxb : x.1.natAbs.size ≤ a + B.size := by
    apply Nat.size_le.mpr
    apply lt_of_le_of_lt hraw
    calc
      _ < 2 ^ a * 2 ^ B.size := Nat.mul_lt_mul_of_pos_left (Nat.lt_size_self B) (by positivity)
      _ = _ := (pow_add (2 : ℕ) a B.size).symm
  have hsizeB : B.size ≤ B := Nat.size_le.mpr Nat.lt_two_pow_self
  have hX : x.1.natAbs.size ≤ S := hxb.trans (by dsimp only [S]; omega)
  have hsB : (B + 1).size ≤ B + 1 := Nat.size_le.mpr Nat.lt_two_pow_self
  have hscale : h ≤ S := by dsimp only [h, gaussianExpScale]; omega
  have hrestore : 2 ^ h ≤ 4 * S :=
    (gaussian_exp_parameter_bounds B p).1.trans (Nat.mul_le_mul_left 4 (by omega))
  have hn : n ≤ 12 * S := by
    have he := (gaussian_exp_parameter_bounds B p).2
    change n ≤ p + 8 * (B + 1) + (B + 1).size + 6 at he
    dsimp only [S, p, gaussianSplitPrecision] at hp ⊢
    dsimp only [p, gaussianSplitPrecision] at he
    omega
  have hn1 : n + 1 ≤ 13 * S := by omega
  have hns : (n + 1).size ≤ 13 * S :=
    (show (n + 1).size ≤ n + 1 from Nat.size_le.mpr Nat.lt_two_pow_self).trans hn1
  have hi : x.1.natAbs.size + (a + h + 1) + (n + 1).size + 2 ≤ 18 * S := by omega
  have hm := Nat.mul_le_mul hn1 hi
  have hT : (n + 1) * (x.1.natAbs.size + (a + h + 1) + (n + 1).size + 2) ≤ 234 * S ^ 2 := by
    nlinarith only [hm]
  have hfinal := Nat.mul_le_mul hrestore (Nat.add_le_add_right hT 1)
  change 2 ^ h * ((n + 1) * (x.1.natAbs.size + (0 : ℤ).natAbs.size +
    (a + h + 1) + (n + 1).size + 2) + 1) + p + 2 ≤ _
  norm_num only [Int.natAbs_zero, Nat.size_zero, Nat.add_zero]
  change _ ≤ 8192 * S ^ 3
  have hcube : S ≤ S ^ 3 := by
    simpa only [pow_one] using pow_le_pow_right₀
      (show 1 ≤ S by omega) (show (1 : ℕ) ≤ 3 by decide)
  nlinarith only [hfinal, hcube, hS, hp]

/-- G169: the phase exponential after arbitrary-angle reduction has bounded
input and only five restoration squares, independent of the original angle. -/
theorem gaussian_reduced_phase_exp_work_bound (a b : ℕ) (y : ℤ) :
    let p := b + 3
    let angle := gaussianReducedAngle a y b
    gaussianIntegerExpBits p (0, angle) 8 p ≤ 512 * (b + 80) ^ 2 := by
  let p := b + 3
  let angle := gaussianReducedAngle a y b
  have hc := gaussian_reduced_angle_error a b y
  have hn : ‖gaussianScalarDecode p (0, angle)‖ ≤ (2 : ℝ) ^ 3 := by
    rw [gaussian_scalar_decode_imag, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
    rw [abs_of_nonneg (by exact div_nonneg (by exact_mod_cast hc.1) (by positivity))]
    norm_num only [show (2 : ℝ) ^ 3 = 8 by norm_num]
    exact hc.2.1
  have hy : angle.natAbs.size ≤ p + 4 := (split_bits_of_norm_pow p 3 (0, angle) hn).2
  have hscale : gaussianExpScale 8 = 5 := by decide
  have hterms : gaussianExpTerms 8 (p + 2) = p + 74 := by
    simp only [gaussianExpTerms, hscale]
    norm_num
  change gaussianIntegerExpBits p (0, angle) 8 p ≤ _
  dsimp only [gaussianIntegerExpBits]
  rw [hscale, hterms]
  norm_num only [Int.natAbs_zero, Nat.size_zero, zero_add, show (2 : ℕ) ^ 5 = 32 by decide]
  have hs : (p + 74 + 1).size ≤ p + 74 + 1 := Nat.size_le.mpr Nat.lt_two_pow_self
  have hi : angle.natAbs.size + (p + 5 + 1) + (p + 74 + 1).size + 2 ≤ 3 * p + 87 := by omega
  have hm := Nat.mul_le_mul_left (p + 74 + 1) hi
  have hb : b + 80 = p + 77 := rfl
  rw [hb]
  nlinarith only [hm]

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
