import QuantumAlgorithmResearch.QSPZeroMarginDeflation.StrictFiniteRatioExp
set_option backward.isDefEq.respectTransparency false
/-! Actual first-transform words and finite negative exponentials supply one
exact integer product. All approximation inputs are derived from original p. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

private theorem product_error (x y U V : ℂ) (M E : ℝ)
    (hU : ‖U‖ ≤ 1) (hV : ‖V‖ ≤ M) (hE : E ≤ 1) (hE0 : 0 ≤ E)
    (hx : ‖x-U‖ ≤ E) (hy : ‖y-V‖ ≤ 3*E) : ‖x*y-U*V‖ ≤ (M+6)*E := by
  have hxn : ‖x‖ ≤ 2 := by
    have h := norm_le_norm_add_norm_sub U x
    rw [norm_sub_rev U x] at h
    linarith
  calc
    _ = ‖x*(y-V)+(x-U)*V‖ := by congr 1; ring
    _ ≤ ‖x*(y-V)‖+‖(x-U)*V‖ := norm_add_le _ _
    _ = ‖x‖*‖y-V‖+‖x-U‖*‖V‖ := by rw [norm_mul,norm_mul]
    _ ≤ 2*(3*E)+E*M := add_le_add
      (mul_le_mul hxn hy (norm_nonneg _) (by norm_num))
      (mul_le_mul hx hV (norm_nonneg _) hE0)
    _ = _ := by ring

theorem strict_finite_ratio_first_error (d k u w : ℕ) (input : GaussianDyadicInput d)
    (hfit : d+1 ≤ 2^k)
    (hP : ∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1-1/(2:ℝ)^u)
    (j : Fin (2^k)) :
    let h := strictFiniteHalfRun d k u w input
    ‖gaussianScalarDecode h.logRun.firstPrecision h.logRun.first.values[j.val] -
      (generalFloorInput (gaussianDyadicDecode input)).eval (strictRatioFFTOmega k ^ j.val)‖ ≤ 1/(2:ℝ)^w := by
  let r := gaussianFFTPrecision k (u+1) w
  let b := gaussianFFTPrecision k (u+1) r
  let a := gaussianFFTPrecision k 1 (u+b+6)
  have hp : ∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1 :=
    fun z hz => (hP z hz).trans (sub_le_self _ (by positivity))
  have he := general_floor_integer_sample_error d k (u+b+6) (gaussianDirectTwiddles a k)
    (gaussianShortShiftReencode input a) (gaussianDyadicDecode input) hfit hp
    (gaussian_optimized_reencode_error d a input) (fun l i => (gaussian_direct_twiddles_error a k l i).1) j
  have hw : w ≤ u+b+6 := by dsimp only [b,r,gaussianFFTPrecision]; omega
  exact he.trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hw))

theorem strict_finite_ratio_negative_exp_norm (d k u : ℕ) (p : Fin (d+1) → ℂ)
    (hP : ∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput p).eval z‖ ≤ 1-1/(2:ℝ)^u)
    (j : Fin (2^k)) :
    ‖Complex.exp (-star ((sampleHalfProjectionRun k (strictFiniteLogReference k p)).1 j))‖ ≤ (2:ℝ)^(2*(u+1)) := by
  rw [Complex.norm_exp]
  have hr : (-star ((sampleHalfProjectionRun k (strictFiniteLogReference k p)).1 j)).re ≤ ((u+1:ℕ):ℝ) := by
    simp only [Complex.neg_re,Complex.star_def,Complex.conj_re,Nat.cast_add,Nat.cast_one]
    have h := (abs_le.mp (strict_finite_half_real_bound d k u p hP j)).1
    linarith
  exact (Real.exp_le_exp.mpr hr).trans (gaussian_exp_nat_real_bound (u+1))

theorem strict_finite_ratio_reference_norm (d k u : ℕ) (p : Fin (d+1) → ℂ)
    (hP : ∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput p).eval z‖ ≤ 1-1/(2:ℝ)^u)
    (j : Fin (2^k)) : ‖strictFiniteRatioReference p k j‖ ≤ (2:ℝ)^(2*(u+1)) := by
  have hz : ‖strictRatioFFTOmega k ^ j.val‖=1 := by rw [norm_pow,strictRatioFFTOmega,Complex.norm_exp_ofReal_mul_I,one_pow]
  have hu := (hP _ hz).trans (sub_le_self 1 (by positivity : 0 ≤ 1/(2:ℝ)^u))
  simpa only [strictFiniteRatioReference,norm_mul,one_mul] using mul_le_mul hu (strict_finite_ratio_negative_exp_norm d k u p hP j)
    (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)

/-- G513: the same two finite children supply each sample and its error. -/
theorem strict_finite_ratio_samples_error (d k u v : ℕ) (input : GaussianDyadicInput d)
    (hfit : d+1 ≤ 2^k)
    (hP : ∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (gaussianDyadicDecode input)).eval z‖ ≤ 1-1/(2:ℝ)^u) :
    let r := strictFiniteRatioRun d k u v input
    ∀ j : Fin (2^k),
      r.samples[j.val] = gaussianIntegerMul r.half.logRun.first.values[j.val] r.exponentials[j.val] ∧
      ‖gaussianScalarDecode r.samplePrecision r.samples[j.val] - strictFiniteRatioReference (gaussianDyadicDecode input) k j‖ ≤
        ((2:ℝ)^(2*(u+1))+6)/(2:ℝ)^r.expPrecision := by
  dsimp only
  let b := strictFiniteRatioExpPrecision k u v
  let w := b+2*(u+1)+3
  let h := strictFiniteHalfRun d k u w input
  let p := gaussianDyadicDecode input
  intro j
  refine ⟨by simp only [strictFiniteRatioRun,Vector.getElem_ofFn],?_⟩
  have he := strict_finite_ratio_exp_error d k u h.precision b p hP j h.third.values[j.val]
    (strict_finite_half_error d k u w input hfit hP j)
  have hf := strict_finite_ratio_first_error d k u w input hfit hP j
  have hmono : 1/(2:ℝ)^w ≤ 1/(2:ℝ)^b :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by dsimp only [w]; omega))
  have hz : ‖strictRatioFFTOmega k ^ j.val‖=1 := by rw [norm_pow,strictRatioFFTOmega,Complex.norm_exp_ofReal_mul_I,one_pow]
  have hu := (hP _ hz).trans (sub_le_self 1 (by positivity : 0 ≤ 1/(2:ℝ)^u))
  have hE : 1/(2:ℝ)^b ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
  have hm := product_error
    (gaussianScalarDecode h.logRun.firstPrecision h.logRun.first.values[j.val])
    (gaussianScalarDecode b (gaussianSplitExp h.precision (strictFiniteRatioNegConj h.third.values[j.val]) (u+2) b))
    ((generalFloorInput p).eval (strictRatioFFTOmega k ^ j.val))
    (Complex.exp (-star ((sampleHalfProjectionRun k (strictFiniteLogReference k p)).1 j)))
    ((2:ℝ)^(2*(u+1))) (1/(2:ℝ)^b) hu
    (strict_finite_ratio_negative_exp_norm d k u p hP j) hE (by positivity) (hf.trans hmono)
    (by simpa only [mul_one_div] using he)
  simpa only [strictFiniteRatioRun,Vector.getElem_ofFn,Vector.getElem_map,
    strict_finite_ratio_mul_decode,strictFiniteRatioReference,mul_one_div] using hm

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
