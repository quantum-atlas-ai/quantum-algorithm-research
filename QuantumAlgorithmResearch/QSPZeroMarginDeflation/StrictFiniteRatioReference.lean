import QuantumAlgorithmResearch.QSPZeroMarginDeflation.StrictFiniteRatioModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.StrictFiniteFourierOutput
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.StrictRatioFFTSamples
set_option backward.isDefEq.respectTransparency false
/-! Same raw zero-floor logarithm, exact negative conjugation and integer
product interpretations. No mathematical reference supplies executed values. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

theorem strict_finite_ratio_neg_decode (a : ℕ) (x : GaussianDyadicScalar) :
    gaussianScalarDecode a (strictFiniteRatioNegConj x) = -star (gaussianScalarDecode a x) := by
  apply Complex.ext <;> simp [gaussianScalarDecode,strictFiniteRatioNegConj,neg_div]

theorem strict_finite_ratio_mul_decode (a b : ℕ) (x y : GaussianDyadicScalar) :
    gaussianScalarDecode (a+b) (gaussianIntegerMul x y) =
      gaussianScalarDecode a x * gaussianScalarDecode b y := by
  apply Complex.ext <;> simp [gaussianScalarDecode,gaussianIntegerMul,pow_add] <;> ring

private theorem ratio_exp_scale_cancel (M : ℝ) (hM : 0 < M) (z : ℂ) :
    Complex.exp (-star (z + (-(Real.log M : ℂ)) / 2)) / (Real.sqrt M : ℂ) =
      Complex.exp (-star z) := by
  have hs : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM
  have he : (Real.sqrt M : ℂ) = Complex.exp ((Real.log M : ℂ) / 2) := by
    rw [show (Real.log M : ℂ) / 2 = ((Real.log M / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_exp, ← Real.log_sqrt hM.le, Real.exp_log hs]
  apply (div_eq_iff (Complex.ofReal_ne_zero.mpr hs.ne')).mpr
  rw [he, ← Complex.exp_add]
  congr 1
  apply Complex.ext <;> simp
  ring

/-- G511: normalized and raw samples are the same original ratio computation. -/
theorem strict_finite_ratio_reference_eq (d k s : ℕ) (p : Fin (d + 1) → ℂ)
    (hfit : d + 1 ≤ 2 ^ k)
    (hP : ∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput p).eval z‖ ≤ 1-1/(2:ℝ)^s) :
    strictFiniteRatioReference p k = (strictRatioFFTExecutionRun p k).ratioValues := by
  let M := generalFloorScale p
  let L := strictFiniteLogReference k p
  let A : Fin (2 ^ k) → ℂ := fun l =>
    ((Real.log ((strictRatioFFTExecutionRun p k).profileValues l).re : ℝ) : ℂ)
  have hM : 0 < M := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (general_floor_scale_two_le p)
  have hlogs : A = fun l => L l + (-(Real.log M : ℂ)) := by
    funext l
    let z := (Complex.exp ((2 * Real.pi / (2 ^ k : ℕ) : ℝ) * Complex.I)) ^ l.val
    have hz : ‖z‖ = 1 := by dsimp [z]; rw [norm_pow, Complex.norm_exp_ofReal_mul_I, one_pow]
    have hF : 0 < 1 - ‖(generalFloorInput p).eval z‖ ^ 2 := by
      have hg := (strict_finite_true_gap s _ (hP z hz)).1
      have hδ : 0 < 1/(2:ℝ)^s := by positivity
      linarith
    change ((Real.log ((1 - Complex.normSq ((strictRatioFFTExecutionRun p k).inputValues l)) / M) : ℝ) : ℂ) = _
    have hi : (strictRatioFFTExecutionRun p k).inputValues l = (generalFloorInput p).eval z :=
      general_floor_input_samples d k p hfit l
    rw [hi, Complex.normSq_eq_norm_sq,
      Real.log_div hF.ne' hM.ne']
    push_cast
    dsimp only [L,strictFiniteLogReference,z]
    simp only [sub_eq_add_neg]

  funext j
  have hi : (strictRatioFFTExecutionRun p k).inputValues j =
      (generalFloorInput p).eval (strictRatioFFTOmega k ^ j.val) :=
    general_floor_input_samples d k p hfit j
  change _ = (strictRatioFFTExecutionRun p k).inputValues j *
    Complex.exp (-star ((sampleHalfProjectionRun k A).1 j)) / (Real.sqrt M : ℂ)
  rw [hi,hlogs,gaussian_half_projection_add_constant,mul_div_assoc,ratio_exp_scale_cancel M hM]
  rfl

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
