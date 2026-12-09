import QuantumAlgorithmResearch.QSPZeroMarginDeflation.StrictRationalRatioCorrectness
set_option backward.isDefEq.respectTransparency false
/-! Reflection transports the actually built zero-free denominator to the
exterior. The Laurent numerator is the original input, not a reencoded target. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

theorem strict_rational_ratio_reflected_circle (Q : Polynomial ℂ) (z : ℂ) (hz : ‖z‖=1) :
    strictRationalRatioReflected Q z=star (Q.eval z) := by
  have hi : (star z)⁻¹=z := by
    have h : z⁻¹=star z := Complex.inv_eq_conj hz
    rw [←h,inv_inv]
  simp only [strictRationalRatioReflected,hi]

theorem strict_rational_ratio_reflected_error (Q q : Polynomial ℂ) (z : ℂ) (hz : ‖z‖=1) :
    ‖(strictRationalRatioReflected q z)⁻¹-(strictRationalRatioReflected Q z)⁻¹‖=
      ‖(q.eval z)⁻¹-(Q.eval z)⁻¹‖ := by
  rw [strict_rational_ratio_reflected_circle q z hz,strict_rational_ratio_reflected_circle Q z hz]
  have hid : star ((q.eval z)⁻¹-(Q.eval z)⁻¹)=(star (q.eval z))⁻¹-(star (Q.eval z))⁻¹ := by
    change (starRingEnd ℂ) ((q.eval z)⁻¹-(Q.eval z)⁻¹)=_
    rw [map_sub,map_inv₀,map_inv₀]
    rfl
  rw [←hid,norm_star]

/-- G543: no exterior spurious poles and uniform whole-circle original Laurent b/a error. -/
theorem strict_rational_ratio_laurent_endpoint : ∀ (d u : ℕ) (input : GaussianDyadicArray (2*d)), 0<d →
  (∀ z : ℂ, ‖z‖=1 → ‖strictRatioLaurentInput d (gaussianDyadicDecode (gaussianArrayInput input)) z‖≤1-1/(2:ℝ)^u) →
  let P := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))
  ∃ Q : Polynomial ℂ, strictRootSafeFactorSpec (2*d) P Q ∧
    ∀ t : ℕ, let q := strictRationalRatioPolynomial (2*d) u t input
      (∀ z : ℂ, 1≤‖z‖ → strictRationalRatioReflected q z≠0) ∧
      (∀ z : ℂ, ‖z‖=1 →
        ‖strictRatioLaurentInput d (gaussianDyadicDecode (gaussianArrayInput input)) z/strictRationalRatioReflected q z-
          strictRatioLaurentInput d (gaussianDyadicDecode (gaussianArrayInput input)) z/strictRationalRatioReflected Q z‖≤1/(2:ℝ)^t) := by
  intro d u input hd hB
  have hP : ∀ z : ℂ, ‖z‖=1 →
      ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖≤1-1/(2:ℝ)^u := by
    intro z hz
    simpa only [strictRatioLaurentInput,norm_mul,norm_zpow,hz,one_zpow,one_mul] using hB z hz
  obtain ⟨Q,hspec,hall⟩ := strict_rational_ratio_common_factor (2*d) u input (by omega) hP
  refine ⟨Q,hspec,?_⟩
  intro t
  let q := strictRationalRatioPolynomial (2*d) u t input
  have h := (hall t).2.2
  refine ⟨?_,?_⟩
  · intro z hz
    apply star_ne_zero.mpr
    exact (h ((star z)⁻¹) (by rw [norm_inv,norm_star]; exact inv_le_one_of_one_le₀ hz)).1
  · intro z hz
    have hi : ‖(strictRationalRatioReflected q z)⁻¹-(strictRationalRatioReflected Q z)⁻¹‖≤1/(2:ℝ)^(t+1) := by
      rw [strict_rational_ratio_reflected_error Q q z hz]
      exact (h z hz.le).2.1
    have hn : ‖strictRatioLaurentInput d (gaussianDyadicDecode (gaussianArrayInput input)) z‖≤1 :=
      (hB z hz).trans (sub_le_self _ (by positivity))
    apply (strict_rational_ratio_mul_error _ _ _ _ hn hi).trans
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
