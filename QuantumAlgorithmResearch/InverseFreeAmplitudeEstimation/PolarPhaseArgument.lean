import QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.PolarPhaseGeometry
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Calculus.MeanValue
/-! # Principal argument bounds for the uniform phase inverse

Right-half-plane identities keep the actual principal branch. Scalar arctan
estimates and explicit quotient differences supply finite-difference bounds.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
open Matrix Set
open scoped Classical BigOperators Matrix.Norms.L2Operator

theorem polar_arctan_lipschitz (s t : ℝ) : |Real.arctan s-Real.arctan t| ≤ |s-t| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s := Set.univ) (f := Real.arctan) (f' := fun x => 1/(1+x^2)) (C := 1)
    (fun x _ => (Real.hasDerivAt_arctan x).hasDerivWithinAt)
    (fun x _ => by
      rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      exact (div_le_one (by positivity)).mpr (by nlinarith [sq_nonneg x]))
    convex_univ (Set.mem_univ t) (Set.mem_univ s)
  simpa only [Real.norm_eq_abs,one_mul] using h

theorem polar_arctan_remainder_lipschitz (s t : ℝ)
    (hs : |s| ≤ 1/7) (ht : |t| ≤ 1/7) :
    |(Real.arctan s-s)-(Real.arctan t-t)| ≤ (1/49)*|s-t| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s := Set.Icc (-(1/7 : ℝ)) (1/7)) (f := fun x => Real.arctan x-x)
    (f' := fun x => 1/(1+x^2)-1) (C := 1/49)
    (fun x _ => ((Real.hasDerivAt_arctan x).sub (hasDerivAt_id x)).hasDerivWithinAt)
    (fun x hx => by
      have hx2 : x^2 ≤ (1/7 : ℝ)^2 := by
        simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg x) (by norm_num)).mpr (abs_le.mpr hx)
      have hd : 0 < 1+x^2 := by positivity
      have he : 1/(1+x^2)-1= -(x^2/(1+x^2)) := by field_simp; ring
      change ‖1/(1+x^2)-1‖ ≤ 1/49
      rw [Real.norm_eq_abs,he,abs_neg,abs_of_nonneg (by positivity)]
      apply (div_le_iff₀ hd).mpr
      nlinarith [sq_nonneg x])
    (convex_Icc _ _) (abs_le.mp ht) (abs_le.mp hs)
  simpa only [Real.norm_eq_abs] using h

theorem polar_arg_eq_arctan (z : ℂ) (hz : 0 < z.re) :
    z.arg=Real.arctan (z.im/z.re) := by
  have h := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz))
  simpa only [Complex.tan_arg] using (Real.arctan_tan h.1 h.2).symm

private theorem polar_right_half_nonzero (z : ℂ) (hz : 0 < z.re) : z ≠ 0 := by
  intro h
  simp only [h,Complex.zero_re,lt_self_iff_false] at hz

theorem polar_arg_mul_right_half (z w : ℂ) (hz : 0 < z.re) (hw : 0 < w.re) :
    (z*w).arg=z.arg+w.arg := by
  have hzarg := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz))
  have hwarg := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw))
  exact Complex.arg_mul (polar_right_half_nonzero z hz) (polar_right_half_nonzero w hw)
    ⟨by linarith,by linarith⟩

theorem polar_arg_product_right_half (z w : ℂ) (hz : 0 < z.re) (hw : 0 < w.re) :
    (z*star w).arg=z.arg-w.arg := by
  have hwarg := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw))
  have hne : w.arg ≠ Real.pi := by linarith [Real.pi_pos]
  rw [polar_arg_mul_right_half z (star w) hz (by simpa only [Complex.star_def,Complex.conj_re]),
    Complex.star_def,Complex.arg_conj,if_neg hne,sub_eq_add_neg]

theorem polar_arg_div_right_half (z w : ℂ) (hz : 0 < z.re) (hw : 0 < w.re) :
    (z/w).arg=z.arg-w.arg := by
  have hzarg := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz))
  have hwarg := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw))
  have hne : w.arg ≠ Real.pi := by linarith [Real.pi_pos]
  have hi : w⁻¹.arg= -w.arg := by rw [Complex.arg_inv,if_neg hne]
  rw [div_eq_mul_inv]
  have h := Complex.arg_mul (polar_right_half_nonzero z hz)
    (inv_ne_zero (polar_right_half_nonzero w hw))
    (show z.arg+w⁻¹.arg ∈ Set.Ioc (-Real.pi) Real.pi from by
      rw [hi]
      constructor <;> linarith)
  simpa only [hi,sub_eq_add_neg] using h

/-- A lower real-part bound gives an explicit principal-argument Lipschitz estimate. -/
theorem polar_arg_lipschitz_rectangle (z w : ℂ) (a b : ℝ) (ha : 0 < a)
    (hz : a ≤ z.re) (hw : a ≤ w.re) (hb : |w.im| ≤ b) :
    |z.arg-w.arg| ≤ (1/a+b/a^2)*‖z-w‖ := by
  have hzr : 0 < z.re := ha.trans_le hz
  have hwr : 0 < w.re := ha.trans_le hw
  have hb0 : 0 ≤ b := (abs_nonneg _).trans hb
  have him : |z.im-w.im| ≤ ‖z-w‖ := by
    simpa only [Complex.sub_im] using Complex.abs_im_le_norm (z-w)
  have hre : |w.re-z.re| ≤ ‖z-w‖ := by
    simpa only [Complex.sub_re,abs_sub_comm] using Complex.abs_re_le_norm (z-w)
  have he : z.im/z.re-w.im/w.re = (z.im-w.im)/z.re+w.im*(w.re-z.re)/(z.re*w.re) := by
    field_simp
    ring
  have hfirst : |(z.im-w.im)/z.re| ≤ ‖z-w‖/a := by
    rw [abs_div,abs_of_pos hzr]
    exact div_le_div₀ (norm_nonneg _) him ha hz
  have hlast : |w.im*(w.re-z.re)/(z.re*w.re)| ≤ (b*‖z-w‖)/a^2 := by
    rw [abs_div,abs_mul,abs_of_pos (mul_pos hzr hwr)]
    apply div_le_div₀ (mul_nonneg hb0 (norm_nonneg _))
      (mul_le_mul hb hre (abs_nonneg _) hb0) (sq_pos_of_pos ha)
    nlinarith [mul_le_mul hz hw ha.le hzr.le]
  rw [polar_arg_eq_arctan z hzr,polar_arg_eq_arctan w hwr]
  apply (polar_arctan_lipschitz _ _).trans
  rw [he]
  calc
    _ ≤ |(z.im-w.im)/z.re|+|w.im*(w.re-z.re)/(z.re*w.re)| := abs_add_le _ _
    _ ≤ ‖z-w‖/a+(b*‖z-w‖)/a^2 := add_le_add hfirst hlast
    _ = (1/a+b/a^2)*‖z-w‖ := by ring

theorem polar_arg_lipschitz_near_one (z w : ℂ)
    (hz : ‖z-1‖ ≤ 1/56) (hw : ‖w-1‖ ≤ 1/56) :
    |z.arg-w.arg| ≤ (3136/3025)*‖z-w‖ := by
  have hzr := (Complex.abs_re_le_norm (z-1)).trans hz
  have hwr := (Complex.abs_re_le_norm (w-1)).trans hw
  have hwi := (Complex.abs_im_le_norm (w-1)).trans hw
  simp only [Complex.sub_re,Complex.one_re] at hzr hwr
  simp only [Complex.sub_im,Complex.one_im,sub_zero] at hwi
  have h := polar_arg_lipschitz_rectangle z w (55/56) (1/56) (by norm_num)
    (by linarith [(abs_le.mp hzr).1]) (by linarith [(abs_le.mp hwr).1]) hwi
  norm_num at h
  exact h

theorem polar_arg_lipschitz_amplitude (z w : ℂ)
    (hz : 55/64 ≤ z.re) (hw : 55/64 ≤ w.re) (hi : |w.im| ≤ 9/64) :
    |z.arg-w.arg| ≤ (4096/3025)*‖z-w‖ := by
  have h := polar_arg_lipschitz_rectangle z w (55/64) (9/64) (by norm_num) hz hw hi
  norm_num at h
  exact h

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation
