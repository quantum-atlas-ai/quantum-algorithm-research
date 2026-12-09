import QuantumAlgorithmResearch.QSPZeroMarginDeflation.StrictRationalPointModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianPointDivision
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.StrictRationalRatioEndpoint
import Qatlib.Concepts.LaurentPolys.CanonicalComplementFFT
open Qatlib.Concepts.LaurentPolys.CanonicalComplementFFT
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.ProfileFftBound

/-! Actual binary point values consume one prepared finite denominator. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

theorem strict_rational_point_local {d u : ℕ} (p : StrictRationalPointPrepared d u)
    (z : GaussianIntegerFraction) (hz : 0<z.denominator)
    (hq : (generalFloorInput (gaussianDyadicDecode
      (gaussianArrayInput p.builder.denominator.previous.output))).eval (gaussianPointValue z)≠0) :
    let r := strictRationalPointQuery p z
    0<r.quotient.divisor ∧
    ‖gaussianScalarDecode p.precision r.quotient.value-
      (generalFloorInput (gaussianDyadicDecode (gaussianArrayInput p.input))).eval (gaussianPointValue z)/
      (generalFloorInput (gaussianDyadicDecode
        (gaussianArrayInput p.builder.denominator.previous.output))).eval (gaussianPointValue z)‖≤2/(2:ℝ)^p.precision := by
  let a := gaussianPointArrayEval d p.input z
  let b := gaussianPointArrayEval d p.builder.denominator.previous.output z
  have ha := gaussian_point_array_correct d p.input z hz
  have hb := gaussian_point_array_correct d p.builder.denominator.previous.output z hz
  have hn : gaussianPointValue b.value≠0 := by rw [hb.2.2]; exact hq
  have hc := gaussian_point_divide_correct p.precision a.value b.value ha.2.1 hb.2.1 hn
  rw [ha.2.2,hb.2.2] at hc
  exact hc

/-- G549: same prepared array, actual positive binary divisor and roundoff. -/
theorem strict_rational_point_prepared : ∀ (d u t : ℕ) (input : GaussianDyadicArray d), 0<d →
  (∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖≤1-1/(2:ℝ)^u) →
  let p := strictRationalPointPrepare d u t input
  p.precision=t+3 ∧ p.builder=strictRationalRatioRun d u (t+2) input ∧
  ∀ z : GaussianIntegerFraction, 0<z.denominator → ‖gaussianPointValue z‖≤1 →
    let r := strictRationalPointQuery p z
    0<r.quotient.divisor ∧
    ‖gaussianScalarDecode p.precision r.quotient.value-
      (generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval (gaussianPointValue z)/
      (strictRationalRatioPolynomial d u (t+2) input).eval (gaussianPointValue z)‖≤2/(2:ℝ)^(t+3) := by
  intro d u t input hd hP
  refine ⟨rfl,rfl,?_⟩
  intro z hD hz
  obtain ⟨Q,_hs,hall⟩ := strict_rational_ratio_common_factor d u input hd hP
  have hq := ((hall (t+2)).2.2 (gaussianPointValue z) hz).1
  exact strict_rational_point_local (strictRationalPointPrepare d u t input) z hD hq

private theorem point_error_budget (t : ℕ) :
    2/(2:ℝ)^(t+3)+1/(2:ℝ)^(t+2)≤1/(2:ℝ)^t := by
  rw [pow_add,pow_add]
  have h : 0<(2:ℝ)^t := by positivity
  field_simp
  norm_num

private theorem point_return_bits (b g : ℕ) (x : GaussianDyadicScalar)
    (hx : ‖gaussianScalarDecode b x‖≤(2:ℝ)^g+1) : GaussianScalarBits x (b+g+4) := by
  have hg : 1≤(2:ℝ)^g := one_le_pow₀ (by norm_num)
  have hp : 0<(2:ℝ)^b := by positivity
  have component (n : ℤ) (hn : |(n:ℝ)/(2:ℝ)^b|≤(2:ℝ)^g+1) : n.natAbs.size≤b+g+4 := by
    rw [abs_div,abs_of_pos hp] at hn
    have hb := (div_le_iff₀ hp).mp hn
    have hh : (n.natAbs:ℝ)<(2:ℝ)^(b+g+4) := by
      have hnabs : (n.natAbs:ℝ)=|(n:ℝ)| := by rw [Nat.cast_natAbs,Int.cast_abs]
      rw [hnabs,pow_add,pow_add]
      norm_num
      nlinarith [mul_pos hp (pow_pos (by norm_num : (0:ℝ)<2) g)]
    apply Nat.size_le.mpr
    exact_mod_cast hh
  exact ⟨component x.1 ((Complex.abs_re_le_norm _).trans hx),
    component x.2 ((Complex.abs_im_le_norm _).trans hx)⟩

/-- G550: one original factor precedes all precisions and all finite query points. -/
theorem strict_rational_point_common_factor : ∀ (d u : ℕ) (input : GaussianDyadicArray d), 0<d →
  (∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖≤1-1/(2:ℝ)^u) →
  let P := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))
  ∃ Q : Polynomial ℂ, strictRootSafeFactorSpec d P Q ∧
    ∀ (t : ℕ) (z : GaussianIntegerFraction), 0<z.denominator → ‖gaussianPointValue z‖≤1 →
    let p := strictRationalPointPrepare d u t input
    let r := strictRationalPointQuery p z
    ‖gaussianScalarDecode p.precision r.quotient.value-P.eval (gaussianPointValue z)/Q.eval (gaussianPointValue z)‖≤1/(2:ℝ)^t ∧
    GaussianScalarBits r.quotient.value (t+strictRootSafeGuard u+8) := by
  intro d u input hd hP
  let P := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))
  obtain ⟨Q,hspec,hall⟩ := strict_rational_ratio_common_factor d u input hd hP
  have hQlow := strict_root_safe_disk_lower u P Q hP hspec.2.2.2.1 hspec.2.2.2.2
  have hPd : ∀ z : ℂ, ‖z‖≤1 → ‖P.eval z‖≤1 :=
    canonicalComplement_polynomial_disk_bound P 1 (fun z hz =>
      (hP z hz).trans (sub_le_self _ (by positivity)))
  refine ⟨Q,hspec,?_⟩
  intro t z hD hz
  let p := strictRationalPointPrepare d u t input
  let r := strictRationalPointQuery p z
  let w := gaussianPointValue z
  let q := strictRationalRatioPolynomial d u (t+2) input
  have hfinite : ‖gaussianScalarDecode p.precision r.quotient.value-P.eval w/q.eval w‖≤2/(2:ℝ)^(t+3) :=
    ((strict_rational_point_prepared d u t input hd hP).2.2 z hD hz).2
  have hmodel : ‖P.eval w/q.eval w-P.eval w/Q.eval w‖≤1/(2:ℝ)^(t+2) :=
    ((hall (t+2)).2.2 w hz).2.2
  have htri : ‖gaussianScalarDecode p.precision r.quotient.value-P.eval w/Q.eval w‖≤
      ‖gaussianScalarDecode p.precision r.quotient.value-P.eval w/q.eval w‖+
      ‖P.eval w/q.eval w-P.eval w/Q.eval w‖ := by
    simpa only [dist_eq_norm] using dist_triangle
      (gaussianScalarDecode p.precision r.quotient.value) (P.eval w/q.eval w) (P.eval w/Q.eval w)
  have he : ‖gaussianScalarDecode p.precision r.quotient.value-P.eval w/Q.eval w‖≤1/(2:ℝ)^t :=
    (htri.trans (add_le_add hfinite hmodel)).trans (point_error_budget t)
  refine ⟨he,?_⟩
  have hnorm : ‖P.eval w/Q.eval w‖≤(2:ℝ)^(strictRootSafeGuard u) := by
    rw [norm_div]
    apply (div_le_div_of_nonneg_right (hPd w hz) (norm_nonneg _)).trans
    have hh := one_div_le_one_div_of_le (by positivity : 0<1/(2:ℝ)^(strictRootSafeGuard u)) (hQlow w hz)
    simpa only [one_div,inv_inv] using hh
  have het : 1/(2:ℝ)^t≤1 := (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
  have hout : ‖gaussianScalarDecode p.precision r.quotient.value‖≤(2:ℝ)^(strictRootSafeGuard u)+1 := by
    have hh := norm_add_le (gaussianScalarDecode p.precision r.quotient.value-P.eval w/Q.eval w)
      (P.eval w/Q.eval w)
    rw [sub_add_cancel] at hh
    linarith
  have hb := point_return_bits p.precision (strictRootSafeGuard u) r.quotient.value hout
  have hp : p.precision=t+3 := rfl
  rw [hp] at hb
  exact ⟨hb.1.trans (by omega),hb.2.trans (by omega)⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
