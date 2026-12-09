import QuantumAlgorithmResearch.QSPZeroMarginDeflation.CompactRationalPointSource
import Qatlib.Concepts.LaurentPolys.CanonicalComplementFFT
open Qatlib.Concepts.LaurentPolys.CanonicalComplementFFT
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.ProfileFftBound

/-! The compact numerator's error, the original finite denominator's error,
and actual quotient roundoff are paid separately against the original P/Q.
A single original canonical factor precedes all precision targets and points. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

private theorem compact_point_error_budget (t : ℕ) :
    2/(2:ℝ)^(t+3)+(1/(2:ℝ)^(t+4)+1/(2:ℝ)^(t+3))≤1/(2:ℝ)^t := by
  have hp : (0:ℝ)<2^t := by positivity
  rw [pow_add,pow_add]
  norm_num
  field_simp
  norm_num

private theorem compact_point_return_bits (b g : ℕ) (x : GaussianDyadicScalar)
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

/-- G555: no source-exponent expansion and no change to the original target. -/
theorem compact_rational_point_common_factor : ∀ (d u : ℕ) (input : GaussianDyadicArray d), 0<d →
  (∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖≤1-1/(2:ℝ)^u) →
  let P := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))
  ∃ Q : Polynomial ℂ, strictRootSafeFactorSpec d P Q ∧
  ∀ (t : ℕ) (z : GaussianIntegerFraction), 0<z.denominator → ‖gaussianPointValue z‖≤1 →
    let p := compactRationalPointPrepare d u t input
    let r := compactRationalPointQuery p z
    0<r.quotient.divisor ∧
    ‖gaussianScalarDecode p.original.precision r.quotient.value-P.eval (gaussianPointValue z)/Q.eval (gaussianPointValue z)‖≤1/(2:ℝ)^t ∧
    GaussianScalarBits r.quotient.value (t+strictRootSafeGuard u+8) := by
  intro d u input hd hP
  let P := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))
  obtain ⟨Q,hspec,hall⟩ := strict_root_safe_common_factor d u input hd hP
  have hQlow := strict_root_safe_disk_lower u P Q hP hspec.2.2.2.1 hspec.2.2.2.2
  have hPd : ∀ z : ℂ, ‖z‖≤1 → ‖P.eval z‖≤1 :=
    canonicalComplement_polynomial_disk_bound P 1 (fun z hz =>
      (hP z hz).trans (sub_le_self _ (by positivity)))
  refine ⟨Q,hspec,?_⟩
  intro t z hD hz
  let g := strictRootSafeGuard u
  let p := compactRationalPointPrepare d u t input
  let core : StrictRationalPointPrepared d u := {p.original with input := p.source.value}
  let r := compactRationalPointQuery p z
  let w := gaussianPointValue z
  let q := strictRationalRatioPolynomial d u (t+2) input
  let a := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput p.source.value))
  have h := hall (t+2+strictRootSafeGuard u)
  dsimp only at h
  rw [←strict_rational_ratio_polynomial_eq d u (t+2) input] at h
  have hc := h.2.2 w hz
  have hfinite := strict_rational_point_local core z hD hc.2.2.1
  change 0<r.quotient.divisor ∧
    ‖gaussianScalarDecode p.original.precision r.quotient.value-a.eval w/q.eval w‖≤2/(2:ℝ)^(t+3) at hfinite
  have hsource := compact_rational_point_source_error d u t input w hz
  change ‖a.eval w-P.eval w‖≤1/(2:ℝ)^(t+g+5) at hsource
  have hquot : ‖a.eval w/q.eval w-P.eval w/q.eval w‖≤1/(2:ℝ)^(t+4) := by
    rw [←sub_div,norm_div]
    calc
      _ ≤ (1/(2:ℝ)^(t+g+5))/(1/(2:ℝ)^(g+1)) :=
        (div_le_div_of_nonneg_right hsource (norm_nonneg _)).trans
          (div_le_div_of_nonneg_left (by positivity) (by positivity) hc.2.1)
      _ = _ := by
        rw [show t+g+5=(t+4)+(g+1) by omega,pow_add]
        field_simp
  have hinv := strict_rational_ratio_inverse_bound g (t+2) (Q.eval w) (q.eval w)
    (hQlow w hz) hc.2.2.1 hc.2.2.2.2.1
  have hmodel : ‖P.eval w/q.eval w-P.eval w/Q.eval w‖≤1/(2:ℝ)^(t+3) :=
    strict_rational_ratio_mul_error _ _ _ _ (hPd w hz) hinv
  have he : ‖gaussianScalarDecode p.original.precision r.quotient.value-P.eval w/Q.eval w‖≤1/(2:ℝ)^t := by
    have htri1 : ‖gaussianScalarDecode p.original.precision r.quotient.value-P.eval w/Q.eval w‖≤
        ‖gaussianScalarDecode p.original.precision r.quotient.value-a.eval w/q.eval w‖+
        ‖a.eval w/q.eval w-P.eval w/Q.eval w‖ := by
      simpa only [dist_eq_norm] using dist_triangle
        (gaussianScalarDecode p.original.precision r.quotient.value) (a.eval w/q.eval w) (P.eval w/Q.eval w)
    have htri2 : ‖a.eval w/q.eval w-P.eval w/Q.eval w‖≤
        ‖a.eval w/q.eval w-P.eval w/q.eval w‖+‖P.eval w/q.eval w-P.eval w/Q.eval w‖ := by
      simpa only [dist_eq_norm] using dist_triangle (a.eval w/q.eval w) (P.eval w/q.eval w) (P.eval w/Q.eval w)
    exact (htri1.trans (add_le_add hfinite.2 (htri2.trans (add_le_add hquot hmodel)))).trans (compact_point_error_budget t)
  refine ⟨hfinite.1,he,?_⟩
  have hnorm : ‖P.eval w/Q.eval w‖≤(2:ℝ)^g := by
    rw [norm_div]
    apply (div_le_div_of_nonneg_right (hPd w hz) (norm_nonneg _)).trans
    have hh := one_div_le_one_div_of_le (by positivity : 0<1/(2:ℝ)^g) (hQlow w hz)
    simpa only [one_div,inv_inv] using hh
  have het : 1/(2:ℝ)^t≤1 := (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
  have hout : ‖gaussianScalarDecode p.original.precision r.quotient.value‖≤(2:ℝ)^g+1 := by
    have hh := norm_add_le (gaussianScalarDecode p.original.precision r.quotient.value-P.eval w/Q.eval w)
      (P.eval w/Q.eval w)
    rw [sub_add_cancel] at hh
    linarith
  have hb := compact_point_return_bits p.original.precision g r.quotient.value hout
  have hp : p.original.precision=t+3 := rfl
  rw [hp] at hb
  exact ⟨hb.1.trans (by dsimp [g]; omega),hb.2.trans (by dsimp [g]; omega)⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
