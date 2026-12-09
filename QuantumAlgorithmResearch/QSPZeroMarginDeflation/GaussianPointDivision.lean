import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianPointHorner
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicSplitExp
set_option backward.isDefEq.respectTransparency false
/-! The true complex quotient is supplied by cross-products and binary divisions,
not a rational or real oracle. Its positive divisor is derived from the input. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation


def gaussianPointDivisor (x y : GaussianIntegerFraction) : ℕ :=
  x.denominator*(y.numerator.1^2+y.numerator.2^2).toNat

def gaussianPointCrossNumerator (x y : GaussianIntegerFraction) : GaussianDyadicScalar :=
  gaussianIntegerScale y.denominator (gaussianIntegerMul x.numerator (gaussianScalarConj y.numerator))

theorem gaussian_point_value_num (x : GaussianDyadicScalar) (D : ℕ) :
    gaussianPointValue ⟨x,D⟩=gaussianScalarDecode 0 x/(D:ℂ) := by
  rw [←gaussian_point_value_one]
  simp only [gaussianPointValue,Nat.cast_one,div_one]
  ring

private theorem point_num_scale (D : ℕ) (x : GaussianDyadicScalar) :
    gaussianScalarDecode 0 (gaussianIntegerScale D x)=(D:ℂ)*gaussianScalarDecode 0 x := by
  apply Complex.ext <;> simp [gaussianScalarDecode,gaussianIntegerScale,Complex.mul_re,
    Complex.mul_im,Int.cast_mul,Int.cast_natCast]

private theorem point_norm_sq (y : GaussianDyadicScalar) :
    ((y.1^2+y.2^2).toNat:ℝ)=Complex.normSq (gaussianScalarDecode 0 y) := by
  have h : 0≤y.1^2+y.2^2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hc : (((y.1^2+y.2^2).toNat:ℕ):ℤ)=y.1^2+y.2^2 := Int.toNat_of_nonneg h
  have hr : (((y.1^2+y.2^2).toNat:ℕ):ℝ)=(y.1:ℝ)^2+(y.2:ℝ)^2 := by exact_mod_cast hc
  rw [hr]
  simp [gaussianScalarDecode,Complex.normSq_apply,pow_two]

theorem gaussian_point_divisor_pos (x y : GaussianIntegerFraction)
    (hx : 0<x.denominator) (hy : gaussianPointValue y≠0) : 0<gaussianPointDivisor x y := by
  have hn : gaussianScalarDecode 0 y.numerator≠0 := by
    intro hz
    have h : gaussianPointValue y=0 := by rw [gaussian_point_value_num,hz,zero_div]
    exact hy h
  have hs : 0<(y.numerator.1^2+y.numerator.2^2).toNat := by
    have h := (Complex.normSq_pos).mpr hn
    rw [←point_norm_sq] at h
    exact_mod_cast h
  exact Nat.mul_pos hx hs

private theorem point_cross_value (x y : GaussianIntegerFraction) :
    gaussianPointValue ⟨gaussianPointCrossNumerator x y,gaussianPointDivisor x y⟩ =
      gaussianPointValue x/gaussianPointValue y := by
  let Y := gaussianScalarDecode 0 y.numerator
  have hi : Y⁻¹=star Y/(((y.numerator.1^2+y.numerator.2^2).toNat:ℕ):ℂ) := by
    have hn : (((y.numerator.1^2+y.numerator.2^2).toNat:ℕ):ℂ)=
        Complex.ofReal (Complex.normSq Y) := by exact_mod_cast point_norm_sq y.numerator
    rw [hn,Complex.inv_def,Complex.star_def,div_eq_mul_inv,Complex.ofReal_inv]
  rw [gaussian_point_value_num,gaussian_point_value_num,gaussian_point_value_num]
  simp only [gaussianPointCrossNumerator,gaussianPointDivisor,point_num_scale,Nat.cast_mul]
  have hm := gaussian_integer_mul_decode 0 0 x.numerator (gaussianScalarConj y.numerator)
  simp only [Nat.zero_add,gaussian_scalar_decode_conj] at hm
  rw [hm]
  change _=(gaussianScalarDecode 0 x.numerator/(x.denominator:ℂ))/(Y/(y.denominator:ℂ))
  simp only [div_eq_mul_inv,mul_inv,inv_inv]
  rw [hi]
  dsimp only [Y]
  ring

theorem gaussian_point_divide_records (b : ℕ) (x y : GaussianIntegerFraction) :
    (gaussianPointDivide b x y).divisor=gaussianPointDivisor x y ∧
    (gaussianPointDivide b x y).value=
      (gaussianRationalRound b ((gaussianFractionValue (gaussianPointCrossNumerator x y)
        (gaussianPointDivisor x y)).1),
       gaussianRationalRound b ((gaussianFractionValue (gaussianPointCrossNumerator x y)
        (gaussianPointDivisor x y)).2)) := by
  simp only [gaussianPointDivide,gaussian_scan_nat_mul_value,gaussian_scan_complex_mul_value,
    gaussian_scan_int_mul_value,gaussian_scan_int_div_value,gaussian_scan_pow2_value,
    gaussianScanIntNeg,gaussianScanIntAdd,gaussianScanIntToNat,gaussianScanNatCast]
  refine ⟨by simp only [gaussianPointDivisor,pow_two],?_⟩
  simp only [gaussianFractionValue,←gaussian_unreduced_round_eq,
    gaussianPointCrossNumerator,gaussianPointDivisor,gaussianIntegerScale,
    gaussianIntegerMul,gaussianScalarConj,pow_two,Int.natCast_mul,Int.natCast_pow,
    Nat.cast_ofNat,mul_neg,sub_neg_eq_add,Int.mul_assoc]

/-- G548: the actual binary quotient has a positive divisor and controlled roundoff. -/
theorem gaussian_point_divide_correct : ∀ (b : ℕ) (x y : GaussianIntegerFraction),
    0<x.denominator → 0<y.denominator → gaussianPointValue y≠0 →
    let r := gaussianPointDivide b x y
    0<r.divisor ∧
    ‖gaussianScalarDecode b r.value-gaussianPointValue x/gaussianPointValue y‖≤2/(2:ℝ)^b := by
  intro b x y hx _hy hy
  have h := gaussian_point_divide_records b x y
  refine ⟨h.1 ▸ gaussian_point_divisor_pos x y hx hy,?_⟩
  rw [h.2,gaussian_rational_pair_round,←gaussian_point_value_fraction,point_cross_value]
  exact gaussian_scalar_round_error b _

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
