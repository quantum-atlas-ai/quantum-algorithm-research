import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryDeflationModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryReinsertionAlgebra
set_option backward.isDefEq.respectTransparency false
/-! Exact quotient/remainder semantics for the actual integer synthetic division. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial

theorem boundary_deflation_decode_zero (c : GaussianDyadicScalar) :
    gaussianScalarDecode 0 c=0 ↔ c=(0,0) := by
  constructor
  · intro h
    have hr := congrArg Complex.re h
    have hi := congrArg Complex.im h
    simp only [gaussianScalarDecode,pow_zero,div_one,Complex.zero_re,Complex.zero_im] at hr hi
    exact Prod.ext (by exact_mod_cast hr) (by exact_mod_cast hi)
  · rintro rfl
    apply Complex.ext <;> norm_num [gaussianScalarDecode]

private theorem decode_scale (D : ℕ) (c : GaussianDyadicScalar) :
    gaussianScalarDecode 0 (gaussianIntegerScale D c)=(D:ℂ)*gaussianScalarDecode 0 c := by
  apply Complex.ext <;> simp [gaussianScalarDecode,gaussianIntegerScale,Complex.mul_re,
    Complex.mul_im,Int.cast_mul,Int.cast_natCast]

theorem boundary_deflation_scale_polynomial (D : ℕ) (cs : List GaussianDyadicScalar) :
    boundaryReinsertionCoefficients (cs.map (gaussianIntegerScale D))=
      C (D:ℂ)*boundaryReinsertionCoefficients cs := by
  induction cs with
  | nil => simp [boundaryReinsertionCoefficients]
  | cons c cs ih =>
    simp only [List.map_cons,boundaryReinsertionCoefficients,decode_scale,C_mul,ih]
    ring

theorem boundary_deflation_raw_shape (r : GaussianIntegerFraction) (cs : List GaussianDyadicScalar) :
    (boundaryDeflationRaw r cs).quotient.denominator=r.denominator^(cs.length-1) ∧
    (boundaryDeflationRaw r cs).quotient.coefficients.length=cs.length-1 := by
  induction cs with
  | nil => simp [boundaryDeflationRaw]
  | cons c cs ih =>
    cases cs with
    | nil => simp [boundaryDeflationRaw]
    | cons b cs =>
      simp only [boundaryDeflationRaw,List.length_cons,Nat.add_sub_cancel,List.length_map] at ih ⊢
      rw [ih.1,ih.2,pow_succ']
      exact ⟨rfl,rfl⟩

theorem boundary_deflation_raw_identity (r : GaussianIntegerFraction)
    (cs : List GaussianDyadicScalar) (hD : 0<r.denominator) :
    let q := boundaryDeflationRaw r cs
    C (q.quotient.denominator:ℂ)*boundaryReinsertionCoefficients cs=
      (X-C (gaussianPointValue r))*boundaryReinsertionCoefficients q.quotient.coefficients+
        C (gaussianScalarDecode 0 q.remainder) := by
  induction cs with
  | nil => simp [boundaryDeflationRaw,boundaryReinsertionCoefficients,
      (boundary_deflation_decode_zero (0,0)).2 rfl]
  | cons c cs ih =>
    cases cs with
    | nil => simp [boundaryDeflationRaw,boundaryReinsertionCoefficients]
    | cons b cs =>
      let q := boundaryDeflationRaw r (b::cs)
      change C (q.quotient.denominator:ℂ)*boundaryReinsertionCoefficients (b::cs)=
        (X-C (gaussianPointValue r))*boundaryReinsertionCoefficients q.quotient.coefficients+
          C (gaussianScalarDecode 0 q.remainder) at ih
      have hmul := gaussian_integer_mul_decode 0 0 r.numerator q.remainder
      simp only [Nat.zero_add] at hmul
      have hDn : (r.denominator:ℂ)≠0 := by exact_mod_cast hD.ne'
      have hroot : (r.denominator:ℂ)*gaussianPointValue r=gaussianScalarDecode 0 r.numerator := by
        rw [gaussian_point_value_num]
        field_simp
      have hC : C (gaussianScalarDecode 0 r.numerator)=C (r.denominator:ℂ)*C (gaussianPointValue r) := by
        rw [←hroot,C_mul]
      change C ((r.denominator*q.quotient.denominator:ℕ):ℂ)*
        boundaryReinsertionCoefficients (c::b::cs)=
        (X-C (gaussianPointValue r))*boundaryReinsertionCoefficients
          (gaussianIntegerScale r.denominator q.remainder ::
            q.quotient.coefficients.map (gaussianIntegerScale r.denominator))+
          C (gaussianScalarDecode 0 (gaussianScalarAdd
            (gaussianIntegerScale (r.denominator*q.quotient.denominator) c)
            (gaussianIntegerMul r.numerator q.remainder)))
      simp only [boundaryReinsertionCoefficients,boundary_deflation_scale_polynomial,
        gaussian_scalar_decode_add,decode_scale,hmul,Nat.cast_mul,C_add,C_mul,hC]
      simp only [boundaryReinsertionCoefficients] at ih
      linear_combination C (r.denominator:ℂ)*X*ih

private theorem denominator_cancel (D E : ℂ) (hE : E≠0) :
    (D*E)⁻¹*E=D⁻¹ := by
  rw [mul_inv,mul_assoc,inv_mul_cancel₀ hE,mul_one]

theorem boundary_deflation_divide_identity (a : BoundaryReinsertionPacket)
    (r : GaussianIntegerFraction) (hD : 0<r.denominator) :
    let q := boundaryDeflationDivide a r
    boundaryReinsertionPolynomial a=
      (X-C (gaussianPointValue r))*boundaryReinsertionPolynomial q.quotient+
      C (gaussianPointValue ⟨q.remainder,q.quotient.denominator⟩) := by
  let t := boundaryDeflationRaw r a.coefficients
  have ht := boundary_deflation_raw_identity r a.coefficients hD
  have hE : 0<t.quotient.denominator := by
    change 0<(boundaryDeflationRaw r a.coefficients).quotient.denominator
    rw [(boundary_deflation_raw_shape r a.coefficients).1]
    positivity
  have hEn : (t.quotient.denominator:ℂ)≠0 := by exact_mod_cast hE.ne'
  have hc := denominator_cancel (a.denominator:ℂ) (t.quotient.denominator:ℂ) hEn
  change C (t.quotient.denominator:ℂ)*boundaryReinsertionCoefficients a.coefficients=
    (X-C (gaussianPointValue r))*boundaryReinsertionCoefficients t.quotient.coefficients+
      C (gaussianScalarDecode 0 t.remainder) at ht
  change C (a.denominator:ℂ)⁻¹*boundaryReinsertionCoefficients a.coefficients=
    (X-C (gaussianPointValue r))*(C (((a.denominator*t.quotient.denominator:ℕ):ℂ)⁻¹)*
      boundaryReinsertionCoefficients t.quotient.coefficients)+
      C (gaussianPointValue ⟨t.remainder,a.denominator*t.quotient.denominator⟩)
  rw [gaussian_point_value_num t.remainder (a.denominator*t.quotient.denominator)]
  simp only [Nat.cast_mul,div_eq_mul_inv,C_mul]
  have h := congrArg (fun p : Polynomial ℂ => C (((a.denominator:ℂ)*(t.quotient.denominator:ℂ))⁻¹)*p) ht
  rw [←mul_assoc,←C_mul,hc] at h
  convert h using 1
  ring

theorem boundary_deflation_fraction_zero (c : GaussianDyadicScalar) (D : ℕ) (hD : 0<D) :
    gaussianPointValue ⟨c,D⟩=0 ↔ c=(0,0) := by
  have hDn : (D:ℂ)≠0 := by exact_mod_cast hD.ne'
  rw [gaussian_point_value_num,div_eq_zero_iff,boundary_deflation_decode_zero]
  simp only [hDn,or_false]

/-- G597: one actual division, exact quotient/remainder and a reliable root test. -/
theorem boundary_deflation_divide_certificate : ∀ (a : BoundaryReinsertionPacket) (r : GaussianIntegerFraction),
  0<a.denominator → 0<r.denominator →
  let p := boundaryReinsertionPolynomial a
  let v := gaussianPointValue r
  let q := boundaryDeflationDivide a r
  let e := gaussianPointValue ⟨q.remainder,q.quotient.denominator⟩
  q.quotient.denominator=a.denominator*r.denominator^(a.coefficients.length-1) ∧
  q.quotient.coefficients.length=a.coefficients.length-1 ∧
  0<q.quotient.denominator ∧
  p=(X-C v)*boundaryReinsertionPolynomial q.quotient+C e ∧
  e=p.eval v ∧ (q.remainder=(0,0) ↔ p.eval v=0) := by
  intro a r ha hr
  let q := boundaryDeflationDivide a r
  have hs := boundary_deflation_raw_shape r a.coefficients
  have hden : q.quotient.denominator=a.denominator*r.denominator^(a.coefficients.length-1) := by
    change a.denominator*(boundaryDeflationRaw r a.coefficients).quotient.denominator=_
    rw [hs.1]
  have hpos : 0<q.quotient.denominator := by rw [hden]; positivity
  have hid := boundary_deflation_divide_identity a r hr
  have he : gaussianPointValue ⟨q.remainder,q.quotient.denominator⟩=
      (boundaryReinsertionPolynomial a).eval (gaussianPointValue r) := by
    have hh := congrArg (fun p : Polynomial ℂ => p.eval (gaussianPointValue r)) hid
    simpa only [eval_add,eval_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul,zero_add] using hh.symm
  exact ⟨hden,hs.2,hpos,hid,he,by rw [←he]; exact (boundary_deflation_fraction_zero _ _ hpos).symm⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
