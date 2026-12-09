import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryDeflationAlgebra
set_option backward.isDefEq.respectTransparency false
/-! The integer zero test recognizes exactly the represented zero polynomial. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial

theorem boundary_deflation_coefficients_zero (cs : List GaussianDyadicScalar) :
    boundaryReinsertionCoefficients cs=0 ↔ ∀ c∈cs,c=(0,0) := by
  induction cs with
  | nil => simp [boundaryReinsertionCoefficients]
  | cons c cs ih =>
    constructor
    · intro hp
      have hh := congrArg (fun p : Polynomial ℂ => p.coeff 0) hp
      simp only [boundaryReinsertionCoefficients,coeff_add,coeff_C_zero,
        coeff_X_mul_zero,add_zero,coeff_zero] at hh
      have hc := (boundary_deflation_decode_zero c).mp hh
      have htail : boundaryReinsertionCoefficients cs=0 := by
        have hmul : X*boundaryReinsertionCoefficients cs=0 := by
          simpa only [boundaryReinsertionCoefficients,hh,C_0,zero_add] using hp
        exact (mul_eq_zero.mp hmul).resolve_left X_ne_zero
      intro x hx
      rcases List.mem_cons.mp hx with he | ht
      · exact he.trans hc
      · exact ih.mp htail x ht
    · intro h
      have hc := (boundary_deflation_decode_zero c).2 (h c List.mem_cons_self)
      have ht := ih.mpr (fun x hx => h x (List.mem_cons_of_mem c hx))
      simp only [boundaryReinsertionCoefficients,hc,ht,C_0,mul_zero,add_zero]

/-- G598: no zero-polynomial input is silently assigned a finite multiplicity. -/
theorem boundary_deflation_zero_certificate : ∀ (a : BoundaryReinsertionPacket), 0<a.denominator →
  (boundaryDeflationZero a=true ↔ boundaryReinsertionPolynomial a=0) := by
  intro a ha
  have hn : (a.denominator:ℂ)≠0 := by exact_mod_cast ha.ne'
  simp only [boundaryDeflationZero,List.all_eq_true,beq_iff_eq]
  rw [boundaryReinsertionPolynomial,mul_eq_zero]
  simp only [C_eq_zero,inv_eq_zero,hn,false_or]
  exact (boundary_deflation_coefficients_zero a.coefficients).symm

theorem boundary_deflation_constant (a : BoundaryReinsertionPacket)
    (h : a.coefficients.length≤1) (v : ℂ) :
    boundaryReinsertionPolynomial a=C ((boundaryReinsertionPolynomial a).eval v) := by
  rcases a with ⟨D,cs⟩
  cases cs with
  | nil => simp [boundaryReinsertionPolynomial,boundaryReinsertionCoefficients]
  | cons c cs =>
    cases cs with
    | nil => simp only [boundaryReinsertionPolynomial,boundaryReinsertionCoefficients,mul_zero,add_zero,eval_mul,eval_C,C_mul]
    | cons b cs => simp only [List.length_cons] at h; omega

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
