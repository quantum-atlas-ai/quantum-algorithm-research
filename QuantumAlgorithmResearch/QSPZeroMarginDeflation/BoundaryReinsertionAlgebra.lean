import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryReinsertionModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianPointDivision
import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentCircleFactorization
open Qatlib.Concepts.OrderedOracle.TiSdpBridge
set_option backward.isDefEq.respectTransparency false

/-! Exact polynomial semantics of the finite integer output, before any
boundary-root or approximation hypothesis. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial
open scoped BigOperators

private theorem decode_neg (c : GaussianDyadicScalar) :
    gaussianScalarDecode 0 (-c.1,-c.2) = -gaussianScalarDecode 0 c := by
  apply Complex.ext <;> simp [gaussianScalarDecode]

private theorem decode_scale (D : ℕ) (c : GaussianDyadicScalar) :
    gaussianScalarDecode 0 (gaussianIntegerScale D c)=(D:ℂ)*gaussianScalarDecode 0 c := by
  apply Complex.ext <;> simp [gaussianScalarDecode,gaussianIntegerScale,Complex.mul_re,
    Complex.mul_im,Int.cast_mul,Int.cast_natCast]

private theorem head_add_poly (c : GaussianDyadicScalar) (cs : List GaussianDyadicScalar) :
    boundaryReinsertionCoefficients (boundaryReinsertionHeadAdd c cs)=
      C (gaussianScalarDecode 0 c)+boundaryReinsertionCoefficients cs := by
  cases cs <;> simp only [boundaryReinsertionHeadAdd,boundaryReinsertionCoefficients,
    gaussian_scalar_decode_add,Polynomial.C_add] <;> ring

private theorem head_add_length (c : GaussianDyadicScalar) (cs : List GaussianDyadicScalar)
    (h : cs≠[]) : (boundaryReinsertionHeadAdd c cs).length=cs.length := by
  cases cs with
  | nil => exact (h rfl).elim
  | cons x xs => rfl

private theorem linear_nonempty (r : GaussianIntegerFraction) (cs : List GaussianDyadicScalar) :
    boundaryReinsertionLinear r cs≠[] := by
  cases cs <;> intro h <;> cases h

/-- G564: one exact integer factor multiplication retains a finite coefficient list. -/
theorem boundary_reinsertion_linear_certificate : ∀ (r : GaussianIntegerFraction) (cs : List GaussianDyadicScalar),
  (boundaryReinsertionLinear r cs).length=cs.length+1 ∧
  boundaryReinsertionCoefficients (boundaryReinsertionLinear r cs)=
    (C (r.denominator : ℂ)*X-C (gaussianScalarDecode 0 r.numerator))*boundaryReinsertionCoefficients cs := by
  intro r cs
  induction cs with
  | nil =>
    have hzero : gaussianScalarDecode 0 (0,0)=0 := by apply Complex.ext <;> norm_num [gaussianScalarDecode]
    simp [boundaryReinsertionLinear,boundaryReinsertionCoefficients,hzero]
  | cons c cs ih =>
    have hm := gaussian_integer_mul_decode 0 0 r.numerator c
    simp only [Nat.zero_add] at hm
    constructor
    · simp only [boundaryReinsertionLinear,List.length_cons,
        head_add_length _ _ (linear_nonempty r cs),ih.1]
    · simp only [boundaryReinsertionLinear,boundaryReinsertionCoefficients,head_add_poly,
        decode_neg,decode_scale,hm,Polynomial.C_neg,Polynomial.C_mul,ih.2]
      ring

private theorem reinsertion_step_polynomial (a : BoundaryReinsertionPacket)
    (r : GaussianIntegerFraction) (hD : 0<r.denominator) :
    boundaryReinsertionPolynomial ⟨r.denominator*a.denominator,boundaryReinsertionLinear r a.coefficients⟩=
      (X-C (gaussianPointValue r))*boundaryReinsertionPolynomial a := by
  let D : ℂ := r.denominator
  let E : ℂ := a.denominator
  let v := gaussianScalarDecode 0 r.numerator
  have hDn : D≠0 := by dsimp [D]; exact_mod_cast hD.ne'
  have hr : gaussianPointValue r=v/D := gaussian_point_value_num r.numerator r.denominator
  have hlin : C D*X-C v=C D*(X-C (v/D)) := by
    rw [mul_sub,←Polynomial.C_mul]
    congr 1
    congr 1
    field_simp
  have hcancel : (D*E)⁻¹*D=E⁻¹ := by
    rw [mul_inv]
    calc
      D⁻¹*E⁻¹*D=E⁻¹*(D⁻¹*D) := by ring
      _ = E⁻¹ := by rw [inv_mul_cancel₀ hDn,mul_one]
  dsimp only [boundaryReinsertionPolynomial]
  rw [(boundary_reinsertion_linear_certificate r a.coefficients).2]
  simp only [Nat.cast_mul]
  change C ((D*E)⁻¹)*((C D*X-C v)*boundaryReinsertionCoefficients a.coefficients)=_
  rw [hlin,←mul_assoc,←mul_assoc,←Polynomial.C_mul,hcancel,hr]
  ring

/-- G565: same whole finite output, exact common denominator and arithmetic counts. -/
theorem boundary_reinsertion_run_certificate : ∀ (a : BoundaryReinsertionPacket) (rs : List GaussianIntegerFraction),
  (∀ r∈rs,0<r.denominator) →
  let out := boundaryReinsertionRun a rs
  let m := rs.length
  let n := a.coefficients.length
  out.output.denominator=a.denominator*(rs.map (fun r => r.denominator)).prod ∧
  out.output.coefficients.length=n+m ∧
  boundaryReinsertionPolynomial out.output=
    boundaryRootProduct (rs.map gaussianPointValue)*boundaryReinsertionPolynomial a ∧
  out.multiplications=6*m*n+3*m*(m-1)+m ∧ out.additions=6*m*n+3*m*(m-1) := by
  intro a rs
  induction rs with
  | nil => intro _; simp [boundaryReinsertionRun,boundaryRootProduct]
  | cons r rs ih =>
    intro h
    have hD := h r List.mem_cons_self
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem r hx))
    dsimp only
    refine ⟨?_,?_,?_,?_,?_⟩
    · simp only [boundaryReinsertionRun,List.map_cons,List.prod_cons,ht.1]
      ring
    · simp only [boundaryReinsertionRun,(boundary_reinsertion_linear_certificate _ _).1,
        ht.2.1,List.length_cons,Nat.add_assoc]
    · change boundaryReinsertionPolynomial
        ⟨r.denominator*(boundaryReinsertionRun a rs).output.denominator,
          boundaryReinsertionLinear r (boundaryReinsertionRun a rs).output.coefficients⟩=_
      rw [reinsertion_step_polynomial _ r hD,ht.2.2.1]
      simp only [List.map_cons,boundaryRootProduct,mul_assoc]
    · simp only [boundaryReinsertionRun,ht.2.1,ht.2.2.2.1,List.length_cons,Nat.add_sub_cancel]
      cases rs.length with
      | zero => simp
      | succ m => simp only [Nat.succ_sub_one]; ring
    · simp only [boundaryReinsertionRun,ht.2.1,ht.2.2.2.2,List.length_cons,Nat.add_sub_cancel]
      cases rs.length with
      | zero => simp
      | succ m => simp only [Nat.succ_sub_one]; ring

private theorem coefficients_eval_ofFn (n : ℕ) (c : Fin n → GaussianDyadicScalar) (z : ℂ) :
    (boundaryReinsertionCoefficients (List.ofFn c)).eval z=
      ∑ i : Fin n,gaussianScalarDecode 0 (c i)*z^i.val := by
  induction n with
  | zero => simp [List.ofFn_zero,boundaryReinsertionCoefficients]
  | succ n ih =>
    rw [List.ofFn_succ,boundaryReinsertionCoefficients,eval_add,eval_C,eval_mul,eval_X,ih,Fin.sum_univ_succ]
    simp only [Fin.val_zero,pow_zero,mul_one,Fin.val_succ,pow_succ,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring

private theorem coefficient_decode (b : ℕ) (x : GaussianDyadicScalar) :
    gaussianScalarDecode b x=gaussianScalarDecode 0 x/((2:ℕ)^b:ℂ) := by
  have h : gaussianScalarDecode b x=gaussianScalarDecode 0 x/Complex.ofReal ((2:ℝ)^b) := by
    apply Complex.ext <;> simp only [Complex.div_ofReal_re,Complex.div_ofReal_im,
      gaussianScalarDecode,pow_zero,div_one]
  rw [h]
  simp only [Nat.cast_ofNat,Complex.ofReal_pow,Complex.ofReal_ofNat]

theorem boundary_reinsertion_input_polynomial {d : ℕ} (a : GaussianDyadicArray d) :
    boundaryReinsertionPolynomial (boundaryReinsertionInput a)=
      generalFloorInput (gaussianDyadicDecode (gaussianArrayInput a)) := by
  apply Polynomial.funext
  intro z
  simp only [boundaryReinsertionPolynomial,boundaryReinsertionInput,eval_mul,eval_C,
    coefficients_eval_ofFn,generalFloorInput,laurentCoefficientPolynomial_eval,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change _=gaussianScalarDecode a.precision a.coefficients[i.val]*z^i.val
  rw [coefficient_decode a.precision a.coefficients[i.val]]
  simp only [Nat.cast_pow,Nat.cast_ofNat]
  ring

theorem boundary_root_product_degree (rs : List ℂ) : (boundaryRootProduct rs).natDegree≤rs.length := by
  induction rs with
  | nil => simp [boundaryRootProduct]
  | cons r rs ih =>
    apply (Polynomial.natDegree_mul_le (p:=X-C r) (q:=boundaryRootProduct rs)).trans
    simpa only [natDegree_X_sub_C,List.length_cons,Nat.add_comm] using Nat.add_le_add_left ih 1

/-- G566: original Gaussian data supplies the actual factor-preserving finite output. -/
theorem boundary_reinsertion_output_certificate : ∀ (d : ℕ) (a : GaussianDyadicArray d) (rs : List GaussianIntegerFraction),
  (∀ r∈rs,0<r.denominator) →
  let out := boundaryReinsertionOutput a rs
  let R := generalFloorInput (gaussianDyadicDecode (gaussianArrayInput a))
  0<out.output.denominator ∧ out.output.coefficients.length=d+1+rs.length ∧
  boundaryReinsertionPolynomial out.output=boundaryRootProduct (rs.map gaussianPointValue)*R ∧
  (boundaryReinsertionPolynomial out.output).natDegree≤d+rs.length := by
  intro d a rs h
  have hc := boundary_reinsertion_run_certificate (boundaryReinsertionInput a) rs h
  have hd : (generalFloorInput (gaussianDyadicDecode (gaussianArrayInput a))).natDegree≤d := by
    simpa only [generalFloorInput,Nat.add_sub_cancel] using
      laurentCoefficientPolynomial_degree (gaussianDyadicDecode (gaussianArrayInput a))
  have hp : 0<(rs.map (fun r => r.denominator)).prod := by
    apply List.prod_pos
    intro n hn
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hn
    exact h r hr
  have hpoly := hc.2.2.1
  rw [boundary_reinsertion_input_polynomial] at hpoly
  refine ⟨?_,?_,hpoly,?_⟩
  · change 0<(boundaryReinsertionRun (boundaryReinsertionInput a) rs).output.denominator
    rw [hc.1]
    exact Nat.mul_pos (by dsimp [boundaryReinsertionInput]; positivity) hp
  · simpa only [boundaryReinsertionOutput,boundaryReinsertionInput,List.length_ofFn] using hc.2.1
  · dsimp only [boundaryReinsertionOutput]
    rw [hpoly]
    apply Polynomial.natDegree_mul_le.trans
    have hg := boundary_root_product_degree (rs.map gaussianPointValue)
    simp only [List.length_map] at hg
    exact (Nat.add_le_add hg hd).trans_eq (Nat.add_comm _ _)

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
