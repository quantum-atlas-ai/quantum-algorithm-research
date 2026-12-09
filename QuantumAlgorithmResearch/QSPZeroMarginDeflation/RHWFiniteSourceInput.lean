import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWFiniteSourceModel
import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentCircleFactorization
import Qatlib.Concepts.UnbiasedBases.ThreeBasis.AmplitudeAmplification
open Qatlib.Concepts.UnbiasedBases.ThreeBasis.QuantumInfo
open Qatlib.Concepts.OrderedOracle.TiSdpBridge
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial Metric
open scoped ComplexConjugate BigOperators
theorem rhw_finite_source_centered_degree (d : ℕ) (a : Fin (d+1) → ℝ) : (rhwEvenChebyshevPolynomial d a).natDegree≤2*d := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  simp only [rhwEvenChebyshevPolynomial,coeff_add,finsetSum_coeff,coeff_C_mul,coeff_X_pow]
  have hc : n≠d := by omega
  rw [if_neg hc,mul_zero,zero_add]
  apply Finset.sum_eq_zero
  intro j _
  have hp : n≠d+(j.val+1) := by have := j.isLt; omega
  have hm : n≠d-(j.val+1) := by omega
  rw [if_neg hp,if_neg hm,zero_add,mul_zero]


theorem rhw_finite_source_original_polynomial (d : ℕ) (a : Fin (d+1) → ℝ) :
    generalFloorInput (rhwEvenChebyshevBeta d a)=rhwEvenChebyshevPolynomial d a := by
  ext n
  simp only [generalFloorInput,laurentCoefficientPolynomial_coeff]
  split_ifs with hn
  · rfl
  · exact (coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (rhw_finite_source_centered_degree d a) (by omega))).symm


theorem rhw_finite_source_original_beta_pure_imaginary (d : ℕ) (a : Fin (d+1) → ℝ) (i : Fin (2*d+1)) :
    (rhwEvenChebyshevBeta d a i).re=0 := by
  simp only [rhwEvenChebyshevBeta,rhwEvenChebyshevPolynomial,coeff_add,finsetSum_coeff,coeff_C_mul,coeff_X_pow]
  simp [Complex.mul_re,apply_ite Complex.re,apply_ite Complex.im]


theorem rhw_finite_source_symmetric_pair_reflect (d : ℕ) (j : Fin d) (a : ℂ) :
    (C a*(X^(d+(j.val+1))+X^(d-(j.val+1)))).reflect (2*d)=
      C a*(X^(d+(j.val+1))+X^(d-(j.val+1))) := by
  have hp : d+(j.val+1)≤2*d := by have := j.isLt; omega
  have hm : d-(j.val+1)≤2*d := by omega
  have ep : 2*d-(d+(j.val+1))=d-(j.val+1) := by omega
  have em : 2*d-(d-(j.val+1))=d+(j.val+1) := by have := j.isLt; omega
  rw [reflect_C_mul,Polynomial.reflect_add,reflect_monomial,reflect_monomial,revAt_le hp,revAt_le hm,ep,em,add_comm]


theorem rhw_finite_source_centered_reflect (d : ℕ) (a : Fin (d+1) → ℝ) :
    (rhwEvenChebyshevPolynomial d a).reflect (2*d)=rhwEvenChebyshevPolynomial d a := by
  have hc : (C (Complex.I*(a 0:ℂ))*X^d).reflect (2*d)=C (Complex.I*(a 0:ℂ))*X^d := by
    rw [reflect_C_mul,reflect_monomial,revAt_le (by omega : d≤2*d),show 2*d-d=d by omega]
  have hs : (∑ j : Fin d, C (Complex.I*((a ⟨j.val+1,by omega⟩/2:ℝ):ℂ))*
      (X^(d+(j.val+1))+X^(d-(j.val+1)))).reflect (2*d)=
      ∑ j : Fin d, C (Complex.I*((a ⟨j.val+1,by omega⟩/2:ℝ):ℂ))*
        (X^(d+(j.val+1))+X^(d-(j.val+1))) := by
    induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      rw [Finset.sum_insert hj,Polynomial.reflect_add,rhw_finite_source_symmetric_pair_reflect d j _,ih]
  simp only [rhwEvenChebyshevPolynomial,Polynomial.reflect_add,hc,hs]


theorem rhw_finite_source_original_beta_palindrome (d : ℕ) (a : Fin (d+1) → ℝ) (i : Fin (2*d+1)) :
    rhwEvenChebyshevBeta d a ⟨2*d-i.val,by omega⟩=rhwEvenChebyshevBeta d a i := by
  have hh := congrArg (fun P : Polynomial ℂ => P.coeff i.val) (rhw_finite_source_centered_reflect d a)
  simpa only [rhwEvenChebyshevBeta,coeff_reflect,revAt_le (by have := i.isLt; omega : i.val≤2*d)] using hh


theorem rhw_finite_source_two_cos_power (θ : ℝ) (j : ℕ) :
    (Complex.exp (((2*θ:ℝ):ℂ)*Complex.I))^j+
      (Complex.exp (((2*θ:ℝ):ℂ)*Complex.I))^(-(j:ℤ))=
      ((2*Real.cos ((2*j:ℕ)*θ):ℝ):ℂ) := by
  calc
    _ = Complex.exp (((((2*j:ℕ):ℝ)*θ:ℝ):ℂ)*Complex.I)+
        Complex.exp (-(((((2*j:ℕ):ℝ)*θ:ℝ):ℂ))*Complex.I) := by
      rw [←Complex.exp_nat_mul,zpow_neg,zpow_natCast,←Complex.exp_nat_mul,←Complex.exp_neg]
      congr 1 <;> congr 1 <;> push_cast <;> ring
    _ = _ := by rw [←Complex.two_cos,←Complex.ofReal_cos]; push_cast; ring


theorem rhw_finite_source_centered_weight_pair (z : ℂ) (hz : z≠0) (d k : ℕ) (hk : k≤d) :
    z^(-(d:ℤ))*(z^(d+k)+z^(d-k))=z^k+z^(-(k:ℤ)) := by
  have hp : z^(-(d:ℤ))*z^(d+k)=z^k := by
    change z^(-(d:ℤ))*z^((d+k:ℕ):ℤ)=z^(k:ℤ)
    rw [←zpow_add₀ hz]
    congr 1
    push_cast
    ring
  have hm : z^(-(d:ℤ))*z^(d-k)=z^(-(k:ℤ)) := by
    change z^(-(d:ℤ))*z^((d-k:ℕ):ℤ)=z^(-(k:ℤ))
    rw [←zpow_add₀ hz,Nat.cast_sub hk]
    congr 1
    ring
  rw [mul_add,hp,hm]


theorem rhw_finite_source_actual_original_Chebyshev_input (d : ℕ) (a : Fin (d+1) → ℝ) (θ : ℝ) :
    strictRatioLaurentInput d (rhwEvenChebyshevBeta d a) (Complex.exp (((2*θ:ℝ):ℂ)*Complex.I))=
      Complex.I*(rhwEvenChebyshevFunction d a (Real.cos θ):ℂ) := by
  let z := Complex.exp (((2*θ:ℝ):ℂ)*Complex.I)
  have hz : z≠0 := Complex.exp_ne_zero _
  have hc : z^(-(d:ℤ))*(Complex.I*(a 0:ℂ)*z^d)=Complex.I*(a 0:ℂ) := by
    have hp : z^(-(d:ℤ))*z^d=1 := by
      change z^(-(d:ℤ))*z^(d:ℤ)=1
      rw [←zpow_add₀ hz,neg_add_cancel,zpow_zero]
    calc
      _ = Complex.I*(a 0:ℂ)*(z^(-(d:ℤ))*z^d) := by ring
      _ = _ := by rw [hp,mul_one]
  have hs (j : Fin d) : z^(-(d:ℤ))*(Complex.I*((a ⟨j.val+1,by omega⟩/2:ℝ):ℂ)*
      (z^(d+(j.val+1))+z^(d-(j.val+1))))=
      Complex.I*((a ⟨j.val+1,by omega⟩*(Polynomial.Chebyshev.T ℝ ((2*(j.val+1):ℕ):ℤ)).eval (Real.cos θ):ℝ):ℂ) := by
    have ht : (Polynomial.Chebyshev.T ℝ ((2*(j.val+1):ℕ):ℤ)).eval (Real.cos θ)=
        Real.cos (((2*(j.val+1):ℕ):ℝ)*θ) := by
      simpa only [Int.cast_natCast] using
        (Polynomial.Chebyshev.T_real_cos (θ:=θ) (n:=((2*(j.val+1):ℕ):ℤ)))
    calc
      _ = Complex.I*((a ⟨j.val+1,by omega⟩/2:ℝ):ℂ)*
          (z^(-(d:ℤ))*(z^(d+(j.val+1))+z^(d-(j.val+1)))) := by ring
      _ = Complex.I*((a ⟨j.val+1,by omega⟩/2:ℝ):ℂ)*(z^(j.val+1)+z^(-((j.val+1:ℕ):ℤ))) := by
        rw [rhw_finite_source_centered_weight_pair z hz d (j.val+1) (by have := j.isLt; omega)]
      _ = _ := by
        rw [rhw_finite_source_two_cos_power θ (j.val+1),ht]
        push_cast
        ring
  change z^(-(d:ℤ))*(generalFloorInput (rhwEvenChebyshevBeta d a)).eval z=_
  rw [rhw_finite_source_original_polynomial]
  simp only [rhwEvenChebyshevPolynomial,eval_add,eval_mul,eval_C,eval_pow,eval_X,eval_finsetSum]
  rw [mul_add,Finset.mul_sum,hc]
  simp_rw [hs]
  simp only [rhwEvenChebyshevFunction]
  push_cast
  rw [mul_add,Finset.mul_sum]


theorem rhw_finite_source_original_circle_parameter_norm (d : ℕ) (a : Fin (d+1) → ℝ) (z : ℂ) (hz : ‖z‖=1) :
    ‖strictRatioLaurentInput d (rhwEvenChebyshevBeta d a) z‖=|rhwEvenChebyshevFunction d a (Real.cos (z.arg/2))| ∧
    0≤Real.cos (z.arg/2) ∧ Real.cos (z.arg/2)≤1 := by
  have he : Complex.exp (((2*(z.arg/2):ℝ):ℂ)*Complex.I)=z := by
    have hp : Complex.exp ((z.arg:ℂ)*Complex.I)=z := by
      simpa only [hz,Complex.ofReal_one,one_mul] using Complex.norm_mul_exp_arg_mul_I z
    convert hp using 1
    congr 1
    push_cast
    ring
  have hl : -(Real.pi/2)≤z.arg/2 := by have := Complex.neg_pi_lt_arg z; linarith
  have hu : z.arg/2≤Real.pi/2 := by have := Complex.arg_le_pi z; linarith
  refine ⟨?_,Real.cos_nonneg_of_mem_Icc ⟨hl,hu⟩,Real.cos_le_one _⟩
  calc
    _ = ‖strictRatioLaurentInput d (rhwEvenChebyshevBeta d a) (Complex.exp (((2*(z.arg/2):ℝ):ℂ)*Complex.I))‖ :=
      congrArg (fun w : ℂ => ‖strictRatioLaurentInput d (rhwEvenChebyshevBeta d a) w‖) he.symm
    _ = _ := by
      rw [rhw_finite_source_actual_original_Chebyshev_input]
      simp only [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]


theorem rhw_finite_source_original_circle_bound (d : ℕ) (a : Fin (d+1) → ℝ) (B : ℝ)
    (hB : ∀ x : ℝ, 0≤x → x≤1 → |rhwEvenChebyshevFunction d a x|≤B) :
    ∀ z : ℂ, ‖z‖=1 → ‖strictRatioLaurentInput d (rhwEvenChebyshevBeta d a) z‖≤B := by
  intro z hz
  have hh := rhw_finite_source_original_circle_parameter_norm d a z hz
  rw [hh.1]
  exact hB _ hh.2.1 hh.2.2


theorem rhw_finite_source_original_strict_input (d : ℕ) (a : Fin (d+1) → ℝ)
    (hB : ∀ x : ℝ, 0≤x → x≤1 → |rhwEvenChebyshevFunction d a x|<1) :
    ∀ z : ℂ, ‖z‖=1 → ‖strictRatioLaurentInput d (rhwEvenChebyshevBeta d a) z‖<1 := by
  intro z hz
  have hh := rhw_finite_source_original_circle_parameter_norm d a z hz
  rw [hh.1]
  exact hB _ hh.2.1 hh.2.2

theorem rhw_finite_source_original_center_coefficient (d : ℕ) (a : Fin (d+1) → ℝ) :
    rhwEvenChebyshevBeta d a ⟨d,by omega⟩=Complex.I*(a 0:ℂ) := by
  simp only [rhwEvenChebyshevBeta,rhwEvenChebyshevPolynomial,coeff_add,finsetSum_coeff,coeff_C_mul,coeff_X_pow]
  rw [if_pos True.intro,mul_one]
  have hs : (∑ j : Fin d, Complex.I*((a ⟨j.val+1,by omega⟩/2:ℝ):ℂ)*
      ((if d=d+(j.val+1) then (1:ℂ) else 0)+(if d=d-(j.val+1) then (1:ℂ) else 0)))=0 := by
    apply Finset.sum_eq_zero
    intro j _
    have hp : d≠d+(j.val+1) := by omega
    have hm : d≠d-(j.val+1) := by have := j.isLt; omega
    rw [if_neg hp,if_neg hm,zero_add,mul_zero]
  rw [hs,add_zero]


theorem rhw_finite_source_original_positive_coefficient (d : ℕ) (a : Fin (d+1) → ℝ) (k : Fin d) :
    rhwEvenChebyshevBeta d a ⟨d+(k.val+1),by have := k.isLt; omega⟩=
      Complex.I*((a ⟨k.val+1,by omega⟩/2:ℝ):ℂ) := by
  simp only [rhwEvenChebyshevBeta,rhwEvenChebyshevPolynomial,coeff_add,finsetSum_coeff,coeff_C_mul,coeff_X_pow]
  rw [if_neg (by omega : d+(k.val+1)≠d),mul_zero,zero_add,Finset.sum_eq_single k]
  · rw [if_pos rfl,if_neg (by omega : d+(k.val+1)≠d-(k.val+1)),add_zero,mul_one]
  · intro j _ hj
    have he : j.val≠k.val := by intro h; exact hj (Fin.ext h)
    rw [if_neg (by omega : d+(k.val+1)≠d+(j.val+1)),if_neg (by omega : d+(k.val+1)≠d-(j.val+1)),zero_add,mul_zero]
  · intro h
    exact (h (Finset.mem_univ k)).elim


theorem rhw_finite_source_original_negative_coefficient (d : ℕ) (a : Fin (d+1) → ℝ) (k : Fin d) :
    rhwEvenChebyshevBeta d a ⟨d-(k.val+1),by omega⟩=
      Complex.I*((a ⟨k.val+1,by omega⟩/2:ℝ):ℂ) := by
  have hk := k.isLt
  simp only [rhwEvenChebyshevBeta,rhwEvenChebyshevPolynomial,coeff_add,finsetSum_coeff,coeff_C_mul,coeff_X_pow]
  rw [if_neg (by omega : d-(k.val+1)≠d),mul_zero,zero_add,Finset.sum_eq_single k]
  · rw [if_neg (by omega : d-(k.val+1)≠d+(k.val+1)),if_pos rfl,zero_add,mul_one]
  · intro j _ hj
    have he : j.val≠k.val := by intro h; exact hj (Fin.ext h)
    have hjb := j.isLt
    rw [if_neg (by omega : d-(k.val+1)≠d+(j.val+1)),if_neg (by omega : d-(k.val+1)≠d-(j.val+1)),zero_add,mul_zero]
  · intro h
    exact (h (Finset.mem_univ k)).elim


/-- Complete original frozen G590. -/
theorem rhw_finite_chebyshev_input_certificate : ∀ (d : ℕ) (a : Fin (d+1) → ℝ),
  let P := rhwEvenChebyshevPolynomial d a
  let β := rhwEvenChebyshevBeta d a
  P.natDegree≤2*d ∧ generalFloorInput β=P ∧
  (∀ i : Fin (2*d+1), (β i).re=0 ∧ β ⟨2*d-i.val,by omega⟩=β i) ∧
  (∀ θ : ℝ, strictRatioLaurentInput d β (Complex.exp (((2*θ:ℝ):ℂ)*Complex.I))=
    Complex.I*(rhwEvenChebyshevFunction d a (Real.cos θ):ℂ)) ∧
  (∀ z : ℂ, ‖z‖=1 →
    ‖strictRatioLaurentInput d β z‖=|rhwEvenChebyshevFunction d a (Real.cos (z.arg/2))| ∧
    0≤Real.cos (z.arg/2) ∧ Real.cos (z.arg/2)≤1) ∧
  (∀ B : ℝ, (∀ x : ℝ, 0≤x → x≤1 → |rhwEvenChebyshevFunction d a x|≤B) →
    ∀ z : ℂ, ‖z‖=1 → ‖strictRatioLaurentInput d β z‖≤B) := by
  intro d a
  exact ⟨rhw_finite_source_centered_degree d a,rhw_finite_source_original_polynomial d a,
    fun i => ⟨rhw_finite_source_original_beta_pure_imaginary d a i,rhw_finite_source_original_beta_palindrome d a i⟩,
    rhw_finite_source_actual_original_Chebyshev_input d a,rhw_finite_source_original_circle_parameter_norm d a,
    rhw_finite_source_original_circle_bound d a⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
