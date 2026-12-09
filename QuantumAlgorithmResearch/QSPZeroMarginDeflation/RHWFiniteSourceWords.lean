import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWFiniteSourceInput
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial Metric
open scoped ComplexConjugate BigOperators
theorem rhw_finite_source_center_word (d b : ℕ) (w : Vector ℤ (d+1)) :
    (rhwFiniteChebyshevInput d b w).coefficients[d]=((0:ℤ),2*w[0]) := by
  simp [rhwFiniteChebyshevInput,Vector.getElem_ofFn]


theorem rhw_finite_source_positive_word (d b : ℕ) (w : Vector ℤ (d+1)) (k : Fin d) :
    (rhwFiniteChebyshevInput d b w).coefficients[d+(k.val+1)]'((by have := k.isLt; omega))=(0,w[k.val+1]) := by
  have he : d+(k.val+1)≠d := by omega
  have hl : ¬d+(k.val+1)<d := by omega
  have hx : d+(k.val+1)-d=k.val+1 := by omega
  simp [rhwFiniteChebyshevInput,Vector.getElem_ofFn,hl,hx]


theorem rhw_finite_source_negative_word (d b : ℕ) (w : Vector ℤ (d+1)) (k : Fin d) :
    (rhwFiniteChebyshevInput d b w).coefficients[d-(k.val+1)]'((by omega))=(0,w[k.val+1]) := by
  have hk := k.isLt
  have he : d-(k.val+1)≠d := by omega
  have hl : d-(k.val+1)<d := by omega
  have hx : d-(d-(k.val+1))=k.val+1 := by omega
  simp [rhwFiniteChebyshevInput,Vector.getElem_ofFn,he,hl,hx]


theorem rhw_finite_source_imaginary_word_decode (b : ℕ) (n : ℤ) :
    gaussianScalarDecode b (0,n)=Complex.I*(((n:ℝ)/(2:ℝ)^b:ℝ):ℂ) := by
  apply Complex.ext
  · simp only [gaussianScalarDecode,Int.cast_zero,zero_div,Complex.mul_re,Complex.I_re,
      Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,sub_zero]
  · simp only [gaussianScalarDecode,Complex.mul_im,Complex.I_re,Complex.I_im,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,one_mul,zero_add]


theorem rhw_finite_source_doubled_word_decode (b : ℕ) (n : ℤ) :
    gaussianScalarDecode (b+1) (0,2*n)=Complex.I*(((n:ℝ)/(2:ℝ)^b:ℝ):ℂ) := by
  rw [rhw_finite_source_imaginary_word_decode]
  have he : ((2*n:ℤ):ℝ)/(2:ℝ)^(b+1)=(n:ℝ)/(2:ℝ)^b := by
    push_cast
    rw [pow_succ]
    field_simp
  exact congrArg (fun x : ℝ => Complex.I*(x:ℂ)) he


theorem rhw_finite_source_halved_word_decode (b : ℕ) (n : ℤ) :
    gaussianScalarDecode (b+1) (0,n)=Complex.I*(((n:ℝ)/(2:ℝ)^b/2:ℝ):ℂ) := by
  rw [rhw_finite_source_imaginary_word_decode]
  have he : (n:ℝ)/(2:ℝ)^(b+1)=(n:ℝ)/(2:ℝ)^b/2 := by
    rw [pow_succ]
    field_simp
  exact congrArg (fun x : ℝ => Complex.I*(x:ℂ)) he


theorem rhw_finite_source_finite_input_exact (d b : ℕ) (w : Vector ℤ (d+1)) (i : Fin (2*d+1)) :
    gaussianScalarDecode (rhwFiniteChebyshevInput d b w).precision (rhwFiniteChebyshevInput d b w).coefficients[i.val]=
      rhwEvenChebyshevBeta d (rhwFiniteChebyshevCoefficients d b w) i := by
  by_cases hc : i.val=d
  · have hi : i=(⟨d,by omega⟩:Fin (2*d+1)) := Fin.ext hc
    rw [hi,rhw_finite_source_center_word,rhw_finite_source_original_center_coefficient]
    exact rhw_finite_source_doubled_word_decode b w[0]
  · by_cases hl : i.val<d
    · let k : Fin d := ⟨d-i.val-1,by omega⟩
      have hi : i=(⟨d-(k.val+1),by omega⟩:Fin (2*d+1)) := by
        apply Fin.ext
        dsimp only [k]
        omega
      rw [hi,rhw_finite_source_negative_word,rhw_finite_source_original_negative_coefficient]
      exact rhw_finite_source_halved_word_decode b w[k.val+1]
    · let k : Fin d := ⟨i.val-d-1,by have := i.isLt; omega⟩
      have hi : i=(⟨d+(k.val+1),by have := k.isLt; omega⟩:Fin (2*d+1)) := by
        apply Fin.ext
        dsimp only [k]
        omega
      rw [hi,rhw_finite_source_positive_word,rhw_finite_source_original_positive_coefficient]
      exact rhw_finite_source_halved_word_decode b w[k.val+1]

theorem rhw_finite_source_finite_array_decode (d b : ℕ) (w : Vector ℤ (d+1)) :
    gaussianDyadicDecode (gaussianArrayInput (rhwFiniteChebyshevInput d b w))=
      rhwEvenChebyshevBeta d (rhwFiniteChebyshevCoefficients d b w) := by
  funext i
  exact rhw_finite_source_finite_input_exact d b w i


theorem rhw_finite_source_finite_original_promise (d b u : ℕ) (w : Vector ℤ (d+1))
    (hB : ∀ x : ℝ, 0≤x → x≤1 → |rhwEvenChebyshevFunction d (rhwFiniteChebyshevCoefficients d b w) x|≤1-1/(2:ℝ)^u) :
    ∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput
      (gaussianDyadicDecode (gaussianArrayInput (rhwFiniteChebyshevInput d b w)))).eval z‖≤1-1/(2:ℝ)^u := by
  intro z hz
  rw [rhw_finite_source_finite_array_decode]
  have hh := rhw_finite_source_original_circle_bound d (rhwFiniteChebyshevCoefficients d b w) (1-1/(2:ℝ)^u) hB z hz
  simpa only [strictRatioLaurentInput,norm_mul,norm_zpow,hz,one_zpow,one_mul] using hh


/-- Complete original frozen G591. -/
theorem rhw_finite_chebyshev_word_certificate : ∀ (d b : ℕ) (w : Vector ℤ (d+1)),
  let input := rhwFiniteChebyshevInput d b w
  let a := rhwFiniteChebyshevCoefficients d b w
  let β := rhwEvenChebyshevBeta d a
  input.precision=b+1 ∧ input.coefficients[d]=((0:ℤ),2*w[0]) ∧
  (∀ k : Fin d,
    input.coefficients[d+(k.val+1)]'((by have := k.isLt; omega))=((0:ℤ),w[k.val+1]) ∧
    input.coefficients[d-(k.val+1)]'((by omega))=((0:ℤ),w[k.val+1])) ∧
  (∀ i : Fin (2*d+1), gaussianScalarDecode input.precision input.coefficients[i.val]=β i) ∧
  gaussianDyadicDecode (gaussianArrayInput input)=β ∧
  (∀ u : ℕ, (∀ x : ℝ, 0≤x → x≤1 → |rhwEvenChebyshevFunction d a x|≤1-1/(2:ℝ)^u) →
    ∀ z : ℂ, ‖z‖=1 → ‖(generalFloorInput (gaussianDyadicDecode (gaussianArrayInput input))).eval z‖≤1-1/(2:ℝ)^u) := by
  intro d b w
  exact ⟨rfl,rhw_finite_source_center_word d b w,
    fun k => ⟨rhw_finite_source_positive_word d b w k,rhw_finite_source_negative_word d b w k⟩,
    rhw_finite_source_finite_input_exact d b w,rhw_finite_source_finite_array_decode d b w,
    fun u => rhw_finite_source_finite_original_promise d b u w⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
