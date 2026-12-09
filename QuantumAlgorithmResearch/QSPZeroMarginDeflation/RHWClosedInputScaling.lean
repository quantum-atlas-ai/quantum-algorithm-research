import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWClosedInputModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GaussianDyadicAccuracy
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

private theorem scale_factor_bits (v : ℕ) : ((2:ℤ)^v-1).natAbs.size ≤ v+1 := by
  have hp : (1:ℝ) ≤ 2^v := one_le_pow₀ (by norm_num)
  have hh : (((2:ℤ)^v-1).natAbs:ℝ) < (2:ℝ)^(v+1) := by
    rw [Nat.cast_natAbs,Int.cast_abs,Int.cast_sub,Int.cast_pow,Int.cast_ofNat,Int.cast_one,
      abs_of_nonneg (by linarith),pow_succ]
    linarith
  exact Nat.size_le.mpr (by exact_mod_cast hh)

/-- G641: actual materialized integer rescaling and its magnitude-bit growth. -/
theorem rhw_closed_input_words_certificate : ∀ (n v : ℕ) (w : Vector ℤ n),
  let out := rhwClosedScaleWords v w
  ∀ i : Fin n,
    out[i.val]=((2:ℤ)^v-1)*w[i.val] ∧
    (out[i.val]'(i.isLt)).natAbs.size ≤ v+1+(w[i.val]'(i.isLt)).natAbs.size := by
  intro n v w
  dsimp only
  intro i
  refine ⟨by simp only [rhwClosedScaleWords,Vector.getElem_map],?_⟩
  have h := gaussian_integer_mul_bits ((2:ℤ)^v-1) (w[i.val]'(i.isLt))
    (v+1) (w[i.val]'(i.isLt)).natAbs.size (scale_factor_bits v) le_rfl
  simpa only [rhwClosedScaleWords,Vector.getElem_map] using h

private theorem scale_nonneg (v : ℕ) : 0 ≤ rhwClosedScaleValue v := by
  have hp : (1:ℝ) ≤ 2^v := one_le_pow₀ (by norm_num)
  exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr hp)

private theorem scaled_coefficient (d b v : ℕ) (w : Vector ℤ (d+1)) (j : Fin (d+1)) :
    rhwFiniteChebyshevCoefficients d (b+v) (rhwClosedScaleWords v w) j=
      rhwClosedScaleValue v*rhwFiniteChebyshevCoefficients d b w j := by
  simp only [rhwFiniteChebyshevCoefficients,rhwClosedScaleWords,Vector.getElem_map,Int.cast_mul,
    Int.cast_sub,Int.cast_pow,Int.cast_ofNat,Int.cast_one,pow_add,rhwClosedScaleValue]
  have hp : (2:ℝ)^v≠0 := by positivity
  have hb : (2:ℝ)^b≠0 := by positivity
  field_simp

private theorem scaled_function (d b v : ℕ) (w : Vector ℤ (d+1)) (x : ℝ) :
    rhwEvenChebyshevFunction d (rhwFiniteChebyshevCoefficients d (b+v) (rhwClosedScaleWords v w)) x=
      rhwClosedScaleValue v*rhwEvenChebyshevFunction d (rhwFiniteChebyshevCoefficients d b w) x := by
  simp only [rhwEvenChebyshevFunction,scaled_coefficient,mul_add,Finset.mul_sum,mul_assoc]

/-- G642: the actual new words decode to one exact amplitude-scaled function. -/
theorem rhw_closed_input_function_certificate : ∀ (d b v : ℕ) (w : Vector ℤ (d+1)),
  let a := rhwFiniteChebyshevCoefficients d b w
  let scaled := rhwFiniteChebyshevCoefficients d (b+v) (rhwClosedScaleWords v w)
  let c := rhwClosedScaleValue v
  0 ≤ c ∧ c ≤ 1 ∧
    (∀ j : Fin (d+1),scaled j=c*a j) ∧
    (∀ x : ℝ,rhwEvenChebyshevFunction d scaled x=c*rhwEvenChebyshevFunction d a x) := by
  intro d b v w
  refine ⟨scale_nonneg v,?_,scaled_coefficient d b v w,scaled_function d b v w⟩
  exact sub_le_self _ (by positivity)

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
