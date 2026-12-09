module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyFiniteModel
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyCircle
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Tactic.Ring
public import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentCircleFactorization

@[expose] public section

set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.OrderedOracle.TiSdpBridge

/-! Exact interpretation of the existing finite integer word array. Uniform
integer scaling is decoded from the actual mapped vector, not an observer
postulated to match the executable output. -/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial
open scoped BigOperators

/-- The literal zero-precision integer array is the conjugate-constant multiple
of the reverse homogeneous Cayley polynomial. -/
theorem boundary_cayley_words_eq_reverse (b : BoundaryCayleyBlock) :
    boundaryCayleyWordPolynomial b =
      C (((b.w - b.u : ℤ) : ℂ) - (b.v : ℂ) * Complex.I) * boundaryCayleyReverse b := by
  apply Polynomial.funext
  intro z
  simp [boundaryCayleyWordPolynomial, boundaryCayleyArrayPolynomial,
    boundaryCayleyWordArray, boundaryCayleyIntegerWords, boundaryCayleyNormalizedWords,
    generalFloorInput, laurentCoefficientPolynomial_eval, gaussianDyadicDecode,
    gaussianArrayInput, Fin.sum_univ_succ, boundaryCayleyReverse,
    Complex.mk_eq_add_mul_I, boundaryCayleyOriginSq]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, pow_two] <;> ring

/-- Actual integer words include the exact common normalization factor S. -/
theorem boundary_cayley_words_eq_normalized (b : BoundaryCayleyBlock)
    (hS : 0 < boundaryCayleyOriginSq b) :
    boundaryCayleyWordPolynomial b =
      C (boundaryCayleyOriginSq b : ℂ) * boundaryCayleyNormalized b := by
  have h0 := boundary_cayley_origin_ne_zero b hS
  have hp :
      (((b.w - b.u : ℤ) : ℂ) - (b.v : ℂ) * Complex.I) *
        (((b.w - b.u : ℤ) : ℂ) + (b.v : ℂ) * Complex.I) =
          (boundaryCayleyOriginSq b : ℂ) := by
    apply Complex.ext
    · simp [boundaryCayleyOriginSq, Complex.mul_re, Complex.mul_im, pow_two]
    · simp [boundaryCayleyOriginSq, Complex.mul_re, Complex.mul_im, pow_two]
      ring
  rw [boundary_cayley_words_eq_reverse, boundaryCayleyNormalized]
  rw [← mul_assoc, ← C_mul, ← hp]
  simp only [mul_assoc, mul_inv_cancel₀ h0, mul_one]

/-- The complete local finite G2 contract uses equality of root multisets. -/
theorem boundary_cayley_words_certificate :
    ∀ b : BoundaryCayleyBlock, 0 < boundaryCayleyOriginSq b →
      boundaryCayleyWordPolynomial b =
        C (boundaryCayleyOriginSq b : ℂ) * boundaryCayleyNormalized b ∧
      (boundaryCayleyWordPolynomial b).roots = (boundaryCayleyReverse b).roots := by
  intro b hS
  refine ⟨boundary_cayley_words_eq_normalized b hS, ?_⟩
  rw [boundary_cayley_words_eq_normalized b hS,
    roots_C_mul _ (by exact_mod_cast (ne_of_gt hS)), boundaryCayleyNormalized,
    roots_C_mul _ (inv_ne_zero (boundary_cayley_origin_ne_zero b hS))]

/-- The exact integer-word polynomial has constant coefficient S. -/
theorem boundary_cayley_words_eval_zero (b : BoundaryCayleyBlock)
    (hS : 0 < boundaryCayleyOriginSq b) :
    (boundaryCayleyWordPolynomial b).eval 0 = (boundaryCayleyOriginSq b : ℂ) := by
  rw [boundary_cayley_words_eq_normalized b hS, eval_mul, eval_C,
    boundary_cayley_normalized_eval_zero b hS, mul_one]

/-- The integer block does not acquire any additional powers of X. -/
theorem boundary_cayley_words_degree (b : BoundaryCayleyBlock) :
    (boundaryCayleyWordPolynomial b).natDegree ≤ 2 := by
  rw [boundary_cayley_words_eq_reverse]
  refine (natDegree_C_mul_le _ _).trans ?_
  unfold boundaryCayleyReverse
  refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
  · refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · rw [natDegree_C]
      decide
    · exact (natDegree_C_mul_le _ _).trans (by simp)
  · exact (natDegree_C_mul_le _ _).trans (by simp)

/-- Decoding an actual uniformly mapped vector factors out its dyadic scale. -/
theorem boundary_cayley_scaled_array_polynomial (words : Vector GaussianDyadicScalar 3)
    (r : BoundaryCayleySqrtResult) :
    boundaryCayleyArrayPolynomial
      ⟨r.precision, words.map (fun w => ((r.word : ℤ) * w.1, (r.word : ℤ) * w.2))⟩ =
      C (boundaryCayleySqrtValue r : ℂ) * boundaryCayleyArrayPolynomial ⟨0, words⟩ := by
  have hc (i : Fin 3) :
      gaussianDyadicDecode (gaussianArrayInput
        (⟨r.precision, words.map
          (fun w => ((r.word : ℤ) * w.1, (r.word : ℤ) * w.2))⟩ : GaussianDyadicArray 2)) i =
      (boundaryCayleySqrtValue r : ℂ) *
        gaussianDyadicDecode (gaussianArrayInput (⟨0, words⟩ : GaussianDyadicArray 2)) i := by
    apply Complex.ext <;>
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] <;>
      simp [gaussianDyadicDecode, gaussianArrayInput, boundaryCayleySqrtValue] <;> ring
  apply Polynomial.funext
  intro z
  simp only [boundaryCayleyArrayPolynomial, generalFloorInput,
    laurentCoefficientPolynomial_eval, eval_mul, eval_C, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [hc]
  ring

/-- The real executable finite build decodes as one scalar times the whole block. -/
theorem boundary_cayley_finite_build_polynomial (p : BoundaryCayleyInput)
    (b : BoundaryCayleyBlock) (s : ℕ) :
    boundaryCayleyArrayPolynomial (boundaryCayleyFiniteBuild p b s).output =
      C (boundaryCayleySqrtValue (boundaryCayleyFiniteBuild p b s).root : ℂ) *
        boundaryCayleyWordPolynomial b := by
  exact boundary_cayley_scaled_array_polynomial (boundaryCayleyIntegerWords b)
    (boundaryCayleySqrtRun (boundaryCayleySqrtNumerator p) (boundaryCayleySqrtDenominator p b) s)

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
