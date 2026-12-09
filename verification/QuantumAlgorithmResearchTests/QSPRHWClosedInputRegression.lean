import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWClosedInputGap
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace Qatlib.Tests.QSPRHWClosedInputRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped Matrix.Norms.L2Operator

-- Complete original G641 literal: no contract module import or weakened alias.
example : ∀ (n v : ℕ) (w : Vector ℤ n),
  let out := rhwClosedScaleWords v w
  ∀ i : Fin n,
    out[i.val]=((2:ℤ)^v-1)*w[i.val] ∧
    (out[i.val]'(i.isLt)).natAbs.size ≤ v+1+(w[i.val]'(i.isLt)).natAbs.size := rhw_closed_input_words_certificate
#print axioms rhw_closed_input_words_certificate

-- Complete original G642 literal: no contract module import or weakened alias.
example : ∀ (d b v : ℕ) (w : Vector ℤ (d+1)),
  let a := rhwFiniteChebyshevCoefficients d b w
  let scaled := rhwFiniteChebyshevCoefficients d (b+v) (rhwClosedScaleWords v w)
  let c := rhwClosedScaleValue v
  0 ≤ c ∧ c ≤ 1 ∧
    (∀ j : Fin (d+1),scaled j=c*a j) ∧
    (∀ x : ℝ,rhwEvenChebyshevFunction d scaled x=c*rhwEvenChebyshevFunction d a x) := rhw_closed_input_function_certificate
#print axioms rhw_closed_input_function_certificate

-- Complete original G643 literal: no contract module import or weakened alias.
example : ∀ (d b v : ℕ) (w : Vector ℤ (d+1)),
  (∀ x : ℝ,0 ≤ x → x ≤ 1 → |rhwEvenChebyshevFunction d (rhwFiniteChebyshevCoefficients d b w) x| ≤ 1) →
  ∀ x : ℝ,0 ≤ x → x ≤ 1 →
    |rhwEvenChebyshevFunction d (rhwFiniteChebyshevCoefficients d (b+v) (rhwClosedScaleWords v w)) x| ≤ 1-1/(2:ℝ)^v ∧
    |rhwEvenChebyshevFunction d (rhwFiniteChebyshevCoefficients d (b+v) (rhwClosedScaleWords v w)) x-
      rhwEvenChebyshevFunction d (rhwFiniteChebyshevCoefficients d b w) x| ≤ 1/(2:ℝ)^v := rhw_closed_input_gap_certificate
#print axioms rhw_closed_input_gap_certificate

-- Actual signed integer words, zero guard and empty encoding.
example : rhwClosedScaleWords 3 (#v[1,-1,0] : Vector ℤ 3)=#v[7,-7,0] := by
  apply Vector.ext
  intro i hi
  interval_cases i <;> norm_num [rhwClosedScaleWords,Vector.getElem_map]
example : rhwClosedScaleWords 0 (#v[9,-7,3] : Vector ℤ 3)=#v[0,0,0] := by
  apply Vector.ext
  intro i hi
  interval_cases i <;> norm_num [rhwClosedScaleWords,Vector.getElem_map]
example (v : ℕ) : rhwClosedScaleWords v (#v[] : Vector ℤ 0)=#v[] := by
  apply Vector.ext
  intro i hi
  omega

-- Saturated T2 is rescaled, not falsely certified to have an original gap.
private def tWords : Vector ℤ 2 := #v[0,1]
private theorem t_function (x : ℝ) :
    rhwEvenChebyshevFunction 1 (rhwFiniteChebyshevCoefficients 1 0 tWords) x=2*x^2-1 := by
  norm_num [rhwEvenChebyshevFunction,rhwFiniteChebyshevCoefficients,tWords,
    Fin.sum_univ_succ,Polynomial.Chebyshev.T_two]
private theorem t_bound : ∀ x : ℝ,0 ≤ x → x ≤ 1 →
    |rhwEvenChebyshevFunction 1 (rhwFiniteChebyshevCoefficients 1 0 tWords) x| ≤ 1 := by
  intro x hx hx1
  rw [t_function]
  apply abs_le.mpr
  constructor <;> nlinarith [sq_nonneg x]
example (v : ℕ) (x : ℝ) (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    |rhwEvenChebyshevFunction 1 (rhwFiniteChebyshevCoefficients 1 (0+v) (rhwClosedScaleWords v tWords)) x| ≤ 1-1/(2:ℝ)^v ∧
    |rhwEvenChebyshevFunction 1 (rhwFiniteChebyshevCoefficients 1 (0+v) (rhwClosedScaleWords v tWords)) x-(2*x^2-1)| ≤ 1/(2:ℝ)^v := by
  simpa only [t_function] using rhw_closed_input_gap_certificate 1 0 v tWords t_bound x hx hx1
example : ¬∃ u : ℕ,∀ x : ℝ,0 ≤ x → x ≤ 1 →
    |rhwEvenChebyshevFunction 1 (rhwFiniteChebyshevCoefficients 1 0 tWords) x| ≤ 1-1/(2:ℝ)^u := by
  rintro ⟨u,hu⟩
  have h := hu 1 (by norm_num) (by norm_num)
  rw [t_function] at h
  norm_num at h
  have hp : (0:ℝ)<(2:ℝ)^u := by positivity
  linarith
end Qatlib.Tests.QSPRHWClosedInputRegression
