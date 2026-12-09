import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWDyadicSourceEndpoint
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWDyadicSolveResources
import Qatlib.Concepts.LaurentPolys.FiniteBitCost.FiniteQSPDefs
open Qatlib.Concepts.LaurentPolys.FiniteBitCost
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.FiniteBitCost

set_option autoImplicit false
namespace Qatlib.Tests.QSPRHWDyadicSourceRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped Matrix.Norms.L2Operator

-- Complete original G621.
example : ∀ (d k n : ℕ) (a : GaussianDyadicArray d),
  let K := rhwDyadicCondition d a
  let x := rhwDyadicLoop d k a K n
  x.denominator.size≤n*(2*K.size+a.precision+1)+1 ∧
  ∀ i : RHWHankelIndex d k,
    (rhwDyadicWord x.words i).natAbs.size≤n*(2*K.size+a.precision+1)+3 := rhw_dyadic_state_words_certificate
#print axioms rhw_dyadic_state_words_certificate

-- Complete original G622.
example : ∀ (d b u : ℕ) (w : Vector ℤ (d+1)), 0<d →
  (∀ x : ℝ,0≤x → x≤1 → |rhwEvenChebyshevFunction d (rhwFiniteChebyshevCoefficients d b w) x|≤1-1/(2:ℝ)^u) →
  let a := rhwFiniteChebyshevCoefficients d b w
  let β := rhwEvenChebyshevBeta d a
  let original := rhwFiniteChebyshevInput d b w
  ∃ R : Polynomial ℂ, strictRatioOuterSpec β R ∧ ∀ s : ℕ,
    let t := rhwHankelTarget d u (rhwQSPBridgeTarget d (s+1))
    let r := rhwDyadicSourceRun d b u s w
    r.previous.entries.length=19 ∧
    r.previous.ledger.retainedCharge≤(2:ℕ)^152*((gaussianArrayPayload original)^2+
      2^(strictFiniteRatioGrid (2*d) u t)*(paidFiniteRatioA (2*d) u t)^7) ∧
    r.data=rhwFiniteChebyshevHankelData d b u t w ∧
    r.projection=rhwHankelProjection d r.data ∧
    r.projection.charge≤512*(gaussianArrayPayload r.data+(d+1)*(d+2).size+r.data.precision.size+32) ∧
    (∀ k : Fin (d+1),0<r.words[k.val].first ∧
      |rhwDyadicWordAngle r.words[k.val]-rhwQSPBridgeActualPhases d β R k.val|≤1/(2:ℝ)^(rhwQSPBridgeTarget d s)) ∧
    (∀ x : ℝ,0≤x → x≤1 →
      rhwQSPBridgeOperator (rhwDyadicSourcePhases r) x d∈Matrix.unitaryGroup Bool ℂ ∧
      ‖rhwQSPBridgeOperator (rhwDyadicSourcePhases r) x d-
        rhwQSPBridgeOperator (rhwQSPBridgeActualPhases d β R) x d‖≤1/(2:ℝ)^s ∧
      |(rhwQSPBridgeOperator (rhwDyadicSourcePhases r) x d false false).im-
        rhwEvenChebyshevFunction d a x|≤1/(2:ℝ)^s) := rhw_dyadic_source_operator_certificate
#print axioms rhw_dyadic_source_operator_certificate

private def signedWords : Vector ℤ 2 := #v[1,-1]
private theorem signed_function (x : ℝ) :
    rhwEvenChebyshevFunction 1 (rhwFiniteChebyshevCoefficients 1 2 signedWords) x=(1-x^2)/2 := by
  norm_num [rhwEvenChebyshevFunction,rhwFiniteChebyshevCoefficients,signedWords,
    Fin.sum_univ_succ,Polynomial.Chebyshev.T_two]
  ring
private theorem signed_bound : ∀ x : ℝ,0≤x → x≤1 →
    |rhwEvenChebyshevFunction 1 (rhwFiniteChebyshevCoefficients 1 2 signedWords) x|≤1-1/(2:ℝ)^1 := by
  intro x hx hx1
  rw [signed_function,abs_of_nonneg (by nlinarith)]
  norm_num
  nlinarith

-- Same original nonconstant f, all targets, actual numerical coordinates and L2 response.
example : ∃ R : Polynomial ℂ,
    strictRatioOuterSpec (rhwEvenChebyshevBeta 1 (rhwFiniteChebyshevCoefficients 1 2 signedWords)) R ∧
    ∀ s : ℕ,
      let r := rhwDyadicSourceRun 1 2 1 s signedWords
      r.previous.entries.length=19 ∧
      (∀ k : Fin 2,0<r.words[k.val].first) ∧
      (∀ x : ℝ,0≤x → x≤1 →
        ‖rhwQSPBridgeOperator (rhwDyadicSourcePhases r) x 1-
          rhwQSPBridgeOperator (rhwQSPBridgeActualPhases 1
            (rhwEvenChebyshevBeta 1 (rhwFiniteChebyshevCoefficients 1 2 signedWords)) R) x 1‖≤1/(2:ℝ)^s ∧
        |(rhwQSPBridgeOperator (rhwDyadicSourcePhases r) x 1 false false).im-(1-x^2)/2|≤1/(2:ℝ)^s) := by
  obtain ⟨R,hR,hall⟩ := rhw_dyadic_source_operator_certificate 1 2 1 signedWords (by decide) signed_bound
  refine ⟨R,hR,fun s => ?_⟩
  have h := hall s
  refine ⟨h.1,fun k => (h.2.2.2.2.2.1 k).1,fun x hx hx1 => ?_⟩
  have hx' := h.2.2.2.2.2.2 x hx hx1
  exact ⟨hx'.2.1,by simpa only [signed_function] using hx'.2.2⟩

-- State widths are about every actual iteration, not just the final rounded payload.
example (d k n : ℕ) (a : GaussianDyadicArray d) :
    let K := rhwDyadicCondition d a
    let x := rhwDyadicLoop d k a K n
    ∀ i : RHWHankelIndex d k,
      (rhwDyadicWord x.words i).natAbs.size≤n*(2*K.size+a.precision+1)+3 :=
  (rhw_dyadic_state_words_certificate d k n a).2
end Qatlib.Tests.QSPRHWDyadicSourceRegression
