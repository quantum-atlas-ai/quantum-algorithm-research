import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWFiniteAngleSourceEndpoint
import Qatlib.Concepts.LaurentPolys.FiniteBitCost.FiniteQSPDefs
open Qatlib.Concepts.LaurentPolys.FiniteBitCost
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.FiniteBitCost
set_option autoImplicit false
namespace Qatlib.Tests.QSPRHWFiniteAngleSourceRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped Matrix.Norms.L2Operator

example : ∀ (d b u : ℕ) (w : Vector ℤ (d+1)), 0<d →
  (∀ x : ℝ,0≤x → x≤1 → |rhwEvenChebyshevFunction d (rhwFiniteChebyshevCoefficients d b w) x|≤1-1/(2:ℝ)^u) →
  let a := rhwFiniteChebyshevCoefficients d b w
  let β := rhwEvenChebyshevBeta d a
  let original := rhwFiniteChebyshevInput d b w
  ∃ R : Polynomial ℂ, strictRatioOuterSpec β R ∧ ∀ s : ℕ,
    let r := rhwFiniteAngleSourceRun d b u s w
    let q := rhwQSPBridgeTarget d (s+1)
    let t := rhwHankelTarget d u (rhwQSPBridgeTarget d ((s+1)+1))
    r.previous=rhwDyadicSourceRun d b u (s+1) w ∧
    r.angles=rhwFiniteAtanArray q r.previous.words ∧
    r.previous.previous.entries.length=19 ∧
    r.previous.previous.ledger.retainedCharge≤(2:ℕ)^152*((gaussianArrayPayload original)^2+
      2^(strictFiniteRatioGrid (2*d) u t)*(paidFiniteRatioA (2*d) u t)^7) ∧
    r.previous.projection.charge≤512*(gaussianArrayPayload r.previous.data+
      (d+1)*(d+2).size+r.previous.data.precision.size+32) ∧
    (∀ j : Fin (d+1),0<(r.previous.words[j.val]'(j.isLt)).first ∧
      (r.angles[j.val]'(j.isLt)).precision=q+2 ∧
      (r.angles[j.val]'(j.isLt)).numerator.natAbs.size≤q+5 ∧
      |rhwFiniteAngleValue (r.angles[j.val]'(j.isLt))-rhwQSPBridgeActualPhases d β R j.val|≤
        1/(2:ℝ)^(rhwQSPBridgeTarget d s)) ∧
    (∀ x : ℝ,0≤x → x≤1 →
      rhwQSPBridgeOperator (rhwFiniteAngleSourcePhases r) x d∈Matrix.unitaryGroup Bool ℂ ∧
      ‖rhwQSPBridgeOperator (rhwFiniteAngleSourcePhases r) x d-
        rhwQSPBridgeOperator (rhwQSPBridgeActualPhases d β R) x d‖≤1/(2:ℝ)^s ∧
      |(rhwQSPBridgeOperator (rhwFiniteAngleSourcePhases r) x d false false).im-
        rhwEvenChebyshevFunction d a x|≤1/(2:ℝ)^s) := rhw_finite_angle_source_certificate
#print axioms rhw_finite_angle_source_certificate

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

-- Same original factor before every target; actual angles and true nonconstant response.
example : ∃ R : Polynomial ℂ,
    strictRatioOuterSpec (rhwEvenChebyshevBeta 1 (rhwFiniteChebyshevCoefficients 1 2 signedWords)) R ∧
    ∀ s : ℕ,
      let r := rhwFiniteAngleSourceRun 1 2 1 s signedWords
      r.previous=rhwDyadicSourceRun 1 2 1 (s+1) signedWords ∧
      r.previous.previous.entries.length=19 ∧
      (∀ j : Fin 2,0<(r.previous.words[j.val]'(j.isLt)).first ∧
        (r.angles[j.val]'(j.isLt)).precision=rhwQSPBridgeTarget 1 (s+1)+2 ∧
        (r.angles[j.val]'(j.isLt)).numerator.natAbs.size≤rhwQSPBridgeTarget 1 (s+1)+5) ∧
      (∀ x : ℝ,0≤x → x≤1 →
        rhwQSPBridgeOperator (rhwFiniteAngleSourcePhases r) x 1∈Matrix.unitaryGroup Bool ℂ ∧
        ‖rhwQSPBridgeOperator (rhwFiniteAngleSourcePhases r) x 1-
          rhwQSPBridgeOperator (rhwQSPBridgeActualPhases 1
            (rhwEvenChebyshevBeta 1 (rhwFiniteChebyshevCoefficients 1 2 signedWords)) R) x 1‖≤1/(2:ℝ)^s ∧
        |(rhwQSPBridgeOperator (rhwFiniteAngleSourcePhases r) x 1 false false).im-(1-x^2)/2|≤1/(2:ℝ)^s) := by
  obtain ⟨R,hR,hall⟩ := rhw_finite_angle_source_certificate 1 2 1 signedWords (by decide) signed_bound
  refine ⟨R,hR,?_⟩
  intro s
  obtain ⟨hp,_ha,h19,_hfee,_hproj,hw,hU⟩ := hall s
  refine ⟨hp,h19,?_,?_⟩
  · intro j
    exact ⟨(hw j).1,(hw j).2.1,(hw j).2.2.1⟩
  · intro x hx hx1
    have h := hU x hx hx1
    refine ⟨h.1,h.2.1,?_⟩
    simpa only [signed_function] using h.2.2

example (d b u s : ℕ) (w : Vector ℤ (d+1)) :
    (rhwFiniteAngleSourceRun d b u s w).angles=
      rhwFiniteAtanArray (rhwQSPBridgeTarget d (s+1))
        (rhwDyadicSourceRun d b u (s+1) w).words := rfl
end Qatlib.Tests.QSPRHWFiniteAngleSourceRegression
