import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWFixedSourceEndpoint
import Qatlib.Concepts.LaurentPolys.FiniteBitCost.FiniteQSPDefs
open Qatlib.Concepts.LaurentPolys.FiniteBitCost
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.FiniteBitCost
set_option autoImplicit false
namespace Qatlib.Tests.QSPRHWFixedSourceRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped Matrix.Norms.L2Operator

-- Complete literal contract G634; no contract-module import.
example : ∀ (d b u : ℕ) (w : Vector ℤ (d+1)), 0<d →
  (∀ x : ℝ,0≤x → x≤1 → |rhwEvenChebyshevFunction d (rhwFiniteChebyshevCoefficients d b w) x|≤1-1/(2:ℝ)^u) →
  let a := rhwFiniteChebyshevCoefficients d b w
  let β := rhwEvenChebyshevBeta d a
  let original := rhwFiniteChebyshevInput d b w
  ∃ R : Polynomial ℂ, strictRatioOuterSpec β R ∧ ∀ s : ℕ,
    let q := rhwQSPBridgeTarget d (s+2)
    let t := rhwHankelTarget d u q
    let r := rhwFixedSourceRun d b u s w
    r.previous=paidFiniteRatioRun (2*d) u t original ∧
    r.data=rhwFiniteChebyshevHankelData d b u t w ∧
    r.projection=rhwHankelProjection d r.data ∧
    r.angles=rhwFiniteAtanArray q r.words ∧
    r.previous.entries.length=19 ∧
    r.previous.ledger.retainedCharge≤(2:ℕ)^152*((gaussianArrayPayload original)^2+
      2^(strictFiniteRatioGrid (2*d) u t)*(paidFiniteRatioA (2*d) u t)^7) ∧
    r.projection.charge≤512*(gaussianArrayPayload r.data+(d+1)*(d+2).size+r.data.precision.size+32) ∧
    (∀ j : Fin (d+1),
      r.words[j.val]'(j.isLt)=rhwFixedPhaseWords (rhwFixedGuardedRun d j.val q r.projection.output) ∧
      0<(r.words[j.val]'(j.isLt)).first ∧
      (r.angles[j.val]'(j.isLt)).precision=q+2 ∧
      (r.angles[j.val]'(j.isLt)).numerator.natAbs.size≤q+5 ∧
      |rhwFiniteAngleValue (r.angles[j.val]'(j.isLt))-rhwQSPBridgeActualPhases d β R j.val|≤
        1/(2:ℝ)^(rhwQSPBridgeTarget d s)) ∧
    (∀ x : ℝ,0≤x → x≤1 →
      rhwQSPBridgeOperator (rhwFixedSourcePhases r) x d∈Matrix.unitaryGroup Bool ℂ ∧
      ‖rhwQSPBridgeOperator (rhwFixedSourcePhases r) x d-
        rhwQSPBridgeOperator (rhwQSPBridgeActualPhases d β R) x d‖≤1/(2:ℝ)^s ∧
      |(rhwQSPBridgeOperator (rhwFixedSourcePhases r) x d false false).im-
        rhwEvenChebyshevFunction d a x|≤1/(2:ℝ)^s) := rhw_fixed_source_certificate
#print axioms rhw_fixed_source_certificate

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


-- A single original factor works for every precision and every signal value.
example : ∃ R : Polynomial ℂ,
  strictRatioOuterSpec (rhwEvenChebyshevBeta 1 (rhwFiniteChebyshevCoefficients 1 2 signedWords)) R ∧
  ∀ s : ℕ,
    let out := rhwFixedSourceRun 1 2 1 s signedWords
    (∀ j : Fin 2,0<(out.words[j.val]'(j.isLt)).first ∧
      (out.angles[j.val]'(j.isLt)).precision=rhwQSPBridgeTarget 1 (s+2)+2) ∧
    (∀ x : ℝ,0≤x → x≤1 →
      ‖rhwQSPBridgeOperator (rhwFixedSourcePhases out) x 1-
        rhwQSPBridgeOperator (rhwQSPBridgeActualPhases 1
          (rhwEvenChebyshevBeta 1 (rhwFiniteChebyshevCoefficients 1 2 signedWords)) R) x 1‖≤1/(2:ℝ)^s ∧
      |(rhwQSPBridgeOperator (rhwFixedSourcePhases out) x 1 false false).im-(1-x^2)/2|≤1/(2:ℝ)^s) := by
  obtain ⟨R,hR,hall⟩ := rhw_fixed_source_certificate 1 2 1 signedWords (by decide) signed_bound
  refine ⟨R,hR,fun s => ?_⟩
  have h := hall s
  dsimp only at h ⊢
  obtain ⟨_h1,_h2,_h3,_h4,_h5,_h6,_h7,h8,h9⟩ := h
  refine ⟨fun j => ⟨(h8 j).2.1,(h8 j).2.2.1⟩,fun x hx hx1 => ?_⟩
  have hh := h9 x hx hx1
  exact ⟨hh.2.1,by simpa only [signed_function] using hh.2.2⟩

example (d b u s : ℕ) (w : Vector ℤ (d+1)) :
    (rhwFixedSourceRun d b u s w).angles=
      rhwFiniteAtanArray (rhwQSPBridgeTarget d (s+2)) (rhwFixedSourceRun d b u s w).words := rfl

end Qatlib.Tests.QSPRHWFixedSourceRegression
