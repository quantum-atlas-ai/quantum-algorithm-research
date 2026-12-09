import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWPlannedSourceEndpoint
import Qatlib.Concepts.LaurentPolys.FiniteBitCost.FiniteQSPDefs
open Qatlib.Concepts.LaurentPolys.FiniteBitCost
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.FiniteBitCost
set_option autoImplicit false
namespace Qatlib.Tests.QSPRHWPlannedSourceRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators Matrix.Norms.L2Operator

-- Independent complete literal for G654; no contract import or weakened alias.
example : ∀ (d b u : ℕ) (w : Vector ℤ (d+1)),0<d →
  (∀ x : ℝ,0≤x → x≤1 → |rhwEvenChebyshevFunction d (rhwFiniteChebyshevCoefficients d b w) x|≤1-1/(2:ℝ)^u) →
  let β := rhwEvenChebyshevBeta d (rhwFiniteChebyshevCoefficients d b w)
  ∃ R : Polynomial ℂ,strictRatioOuterSpec β R ∧ ∀ s : ℕ,
    let r := rhwPlannedSourceRun d b u s w
    let q := rhwQSPBridgeTarget d (s+2)
    let data := r.previous.previous.projection.output
    let g := rhwDyadicGuard d q data
    r.previous=rhwKernelSourceRun d b u s w ∧
    r.condition=rhwParameterCondition d data ∧
    (∀ j : Fin (d+1),r.scheduleCharges[j.val]'(j.isLt)=
      (rhwParameterSchedule d j.val q r.condition.value).charge) ∧
    r.parameterCharge=r.condition.charge+(∑ j : Fin (d+1),r.scheduleCharges[j.val]) ∧
    r.parameterCharge≤rhwParameterSourceBudget d q data ∧
    r.parameterCharge+r.previous.kernelCharge≤rhwParameterSourceBudget d q data+
      ∑ j : Fin (d+1),rhwKernelLoopBound d j.val g (rhwDyadicIterations d g data) data ∧
    (∀ j : Fin (d+1),0<(r.previous.previous.words[j.val]'(j.isLt)).first ∧
      (r.previous.previous.angles[j.val]'(j.isLt)).precision=q+2 ∧
      (r.previous.previous.angles[j.val]'(j.isLt)).numerator.natAbs.size≤q+5) ∧
    (∀ x : ℝ,0≤x → x≤1 →
      rhwQSPBridgeOperator (rhwFixedSourcePhases r.previous.previous) x d∈Matrix.unitaryGroup Bool ℂ ∧
      ‖rhwQSPBridgeOperator (rhwFixedSourcePhases r.previous.previous) x d-
        rhwQSPBridgeOperator (rhwQSPBridgeActualPhases d β R) x d‖≤1/(2:ℝ)^s ∧
      |(rhwQSPBridgeOperator (rhwFixedSourcePhases r.previous.previous) x d false false).im-
        rhwEvenChebyshevFunction d (rhwFiniteChebyshevCoefficients d b w) x|≤1/(2:ℝ)^s) := rhw_planned_source_certificate
#print axioms rhw_planned_source_certificate

-- Independent complete literal for G655; no contract import or weakened alias.
example : ∀ (d b : ℕ) (w : Vector ℤ (d+1)),0<d →
  (∀ x : ℝ,0≤x → x≤1 → |rhwEvenChebyshevFunction d (rhwFiniteChebyshevCoefficients d b w) x|≤1) →
  ∀ s : ℕ,
    let r := rhwPlannedClosedRun d b s w
    let q := rhwQSPBridgeTarget d ((s+1)+2)
    let data := r.planned.previous.previous.projection.output
    let g := rhwDyadicGuard d q data
    r.previous=rhwClosedSourceRun d b s w ∧
    r.previous.previous=r.planned.previous.previous ∧
    r.planned.condition=rhwParameterCondition d data ∧
    r.planned.parameterCharge≤rhwParameterSourceBudget d q data ∧
    r.planned.parameterCharge+r.planned.previous.kernelCharge≤rhwParameterSourceBudget d q data+
      ∑ j : Fin (d+1),rhwKernelLoopBound d j.val g (rhwDyadicIterations d g data) data ∧
    (∀ j : Fin (d+1),0<(r.previous.previous.words[j.val]'(j.isLt)).first ∧
      (r.previous.previous.angles[j.val]'(j.isLt)).precision=q+2 ∧
      (r.previous.previous.angles[j.val]'(j.isLt)).numerator.natAbs.size≤q+5) ∧
    (∀ x : ℝ,0≤x → x≤1 →
      rhwQSPBridgeOperator (rhwClosedSourcePhases r.previous) x d∈Matrix.unitaryGroup Bool ℂ ∧
      |(rhwQSPBridgeOperator (rhwClosedSourcePhases r.previous) x d false false).im-
        rhwEvenChebyshevFunction d (rhwFiniteChebyshevCoefficients d b w) x|≤1/(2:ℝ)^s) := rhw_planned_closed_certificate
#print axioms rhw_planned_closed_certificate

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

-- One original reference, all precisions, and actual shared selection fees.
example : ∃ R : Polynomial ℂ,
  strictRatioOuterSpec (rhwEvenChebyshevBeta 1 (rhwFiniteChebyshevCoefficients 1 2 signedWords)) R ∧
  ∀ s : ℕ,
    let out := rhwPlannedSourceRun 1 2 1 s signedWords
    out.parameterCharge≤rhwParameterSourceBudget 1 (rhwQSPBridgeTarget 1 (s+2))
      out.previous.previous.projection.output ∧
    (∀ x : ℝ,0≤x → x≤1 →
      ‖rhwQSPBridgeOperator (rhwFixedSourcePhases out.previous.previous) x 1-
        rhwQSPBridgeOperator (rhwQSPBridgeActualPhases 1
          (rhwEvenChebyshevBeta 1 (rhwFiniteChebyshevCoefficients 1 2 signedWords)) R) x 1‖≤1/(2:ℝ)^s ∧
      |(rhwQSPBridgeOperator (rhwFixedSourcePhases out.previous.previous) x 1 false false).im-
        (1-x^2)/2|≤1/(2:ℝ)^s) := by
  obtain ⟨R,hR,hall⟩ := rhw_planned_source_certificate 1 2 1 signedWords (by decide) signed_bound
  refine ⟨R,hR,fun s => ?_⟩
  obtain ⟨_h1,_h2,_h3,_h4,hfee,_h6,_h7,hresponse⟩ := hall s
  refine ⟨hfee,fun x hx hx1 => ?_⟩
  have h := hresponse x hx hx1
  exact ⟨h.2.1,by simpa only [signed_function] using h.2.2⟩

private def tWords : Vector ℤ 2 := #v[0,1]
private theorem t_function (x : ℝ) :
    rhwEvenChebyshevFunction 1 (rhwFiniteChebyshevCoefficients 1 0 tWords) x=2*x^2-1 := by
  norm_num [rhwEvenChebyshevFunction,rhwFiniteChebyshevCoefficients,tWords,
    Fin.sum_univ_succ,Polynomial.Chebyshev.T_two]
private theorem t_bound : ∀ x : ℝ,0≤x → x≤1 →
    |rhwEvenChebyshevFunction 1 (rhwFiniteChebyshevCoefficients 1 0 tWords) x|≤1 := by
  intro x hx hx1
  rw [t_function]
  apply abs_le.mpr
  constructor <;> nlinarith [sq_nonneg x]

-- The original nonconstant function saturates both endpoints.
example : rhwEvenChebyshevFunction 1 (rhwFiniteChebyshevCoefficients 1 0 tWords) 0= -1 ∧
    rhwEvenChebyshevFunction 1 (rhwFiniteChebyshevCoefficients 1 0 tWords) 1=1 := by
  constructor <;> rw [t_function] <;> norm_num

example (s : ℕ) :
    let out := rhwPlannedClosedRun 1 0 s tWords
    out.planned.parameterCharge≤rhwParameterSourceBudget 1 (rhwQSPBridgeTarget 1 ((s+1)+2))
      out.planned.previous.previous.projection.output ∧
    (∀ x : ℝ,0≤x → x≤1 →
      rhwQSPBridgeOperator (rhwClosedSourcePhases out.previous) x 1∈Matrix.unitaryGroup Bool ℂ ∧
      |(rhwQSPBridgeOperator (rhwClosedSourcePhases out.previous) x 1 false false).im-
        (2*x^2-1)|≤1/(2:ℝ)^s) := by
  have h := rhw_planned_closed_certificate 1 0 tWords (by decide) t_bound s
  dsimp only at h ⊢
  obtain ⟨_h1,_h2,_h3,hfee,_h5,_h6,hresponse⟩ := h
  refine ⟨hfee,fun x hx hx1 => ?_⟩
  have hu := hresponse x hx hx1
  exact ⟨hu.1,by simpa only [t_function] using hu.2⟩

end Qatlib.Tests.QSPRHWPlannedSourceRegression
