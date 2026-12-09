import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWPlannedSourceValue
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWClosedSourceEndpoint
import Qatlib.Concepts.LaurentPolys.FiniteBitCost.FiniteQSPDefs
open Qatlib.Concepts.LaurentPolys.FiniteBitCost
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.FiniteBitCost
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators Matrix.Norms.L2Operator

/-- G654: one condition scan and all actual schedules preserve the strict-source record. -/
theorem rhw_planned_source_certificate : ∀ (d b u : ℕ) (w : Vector ℤ (d+1)),0<d →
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
        rhwEvenChebyshevFunction d (rhwFiniteChebyshevCoefficients d b w) x|≤1/(2:ℝ)^s) := by
  intro d b u w hd hgap
  obtain ⟨R,hR,hall⟩ := rhw_kernel_source_certificate d b u w hd hgap
  refine ⟨R,hR,?_⟩
  intro s
  have hp := rhw_planned_source_parameter_charge d b u s w
  have hk := rhw_planned_source_kernel_charge d b u s w
  dsimp only
  refine ⟨rhw_planned_source_value d b u s w,rhw_planned_source_condition d b u s w,
    fun j => rhw_planned_source_schedule d b u s w j,rfl,hp,Nat.add_le_add hp hk,?_⟩
  rw [rhw_planned_source_value]
  obtain ⟨_h1,_h2,_h3,_h4,_h5,_h6,_h7,hwords,hresponse⟩ := hall s
  exact ⟨hwords,hresponse⟩

/-- G655: the shared-parameter execution retains the ORIGINAL closed-bound observable. -/
theorem rhw_planned_closed_certificate : ∀ (d b : ℕ) (w : Vector ℤ (d+1)),0<d →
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
        rhwEvenChebyshevFunction d (rhwFiniteChebyshevCoefficients d b w) x|≤1/(2:ℝ)^s) := by
  intro d b w hd hgap s
  have h := rhw_planned_closed_resources d b s w
  dsimp only
  refine ⟨rhw_planned_closed_value d b s w,h.1,h.2.1,h.2.2.1,h.2.2.2,?_⟩
  rw [rhw_planned_closed_value]
  exact rhw_closed_source_response_certificate d b w hd hgap s

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
