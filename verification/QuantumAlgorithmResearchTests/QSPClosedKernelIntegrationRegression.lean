import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWKernelSourceEndpoint
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWClosedSourceEndpoint
import Qatlib.Concepts.LaurentPolys.FiniteBitCost.FiniteQSPDefs
open Qatlib.Concepts.LaurentPolys.FiniteBitCost
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.FiniteBitCost
set_option autoImplicit false
namespace Qatlib.Tests.QSPClosedKernelIntegrationRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators Matrix.Norms.L2Operator

-- The alternate charged execution on the ACTUAL scaled words preserves the
-- complete old source record, not only an arbitrarily chosen comparison angle.
private theorem same_scaled_record (d b s : ℕ) (w : Vector ℤ (d+1)) :
    (rhwKernelSourceRun d (b+(s+1)) (s+1) (s+1) (rhwClosedScaleWords (s+1) w)).previous=
      (rhwClosedSourceRun d b s w).previous := by
  rw [rhw_kernel_source_value]
  rfl

-- Joint consumer only: no full source fee, setup/atan/host or original fixed
-- reference is smuggled into the inherited iteration-kernel bound.
example (d b : ℕ) (w : Vector ℤ (d+1)) (hd : 0 < d)
    (h : ∀ x : ℝ,0 ≤ x → x ≤ 1 → |rhwEvenChebyshevFunction d (rhwFiniteChebyshevCoefficients d b w) x| ≤ 1) :
    ∀ s : ℕ,
      let v := s+1
      let q := rhwQSPBridgeTarget d (v+2)
      let r := rhwKernelSourceRun d (b+v) v v (rhwClosedScaleWords v w)
      let data := r.previous.projection.output
      let g := rhwDyadicGuard d q data
      r.kernelCharge ≤ ∑ j : Fin (d+1),rhwKernelLoopBound d j.val g (rhwDyadicIterations d g data) data ∧
      (∀ x : ℝ,0 ≤ x → x ≤ 1 →
        rhwQSPBridgeOperator (rhwFixedSourcePhases r.previous) x d∈Matrix.unitaryGroup Bool ℂ ∧
        |(rhwQSPBridgeOperator (rhwFixedSourcePhases r.previous) x d false false).im-
          rhwEvenChebyshevFunction d (rhwFiniteChebyshevCoefficients d b w) x| ≤ 1/(2:ℝ)^s) := by
  intro s
  dsimp only
  generalize hv : s+1=v
  have hg := rhw_closed_input_gap_certificate d b v w h
  obtain ⟨_R,_hR,hall⟩ := rhw_kernel_source_certificate d (b+v) v (rhwClosedScaleWords v w) hd
    (fun x hx hx1 => (hg x hx hx1).1)
  obtain ⟨_eq,_fees,_sum,hcost,_entries,_old,_proj,_words,hresponse⟩ := hall v
  refine ⟨hcost,?_⟩
  intro x hx hx1
  have hu := hresponse x hx hx1
  refine ⟨hu.1,?_⟩
  have hb := (hg x hx hx1).2
  have ht := abs_sub_le
    ((rhwQSPBridgeOperator (rhwFixedSourcePhases
      (rhwKernelSourceRun d (b+v) v v (rhwClosedScaleWords v w)).previous) x d false false).im)
    (rhwEvenChebyshevFunction d (rhwFiniteChebyshevCoefficients d (b+v) (rhwClosedScaleWords v w)) x)
    (rhwEvenChebyshevFunction d (rhwFiniteChebyshevCoefficients d b w) x)
  apply (ht.trans (add_le_add hu.2.2 hb)).trans_eq
  change 1/(2:ℝ)^v+1/(2:ℝ)^v=1/(2:ℝ)^s
  rw [←hv,pow_succ]
  field_simp
  ring
end Qatlib.Tests.QSPClosedKernelIntegrationRegression
