import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWKernelSourceModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWFixedKernelLoop
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWFixedSourceEndpoint
import Qatlib.Concepts.LaurentPolys.FiniteBitCost.FiniteQSPDefs
open Qatlib.Concepts.LaurentPolys.FiniteBitCost
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.FiniteBitCost
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators Matrix.Norms.L2Operator

theorem rhw_kernel_source_value (d b u s : ℕ) (w : Vector ℤ (d+1)) :
    (rhwKernelSourceRun d b u s w).previous=rhwFixedSourceRun d b u s w := by
  simp only [rhwKernelSourceRun,rhwFixedSourceRun,Vector.map_ofFn,
    rhwKernelGuardedRun,rhw_kernel_run_value,rhwFixedGuardedRun,Function.comp_def]

theorem rhw_kernel_source_charge (d b u s : ℕ) (w : Vector ℤ (d+1)) (j : Fin (d+1)) :
    ((rhwKernelSourceRun d b u s w).kernelCharges[j.val]'(j.isLt))=
      (rhwKernelGuardedRun d j.val (rhwQSPBridgeTarget d (s+2))
        (rhwKernelSourceRun d b u s w).previous.projection.output).charge := by
  simp only [rhwKernelSourceRun,Vector.getElem_map,Vector.getElem_ofFn]

/-- G647: one original source execution consumes the charged numerical kernel. -/
theorem rhw_kernel_source_certificate : ∀ (d b u : ℕ) (w : Vector ℤ (d+1)), 0<d →
  (∀ x : ℝ,0≤x → x≤1 → |rhwEvenChebyshevFunction d (rhwFiniteChebyshevCoefficients d b w) x|≤1-1/(2:ℝ)^u) →
  let a := rhwFiniteChebyshevCoefficients d b w
  let β := rhwEvenChebyshevBeta d a
  let original := rhwFiniteChebyshevInput d b w
  ∃ R : Polynomial ℂ, strictRatioOuterSpec β R ∧ ∀ s : ℕ,
    let q := rhwQSPBridgeTarget d (s+2)
    let t := rhwHankelTarget d u q
    let r := rhwKernelSourceRun d b u s w
    let data := r.previous.projection.output
    let g := rhwDyadicGuard d q data
    r.previous=rhwFixedSourceRun d b u s w ∧
    (∀ j : Fin (d+1),
      r.kernelCharges[j.val]'(j.isLt)=(rhwKernelGuardedRun d j.val q data).charge ∧
      r.kernelCharges[j.val]'(j.isLt)≤rhwKernelLoopBound d j.val g (rhwDyadicIterations d g data) data) ∧
    r.kernelCharge=(∑ j : Fin (d+1),r.kernelCharges[j.val]) ∧
    r.kernelCharge≤∑ j : Fin (d+1),rhwKernelLoopBound d j.val g (rhwDyadicIterations d g data) data ∧
    r.previous.previous.entries.length=19 ∧
    r.previous.previous.ledger.retainedCharge≤(2:ℕ)^152*((gaussianArrayPayload original)^2+
      2^(strictFiniteRatioGrid (2*d) u t)*(paidFiniteRatioA (2*d) u t)^7) ∧
    r.previous.projection.charge≤512*(gaussianArrayPayload r.previous.data+
      (d+1)*(d+2).size+r.previous.data.precision.size+32) ∧
    (∀ j : Fin (d+1),0<(r.previous.words[j.val]'(j.isLt)).first ∧
      (r.previous.angles[j.val]'(j.isLt)).precision=q+2 ∧
      (r.previous.angles[j.val]'(j.isLt)).numerator.natAbs.size≤q+5) ∧
    (∀ x : ℝ,0≤x → x≤1 →
      rhwQSPBridgeOperator (rhwFixedSourcePhases r.previous) x d∈Matrix.unitaryGroup Bool ℂ ∧
      ‖rhwQSPBridgeOperator (rhwFixedSourcePhases r.previous) x d-
        rhwQSPBridgeOperator (rhwQSPBridgeActualPhases d β R) x d‖≤1/(2:ℝ)^s ∧
      |(rhwQSPBridgeOperator (rhwFixedSourcePhases r.previous) x d false false).im-
        rhwEvenChebyshevFunction d a x|≤1/(2:ℝ)^s) := by
  intro d b u w hd hgap
  obtain ⟨R,hR,hall⟩ := rhw_fixed_source_certificate d b u w hd hgap
  refine ⟨R,hR,?_⟩
  intro s
  let q := rhwQSPBridgeTarget d (s+2)
  let r := rhwKernelSourceRun d b u s w
  let data := r.previous.projection.output
  let g := rhwDyadicGuard d q data
  have hfees (j : Fin (d+1)) :
      r.kernelCharges[j.val]'(j.isLt)=(rhwKernelGuardedRun d j.val q data).charge ∧
      r.kernelCharges[j.val]'(j.isLt)≤rhwKernelLoopBound d j.val g (rhwDyadicIterations d g data) data := by
    have he := rhw_kernel_source_charge d b u s w j
    refine ⟨he,?_⟩
    rw [he]
    exact (rhw_kernel_guarded_certificate d j.val q data).2.1
  have hsum : r.kernelCharge≤∑ j : Fin (d+1),rhwKernelLoopBound d j.val g (rhwDyadicIterations d g data) data := by
    change (∑ j : Fin (d+1),r.kernelCharges[j.val])≤_
    exact Finset.sum_le_sum (fun j _ => (hfees j).2)
  dsimp only
  refine ⟨rhw_kernel_source_value d b u s w,hfees,rfl,hsum,?_⟩
  rw [rhw_kernel_source_value]
  have ho := hall s
  obtain ⟨_h1,_h2,_h3,_h4,h5,h6,h7,h8,h9⟩ := ho
  exact ⟨h5,h6,h7,fun j => ⟨(h8 j).2.1,(h8 j).2.2.1,(h8 j).2.2.2.1⟩,h9⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
