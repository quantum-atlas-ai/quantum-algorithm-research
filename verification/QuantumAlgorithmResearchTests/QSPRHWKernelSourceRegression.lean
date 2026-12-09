import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RHWKernelSourceEndpoint
import Qatlib.Concepts.LaurentPolys.FiniteBitCost.FiniteQSPDefs
open Qatlib.Concepts.LaurentPolys.FiniteBitCost
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.FiniteBitCost
set_option autoImplicit false
namespace Qatlib.Tests.QSPRHWKernelSourceRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators Matrix.Norms.L2Operator

example : ∀ (d b u : ℕ) (w : Vector ℤ (d+1)), 0<d →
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
        rhwEvenChebyshevFunction d a x|≤1/(2:ℝ)^s) := rhw_kernel_source_certificate
#print axioms rhw_kernel_source_certificate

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


-- One original factor, all tolerances, actual charged execution and its finite response.
example : ∃ R : Polynomial ℂ,
  strictRatioOuterSpec (rhwEvenChebyshevBeta 1 (rhwFiniteChebyshevCoefficients 1 2 signedWords)) R ∧
  ∀ s : ℕ,
    let out := rhwKernelSourceRun 1 2 1 s signedWords
    let data := out.previous.projection.output
    let q := rhwQSPBridgeTarget 1 (s+2)
    let g := rhwDyadicGuard 1 q data
    out.kernelCharge≤∑ j : Fin 2,rhwKernelLoopBound 1 j.val g (rhwDyadicIterations 1 g data) data ∧
    out.previous.previous.entries.length=19 ∧
    (∀ j : Fin 2,0<(out.previous.words[j.val]'(j.isLt)).first ∧
      (out.previous.angles[j.val]'(j.isLt)).precision=q+2) ∧
    (∀ x : ℝ,0≤x → x≤1 →
      ‖rhwQSPBridgeOperator (rhwFixedSourcePhases out.previous) x 1-
        rhwQSPBridgeOperator (rhwQSPBridgeActualPhases 1
          (rhwEvenChebyshevBeta 1 (rhwFiniteChebyshevCoefficients 1 2 signedWords)) R) x 1‖≤1/(2:ℝ)^s ∧
      |(rhwQSPBridgeOperator (rhwFixedSourcePhases out.previous) x 1 false false).im-(1-x^2)/2|≤1/(2:ℝ)^s) := by
  obtain ⟨R,hR,hall⟩ := rhw_kernel_source_certificate 1 2 1 signedWords (by decide) signed_bound
  refine ⟨R,hR,fun s => ?_⟩
  have h := hall s
  dsimp only at h ⊢
  obtain ⟨_eq,_fees,_sum,hcost,hentries,_old,_proj,hwords,hresponse⟩ := h
  refine ⟨hcost,hentries,fun j => ⟨(hwords j).1,(hwords j).2.1⟩,fun x hx hx1 => ?_⟩
  have hh := hresponse x hx hx1
  exact ⟨hh.2.1,by simpa only [signed_function] using hh.2.2⟩

-- Erasure preserves the entire previous record even outside the accuracy premises.
example (d b u s : ℕ) (w : Vector ℤ (d+1)) :
    (rhwKernelSourceRun d b u s w).previous=rhwFixedSourceRun d b u s w :=
  rhw_kernel_source_value d b u s w

end Qatlib.Tests.QSPRHWKernelSourceRegression
