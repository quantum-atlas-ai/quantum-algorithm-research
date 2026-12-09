import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyRotationSigned
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyRotationComplete
import Qatlib.Concepts.LaurentPolys.CircleComplement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon

/-! Actual original-source producer, retaining all twenty old fields and the
new signed lower-and-upper bound. No pre-supplied result, root, factor or gap. -/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped Classical

theorem boundary_cayley_rotation_signed_source_endpoint (p : BoundaryCayleyInput)
    (hp : boundaryCayleyLinearSourcePromise p)
    (hb : ∀ z : ℂ, ‖z‖ = 1 → ‖(boundaryCayleyInputPolynomial p).eval z‖ ≤ 1) :
    ∀ s : ℕ, ∃ r : BoundaryCayleyRotationResult, boundaryCayleyRotationRun p s = some r ∧
  let W := boundaryCayleyArrayPolynomial r.output
  boundaryCayleyContactRun p = some r.contact ∧
  boundaryCayleyKnownPoleRun (boundaryCayleyRotateInput p r.contact) (s+2) = some r.rotated ∧
  r.shift = boundaryCayleyRotationShift r.contact s ∧
  r.quotient = boundaryCayleyRotationQuotient r.contact s ∧
  r.output = boundaryCayleyClearRotate r.contact (boundaryCayleyKnownPoleOutput r.rotated) s ∧
  BoundaryCanonical (boundaryCayleyInputPolynomial p) (boundaryCayleyRotationReference p) 2 ∧
  W.natDegree ≤ 2 ∧ (W.eval 0).im = 0 ∧ 0 < (W.eval 0).re ∧
  (∀ z : ℂ, ‖z‖ < 1 → W.eval z ≠ 0) ∧
  (W = 0 ↔ boundaryCayleyRotationReference p = 0) ∧
  W.roots.filter (fun z => ‖z‖ = 1) =
    (boundaryCayleyRotationReference p).roots.filter (fun z => ‖z‖ = 1) ∧
  (∀ S : Polynomial ℂ, BoundaryCanonical (boundaryCayleyInputPolynomial p) S 2 →
    S = boundaryCayleyRotationReference p) ∧
  (∀ z : ℂ, ‖z‖ = 1 → circleResidual (boundaryCayleyInputPolynomial p) W z ≤ 1/(2:ℝ)^s) ∧
  0 < r.contact.etaDen ∧ boundaryCayleyContactPoint r.contact ≠ 1 ∧
  ‖boundaryCayleyContactPoint r.contact‖ = 1 ∧
  ‖(boundaryCayleyInputPolynomial p).eval (boundaryCayleyContactPoint r.contact)‖ = 1 ∧
  W.eval (boundaryCayleyContactPoint r.contact) = 0 ∧
  circleResidual (boundaryCayleyInputPolynomial p) W (boundaryCayleyContactPoint r.contact) = 0 ∧
  (∀ z : ℂ, ‖z‖ = 1 →
    0 ≤ 1-‖(boundaryCayleyInputPolynomial p).eval z‖^2-‖W.eval z‖^2 ∧
    1-‖(boundaryCayleyInputPolynomial p).eval z‖^2-‖W.eval z‖^2 ≤ 1/(2:ℝ)^s) := by
  intro s
  obtain ⟨r,hr⟩ := boundary_cayley_rotation_complete_certificate p hp hb s
  exact ⟨r,hr,boundary_cayley_rotation_signed_certificate p s r hr⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
end
