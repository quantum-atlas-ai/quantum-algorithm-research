import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyKnownPoleSigned
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyRotationUnderfit
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyRotationSoundness
import Qatlib.Concepts.LaurentPolys.CircleComplement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon

/-! The entire old twenty-field success interface plus signed error. No
executable or reference is changed and no caller premise is added. -/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped Classical

theorem boundary_cayley_rotation_signed_certificate : ∀ (p : BoundaryCayleyInput) (s : ℕ) (r : BoundaryCayleyRotationResult),
  boundaryCayleyRotationRun p s = some r →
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
  intro p s r hr
  obtain ⟨hc,hk,hshift,hquot,hout,hcanon,hdeg,him,hpos,hdisk,hzero,hroots,hunique,
    habs,hE,hnonpole,hunit,hcontact,hroot,hres⟩ :=
    boundary_cayley_rotation_soundness_certificate p s r hr
  have hlower : ∀ z : ℂ, ‖z‖ = 1 →
      0 ≤ 1-‖(boundaryCayleyInputPolynomial p).eval z‖^2-
        ‖(boundaryCayleyArrayPolynomial r.output).eval z‖^2 := by
    rw [hout]
    apply boundary_cayley_rotation_underfit_transfer p r.contact
      (boundaryCayleyKnownPoleOutput r.rotated) s hc
    exact boundary_cayley_known_pole_underfit_certificate
      (boundaryCayleyRotateInput p r.contact) (s+2) r.rotated hk
  refine ⟨hc,hk,hshift,hquot,hout,hcanon,hdeg,him,hpos,hdisk,hzero,hroots,hunique,
    habs,hE,hnonpole,hunit,hcontact,hroot,hres,?_⟩
  intro z hz
  have hl := hlower z hz
  have ha := habs z hz
  simp only [circleResidual] at ha
  exact ⟨hl,by linarith [(abs_le.mp ha).1]⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
end
