import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyGeneralSoundness
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyGeneralComplete
import Qatlib.Concepts.LaurentPolys.CircleComplement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon

/-! Actual full bounded zero-margin producer for every original degree-two input.
The original Dpos/bound/contact premises supply no gcd, root, factor or success
packet. All fixed-reference, signed, zero-alternative and route fields survive. -/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

theorem boundary_cayley_general_source_endpoint :
  ∀ p : BoundaryCayleyInput, 0 < p.denominator →
    (∀ z : ℂ, ‖z‖ = 1 → ‖(boundaryCayleyInputPolynomial p).eval z‖ ≤ 1) →
    (∃ z : ℂ, ‖z‖ = 1 ∧ ‖(boundaryCayleyInputPolynomial p).eval z‖ = 1) →
    ∀ s : ℕ, ∃ r : BoundaryCayleyGeneralResult, boundaryCayleyGeneralRun p s = some r ∧
    let W := boundaryCayleyArrayPolynomial (boundaryCayleyGeneralOutput r)
    BoundaryCanonical (boundaryCayleyInputPolynomial p) (boundaryCayleyGeneralReference p) 2 ∧
    W.natDegree ≤ 2 ∧
    (W = 0 ∨ (W.eval 0).im = 0 ∧ 0 < (W.eval 0).re ∧
      (∀ z : ℂ, ‖z‖ < 1 → W.eval z ≠ 0)) ∧
    (W = 0 ↔ boundaryCayleyGeneralReference p = 0) ∧
    W.roots.filter (fun z => ‖z‖ = 1) =
      (boundaryCayleyGeneralReference p).roots.filter (fun z => ‖z‖ = 1) ∧
    (∀ S : Polynomial ℂ, BoundaryCanonical (boundaryCayleyInputPolynomial p) S 2 →
      S = boundaryCayleyGeneralReference p) ∧
    (∀ z : ℂ, ‖z‖ = 1 → circleResidual (boundaryCayleyInputPolynomial p) W z ≤ 1/(2:ℝ)^s) ∧
    (∀ z : ℂ, ‖z‖ = 1 →
      0 ≤ 1-‖(boundaryCayleyInputPolynomial p).eval z‖^2-‖W.eval z‖^2 ∧
      1-‖(boundaryCayleyInputPolynomial p).eval z‖^2-‖W.eval z‖^2 ≤ 1/(2:ℝ)^s) ∧
    (W = 0 ↔ ∀ z : ℂ, ‖z‖ = 1 → ‖(boundaryCayleyInputPolynomial p).eval z‖ = 1) ∧
    (match r with
    | .known k =>
      (boundaryCayleyDefect p).c4 = 0 ∧
      boundaryCayleyKnownPoleRun p s = some k ∧
      boundaryCayleyGeneralReference p = boundaryCayleyKnownPoleReference p ∧
      ((boundaryCayleySaturatedTest p ∧ k = .zero boundaryCayleyZeroArray) ∨
       (¬boundaryCayleySaturatedTest p ∧ ∃ w : BoundaryCayleyPoleFiniteResult,
         boundaryCayleyPoleFiniteRun p s = some w ∧ k = .whole w) ∨
       (¬boundaryCayleySaturatedTest p ∧ boundaryCayleyPoleFiniteRun p s = none ∧
         ∃ t : BoundaryCayleyTailResult, boundaryCayleyTailRun p s = some t ∧ k = .tail t)) ∧
      W.eval 1 = 0 ∧ circleResidual (boundaryCayleyInputPolynomial p) W 1 = 0
    | .whole w =>
      (boundaryCayleyDefect p).c4 ≠ 0 ∧
      boundaryCayleyRecognize p = some w.block ∧
      boundaryCayleyFiniteRun p s = some w ∧ w = boundaryCayleyFiniteBuild p w.block s ∧
      boundaryCayleyGeneralReference p = boundaryCayleyComplement p w.block ∧
      w.root = boundaryCayleySqrtRun (boundaryCayleySqrtNumerator p)
        (boundaryCayleySqrtDenominator p w.block) s ∧
      w.output.precision = s+(boundaryCayleySqrtDenominator p w.block).size+4 ∧
      0 < w.root.word ∧ (W.eval 0).im = 0 ∧ 0 < (W.eval 0).re ∧
      (∀ z : ℂ, ‖z‖ < 1 → W.eval z ≠ 0) ∧
      W.roots = (boundaryCayleyReverse w.block).roots ∧
      W.roots = (boundaryCayleyGeneralReference p).roots ∧
      (∀ z : ℂ, W.eval z = 0 → ‖z‖ = 1)
    | .linear t =>
      (boundaryCayleyDefect p).c4 ≠ 0 ∧ boundaryCayleyRecognize p = none ∧
      boundaryCayleyRotationRun p s = some t ∧
      boundaryCayleyGeneralReference p = boundaryCayleyRotationReference p ∧
      boundaryCayleyContactRun p = some t.contact ∧
      boundaryCayleyKnownPoleRun (boundaryCayleyRotateInput p t.contact) (s+2) = some t.rotated ∧
      t.shift = boundaryCayleyRotationShift t.contact s ∧
      t.quotient = boundaryCayleyRotationQuotient t.contact s ∧
      t.output = boundaryCayleyClearRotate t.contact (boundaryCayleyKnownPoleOutput t.rotated) s ∧
      (W.eval 0).im = 0 ∧ 0 < (W.eval 0).re ∧
      (∀ z : ℂ, ‖z‖ < 1 → W.eval z ≠ 0) ∧
      0 < t.contact.etaDen ∧ boundaryCayleyContactPoint t.contact ≠ 1 ∧
      ‖boundaryCayleyContactPoint t.contact‖ = 1 ∧
      ‖(boundaryCayleyInputPolynomial p).eval (boundaryCayleyContactPoint t.contact)‖ = 1 ∧
      W.eval (boundaryCayleyContactPoint t.contact) = 0 ∧
      circleResidual (boundaryCayleyInputPolynomial p) W (boundaryCayleyContactPoint t.contact) = 0) := by
  intro p hD hb hc s
  obtain ⟨r,hr⟩ := boundary_cayley_general_complete_certificate p hD hb hc s
  exact ⟨r,hr,boundary_cayley_general_soundness_certificate p s r hr⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
end
