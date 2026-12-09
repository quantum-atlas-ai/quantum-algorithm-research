import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyGeneralEndpoint
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleySignedEndpoint
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyFiniteEndpoint
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyDyadicRepresentation
import Qatlib.Concepts.LaurentPolys.CircleComplement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon

/-! Independent full literal G1–G5 for the actual frozen integer dispatcher.
No Contracts import or type alias. Original-input totality retains D>0, the full
circle bound and an existing unit contact; actual-success soundness adds NONE of
these caller premises. The source-only reference is unscaled and precision-free.
Common roots are BOUNDARY multisets; whole-route full roots and saturated zero
are tested separately. No generic-degree/noise/bit/heap/phase/physical claim. -/
set_option autoImplicit false
noncomputable section
namespace Qatlib.Tests.QSPBoundaryCayleyGeneralRegression
open Polynomial
open QuantumAlgorithmResearch.QSPZeroMarginDeflation

theorem FULLG1 : ∀ (p : BoundaryCayleyInput) (s : ℕ) (w : BoundaryCayleyFiniteResult),
    boundaryCayleyFiniteRun p s = some w →
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
      boundaryCayleyArrayPolynomial w.output = C (t : ℂ)*boundaryCayleyComplement p w.block :=
  boundary_cayley_finite_output_scale

theorem FULLG2 : ∀ (p : BoundaryCayleyInput) (s : ℕ) (w : BoundaryCayleyFiniteResult),
    boundaryCayleyFiniteRun p s = some w → ∀ z : ℂ, ‖z‖ = 1 →
    0 ≤ 1-‖(boundaryCayleyInputPolynomial p).eval z‖^2-
      ‖(boundaryCayleyArrayPolynomial w.output).eval z‖^2 :=
  boundary_cayley_finite_underfit

-- Entire common profile AND every literal route trace, not only signed extras.
theorem FULLG3 :
    ∀ (p : BoundaryCayleyInput) (s : ℕ) (r : BoundaryCayleyGeneralResult),
      boundaryCayleyGeneralRun p s = some r →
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
        circleResidual (boundaryCayleyInputPolynomial p) W (boundaryCayleyContactPoint t.contact) = 0) :=
  boundary_cayley_general_soundness_certificate

theorem FULLG4 : ∀ p : BoundaryCayleyInput, 0 < p.denominator →
    (∀ z : ℂ, ‖z‖ = 1 → ‖(boundaryCayleyInputPolynomial p).eval z‖ ≤ 1) →
    (∃ z : ℂ, ‖z‖ = 1 ∧ ‖(boundaryCayleyInputPolynomial p).eval z‖ = 1) →
    ∀ s : ℕ, ∃ r : BoundaryCayleyGeneralResult, boundaryCayleyGeneralRun p s = some r :=
  boundary_cayley_general_complete_certificate

theorem FULLG5 :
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
        circleResidual (boundaryCayleyInputPolynomial p) W (boundaryCayleyContactPoint t.contact) = 0) :=
  boundary_cayley_general_source_endpoint


private def zeroDenInput : BoundaryCayleyInput := ⟨0,0,0,0,0,0,0⟩
private def noContactInput : BoundaryCayleyInput := ⟨0,0,0,0,0,0,1⟩
private def invalidInput : BoundaryCayleyInput := ⟨4,0,-3,0,-3,0,4⟩
private def saturatedInput : BoundaryCayleyInput := ⟨1,0,0,0,0,0,1⟩
private def poleInput : BoundaryCayleyInput := ⟨1,0,1,0,0,0,2⟩
private def polePacket : BoundaryCayleyTailPacket := ⟨2,4,0,4⟩
private def twoArray : GaussianDyadicArray 2 := ⟨3,#v[(3,4),(0,0),(3,0)]⟩
private def twoInput : BoundaryCayleyInput := ⟨3,4,0,0,3,0,8⟩
private def twoBlock : BoundaryCayleyBlock := ⟨1152,4608,-1152⟩
private def fourthInput : BoundaryCayleyInput := ⟨3,0,-6,0,-1,0,8⟩
private def fourthBlock : BoundaryCayleyBlock := ⟨18432,0,0⟩
private def e5Array : GaussianDyadicArray 2 := ⟨3,#v[(3,4),(3,0),(0,0)]⟩
private def e5Input : BoundaryCayleyInput := ⟨3,4,3,0,0,0,8⟩
private def e5Contact : BoundaryCayleyContactResult := ⟨[1200,600],-2,3,4,5⟩

theorem zero_den_rejected (s : ℕ) : boundaryCayleyGeneralRun zeroDenInput s = none := by
  have hc : (boundaryCayleyDefect zeroDenInput).c4 = 0 := by decide +kernel
  have hs : ¬boundaryCayleySaturatedTest zeroDenInput := by decide +kernel
  have hw : boundaryCayleyPoleRecognize zeroDenInput = none := by decide +kernel
  have ht : boundaryCayleyTailRecognize zeroDenInput = none := by decide +kernel
  simp only [boundaryCayleyGeneralRun,ite_eq_left hc,boundaryCayleyKnownPoleRun,ite_eq_right hs,
    boundaryCayleyPoleFiniteRun,hw,boundaryCayleyTailRun,ht,Option.map_none]

theorem no_contact_rejected (s : ℕ) : boundaryCayleyGeneralRun noContactInput s = none := by
  have hc : (boundaryCayleyDefect noContactInput).c4 ≠ 0 := by decide +kernel
  have hw : boundaryCayleyRecognize noContactInput = none := by decide +kernel
  have ht : boundaryCayleyContactRun noContactInput = none := by decide +kernel
  simp only [boundaryCayleyGeneralRun,ite_eq_right hc,hw,boundaryCayleyRotationRun,ht,Option.map_none]

theorem no_contact_not_promised : ¬ (∃ z : ℂ, ‖z‖ = 1 ∧
    ‖(boundaryCayleyInputPolynomial noContactInput).eval z‖ = 1) := by
  rintro ⟨z,_,hz⟩
  norm_num [noContactInput,boundaryCayleyInputPolynomial] at hz

theorem invalid_actual_rejected : boundaryCayleyGeneralRun invalidInput 0 = none := by decide +kernel

theorem saturated_known_zero (s : ℕ) : boundaryCayleyGeneralRun saturatedInput s =
    some (.known (.zero boundaryCayleyZeroArray)) := by
  have hc : (boundaryCayleyDefect saturatedInput).c4 = 0 := by decide +kernel
  have hs : boundaryCayleySaturatedTest saturatedInput := by decide +kernel
  simp only [boundaryCayleyGeneralRun,ite_eq_left hc,boundaryCayleyKnownPoleRun,ite_eq_left hs,Option.map_some]

theorem saturated_reference_zero : boundaryCayleyGeneralReference saturatedInput = 0 := by
  have hc : (boundaryCayleyDefect saturatedInput).c4 = 0 := by decide +kernel
  have hs : boundaryCayleySaturatedTest saturatedInput := by decide +kernel
  simp only [boundaryCayleyGeneralReference,ite_eq_left hc,boundaryCayleyKnownPoleReference,ite_eq_left hs]

theorem saturated_array_zero : boundaryCayleyArrayPolynomial
    (boundaryCayleyGeneralOutput (.known (.zero boundaryCayleyZeroArray))) = 0 :=
  boundary_cayley_zero_array_polynomial

theorem pole_known_tail (s : ℕ) : boundaryCayleyGeneralRun poleInput s =
    some (.known (.tail (boundaryCayleyTailBuild polePacket s))) := by
  have hc : (boundaryCayleyDefect poleInput).c4 = 0 := by decide +kernel
  have hs : ¬boundaryCayleySaturatedTest poleInput := by decide +kernel
  have hw : boundaryCayleyPoleRecognize poleInput = none := by decide +kernel
  have ht : boundaryCayleyTailRecognize poleInput = some polePacket := by decide +kernel
  simp only [boundaryCayleyGeneralRun,ite_eq_left hc,boundaryCayleyKnownPoleRun,ite_eq_right hs,
    boundaryCayleyPoleFiniteRun,hw,boundaryCayleyTailRun,ht,Option.map_some]

theorem two_original_dyadic : boundaryCayleyFromDyadic twoArray = twoInput := by decide +kernel

theorem two_whole_all_targets (s : ℕ) : boundaryCayleyGeneralRun twoInput s =
    some (.whole (boundaryCayleyFiniteBuild twoInput twoBlock s)) := by
  have hc : (boundaryCayleyDefect twoInput).c4 ≠ 0 := by decide +kernel
  have hw : boundaryCayleyRecognize twoInput = some twoBlock := by decide +kernel
  simp only [boundaryCayleyGeneralRun,ite_eq_right hc,hw]

theorem two_reference_unscaled : boundaryCayleyGeneralReference twoInput =
    boundaryCayleyComplement twoInput twoBlock := by
  have hc : (boundaryCayleyDefect twoInput).c4 ≠ 0 := by decide +kernel
  have hw : boundaryCayleyRecognize twoInput = some twoBlock := by decide +kernel
  simp only [boundaryCayleyGeneralReference,ite_eq_right hc,hw]

theorem two_gcd_degree : (boundaryCayleySourceGCD twoInput).natDegree = 2 := by
  have hg : boundaryCayleyRatEuclidRun (boundaryCayleyRatSource twoInput)
      (boundaryCayleyRatDerivativeSource twoInput) = some [60,-240,-60] := by decide +kernel
  rw [← boundary_cayley_linear_source_gcd_degree twoInput _ hg]
  exact Polynomial.natDegree_eq_of_degree_eq_some
    (boundary_cayley_rat_normalized_degree _ (by decide +kernel) (by decide +kernel))

theorem fourth_whole_all_targets (s : ℕ) : boundaryCayleyGeneralRun fourthInput s =
    some (.whole (boundaryCayleyFiniteBuild fourthInput fourthBlock s)) := by
  have hc : (boundaryCayleyDefect fourthInput).c4 ≠ 0 := by decide +kernel
  have hw : boundaryCayleyRecognize fourthInput = some fourthBlock := by decide +kernel
  simp only [boundaryCayleyGeneralRun,ite_eq_right hc,hw]

theorem fourth_gcd_degree : (boundaryCayleySourceGCD fourthInput).natDegree = 3 := by
  have hg : boundaryCayleyRatEuclidRun (boundaryCayleyRatSource fourthInput)
      (boundaryCayleyRatDerivativeSource fourthInput) = some [0,0,0,192] := by decide +kernel
  rw [← boundary_cayley_linear_source_gcd_degree fourthInput _ hg]
  exact Polynomial.natDegree_eq_of_degree_eq_some
    (boundary_cayley_rat_normalized_degree _ (by decide +kernel) (by decide +kernel))

theorem e5_original_dyadic : boundaryCayleyFromDyadic e5Array = e5Input := by decide +kernel

theorem e5_actual_rotation_isSome : (boundaryCayleyRotationRun e5Input 0).isSome = true := by decide +kernel
private def e5Payload : BoundaryCayleyRotationResult :=
  (boundaryCayleyRotationRun e5Input 0).get (by exact e5_actual_rotation_isSome)

theorem e5_linear_actual : boundaryCayleyGeneralRun e5Input 0 = some (.linear e5Payload) := by
  have hc : (boundaryCayleyDefect e5Input).c4 ≠ 0 := by decide +kernel
  have hw : boundaryCayleyRecognize e5Input = none := by decide +kernel
  have hr : boundaryCayleyRotationRun e5Input 0 = some e5Payload := (Option.some_get _).symm
  simp only [boundaryCayleyGeneralRun,ite_eq_right hc,hw,hr,Option.map_some]

theorem e5_reference_unscaled : boundaryCayleyGeneralReference e5Input = boundaryCayleyRotationReference e5Input := by
  have hc : (boundaryCayleyDefect e5Input).c4 ≠ 0 := by decide +kernel
  have hw : boundaryCayleyRecognize e5Input = none := by decide +kernel
  simp only [boundaryCayleyGeneralReference,ite_eq_right hc,hw]

theorem e5_gamma_strict : e5Payload.contact = e5Contact ∧
    boundaryCayleyRotationGamma e5Payload.contact 0 = 1000/1024 ∧
    boundaryCayleyRotationGamma e5Payload.contact 0 < 1 := by
  have hc : e5Payload.contact = e5Contact := by decide +kernel
  rw [hc]
  have hk : boundaryCayleyRotationShift e5Contact 0 = 10 := by decide +kernel
  have hh : boundaryCayleyRotationQuotient e5Contact 0 = 40 := by decide +kernel
  rw [boundaryCayleyRotationGamma,hk,hh]
  norm_num [e5Contact]


-- Independent producer-first assembly retains EVERY common and route field.
theorem FULL_ACTUAL_PRODUCER_CONSUMER :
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
  obtain ⟨r,hr⟩ := FULLG4 p hD hb hc s
  exact ⟨r,hr,FULLG3 p s r hr⟩

-- The known zero route has empty roots but vanishes everywhere: do not infer a unit zero locus.
theorem saturated_roots_not_zero_locus :
    (boundaryCayleyArrayPolynomial (boundaryCayleyGeneralOutput (.known (.zero boundaryCayleyZeroArray)))).roots = 0 ∧
    (boundaryCayleyArrayPolynomial (boundaryCayleyGeneralOutput (.known (.zero boundaryCayleyZeroArray)))).eval 2 = 0 ∧
    ‖(2:ℂ)‖ ≠ 1 := by
  rw [saturated_array_zero]
  norm_num

-- Only the whole route is entitled to the FULL roots equality.
theorem two_whole_full_roots (s : ℕ) :
    (boundaryCayleyArrayPolynomial (boundaryCayleyFiniteBuild twoInput twoBlock s).output).roots =
      (boundaryCayleyGeneralReference twoInput).roots := by
  obtain ⟨_,_,_,_,_,_,_,_,_,hr⟩ := FULLG3 twoInput s
    (.whole (boundaryCayleyFiniteBuild twoInput twoBlock s)) (two_whole_all_targets s)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hroots,_⟩ := hr
  exact hroots

theorem fourth_whole_full_roots (s : ℕ) :
    (boundaryCayleyArrayPolynomial (boundaryCayleyFiniteBuild fourthInput fourthBlock s).output).roots =
      (boundaryCayleyGeneralReference fourthInput).roots := by
  obtain ⟨_,_,_,_,_,_,_,_,_,hr⟩ := FULLG3 fourthInput s
    (.whole (boundaryCayleyFiniteBuild fourthInput fourthBlock s)) (fourth_whole_all_targets s)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hroots,_⟩ := hr
  exact hroots

theorem two_whole_actual_scale (s : ℕ) : ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
    boundaryCayleyArrayPolynomial (boundaryCayleyFiniteBuild twoInput twoBlock s).output =
      C (t:ℂ)*boundaryCayleyComplement twoInput twoBlock := by
  have hr : boundaryCayleyFiniteRun twoInput s = some (boundaryCayleyFiniteBuild twoInput twoBlock s) := by
    have hw : boundaryCayleyRecognize twoInput = some twoBlock := by decide +kernel
    simp only [boundaryCayleyFiniteRun,hw]
  exact FULLG1 twoInput s _ hr

theorem two_whole_actual_underfit (s : ℕ) (z : ℂ) (hz : ‖z‖ = 1) :
    0 ≤ 1-‖(boundaryCayleyInputPolynomial twoInput).eval z‖^2-
      ‖(boundaryCayleyArrayPolynomial (boundaryCayleyFiniteBuild twoInput twoBlock s).output).eval z‖^2 := by
  have hr : boundaryCayleyFiniteRun twoInput s = some (boundaryCayleyFiniteBuild twoInput twoBlock s) := by
    have hw : boundaryCayleyRecognize twoInput = some twoBlock := by decide +kernel
    simp only [boundaryCayleyFiniteRun,hw]
  exact FULLG2 twoInput s _ hr z hz

-- The linear route is asserted only with the full FILTERED boundary profile.
theorem e5_actual_signed_and_boundary :
    (boundaryCayleyArrayPolynomial e5Payload.output).roots.filter (fun z => ‖z‖ = 1) =
      (boundaryCayleyGeneralReference e5Input).roots.filter (fun z => ‖z‖ = 1) ∧
    (∀ z : ℂ, ‖z‖ = 1 →
      0 ≤ 1-‖(boundaryCayleyInputPolynomial e5Input).eval z‖^2-
        ‖(boundaryCayleyArrayPolynomial e5Payload.output).eval z‖^2 ∧
      1-‖(boundaryCayleyInputPolynomial e5Input).eval z‖^2-
        ‖(boundaryCayleyArrayPolynomial e5Payload.output).eval z‖^2 ≤ 1/(2:ℝ)^0) := by
  obtain ⟨_,_,_,_,hroots,_,_,hsigned,_,_⟩ :=
    FULLG3 e5Input 0 (.linear e5Payload) e5_linear_actual
  exact ⟨hroots,hsigned⟩

theorem e5_original_bound (z : ℂ) (hz : ‖z‖ = 1) :
    ‖(boundaryCayleyInputPolynomial e5Input).eval z‖ ≤ 1 := by
  have he : (boundaryCayleyInputPolynomial e5Input).eval z = (8:ℂ)⁻¹*((3+4*Complex.I)+3*z) := by
    simp [e5Input,boundaryCayleyInputPolynomial]
  have hn : ‖(3+4*Complex.I:ℂ)‖ = 5 := by
    rw [Complex.norm_def]
    norm_num [Complex.normSq_apply]
  rw [he,norm_mul]
  have ht := norm_add_le (3+4*Complex.I:ℂ) (3*z)
  rw [hn,norm_mul,hz] at ht
  norm_num at ht ⊢
  linarith

theorem e5_original_contact : ∃ z : ℂ, ‖z‖ = 1 ∧
    ‖(boundaryCayleyInputPolynomial e5Input).eval z‖ = 1 := by
  have hr : boundaryCayleyContactRun e5Input = some e5Contact := by decide +kernel
  obtain ⟨_,_,_,_,_,_,hu,hp⟩ := boundary_cayley_rat_contact_soundness_certificate e5Input e5Contact hr
  exact ⟨_,hu,hp⟩

-- This executes the general producer at every target using ORIGINAL input promises,
-- not a SourceGCD-degree-one assumption or a supplied previous successful result.
theorem e5_original_all_targets : ∀ s : ℕ, ∃ r : BoundaryCayleyGeneralResult,
    boundaryCayleyGeneralRun e5Input s = some r :=
  FULLG4 e5Input (by decide +kernel) e5_original_bound e5_original_contact


run_cmd do
  for target in #[
      ``boundary_cayley_finite_output_scale,
      ``boundary_cayley_finite_underfit,
      ``boundary_cayley_general_soundness_certificate,
      ``boundary_cayley_general_complete_certificate,
      ``boundary_cayley_general_source_endpoint,
      ``FULLG1,
      ``FULLG2,
      ``FULLG3,
      ``FULLG4,
      ``FULLG5,
      ``zero_den_rejected,
      ``no_contact_rejected,
      ``no_contact_not_promised,
      ``invalid_actual_rejected,
      ``saturated_known_zero,
      ``saturated_reference_zero,
      ``saturated_array_zero,
      ``pole_known_tail,
      ``two_original_dyadic,
      ``two_whole_all_targets,
      ``two_reference_unscaled,
      ``two_gcd_degree,
      ``fourth_whole_all_targets,
      ``fourth_gcd_degree,
      ``e5_original_dyadic,
      ``e5_actual_rotation_isSome,
      ``e5_linear_actual,
      ``e5_reference_unscaled,
      ``e5_gamma_strict,
      ``FULL_ACTUAL_PRODUCER_CONSUMER,
      ``saturated_roots_not_zero_locus,
      ``two_whole_full_roots,
      ``fourth_whole_full_roots,
      ``two_whole_actual_scale,
      ``two_whole_actual_underfit,
      ``e5_actual_signed_and_boundary,
      ``e5_original_bound,
      ``e5_original_contact,
      ``e5_original_all_targets] do
    for axiomName in (← Lean.collectAxioms target) do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "unexpected axiom {axiomName} in {target}"

end Qatlib.Tests.QSPBoundaryCayleyGeneralRegression
end
