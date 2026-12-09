import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyClassification
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleySignedEndpoint
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyFiniteEndpoint
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyDyadicRepresentation
set_option backward.isDefEq.respectTransparency false
/-! Six independent literal mathematical classification interfaces. No Contracts
import/alias, no new computable selector, and no generic C05/fee/noise claim.
Original-input consumers retain D>0, the full circle bound AND an actual contact.
Existing recognized old backends are used only inside a mathematical disjunction. -/
set_option autoImplicit false
noncomputable section
namespace Qatlib.Tests.QSPBoundaryCayleyClassificationRegression
open Polynomial
open QuantumAlgorithmResearch.QSPZeroMarginDeflation

-- The complete explicit quotient, including derivative zero and positivity at r.
theorem FULLG1 : ∀ (A B C D E r : ℝ),
    let F : Polynomial ℝ := Polynomial.C E + Polynomial.C D*X + Polynomial.C C*X^2 +
      Polynomial.C B*X^3 + Polynomial.C A*X^4
    let K : Polynomial ℝ := Polynomial.C (C+2*B*r+3*A*r^2) +
      Polynomial.C (B+2*A*r)*X + Polynomial.C A*X^2
    0 < A → (∀ x : ℝ, 0 ≤ F.eval x) → F.eval r = 0 →
    F.derivative.eval r = 0 ∧ F = (X-Polynomial.C r)^2*K ∧
      (∀ x : ℝ, 0 ≤ K.eval x) :=
  boundary_cayley_quartic_factor_certificate

theorem FULLG2 : ∀ (A B C D E r : ℝ), 0 < A →
    A*r^4+B*r^3+C*r^2+D*r+E = 0 →
    4*A*r^3+3*B*r^2+2*C*r+D = 0 →
    (B+2*A*r)^2-4*A*(C+2*B*r+3*A*r^2) = 0 →
    8*A^2*D = B*(4*A*C-B^2) ∧
    64*A^3*E = (4*A*C-B^2)^2 ∧
    3*B^2-8*A*C = (B+4*A*r)^2 :=
  boundary_cayley_quartic_square_scalar_certificate

theorem FULLG3 : ∀ (F K : Polynomial ℝ) (r : ℝ),
    F = (X-Polynomial.C r)^2*K → K.eval r ≠ 0 → IsCoprime K K.derivative →
    (EuclideanDomain.gcd F F.derivative).natDegree = 1 :=
  boundary_cayley_linear_square_gcd_certificate

theorem FULLG4 : ∀ (A B C : ℝ),
    let K : Polynomial ℝ := Polynomial.C A*X^2+Polynomial.C B*X+Polynomial.C C
    0 < A → 0 < 4*A*C-B^2 →
    (∀ x : ℝ, 0 < K.eval x) ∧ IsCoprime K K.derivative :=
  boundary_cayley_strict_quadratic_certificate

theorem FULLG5 : ∀ q : BoundaryCayleyQuartic, 0 < q.c4 →
    (∀ x : ℝ, 0 ≤ (boundaryCayleyQuarticPolynomial q).eval₂ (Int.castRingHom ℝ) x) →
    (∃ x : ℝ, (boundaryCayleyQuarticPolynomial q).eval₂ (Int.castRingHom ℝ) x = 0) →
    boundaryCayleySquareTest q ∨
    (EuclideanDomain.gcd
      ((boundaryCayleyQuarticPolynomial q).map (Int.castRingHom ℚ))
      (((boundaryCayleyQuarticPolynomial q).map (Int.castRingHom ℚ)).derivative)).natDegree = 1 :=
  boundary_cayley_quartic_classification_certificate

theorem FULLG6 : ∀ p : BoundaryCayleyInput, 0 < p.denominator →
    (∀ z : ℂ, ‖z‖ = 1 → ‖(boundaryCayleyInputPolynomial p).eval z‖ ≤ 1) →
    (∃ z : ℂ, ‖z‖ = 1 ∧ ‖(boundaryCayleyInputPolynomial p).eval z‖ = 1) →
    boundaryCayleyKnownPoleAdmissible p ∨
      boundaryCayleySquareTest (boundaryCayleyDefect p) ∨ boundaryCayleyLinearSourcePromise p :=
  boundary_cayley_classification_certificate

-- A mathematical OR of existing producer theorems, NOT a computed new dispatcher.
-- In the whole branch, recognition itself yields the finite build for EVERY s.
theorem ORIGINAL_BRANCH_BACKEND_CONSUMER (p : BoundaryCayleyInput)
    (hD : 0 < p.denominator)
    (hbound : ∀ z : ℂ, ‖z‖ = 1 → ‖(boundaryCayleyInputPolynomial p).eval z‖ ≤ 1)
    (hcontact : ∃ z : ℂ, ‖z‖ = 1 ∧ ‖(boundaryCayleyInputPolynomial p).eval z‖ = 1) :
    (∀ s : ℕ, ∃ r : BoundaryCayleyKnownPoleResult, boundaryCayleyKnownPoleRun p s = some r) ∨
    (∃ b : BoundaryCayleyBlock, boundaryCayleyRecognize p = some b ∧
      ∀ s : ℕ, boundaryCayleyFiniteRun p s = some (boundaryCayleyFiniteBuild p b s)) ∨
    (∀ s : ℕ, ∃ r : BoundaryCayleyRotationResult, boundaryCayleyRotationRun p s = some r) := by
  rcases FULLG6 p hD hbound hcontact with hpole | hwhole | hlinear
  · exact Or.inl (boundary_cayley_known_pole_complete_certificate p hpole)
  · have hr : boundaryCayleyRecognize p = some (boundaryCayleyCandidate (boundaryCayleyDefect p)) := by
      simp only [boundaryCayleyRecognize,ite_eq_left hD,boundaryCayleySquare?,ite_eq_left hwhole]
    exact Or.inr (Or.inl ⟨_,hr,fun s => by simp only [boundaryCayleyFiniteRun,hr]⟩)
  · exact Or.inr (Or.inr (boundary_cayley_rotation_complete_certificate p hlinear hbound))

-- The following fixtures and helpers depend only on old immutable production APIs.
private def saturatedInput : BoundaryCayleyInput := ⟨1,0,0,0,0,0,1⟩
private def poleInput : BoundaryCayleyInput := ⟨1,0,1,0,0,0,2⟩
private def e5Input : BoundaryCayleyInput := ⟨3,4,3,0,0,0,8⟩
private def e5Contact : BoundaryCayleyContactResult := ⟨[1200,600],-2,3,4,5⟩
private def twoArray : GaussianDyadicArray 2 := ⟨3,#v[(3,4),(0,0),(3,0)]⟩
private def twoInput : BoundaryCayleyInput := ⟨3,4,0,0,3,0,8⟩
private def twoBlock : BoundaryCayleyBlock := ⟨1152,4608,-1152⟩
private def fourthInput : BoundaryCayleyInput := ⟨3,0,-6,0,-1,0,8⟩
private def fourthBlock : BoundaryCayleyBlock := ⟨18432,0,0⟩
private def noContactInput : BoundaryCayleyInput := ⟨0,0,0,0,0,0,1⟩

theorem saturated_global_zero : boundaryCayleyDefect saturatedInput = ⟨0,0,0,0,0⟩ ∧
    ∀ s : ℕ, boundaryCayleyKnownPoleRun saturatedInput s = some (.zero boundaryCayleyZeroArray) := by
  refine ⟨by decide +kernel,?_⟩
  intro s
  have hs : boundaryCayleySaturatedTest saturatedInput := by decide +kernel
  simp only [boundaryCayleyKnownPoleRun,ite_eq_left hs]

theorem saturated_bound (z : ℂ) : ‖(boundaryCayleyInputPolynomial saturatedInput).eval z‖ ≤ 1 := by
  norm_num [saturatedInput,boundaryCayleyInputPolynomial]

theorem saturated_contact : ∃ z : ℂ, ‖z‖ = 1 ∧
    ‖(boundaryCayleyInputPolynomial saturatedInput).eval z‖ = 1 := by
  refine ⟨1,by norm_num,?_⟩
  norm_num [saturatedInput,boundaryCayleyInputPolynomial]

theorem pole_bound (z : ℂ) (hz : ‖z‖ = 1) :
    ‖(boundaryCayleyInputPolynomial poleInput).eval z‖ ≤ 1 := by
  have he : (boundaryCayleyInputPolynomial poleInput).eval z = (2:ℂ)⁻¹*(1+z) := by
    simp [poleInput,boundaryCayleyInputPolynomial]
  rw [he,norm_mul]
  have ht := norm_add_le (1:ℂ) z
  rw [hz] at ht
  norm_num at ht ⊢
  linarith

theorem pole_contact : ∃ z : ℂ, ‖z‖ = 1 ∧
    ‖(boundaryCayleyInputPolynomial poleInput).eval z‖ = 1 := by
  refine ⟨1,by norm_num,?_⟩
  norm_num [poleInput,boundaryCayleyInputPolynomial]

theorem e5_actual_gcd : boundaryCayleyRatEuclidRun (boundaryCayleyRatSource e5Input)
    (boundaryCayleyRatDerivativeSource e5Input) = some [1200,600] := by decide +kernel

theorem e5_linear_promise : boundaryCayleyLinearSourcePromise e5Input := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  rw [← boundary_cayley_linear_source_gcd_degree e5Input _ e5_actual_gcd]
  exact Polynomial.natDegree_eq_of_degree_eq_some
    (boundary_cayley_rat_normalized_degree _ (by decide +kernel) (by decide +kernel))

theorem e5_bound (z : ℂ) (hz : ‖z‖ = 1) :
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

theorem e5_contact : ∃ z : ℂ, ‖z‖ = 1 ∧
    ‖(boundaryCayleyInputPolynomial e5Input).eval z‖ = 1 := by
  have hr : boundaryCayleyContactRun e5Input = some e5Contact := by decide +kernel
  obtain ⟨_,_,_,_,_,_,hu,hp⟩ := boundary_cayley_rat_contact_soundness_certificate e5Input e5Contact hr
  exact ⟨_,hu,hp⟩

theorem two_original_dyadic : boundaryCayleyFromDyadic twoArray = twoInput := by decide +kernel

theorem two_actual_source : boundaryCayleyRatSource twoInput = [12,-96,168,96,12] := by decide +kernel

theorem two_actual_gcd : boundaryCayleyRatEuclidRun (boundaryCayleyRatSource twoInput)
    (boundaryCayleyRatDerivativeSource twoInput) = some [60,-240,-60] := by decide +kernel

theorem two_gcd_degree : (boundaryCayleySourceGCD twoInput).natDegree = 2 := by
  rw [← boundary_cayley_linear_source_gcd_degree twoInput _ two_actual_gcd]
  exact Polynomial.natDegree_eq_of_degree_eq_some
    (boundary_cayley_rat_normalized_degree _ (by decide +kernel) (by decide +kernel))

theorem two_old_square_and_recognizer : boundaryCayleySquareTest (boundaryCayleyDefect twoInput) ∧
    boundaryCayleyRecognize twoInput = some twoBlock := by decide +kernel

theorem two_source_real (t : ℝ) :
    (boundaryCayleyQuarticPolynomial (boundaryCayleyDefect twoInput)).eval₂ (Int.castRingHom ℝ) t =
      12*(t^2+4*t-1)^2 := by
  norm_num [twoInput,boundaryCayleyDefect,boundaryCayleyQuarticPolynomial]
  ring

theorem fourth_actual_source : boundaryCayleyRatSource fourthInput = [0,0,0,0,48] := by decide +kernel

theorem fourth_actual_gcd : boundaryCayleyRatEuclidRun (boundaryCayleyRatSource fourthInput)
    (boundaryCayleyRatDerivativeSource fourthInput) = some [0,0,0,192] := by decide +kernel

theorem fourth_gcd_degree : (boundaryCayleySourceGCD fourthInput).natDegree = 3 := by
  rw [← boundary_cayley_linear_source_gcd_degree fourthInput _ fourth_actual_gcd]
  exact Polynomial.natDegree_eq_of_degree_eq_some
    (boundary_cayley_rat_normalized_degree _ (by decide +kernel) (by decide +kernel))

theorem fourth_old_square_and_recognizer : boundaryCayleySquareTest (boundaryCayleyDefect fourthInput) ∧
    boundaryCayleyRecognize fourthInput = some fourthBlock := by decide +kernel

theorem fourth_source_real (t : ℝ) :
    (boundaryCayleyQuarticPolynomial (boundaryCayleyDefect fourthInput)).eval₂ (Int.castRingHom ℝ) t = 48*t^4 := by
  norm_num [fourthInput,boundaryCayleyDefect,boundaryCayleyQuarticPolynomial]

theorem recognized_circle_bound (p : BoundaryCayleyInput) (b : BoundaryCayleyBlock)
    (hr : boundaryCayleyRecognize p = some b) (z : ℂ) (hz : ‖z‖ = 1) :
    ‖(boundaryCayleyInputPolynomial p).eval z‖ ≤ 1 := by
  obtain ⟨_,_,_,_,hidentity,_⟩ := boundary_cayley_complement_certificate p b hr
  have he := hidentity z hz
  nlinarith only [he,norm_nonneg ((boundaryCayleyInputPolynomial p).eval z),
    sq_nonneg ‖(boundaryCayleyComplement p b).eval z‖]

theorem source_root_is_contact (p : BoundaryCayleyInput) (hD : 0 < p.denominator) (t : ℝ)
    (ht : (boundaryCayleyQuarticPolynomial (boundaryCayleyDefect p)).eval₂ (Int.castRingHom ℝ) t = 0) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ‖(boundaryCayleyInputPolynomial p).eval z‖ = 1 := by
  refine ⟨boundaryCayleyPoint t,boundary_cayley_known_pole_point_norm t,?_⟩
  rw [boundary_cayley_original_defect p hD t] at ht
  have hs : (p.denominator:ℝ)^2*(t^2+1)^2 ≠ 0 := by positivity
  have he := (mul_eq_zero.mp ht).resolve_left hs
  nlinarith only [he,norm_nonneg ((boundaryCayleyInputPolynomial p).eval (boundaryCayleyPoint t))]

theorem two_contact : ∃ z : ℂ, ‖z‖ = 1 ∧
    ‖(boundaryCayleyInputPolynomial twoInput).eval z‖ = 1 := by
  apply source_root_is_contact twoInput (by decide +kernel) (-2+Real.sqrt 5)
  rw [two_source_real]
  have hr : (-2+Real.sqrt 5)^2+4*(-2+Real.sqrt 5)-1 = 0 := by
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
  rw [hr]
  norm_num

theorem fourth_contact : ∃ z : ℂ, ‖z‖ = 1 ∧
    ‖(boundaryCayleyInputPolynomial fourthInput).eval z‖ = 1 := by
  apply source_root_is_contact fourthInput (by decide +kernel) 0
  rw [fourth_source_real]
  norm_num

-- These old successful recognitions provide all-target finite arrays without an unknown root input.
theorem two_actual_finite_all_targets (s : ℕ) : boundaryCayleyFiniteRun twoInput s =
    some (boundaryCayleyFiniteBuild twoInput twoBlock s) := by
  simp only [boundaryCayleyFiniteRun,two_old_square_and_recognizer.2]

theorem fourth_actual_finite_all_targets (s : ℕ) : boundaryCayleyFiniteRun fourthInput s =
    some (boundaryCayleyFiniteBuild fourthInput fourthBlock s) := by
  simp only [boundaryCayleyFiniteRun,fourth_old_square_and_recognizer.2]

theorem no_contact_bound (z : ℂ) : ‖(boundaryCayleyInputPolynomial noContactInput).eval z‖ ≤ 1 := by
  norm_num [noContactInput,boundaryCayleyInputPolynomial]

theorem no_contact : ¬ (∃ z : ℂ, ‖z‖ = 1 ∧
    ‖(boundaryCayleyInputPolynomial noContactInput).eval z‖ = 1) := by
  rintro ⟨z,_,hz⟩
  norm_num [noContactInput,boundaryCayleyInputPolynomial] at hz

theorem no_contact_source_positive (t : ℝ) :
    (boundaryCayleyQuarticPolynomial (boundaryCayleyDefect noContactInput)).eval₂ (Int.castRingHom ℝ) t =
      (t^2+1)^2 ∧ 0 < (t^2+1)^2 := by
  constructor
  · norm_num [noContactInput,boundaryCayleyDefect,boundaryCayleyQuarticPolynomial]
    ring
  · positivity

theorem no_contact_square_test_rejected : ¬ boundaryCayleySquareTest (boundaryCayleyDefect noContactInput) := by
  decide +kernel

theorem no_contact_gcd_degree : (boundaryCayleySourceGCD noContactInput).natDegree = 2 := by
  have hg : boundaryCayleyRatEuclidRun (boundaryCayleyRatSource noContactInput)
      (boundaryCayleyRatDerivativeSource noContactInput) = some [1,0,1] := by decide +kernel
  rw [← boundary_cayley_linear_source_gcd_degree noContactInput _ hg]
  exact Polynomial.natDegree_eq_of_degree_eq_some
    (boundary_cayley_rat_normalized_degree _ (by decide +kernel) (by decide +kernel))

-- Dropping existsContact would make the mathematical three-class conclusion false.
theorem no_contact_all_three_false : ¬ (boundaryCayleyKnownPoleAdmissible noContactInput ∨
    boundaryCayleySquareTest (boundaryCayleyDefect noContactInput) ∨ boundaryCayleyLinearSourcePromise noContactInput) := by
  rintro (hpole | hwhole | hlinear)
  · have he := hpole.2.2
    norm_num [noContactInput,boundaryCayleyInputPolynomial] at he
  · exact no_contact_square_test_rejected hwhole
  · have hd := hlinear.2.2
    rw [no_contact_gcd_degree] at hd
    norm_num at hd

-- Direct original zero-margin applications retain the full frozen G6 conclusion.
theorem saturated_classification : boundaryCayleyKnownPoleAdmissible saturatedInput ∨
    boundaryCayleySquareTest (boundaryCayleyDefect saturatedInput) ∨ boundaryCayleyLinearSourcePromise saturatedInput :=
  FULLG6 saturatedInput (by decide +kernel) (fun z _ => saturated_bound z) saturated_contact

theorem pole_classification : boundaryCayleyKnownPoleAdmissible poleInput ∨
    boundaryCayleySquareTest (boundaryCayleyDefect poleInput) ∨ boundaryCayleyLinearSourcePromise poleInput :=
  FULLG6 poleInput (by decide +kernel) pole_bound pole_contact

theorem e5_classification : boundaryCayleyKnownPoleAdmissible e5Input ∨
    boundaryCayleySquareTest (boundaryCayleyDefect e5Input) ∨ boundaryCayleyLinearSourcePromise e5Input :=
  FULLG6 e5Input (by decide +kernel) e5_bound e5_contact

theorem two_classification : boundaryCayleyKnownPoleAdmissible twoInput ∨
    boundaryCayleySquareTest (boundaryCayleyDefect twoInput) ∨ boundaryCayleyLinearSourcePromise twoInput :=
  FULLG6 twoInput (by decide +kernel)
    (recognized_circle_bound twoInput twoBlock two_old_square_and_recognizer.2) two_contact

theorem fourth_classification : boundaryCayleyKnownPoleAdmissible fourthInput ∨
    boundaryCayleySquareTest (boundaryCayleyDefect fourthInput) ∨ boundaryCayleyLinearSourcePromise fourthInput :=
  FULLG6 fourthInput (by decide +kernel)
    (recognized_circle_bound fourthInput fourthBlock fourth_old_square_and_recognizer.2) fourth_contact

run_cmd do
  for target in #[
      ``boundary_cayley_quartic_factor_certificate, ``boundary_cayley_quartic_square_scalar_certificate,
      ``boundary_cayley_linear_square_gcd_certificate, ``boundary_cayley_strict_quadratic_certificate,
      ``boundary_cayley_quartic_classification_certificate, ``boundary_cayley_classification_certificate,
      ``FULLG1, ``FULLG2, ``FULLG3, ``FULLG4, ``FULLG5, ``FULLG6, ``ORIGINAL_BRANCH_BACKEND_CONSUMER,
      ``saturated_global_zero, ``saturated_bound, ``saturated_contact, ``pole_bound, ``pole_contact,
      ``e5_actual_gcd, ``e5_linear_promise, ``e5_bound, ``e5_contact,
      ``two_original_dyadic, ``two_actual_source, ``two_actual_gcd, ``two_gcd_degree,
      ``two_old_square_and_recognizer, ``two_source_real,
      ``fourth_actual_source, ``fourth_actual_gcd, ``fourth_gcd_degree,
      ``fourth_old_square_and_recognizer, ``fourth_source_real,
      ``recognized_circle_bound, ``source_root_is_contact, ``two_contact, ``fourth_contact,
      ``two_actual_finite_all_targets, ``fourth_actual_finite_all_targets,
      ``no_contact_bound, ``no_contact, ``no_contact_source_positive, ``no_contact_square_test_rejected,
      ``no_contact_gcd_degree, ``no_contact_all_three_false,
      ``saturated_classification, ``pole_classification, ``e5_classification, ``two_classification,
      ``fourth_classification] do
    for axiomName in (← Lean.collectAxioms target) do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "unexpected axiom {axiomName} in {target}"
end Qatlib.Tests.QSPBoundaryCayleyClassificationRegression
end
