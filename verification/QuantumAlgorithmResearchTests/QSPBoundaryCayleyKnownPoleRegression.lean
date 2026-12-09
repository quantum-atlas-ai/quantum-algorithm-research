import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyKnownPoleModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyKnownPoleClassify
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyKnownPoleZero
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyKnownPoleSoundness
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyKnownPoleComplete
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyKnownPoleSaturation
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyPoleRecognize
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyPoleGeometry
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyPoleFinite
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyTailEndpoint
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Qatlib.Concepts.LaurentPolys.CircleComplement
import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentCircleFactorization
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon

/-! Actual known-pole route selection, stored finite output, and six complete
contracts. Saturated zero output has separate semantics; an empty polynomial
roots multiset is not a statement about its evaluation zero locus. -/
set_option autoImplicit false
noncomputable section
namespace Qatlib.Tests.QSPBoundaryCayleyKnownPoleRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation Polynomial
open scoped Classical

private def oneInput : BoundaryCayleyInput := ⟨1, 0, 0, 0, 0, 0, 1⟩
example : boundaryCayleyDefect oneInput = ⟨0, 0, 0, 0, 0⟩ := by decide
private def oneResult (_s : ℕ) : BoundaryCayleyKnownPoleResult :=
  .zero boundaryCayleyZeroArray
private theorem one_from_run (s : ℕ) :
    boundaryCayleyKnownPoleRun oneInput s = some (oneResult s) := by
  have hs : boundaryCayleySaturatedTest oneInput := by decide
  simp only [boundaryCayleyKnownPoleRun, ite_eq_left hs, oneResult]
example (s : ℕ) : boundaryCayleyKnownPoleRun oneInput s =
    some (.zero ⟨0, #v[(0, 0), (0, 0), (0, 0)]⟩) :=
  one_from_run s
example : boundaryCayleyKnownPoleOutput (oneResult 0) =
    ⟨0, #v[(0, 0), (0, 0), (0, 0)]⟩ := by decide +kernel

private def imaginaryUnitInput : BoundaryCayleyInput := ⟨0, 1, 0, 0, 0, 0, 1⟩
example : boundaryCayleyDefect imaginaryUnitInput = ⟨0, 0, 0, 0, 0⟩ := by decide
private def imaginaryUnitResult (_s : ℕ) : BoundaryCayleyKnownPoleResult :=
  .zero boundaryCayleyZeroArray
private theorem imaginaryUnit_from_run (s : ℕ) :
    boundaryCayleyKnownPoleRun imaginaryUnitInput s = some (imaginaryUnitResult s) := by
  have hs : boundaryCayleySaturatedTest imaginaryUnitInput := by decide
  simp only [boundaryCayleyKnownPoleRun, ite_eq_left hs, imaginaryUnitResult]
example (s : ℕ) : boundaryCayleyKnownPoleRun imaginaryUnitInput s =
    some (.zero ⟨0, #v[(0, 0), (0, 0), (0, 0)]⟩) :=
  imaginaryUnit_from_run s
example : boundaryCayleyKnownPoleOutput (imaginaryUnitResult 0) =
    ⟨0, #v[(0, 0), (0, 0), (0, 0)]⟩ := by decide +kernel

private def monomialInput : BoundaryCayleyInput := ⟨0, 0, 1, 0, 0, 0, 1⟩
example : boundaryCayleyDefect monomialInput = ⟨0, 0, 0, 0, 0⟩ := by decide
private def monomialResult (_s : ℕ) : BoundaryCayleyKnownPoleResult :=
  .zero boundaryCayleyZeroArray
private theorem monomial_from_run (s : ℕ) :
    boundaryCayleyKnownPoleRun monomialInput s = some (monomialResult s) := by
  have hs : boundaryCayleySaturatedTest monomialInput := by decide
  simp only [boundaryCayleyKnownPoleRun, ite_eq_left hs, monomialResult]
example (s : ℕ) : boundaryCayleyKnownPoleRun monomialInput s =
    some (.zero ⟨0, #v[(0, 0), (0, 0), (0, 0)]⟩) :=
  monomial_from_run s
example : boundaryCayleyKnownPoleOutput (monomialResult 0) =
    ⟨0, #v[(0, 0), (0, 0), (0, 0)]⟩ := by decide +kernel

private def quadraticMonomialInput : BoundaryCayleyInput := ⟨0, 0, 0, 0, 1, 0, 1⟩
example : boundaryCayleyDefect quadraticMonomialInput = ⟨0, 0, 0, 0, 0⟩ := by decide
private def quadraticMonomialResult (_s : ℕ) : BoundaryCayleyKnownPoleResult :=
  .zero boundaryCayleyZeroArray
private theorem quadraticMonomial_from_run (s : ℕ) :
    boundaryCayleyKnownPoleRun quadraticMonomialInput s = some (quadraticMonomialResult s) := by
  have hs : boundaryCayleySaturatedTest quadraticMonomialInput := by decide
  simp only [boundaryCayleyKnownPoleRun, ite_eq_left hs, quadraticMonomialResult]
example (s : ℕ) : boundaryCayleyKnownPoleRun quadraticMonomialInput s =
    some (.zero ⟨0, #v[(0, 0), (0, 0), (0, 0)]⟩) :=
  quadraticMonomial_from_run s
example : boundaryCayleyKnownPoleOutput (quadraticMonomialResult 0) =
    ⟨0, #v[(0, 0), (0, 0), (0, 0)]⟩ := by decide +kernel

private def rotatedMonomialInput : BoundaryCayleyInput := ⟨0, 0, 3, 4, 0, 0, 5⟩
example : boundaryCayleyDefect rotatedMonomialInput = ⟨0, 0, 0, 0, 0⟩ := by decide
private def rotatedMonomialResult (_s : ℕ) : BoundaryCayleyKnownPoleResult :=
  .zero boundaryCayleyZeroArray
private theorem rotatedMonomial_from_run (s : ℕ) :
    boundaryCayleyKnownPoleRun rotatedMonomialInput s = some (rotatedMonomialResult s) := by
  have hs : boundaryCayleySaturatedTest rotatedMonomialInput := by decide
  simp only [boundaryCayleyKnownPoleRun, ite_eq_left hs, rotatedMonomialResult]
example (s : ℕ) : boundaryCayleyKnownPoleRun rotatedMonomialInput s =
    some (.zero ⟨0, #v[(0, 0), (0, 0), (0, 0)]⟩) :=
  rotatedMonomial_from_run s
example : boundaryCayleyKnownPoleOutput (rotatedMonomialResult 0) =
    ⟨0, #v[(0, 0), (0, 0), (0, 0)]⟩ := by decide +kernel

private def redundantRotationInput : BoundaryCayleyInput := ⟨0, 0, 6, 8, 0, 0, 10⟩
example : boundaryCayleyDefect redundantRotationInput = ⟨0, 0, 0, 0, 0⟩ := by decide
private def redundantRotationResult (_s : ℕ) : BoundaryCayleyKnownPoleResult :=
  .zero boundaryCayleyZeroArray
private theorem redundantRotation_from_run (s : ℕ) :
    boundaryCayleyKnownPoleRun redundantRotationInput s = some (redundantRotationResult s) := by
  have hs : boundaryCayleySaturatedTest redundantRotationInput := by decide
  simp only [boundaryCayleyKnownPoleRun, ite_eq_left hs, redundantRotationResult]
example (s : ℕ) : boundaryCayleyKnownPoleRun redundantRotationInput s =
    some (.zero ⟨0, #v[(0, 0), (0, 0), (0, 0)]⟩) :=
  redundantRotation_from_run s
example : boundaryCayleyKnownPoleOutput (redundantRotationResult 0) =
    ⟨0, #v[(0, 0), (0, 0), (0, 0)]⟩ := by decide +kernel

private def simplePoleInput : BoundaryCayleyInput := ⟨1, 0, 0, 0, 1, 0, 2⟩
example : boundaryCayleyDefect simplePoleInput = ⟨0, 0, 16, 0, 0⟩ := by decide
private def simplePolePacket : BoundaryCayleyPolePacket := ⟨.quadratic, ⟨0, 32, 0⟩, 1, 4194304⟩
private def simplePoleResult (s : ℕ) : BoundaryCayleyKnownPoleResult :=
  .whole (boundaryCayleyPoleFiniteBuild simplePolePacket s)
private theorem simplePole_from_run (s : ℕ) :
    boundaryCayleyKnownPoleRun simplePoleInput s = some (simplePoleResult s) := by
  have hs : ¬ boundaryCayleySaturatedTest simplePoleInput := by decide
  have hw : boundaryCayleyPoleRecognize simplePoleInput = some simplePolePacket := by decide
  simp only [boundaryCayleyKnownPoleRun, ite_eq_right hs, boundaryCayleyPoleFiniteRun, hw, simplePoleResult]
example : boundaryCayleyKnownPoleOutput (simplePoleResult 0) =
    ⟨27, #v[(67108864, 0), (0, 0), (-67108864, 0)]⟩ := by decide +kernel

private def doublePoleInput : BoundaryCayleyInput := ⟨-1, 0, 6, 0, 3, 0, 8⟩
example : boundaryCayleyDefect doublePoleInput = ⟨48, 0, 0, 0, 0⟩ := by decide
private def doublePolePacket : BoundaryCayleyPolePacket := ⟨.constant, ⟨0, 0, 1⟩, 48, 1024⟩
private def doublePoleResult (s : ℕ) : BoundaryCayleyKnownPoleResult :=
  .whole (boundaryCayleyPoleFiniteBuild doublePolePacket s)
private theorem doublePole_from_run (s : ℕ) :
    boundaryCayleyKnownPoleRun doublePoleInput s = some (doublePoleResult s) := by
  have hs : ¬ boundaryCayleySaturatedTest doublePoleInput := by decide
  have hw : boundaryCayleyPoleRecognize doublePoleInput = some doublePolePacket := by decide
  simp only [boundaryCayleyKnownPoleRun, ite_eq_right hs, boundaryCayleyPoleFiniteRun, hw, doublePoleResult]
example : boundaryCayleyKnownPoleOutput (doublePoleResult 0) =
    ⟨15, #v[(7094, 0), (-14188, 0), (7094, 0)]⟩ := by decide +kernel

private def constantTailInput : BoundaryCayleyInput := ⟨1, 0, 1, 0, 0, 0, 2⟩
example : boundaryCayleyDefect constantTailInput = ⟨4, 0, 4, 0, 0⟩ := by decide
private def constantTailPacket : BoundaryCayleyTailPacket := ⟨2, 4, 0, 4⟩
private def constantTailResult (s : ℕ) : BoundaryCayleyKnownPoleResult :=
  .tail (boundaryCayleyTailBuild constantTailPacket s)
private theorem constantTail_from_run (s : ℕ) :
    boundaryCayleyKnownPoleRun constantTailInput s = some (constantTailResult s) := by
  have hs : ¬ boundaryCayleySaturatedTest constantTailInput := by decide
  have hw : boundaryCayleyPoleRecognize constantTailInput = none := by decide
  have ht : boundaryCayleyTailRecognize constantTailInput = some constantTailPacket := by decide
  simp only [boundaryCayleyKnownPoleRun, ite_eq_right hs, boundaryCayleyPoleFiniteRun, hw,
    boundaryCayleyTailRun, ht, Option.map_some, constantTailResult]
example : boundaryCayleyKnownPoleOutput (constantTailResult 0) =
    ⟨74, #v[(9297159013149614014464, 0), (-9297159013149614014464, 0), (0, 0)]⟩ := by decide +kernel

private def irrationalOuterInput : BoundaryCayleyInput := ⟨2, -1, 4, 2, 2, -1, 8⟩
example : boundaryCayleyDefect irrationalOuterInput = ⟨48, 0, 128, 0, 0⟩ := by decide
private def irrationalOuterPacket : BoundaryCayleyTailPacket := ⟨8, 128, 0, 48⟩
private def irrationalOuterResult (s : ℕ) : BoundaryCayleyKnownPoleResult :=
  .tail (boundaryCayleyTailBuild irrationalOuterPacket s)
private theorem irrationalOuter_from_run (s : ℕ) :
    boundaryCayleyKnownPoleRun irrationalOuterInput s = some (irrationalOuterResult s) := by
  have hs : ¬ boundaryCayleySaturatedTest irrationalOuterInput := by decide
  have hw : boundaryCayleyPoleRecognize irrationalOuterInput = none := by decide
  have ht : boundaryCayleyTailRecognize irrationalOuterInput = some irrationalOuterPacket := by decide
  simp only [boundaryCayleyKnownPoleRun, ite_eq_right hs, boundaryCayleyPoleFiniteRun, hw,
    boundaryCayleyTailRun, ht, Option.map_some, irrationalOuterResult]
example : boundaryCayleyKnownPoleOutput (irrationalOuterResult 0) =
    ⟨116, #v[(46618730631460832234381949757807224, 0), (-35411205244915209163376295755407368, 0), (-11207525386545623071005654002399856, 0)]⟩ := by decide +kernel

private def negativeImagInput : BoundaryCayleyInput := ⟨5, -2, 8, 4, 3, -2, 16⟩
example : boundaryCayleyDefect negativeImagInput = ⟨192, -64, 496, 0, 0⟩ := by decide
private def negativeImagPacket : BoundaryCayleyTailPacket := ⟨16, 496, -64, 192⟩
private def negativeImagResult (s : ℕ) : BoundaryCayleyKnownPoleResult :=
  .tail (boundaryCayleyTailBuild negativeImagPacket s)
private theorem negativeImag_from_run (s : ℕ) :
    boundaryCayleyKnownPoleRun negativeImagInput s = some (negativeImagResult s) := by
  have hs : ¬ boundaryCayleySaturatedTest negativeImagInput := by decide
  have hw : boundaryCayleyPoleRecognize negativeImagInput = none := by decide
  have ht : boundaryCayleyTailRecognize negativeImagInput = some negativeImagPacket := by decide
  simp only [boundaryCayleyKnownPoleRun, ite_eq_right hs, boundaryCayleyPoleFiniteRun, hw,
    boundaryCayleyTailRun, ht, Option.map_some, negativeImagResult]
example : boundaryCayleyKnownPoleOutput (negativeImagResult 0) =
    ⟨136, #v[(48344071863508875122138421363125440901433, 0), (-37055204241165571765548183931479168216396, -2376603709967011232966365775083425828462), (-11288867622343303356590237431646272685037, 2376603709967011232966365775083425828462)]⟩ := by decide +kernel

private def rotatedInput : BoundaryCayleyInput := ⟨23, 14, 8, 44, 17, 6, 80⟩
example : boundaryCayleyDefect rotatedInput = ⟨4800, -1600, 12400, 0, 0⟩ := by decide +kernel
private def rotatedPacket : BoundaryCayleyTailPacket := ⟨80, 12400, -1600, 4800⟩
private def rotatedResult (s : ℕ) : BoundaryCayleyKnownPoleResult :=
  .tail (boundaryCayleyTailBuild rotatedPacket s)
private theorem rotated_from_run (s : ℕ) :
    boundaryCayleyKnownPoleRun rotatedInput s = some (rotatedResult s) := by
  have hs : ¬ boundaryCayleySaturatedTest rotatedInput := by decide
  have hw : boundaryCayleyPoleRecognize rotatedInput = none := by decide
  have ht : boundaryCayleyTailRecognize rotatedInput = some rotatedPacket := by decide +kernel
  simp only [boundaryCayleyKnownPoleRun, ite_eq_right hs, boundaryCayleyPoleFiniteRun, hw,
    boundaryCayleyTailRun, ht, Option.map_some, rotatedResult]
example : boundaryCayleyKnownPoleOutput (rotatedResult 0) =
    ⟨182, #v[(3401911625469860158757565163823125883124843368613736158, 0), (-2607528187697670187487651616307620637738321479022606692, -167238618478355783425244957371685314818215134650764118), (-794383437772189971269913547515505245386521889591129466, 167238618478355783425244957371685314818215134650764118)]⟩ := by decide +kernel

private def zeroPolynomialIsNotSaturatedInput : BoundaryCayleyInput := ⟨0, 0, 0, 0, 0, 0, 1⟩
example : boundaryCayleyDefect zeroPolynomialIsNotSaturatedInput = ⟨1, 0, 2, 0, 1⟩ := by decide
example (s : ℕ) : boundaryCayleyKnownPoleRun zeroPolynomialIsNotSaturatedInput s = none := by
  have hs : ¬ boundaryCayleySaturatedTest zeroPolynomialIsNotSaturatedInput := by decide
  have hw : boundaryCayleyPoleRecognize zeroPolynomialIsNotSaturatedInput = none := by decide
  have ht : boundaryCayleyTailRecognize zeroPolynomialIsNotSaturatedInput = none := by decide
  simp only [boundaryCayleyKnownPoleRun, ite_eq_right hs, boundaryCayleyPoleFiniteRun, hw,
    boundaryCayleyTailRun, ht, Option.map_none]

private def zeroDenominatorZeroDefectInput : BoundaryCayleyInput := ⟨0, 0, 0, 0, 0, 0, 0⟩
example : boundaryCayleyDefect zeroDenominatorZeroDefectInput = ⟨0, 0, 0, 0, 0⟩ := by decide
example (s : ℕ) : boundaryCayleyKnownPoleRun zeroDenominatorZeroDefectInput s = none := by
  have hs : ¬ boundaryCayleySaturatedTest zeroDenominatorZeroDefectInput := by decide
  have hw : boundaryCayleyPoleRecognize zeroDenominatorZeroDefectInput = none := by decide
  have ht : boundaryCayleyTailRecognize zeroDenominatorZeroDefectInput = none := by decide
  simp only [boundaryCayleyKnownPoleRun, ite_eq_right hs, boundaryCayleyPoleFiniteRun, hw,
    boundaryCayleyTailRun, ht, Option.map_none]

private def constantHalfHasNoKnownPoleInput : BoundaryCayleyInput := ⟨1, 0, 0, 0, 0, 0, 2⟩
example : boundaryCayleyDefect constantHalfHasNoKnownPoleInput = ⟨3, 0, 6, 0, 3⟩ := by decide
example (s : ℕ) : boundaryCayleyKnownPoleRun constantHalfHasNoKnownPoleInput s = none := by
  have hs : ¬ boundaryCayleySaturatedTest constantHalfHasNoKnownPoleInput := by decide
  have hw : boundaryCayleyPoleRecognize constantHalfHasNoKnownPoleInput = none := by decide
  have ht : boundaryCayleyTailRecognize constantHalfHasNoKnownPoleInput = none := by decide
  simp only [boundaryCayleyKnownPoleRun, ite_eq_right hs, boundaryCayleyPoleFiniteRun, hw,
    boundaryCayleyTailRun, ht, Option.map_none]

-- The zero constructor REALLY stores its array; the observer is only a projection.
example : boundaryCayleyKnownPoleOutput
    (.zero ⟨3, #v[(1, 2), (3, 4), (5, 6)]⟩) =
    ⟨3, #v[(1, 2), (3, 4), (5, 6)]⟩ := rfl

-- P=0 is not a saturated defect, while D=0/all-zero data has zero defect but is invalid.
example : ¬ boundaryCayleySaturatedTest zeroPolynomialIsNotSaturatedInput := by decide
example : boundaryCayleyDefect zeroDenominatorZeroDefectInput = ⟨0, 0, 0, 0, 0⟩ ∧
    ¬ boundaryCayleySaturatedTest zeroDenominatorZeroDefectInput := by decide
example : ¬ boundaryCayleyKnownPoleAdmissible constantHalfHasNoKnownPoleInput := by
  intro h
  have h1 := h.2.2
  norm_num [boundaryCayleyInputPolynomial, constantHalfHasNoKnownPoleInput] at h1

private theorem zero_array_polynomial :
    boundaryCayleyArrayPolynomial boundaryCayleyZeroArray = 0 := by
  apply Polynomial.funext
  intro z
  simp [boundaryCayleyArrayPolynomial, boundaryCayleyZeroArray, generalFloorInput,
    Qatlib.Concepts.OrderedOracle.TiSdpBridge.laurentCoefficientPolynomial_eval,
    gaussianDyadicDecode, gaussianArrayInput, Fin.sum_univ_succ, Complex.mk_eq_add_mul_I]

-- Explicit counterexample to interpreting roots(0)=empty as all eval zeros unit-norm.
example : (boundaryCayleyArrayPolynomial boundaryCayleyZeroArray).roots = 0 ∧
    (boundaryCayleyArrayPolynomial boundaryCayleyZeroArray).eval 2 = 0 ∧
    ‖(2 : ℂ)‖ ≠ 1 ∧
    ((boundaryCayleyArrayPolynomial boundaryCayleyZeroArray).eval 0).re = 0 := by
  rw [zero_array_polynomial]
  norm_num

-- Six independent COMPLETE literal expectations, never contract aliases.
example :
  ∀ p : BoundaryCayleyInput, boundaryCayleyKnownPoleAdmissible p →
    (boundaryCayleyDefect p).c4 = 0 ∧
    (∀ t : ℝ, 0 ≤ (boundaryCayleyQuarticPolynomial (boundaryCayleyDefect p)).eval₂
      (Int.castRingHom ℝ) t) :=
  boundary_cayley_known_pole_source_certificate
#print axioms boundary_cayley_known_pole_source_certificate

example :
  ∀ q : BoundaryCayleyQuartic, q.c4 = 0 →
    (∀ t : ℝ, 0 ≤ (boundaryCayleyQuarticPolynomial q).eval₂ (Int.castRingHom ℝ) t) →
    q.c3 = 0 ∧ 0 ≤ q.c2 ∧ 0 ≤ q.c0 ∧
    (q.c2 = 0 → q.c1 = 0) ∧
    (0 < q.c2 → 0 ≤ 4*q.c2*q.c0-q.c1^2) :=
  boundary_cayley_known_pole_classification_certificate
#print axioms boundary_cayley_known_pole_classification_certificate

example :
  ∀ p : BoundaryCayleyInput, boundaryCayleySaturatedTest p →
    boundaryCayleyArrayPolynomial boundaryCayleyZeroArray = 0 ∧
    BoundaryCanonical (boundaryCayleyInputPolynomial p) 0 2 ∧
    (∀ z : ℂ, ‖z‖ = 1 →
      circleResidual (boundaryCayleyInputPolynomial p)
        (boundaryCayleyArrayPolynomial boundaryCayleyZeroArray) z = 0) ∧
    (∀ S : Polynomial ℂ, BoundaryCanonical (boundaryCayleyInputPolynomial p) S 2 → S = 0) :=
  boundary_cayley_saturated_certificate
#print axioms boundary_cayley_saturated_certificate

example :
  ∀ (p : BoundaryCayleyInput) (s : ℕ) (r : BoundaryCayleyKnownPoleResult),
    boundaryCayleyKnownPoleRun p s = some r →
    let W := boundaryCayleyArrayPolynomial (boundaryCayleyKnownPoleOutput r)
    BoundaryCanonical (boundaryCayleyInputPolynomial p) (boundaryCayleyKnownPoleReference p) 2 ∧
    W.natDegree ≤ 2 ∧
    (W = 0 ∨ (W.eval 0).im = 0 ∧ 0 < (W.eval 0).re ∧
      (∀ z : ℂ, ‖z‖ < 1 → W.eval z ≠ 0)) ∧
    (W = 0 ↔ boundaryCayleyKnownPoleReference p = 0) ∧
    W.roots.filter (fun z => ‖z‖ = 1) =
      (boundaryCayleyKnownPoleReference p).roots.filter (fun z => ‖z‖ = 1) ∧
    (∀ S : Polynomial ℂ, BoundaryCanonical (boundaryCayleyInputPolynomial p) S 2 →
      S = boundaryCayleyKnownPoleReference p) ∧
    (∀ z : ℂ, ‖z‖ = 1 → circleResidual (boundaryCayleyInputPolynomial p) W z ≤ 1/(2:ℝ)^s) ∧
    W.eval 1 = 0 ∧ circleResidual (boundaryCayleyInputPolynomial p) W 1 = 0 :=
  boundary_cayley_known_pole_soundness_certificate
#print axioms boundary_cayley_known_pole_soundness_certificate

example :
  ∀ p : BoundaryCayleyInput, boundaryCayleyKnownPoleAdmissible p →
    ∀ s : ℕ, ∃ r : BoundaryCayleyKnownPoleResult, boundaryCayleyKnownPoleRun p s = some r :=
  boundary_cayley_known_pole_complete_certificate
#print axioms boundary_cayley_known_pole_complete_certificate

example :
  ∀ (p : BoundaryCayleyInput) (s : ℕ) (r : BoundaryCayleyKnownPoleResult),
    boundaryCayleyKnownPoleRun p s = some r →
    let W := boundaryCayleyArrayPolynomial (boundaryCayleyKnownPoleOutput r)
    (W = 0 ↔ ∀ z : ℂ, ‖z‖ = 1 → ‖(boundaryCayleyInputPolynomial p).eval z‖ = 1) ∧
    (∀ S : Polynomial ℂ, BoundaryCanonical (boundaryCayleyInputPolynomial p) S 2 →
      (W = 0 ↔ S = 0)) :=
  boundary_cayley_known_pole_saturation_certificate
#print axioms boundary_cayley_known_pole_saturation_certificate

-- These reproduce the ENTIRE G4 and G6, including the proper zero alternative.
private def SoundFacts (p : BoundaryCayleyInput) (s : ℕ)
    (r : BoundaryCayleyKnownPoleResult) : Prop :=
  let W := boundaryCayleyArrayPolynomial (boundaryCayleyKnownPoleOutput r)
  BoundaryCanonical (boundaryCayleyInputPolynomial p) (boundaryCayleyKnownPoleReference p) 2 ∧
  W.natDegree ≤ 2 ∧
  (W = 0 ∨ (W.eval 0).im = 0 ∧ 0 < (W.eval 0).re ∧
    (∀ z : ℂ, ‖z‖ < 1 → W.eval z ≠ 0)) ∧
  (W = 0 ↔ boundaryCayleyKnownPoleReference p = 0) ∧
  W.roots.filter (fun z => ‖z‖ = 1) =
    (boundaryCayleyKnownPoleReference p).roots.filter (fun z => ‖z‖ = 1) ∧
  (∀ S : Polynomial ℂ, BoundaryCanonical (boundaryCayleyInputPolynomial p) S 2 →
    S = boundaryCayleyKnownPoleReference p) ∧
  (∀ z : ℂ, ‖z‖ = 1 → circleResidual (boundaryCayleyInputPolynomial p) W z ≤ 1/(2:ℝ)^s) ∧
  W.eval 1 = 0 ∧ circleResidual (boundaryCayleyInputPolynomial p) W 1 = 0

private def SaturationFacts (p : BoundaryCayleyInput) (r : BoundaryCayleyKnownPoleResult) : Prop :=
  let W := boundaryCayleyArrayPolynomial (boundaryCayleyKnownPoleOutput r)
  (W = 0 ↔ ∀ z : ℂ, ‖z‖ = 1 → ‖(boundaryCayleyInputPolynomial p).eval z‖ = 1) ∧
  (∀ S : Polynomial ℂ, BoundaryCanonical (boundaryCayleyInputPolynomial p) S 2 →
    (W = 0 ↔ S = 0))

private def AllFacts (p : BoundaryCayleyInput) (s : ℕ) (r : BoundaryCayleyKnownPoleResult) : Prop :=
  SoundFacts p s r ∧ SaturationFacts p r

private theorem facts_from_execution (p : BoundaryCayleyInput) (s : ℕ)
    (r : BoundaryCayleyKnownPoleResult) (hr : boundaryCayleyKnownPoleRun p s = some r) :
    AllFacts p s r :=
  ⟨boundary_cayley_known_pole_soundness_certificate p s r hr,
    boundary_cayley_known_pole_saturation_certificate p s r hr⟩

-- Twelve original inputs, EVERY requested s, and both complete G4/G6 conclusions.
example : ∀ s : ℕ, AllFacts oneInput s (oneResult s) :=
  fun s => facts_from_execution oneInput s (oneResult s) (one_from_run s)
example : ∀ s : ℕ, AllFacts imaginaryUnitInput s (imaginaryUnitResult s) :=
  fun s => facts_from_execution imaginaryUnitInput s (imaginaryUnitResult s) (imaginaryUnit_from_run s)
example : ∀ s : ℕ, AllFacts monomialInput s (monomialResult s) :=
  fun s => facts_from_execution monomialInput s (monomialResult s) (monomial_from_run s)
example : ∀ s : ℕ, AllFacts quadraticMonomialInput s (quadraticMonomialResult s) :=
  fun s => facts_from_execution quadraticMonomialInput s (quadraticMonomialResult s) (quadraticMonomial_from_run s)
example : ∀ s : ℕ, AllFacts rotatedMonomialInput s (rotatedMonomialResult s) :=
  fun s => facts_from_execution rotatedMonomialInput s (rotatedMonomialResult s) (rotatedMonomial_from_run s)
example : ∀ s : ℕ, AllFacts redundantRotationInput s (redundantRotationResult s) :=
  fun s => facts_from_execution redundantRotationInput s (redundantRotationResult s) (redundantRotation_from_run s)
example : ∀ s : ℕ, AllFacts simplePoleInput s (simplePoleResult s) :=
  fun s => facts_from_execution simplePoleInput s (simplePoleResult s) (simplePole_from_run s)
example : ∀ s : ℕ, AllFacts doublePoleInput s (doublePoleResult s) :=
  fun s => facts_from_execution doublePoleInput s (doublePoleResult s) (doublePole_from_run s)
example : ∀ s : ℕ, AllFacts constantTailInput s (constantTailResult s) :=
  fun s => facts_from_execution constantTailInput s (constantTailResult s) (constantTail_from_run s)
example : ∀ s : ℕ, AllFacts irrationalOuterInput s (irrationalOuterResult s) :=
  fun s => facts_from_execution irrationalOuterInput s (irrationalOuterResult s) (irrationalOuter_from_run s)
example : ∀ s : ℕ, AllFacts negativeImagInput s (negativeImagResult s) :=
  fun s => facts_from_execution negativeImagInput s (negativeImagResult s) (negativeImag_from_run s)
example : ∀ s : ℕ, AllFacts rotatedInput s (rotatedResult s) :=
  fun s => facts_from_execution rotatedInput s (rotatedResult s) (rotated_from_run s)

-- The zero route consumes G3 separately, never the positive-origin alternative.
private def ZeroFacts (p : BoundaryCayleyInput) : Prop :=
  boundaryCayleyArrayPolynomial boundaryCayleyZeroArray = 0 ∧
  BoundaryCanonical (boundaryCayleyInputPolynomial p) 0 2 ∧
  (∀ z : ℂ, ‖z‖ = 1 →
    circleResidual (boundaryCayleyInputPolynomial p)
      (boundaryCayleyArrayPolynomial boundaryCayleyZeroArray) z = 0) ∧
  (∀ S : Polynomial ℂ, BoundaryCanonical (boundaryCayleyInputPolynomial p) S 2 → S = 0)
example : ZeroFacts oneInput :=
  boundary_cayley_saturated_certificate oneInput (by decide)
example : ZeroFacts imaginaryUnitInput :=
  boundary_cayley_saturated_certificate imaginaryUnitInput (by decide)
example : ZeroFacts monomialInput :=
  boundary_cayley_saturated_certificate monomialInput (by decide)
example : ZeroFacts quadraticMonomialInput :=
  boundary_cayley_saturated_certificate quadraticMonomialInput (by decide)
example : ZeroFacts rotatedMonomialInput :=
  boundary_cayley_saturated_certificate rotatedMonomialInput (by decide)
example : ZeroFacts redundantRotationInput :=
  boundary_cayley_saturated_certificate redundantRotationInput (by decide)

-- These source promises are DERIVED, not supplied factor/gap/error certificates.
private theorem admissible_from_saturation (p : BoundaryCayleyInput)
    (hp : boundaryCayleySaturatedTest p) : boundaryCayleyKnownPoleAdmissible p := by
  have hcanon := (boundary_cayley_saturated_certificate p hp).2.1
  have hn : ∀ z : ℂ, ‖z‖ = 1 → ‖(boundaryCayleyInputPolynomial p).eval z‖ = 1 := by
    intro z hz
    have hsq : ‖(boundaryCayleyInputPolynomial p).eval z‖^2 = 1 := by
      simpa using hcanon.2.1 z hz
    nlinarith only [hsq, norm_nonneg ((boundaryCayleyInputPolynomial p).eval z)]
  exact ⟨hp.1, fun z hz => (hn z hz).le, hn 1 (by simp)⟩

-- One fully ground Some at s=0 + G4 soundness gives the ORIGINAL promise.
-- This is not a use of completeness G5 to manufacture its own premise.
private theorem admissible_from_success (p : BoundaryCayleyInput)
    (r : BoundaryCayleyKnownPoleResult) (hD : 0 < p.denominator)
    (hr : boundaryCayleyKnownPoleRun p 0 = some r) : boundaryCayleyKnownPoleAdmissible p := by
  obtain ⟨hcanon, _, _, _, _, _, _, hpole, hres⟩ :=
    boundary_cayley_known_pole_soundness_certificate p 0 r hr
  refine ⟨hD, ?_, ?_⟩
  · intro z hz
    have hc := hcanon.2.1 z hz
    nlinarith only [hc, norm_nonneg ((boundaryCayleyInputPolynomial p).eval z),
      sq_nonneg ‖(boundaryCayleyKnownPoleReference p).eval z‖]
  · have he : |‖(boundaryCayleyInputPolynomial p).eval 1‖^2-1| = 0 := by
      simpa only [circleResidual, hpole, norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero] using hres
    have hsq := sub_eq_zero.mp (abs_eq_zero.mp he)
    nlinarith only [hsq, norm_nonneg ((boundaryCayleyInputPolynomial p).eval 1)]

private theorem one_admissible : boundaryCayleyKnownPoleAdmissible oneInput :=
  admissible_from_saturation oneInput (by decide)
private theorem imaginaryUnit_admissible : boundaryCayleyKnownPoleAdmissible imaginaryUnitInput :=
  admissible_from_saturation imaginaryUnitInput (by decide)
private theorem monomial_admissible : boundaryCayleyKnownPoleAdmissible monomialInput :=
  admissible_from_saturation monomialInput (by decide)
private theorem quadraticMonomial_admissible : boundaryCayleyKnownPoleAdmissible quadraticMonomialInput :=
  admissible_from_saturation quadraticMonomialInput (by decide)
private theorem rotatedMonomial_admissible : boundaryCayleyKnownPoleAdmissible rotatedMonomialInput :=
  admissible_from_saturation rotatedMonomialInput (by decide)
private theorem redundantRotation_admissible : boundaryCayleyKnownPoleAdmissible redundantRotationInput :=
  admissible_from_saturation redundantRotationInput (by decide)
private theorem simplePole_admissible : boundaryCayleyKnownPoleAdmissible simplePoleInput :=
  admissible_from_success simplePoleInput (simplePoleResult 0) (by decide) (simplePole_from_run 0)
private theorem doublePole_admissible : boundaryCayleyKnownPoleAdmissible doublePoleInput :=
  admissible_from_success doublePoleInput (doublePoleResult 0) (by decide) (doublePole_from_run 0)
private theorem constantTail_admissible : boundaryCayleyKnownPoleAdmissible constantTailInput :=
  admissible_from_success constantTailInput (constantTailResult 0) (by decide) (constantTail_from_run 0)
private theorem irrationalOuter_admissible : boundaryCayleyKnownPoleAdmissible irrationalOuterInput :=
  admissible_from_success irrationalOuterInput (irrationalOuterResult 0) (by decide) (irrationalOuter_from_run 0)
private theorem negativeImag_admissible : boundaryCayleyKnownPoleAdmissible negativeImagInput :=
  admissible_from_success negativeImagInput (negativeImagResult 0) (by decide) (negativeImag_from_run 0)
private theorem rotated_admissible : boundaryCayleyKnownPoleAdmissible rotatedInput :=
  admissible_from_success rotatedInput (rotatedResult 0) (by decide) (rotated_from_run 0)

-- Consume actual completeness G5 with the unmodified Admissible source promise, for ALL s.
example : ∀ s : ℕ, ∃ r : BoundaryCayleyKnownPoleResult,
    boundaryCayleyKnownPoleRun oneInput s = some r :=
  boundary_cayley_known_pole_complete_certificate oneInput one_admissible
example : ∀ s : ℕ, ∃ r : BoundaryCayleyKnownPoleResult,
    boundaryCayleyKnownPoleRun imaginaryUnitInput s = some r :=
  boundary_cayley_known_pole_complete_certificate imaginaryUnitInput imaginaryUnit_admissible
example : ∀ s : ℕ, ∃ r : BoundaryCayleyKnownPoleResult,
    boundaryCayleyKnownPoleRun monomialInput s = some r :=
  boundary_cayley_known_pole_complete_certificate monomialInput monomial_admissible
example : ∀ s : ℕ, ∃ r : BoundaryCayleyKnownPoleResult,
    boundaryCayleyKnownPoleRun quadraticMonomialInput s = some r :=
  boundary_cayley_known_pole_complete_certificate quadraticMonomialInput quadraticMonomial_admissible
example : ∀ s : ℕ, ∃ r : BoundaryCayleyKnownPoleResult,
    boundaryCayleyKnownPoleRun rotatedMonomialInput s = some r :=
  boundary_cayley_known_pole_complete_certificate rotatedMonomialInput rotatedMonomial_admissible
example : ∀ s : ℕ, ∃ r : BoundaryCayleyKnownPoleResult,
    boundaryCayleyKnownPoleRun redundantRotationInput s = some r :=
  boundary_cayley_known_pole_complete_certificate redundantRotationInput redundantRotation_admissible
example : ∀ s : ℕ, ∃ r : BoundaryCayleyKnownPoleResult,
    boundaryCayleyKnownPoleRun simplePoleInput s = some r :=
  boundary_cayley_known_pole_complete_certificate simplePoleInput simplePole_admissible
example : ∀ s : ℕ, ∃ r : BoundaryCayleyKnownPoleResult,
    boundaryCayleyKnownPoleRun doublePoleInput s = some r :=
  boundary_cayley_known_pole_complete_certificate doublePoleInput doublePole_admissible
example : ∀ s : ℕ, ∃ r : BoundaryCayleyKnownPoleResult,
    boundaryCayleyKnownPoleRun constantTailInput s = some r :=
  boundary_cayley_known_pole_complete_certificate constantTailInput constantTail_admissible
example : ∀ s : ℕ, ∃ r : BoundaryCayleyKnownPoleResult,
    boundaryCayleyKnownPoleRun irrationalOuterInput s = some r :=
  boundary_cayley_known_pole_complete_certificate irrationalOuterInput irrationalOuter_admissible
example : ∀ s : ℕ, ∃ r : BoundaryCayleyKnownPoleResult,
    boundaryCayleyKnownPoleRun negativeImagInput s = some r :=
  boundary_cayley_known_pole_complete_certificate negativeImagInput negativeImag_admissible
example : ∀ s : ℕ, ∃ r : BoundaryCayleyKnownPoleResult,
    boundaryCayleyKnownPoleRun rotatedInput s = some r :=
  boundary_cayley_known_pole_complete_certificate rotatedInput rotated_admissible

-- S is only a universally quantified mathematical comparison, never runtime data.
private def CanonicalBoundaryFacts (p : BoundaryCayleyInput)
    (r : BoundaryCayleyKnownPoleResult) : Prop :=
  ∀ S : Polynomial ℂ, BoundaryCanonical (boundaryCayleyInputPolynomial p) S 2 →
    (boundaryCayleyArrayPolynomial (boundaryCayleyKnownPoleOutput r)).roots.filter (fun z => ‖z‖ = 1) =
      S.roots.filter (fun z => ‖z‖ = 1)

private theorem canonical_boundary_from_execution (p : BoundaryCayleyInput) (s : ℕ)
    (r : BoundaryCayleyKnownPoleResult) (hr : boundaryCayleyKnownPoleRun p s = some r) :
    CanonicalBoundaryFacts p r := by
  obtain ⟨_, _, _, _, hroots, hunique, _, _, _⟩ :=
    boundary_cayley_known_pole_soundness_certificate p s r hr
  intro S hS
  rw [hunique S hS]
  exact hroots

-- All three routes preserve only the full BOUNDARY-root multiset, including empty roots(0).
example : ∀ s : ℕ, CanonicalBoundaryFacts oneInput (oneResult s) :=
  fun s => canonical_boundary_from_execution oneInput s (oneResult s) (one_from_run s)
example : ∀ s : ℕ, CanonicalBoundaryFacts imaginaryUnitInput (imaginaryUnitResult s) :=
  fun s => canonical_boundary_from_execution imaginaryUnitInput s (imaginaryUnitResult s) (imaginaryUnit_from_run s)
example : ∀ s : ℕ, CanonicalBoundaryFacts monomialInput (monomialResult s) :=
  fun s => canonical_boundary_from_execution monomialInput s (monomialResult s) (monomial_from_run s)
example : ∀ s : ℕ, CanonicalBoundaryFacts quadraticMonomialInput (quadraticMonomialResult s) :=
  fun s => canonical_boundary_from_execution quadraticMonomialInput s (quadraticMonomialResult s) (quadraticMonomial_from_run s)
example : ∀ s : ℕ, CanonicalBoundaryFacts rotatedMonomialInput (rotatedMonomialResult s) :=
  fun s => canonical_boundary_from_execution rotatedMonomialInput s (rotatedMonomialResult s) (rotatedMonomial_from_run s)
example : ∀ s : ℕ, CanonicalBoundaryFacts redundantRotationInput (redundantRotationResult s) :=
  fun s => canonical_boundary_from_execution redundantRotationInput s (redundantRotationResult s) (redundantRotation_from_run s)
example : ∀ s : ℕ, CanonicalBoundaryFacts simplePoleInput (simplePoleResult s) :=
  fun s => canonical_boundary_from_execution simplePoleInput s (simplePoleResult s) (simplePole_from_run s)
example : ∀ s : ℕ, CanonicalBoundaryFacts doublePoleInput (doublePoleResult s) :=
  fun s => canonical_boundary_from_execution doublePoleInput s (doublePoleResult s) (doublePole_from_run s)
example : ∀ s : ℕ, CanonicalBoundaryFacts constantTailInput (constantTailResult s) :=
  fun s => canonical_boundary_from_execution constantTailInput s (constantTailResult s) (constantTail_from_run s)
example : ∀ s : ℕ, CanonicalBoundaryFacts irrationalOuterInput (irrationalOuterResult s) :=
  fun s => canonical_boundary_from_execution irrationalOuterInput s (irrationalOuterResult s) (irrationalOuter_from_run s)
example : ∀ s : ℕ, CanonicalBoundaryFacts negativeImagInput (negativeImagResult s) :=
  fun s => canonical_boundary_from_execution negativeImagInput s (negativeImagResult s) (negativeImag_from_run s)
example : ∀ s : ℕ, CanonicalBoundaryFacts rotatedInput (rotatedResult s) :=
  fun s => canonical_boundary_from_execution rotatedInput s (rotatedResult s) (rotated_from_run s)

-- The three routes have DIFFERENT boundary multisets: empty, two, or one.
-- The positive-origin statements below occur ONLY for the six nonzero examples.
private theorem whole_boundary_from_execution (p : BoundaryCayleyInput) (s : ℕ)
    (a : BoundaryCayleyPolePacket)
    (hr : boundaryCayleyPoleFiniteRun p s = some (boundaryCayleyPoleFiniteBuild a s)) :
    let W := boundaryCayleyArrayPolynomial (boundaryCayleyPoleFiniteBuild a s).output
    W.roots.filter (fun z => ‖z‖ = 1) =
      ({(1 : ℂ)} : Multiset ℂ)+{boundaryCayleyPoleRoot a.block} ∧
    (W.eval 0).im = 0 ∧ 0 < (W.eval 0).re := by
  obtain ⟨hrec, _, _, _, _, him, hpos, hroots, _, _⟩ :=
    boundary_cayley_pole_finite_certificate p s (boundaryCayleyPoleFiniteBuild a s) hr
  change (boundaryCayleyArrayPolynomial (boundaryCayleyPoleFiniteBuild a s).output).roots =
    (boundaryCayleyReverse a.block).roots at hroots
  obtain ⟨_, _, _, _, hu, hS, _, _⟩ := boundary_cayley_pole_recognize_certificate p a hrec
  obtain ⟨_, _, hnorm, hH, _⟩ := boundary_cayley_pole_geometry_certificate a.block hu hS
  refine ⟨?_, him, hpos⟩
  rw [hroots, hH]
  simp [hnorm]

private theorem simplePole_rho : boundaryCayleyPoleRoot simplePolePacket.block = -1 := by
  apply Complex.ext <;>
    norm_num [boundaryCayleyPoleRoot, simplePolePacket, Complex.div_re, Complex.div_im, Complex.normSq_apply]
private theorem doublePole_rho : boundaryCayleyPoleRoot doublePolePacket.block = 1 := by
  apply Complex.ext <;>
    norm_num [boundaryCayleyPoleRoot, doublePolePacket, Complex.div_re, Complex.div_im, Complex.normSq_apply]

example (s : ℕ) :
    let W := boundaryCayleyArrayPolynomial (boundaryCayleyKnownPoleOutput (simplePoleResult s))
    W.roots.filter (fun z => ‖z‖ = 1) = ({(1 : ℂ)} : Multiset ℂ)+{(-1 : ℂ)} ∧
    (W.eval 0).im = 0 ∧ 0 < (W.eval 0).re := by
  have hr : boundaryCayleyPoleFiniteRun simplePoleInput s =
      some (boundaryCayleyPoleFiniteBuild simplePolePacket s) := by
    have h : boundaryCayleyPoleRecognize simplePoleInput = some simplePolePacket := by decide
    simp only [boundaryCayleyPoleFiniteRun, h]
  simpa only [simplePoleResult, boundaryCayleyKnownPoleOutput, simplePole_rho] using
    whole_boundary_from_execution simplePoleInput s simplePolePacket hr
example (s : ℕ) :
    let W := boundaryCayleyArrayPolynomial (boundaryCayleyKnownPoleOutput (doublePoleResult s))
    W.roots.filter (fun z => ‖z‖ = 1) = ({(1 : ℂ)} : Multiset ℂ)+{(1 : ℂ)} ∧
    (W.eval 0).im = 0 ∧ 0 < (W.eval 0).re := by
  have hr : boundaryCayleyPoleFiniteRun doublePoleInput s =
      some (boundaryCayleyPoleFiniteBuild doublePolePacket s) := by
    have h : boundaryCayleyPoleRecognize doublePoleInput = some doublePolePacket := by decide
    simp only [boundaryCayleyPoleFiniteRun, h]
  simpa only [doublePoleResult, boundaryCayleyKnownPoleOutput, doublePole_rho] using
    whole_boundary_from_execution doublePoleInput s doublePolePacket hr

private theorem tail_boundary_from_execution (p : BoundaryCayleyInput) (s : ℕ)
    (a : BoundaryCayleyTailPacket)
    (hr : boundaryCayleyTailRun p s = some (boundaryCayleyTailBuild a s)) :
    let W := boundaryCayleyArrayPolynomial (boundaryCayleyTailBuild a s).output
    W.roots.filter (fun z => ‖z‖ = 1) = {1} ∧ (W.eval 0).im = 0 ∧ 0 < (W.eval 0).re := by
  obtain ⟨_, _, _, _, _, him, hpos, _, hroots, _, _, _, _⟩ :=
    boundary_cayley_tail_finite_certificate p s (boundaryCayleyTailBuild a s) hr
  exact ⟨hroots, him, hpos⟩

example (s : ℕ) :
    let W := boundaryCayleyArrayPolynomial (boundaryCayleyKnownPoleOutput (constantTailResult s))
    W.roots.filter (fun z => ‖z‖ = 1) = {1} ∧ (W.eval 0).im = 0 ∧ 0 < (W.eval 0).re := by
  have hr : boundaryCayleyTailRun constantTailInput s = some (boundaryCayleyTailBuild constantTailPacket s) := by
    have h : boundaryCayleyTailRecognize constantTailInput = some constantTailPacket := by decide
    simp only [boundaryCayleyTailRun, h]
  exact tail_boundary_from_execution constantTailInput s constantTailPacket hr
example (s : ℕ) :
    let W := boundaryCayleyArrayPolynomial (boundaryCayleyKnownPoleOutput (irrationalOuterResult s))
    W.roots.filter (fun z => ‖z‖ = 1) = {1} ∧ (W.eval 0).im = 0 ∧ 0 < (W.eval 0).re := by
  have hr : boundaryCayleyTailRun irrationalOuterInput s = some (boundaryCayleyTailBuild irrationalOuterPacket s) := by
    have h : boundaryCayleyTailRecognize irrationalOuterInput = some irrationalOuterPacket := by decide
    simp only [boundaryCayleyTailRun, h]
  exact tail_boundary_from_execution irrationalOuterInput s irrationalOuterPacket hr
example (s : ℕ) :
    let W := boundaryCayleyArrayPolynomial (boundaryCayleyKnownPoleOutput (negativeImagResult s))
    W.roots.filter (fun z => ‖z‖ = 1) = {1} ∧ (W.eval 0).im = 0 ∧ 0 < (W.eval 0).re := by
  have hr : boundaryCayleyTailRun negativeImagInput s = some (boundaryCayleyTailBuild negativeImagPacket s) := by
    have h : boundaryCayleyTailRecognize negativeImagInput = some negativeImagPacket := by decide
    simp only [boundaryCayleyTailRun, h]
  exact tail_boundary_from_execution negativeImagInput s negativeImagPacket hr
example (s : ℕ) :
    let W := boundaryCayleyArrayPolynomial (boundaryCayleyKnownPoleOutput (rotatedResult s))
    W.roots.filter (fun z => ‖z‖ = 1) = {1} ∧ (W.eval 0).im = 0 ∧ 0 < (W.eval 0).re := by
  have hr : boundaryCayleyTailRun rotatedInput s = some (boundaryCayleyTailBuild rotatedPacket s) := by
    have h : boundaryCayleyTailRecognize rotatedInput = some rotatedPacket := by decide +kernel
    simp only [boundaryCayleyTailRun, h]
  exact tail_boundary_from_execution rotatedInput s rotatedPacket hr

example (s : ℕ) :
    let W := boundaryCayleyArrayPolynomial (boundaryCayleyKnownPoleOutput (oneResult s))
    W.roots.filter (fun z => ‖z‖ = 1) = 0 ∧ (W.eval 0).re = 0 := by
  change (boundaryCayleyArrayPolynomial boundaryCayleyZeroArray).roots.filter (fun z => ‖z‖ = 1) = 0 ∧
    ((boundaryCayleyArrayPolynomial boundaryCayleyZeroArray).eval 0).re = 0
  rw [zero_array_polynomial]
  simp
example (s : ℕ) :
    let W := boundaryCayleyArrayPolynomial (boundaryCayleyKnownPoleOutput (imaginaryUnitResult s))
    W.roots.filter (fun z => ‖z‖ = 1) = 0 ∧ (W.eval 0).re = 0 := by
  change (boundaryCayleyArrayPolynomial boundaryCayleyZeroArray).roots.filter (fun z => ‖z‖ = 1) = 0 ∧
    ((boundaryCayleyArrayPolynomial boundaryCayleyZeroArray).eval 0).re = 0
  rw [zero_array_polynomial]
  simp
example (s : ℕ) :
    let W := boundaryCayleyArrayPolynomial (boundaryCayleyKnownPoleOutput (monomialResult s))
    W.roots.filter (fun z => ‖z‖ = 1) = 0 ∧ (W.eval 0).re = 0 := by
  change (boundaryCayleyArrayPolynomial boundaryCayleyZeroArray).roots.filter (fun z => ‖z‖ = 1) = 0 ∧
    ((boundaryCayleyArrayPolynomial boundaryCayleyZeroArray).eval 0).re = 0
  rw [zero_array_polynomial]
  simp
example (s : ℕ) :
    let W := boundaryCayleyArrayPolynomial (boundaryCayleyKnownPoleOutput (quadraticMonomialResult s))
    W.roots.filter (fun z => ‖z‖ = 1) = 0 ∧ (W.eval 0).re = 0 := by
  change (boundaryCayleyArrayPolynomial boundaryCayleyZeroArray).roots.filter (fun z => ‖z‖ = 1) = 0 ∧
    ((boundaryCayleyArrayPolynomial boundaryCayleyZeroArray).eval 0).re = 0
  rw [zero_array_polynomial]
  simp
example (s : ℕ) :
    let W := boundaryCayleyArrayPolynomial (boundaryCayleyKnownPoleOutput (rotatedMonomialResult s))
    W.roots.filter (fun z => ‖z‖ = 1) = 0 ∧ (W.eval 0).re = 0 := by
  change (boundaryCayleyArrayPolynomial boundaryCayleyZeroArray).roots.filter (fun z => ‖z‖ = 1) = 0 ∧
    ((boundaryCayleyArrayPolynomial boundaryCayleyZeroArray).eval 0).re = 0
  rw [zero_array_polynomial]
  simp
example (s : ℕ) :
    let W := boundaryCayleyArrayPolynomial (boundaryCayleyKnownPoleOutput (redundantRotationResult s))
    W.roots.filter (fun z => ‖z‖ = 1) = 0 ∧ (W.eval 0).re = 0 := by
  change (boundaryCayleyArrayPolynomial boundaryCayleyZeroArray).roots.filter (fun z => ‖z‖ = 1) = 0 ∧
    ((boundaryCayleyArrayPolynomial boundaryCayleyZeroArray).eval 0).re = 0
  rw [zero_array_polynomial]
  simp

end Qatlib.Tests.QSPBoundaryCayleyKnownPoleRegression
