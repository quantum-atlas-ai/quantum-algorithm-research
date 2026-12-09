import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleySquare
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyCircle
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyEndpoint
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyFiniteModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleySqrt
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyWords
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyScale
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyFiniteEndpoint
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyPoleModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyPoleRecognize
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyPoleGeometry
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyPoleSource
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyPoleFinite
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyCanonical
import Mathlib.Tactic.NormNum
import Qatlib.Concepts.LaurentPolys.CircleComplement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon

/-! Whole-block Cayley recognition: independent complete contract expectations,
actual original integer inputs, non-rational-root and repeated-root fixtures,
and explicit rejection of unsupported or invalid branches. -/
set_option autoImplicit false
set_option maxRecDepth 30000
noncomputable section
namespace Qatlib.Tests.QSPBoundaryCayleyRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation Polynomial

-- Independent literal full local G1, not a reference to the contract alias.
example :
  ∀ (p : BoundaryCayleyInput) (b : BoundaryCayleyBlock),
    boundaryCayleyRecognize p = some b →
      0 < p.denominator ∧
      b = boundaryCayleyCandidate (boundaryCayleyDefect p) ∧
      boundaryCayleySquareTest (boundaryCayleyDefect p) :=
  boundary_cayley_recognize_success
#print axioms boundary_cayley_recognize_success

-- Independent literal full local G2, including the entire quartic identity.
example :
  ∀ q : BoundaryCayleyQuartic, boundaryCayleySquareTest q →
    C (64*q.c4^3) * boundaryCayleyQuarticPolynomial q =
      boundaryCayleyQuadratic (boundaryCayleyCandidate q)^2 :=
  boundary_cayley_square_identity
#print axioms boundary_cayley_square_identity

-- Independent literal full local G3; the Cayley pole is not silently lost.
example :
  ∀ b : BoundaryCayleyBlock, 0 < b.u → 0 ≤ b.v^2-4*b.u*b.w →
    0 < boundaryCayleyOriginSq b ∧
    (boundaryCayleyReverse b).eval 1 ≠ 0 ∧
    (boundaryCayleyNormalized b).eval 0 = 1 ∧
    ∀ z : ℂ, (boundaryCayleyReverse b).eval z = 0 → ‖z‖ = 1 :=
  boundary_cayley_circle_geometry
#print axioms boundary_cayley_circle_geometry

-- Independent literal full local G4: the ORIGINAL unscaled input, every
-- circle point (including z=1), positive origin, degree, and every root.
example :
  ∀ (p : BoundaryCayleyInput) (b : BoundaryCayleyBlock),
    boundaryCayleyRecognize p = some b →
      0 < boundaryCayleyScaleSq p b ∧
      (boundaryCayleyComplement p b).natDegree ≤ 2 ∧
      ((boundaryCayleyComplement p b).eval 0).im = 0 ∧
      0 < ((boundaryCayleyComplement p b).eval 0).re ∧
      (∀ z : ℂ, ‖z‖ = 1 →
        ‖(boundaryCayleyInputPolynomial p).eval z‖^2 +
          ‖(boundaryCayleyComplement p b).eval z‖^2 = 1) ∧
      (∀ z : ℂ, (boundaryCayleyComplement p b).eval z = 0 → ‖z‖ = 1) :=
  boundary_cayley_complement_certificate
#print axioms boundary_cayley_complement_certificate

-- The exact full G4 conclusion, instantiated below only from actual execution.
private def ComplementFacts (p : BoundaryCayleyInput) (b : BoundaryCayleyBlock) : Prop :=
  0 < boundaryCayleyScaleSq p b ∧
  (boundaryCayleyComplement p b).natDegree ≤ 2 ∧
  ((boundaryCayleyComplement p b).eval 0).im = 0 ∧
  0 < ((boundaryCayleyComplement p b).eval 0).re ∧
  (∀ z : ℂ, ‖z‖ = 1 →
    ‖(boundaryCayleyInputPolynomial p).eval z‖^2 +
      ‖(boundaryCayleyComplement p b).eval z‖^2 = 1) ∧
  (∀ z : ℂ, (boundaryCayleyComplement p b).eval z = 0 → ‖z‖ = 1)

-- A has an entire quadratic block with non-rational Cayley root positions.
private def inputA : BoundaryCayleyInput := ⟨-12, 0, 48, 0, 27, 0, 65⟩
private def blockA : BoundaryCayleyBlock := ⟨524288, 0, -1835008⟩
-- B has genuinely complex input coefficients and a nonzero recovered linear term.
private def inputB : BoundaryCayleyInput := ⟨-12, 0, 0, 48, -27, 0, 65⟩
private def blockB : BoundaryCayleyBlock := ⟨1280000, -4608000, 1280000⟩
-- C has a repeated boundary root, with zero recovered discriminant.
private def inputC : BoundaryCayleyInput := ⟨-2, 0, -9, 0, 18, 0, 25⟩
private def blockC : BoundaryCayleyBlock := ⟨2654208, 0, 0⟩
-- D has squared scale 3/64, so its positive algebraic scale is genuinely
-- irrational; the finite result does not pretend to encode that square root.
private def inputD : BoundaryCayleyInput := ⟨-1, 0, -6, 0, 3, 0, 8⟩
private def blockD : BoundaryCayleyBlock := ⟨18432, 0, 0⟩

example : boundaryCayleyDefect inputA = ⟨3136, 0, -1792, 0, 256⟩ := by decide
example : boundaryCayleyDefect inputB = ⟨400, -2880, 5984, -2880, 400⟩ := by decide
example : boundaryCayleyDefect inputC = ⟨0, 0, 0, 0, 576⟩ := by decide

private theorem inputA_recognized : boundaryCayleyRecognize inputA = some blockA := by decide
private theorem inputB_recognized : boundaryCayleyRecognize inputB = some blockB := by decide
private theorem inputC_recognized : boundaryCayleyRecognize inputC = some blockC := by decide
example : boundaryCayleyDefect inputD = ⟨0, 0, 0, 0, 48⟩ := by decide
private theorem inputD_recognized : boundaryCayleyRecognize inputD = some blockD := by decide

example : boundaryCayleyScaleSq inputA blockA = (324:ℝ)/4225 := by
  norm_num [boundaryCayleyScaleSq, boundaryCayleyDefect, boundaryCayleyOriginSq, inputA, blockA]
example : boundaryCayleyScaleSq inputB blockB = (324:ℝ)/4225 := by
  norm_num [boundaryCayleyScaleSq, boundaryCayleyDefect, boundaryCayleyOriginSq, inputB, blockB]
example : boundaryCayleyScaleSq inputC blockC = (36:ℝ)/625 := by
  norm_num [boundaryCayleyScaleSq, boundaryCayleyDefect, boundaryCayleyOriginSq, inputC, blockC]
example : blockC.v^2-4*blockC.u*blockC.w = 0 := by decide
example : boundaryCayleyScaleSq inputD blockD = (3:ℝ)/64 := by
  norm_num [boundaryCayleyScaleSq, boundaryCayleyDefect, boundaryCayleyOriginSq, inputD, blockD]

-- Successful execution, rather than a supplied root or square certificate,
-- produces all hypotheses of the complete G3 geometry consumer.
private theorem geometry_from_execution (p : BoundaryCayleyInput) (b : BoundaryCayleyBlock)
    (h : boundaryCayleyRecognize p = some b) :
    0 < boundaryCayleyOriginSq b ∧
    (boundaryCayleyReverse b).eval 1 ≠ 0 ∧
    (boundaryCayleyNormalized b).eval 0 = 1 ∧
    ∀ z : ℂ, (boundaryCayleyReverse b).eval z = 0 → ‖z‖ = 1 := by
  obtain ⟨_, rfl, ht⟩ := boundary_cayley_recognize_success p b h
  exact boundary_cayley_circle_geometry _
    (boundary_cayley_candidate_u_pos _ ht)
    (boundary_cayley_candidate_discriminant_nonneg _ ht)

example : 0 < boundaryCayleyOriginSq blockA ∧
    (boundaryCayleyReverse blockA).eval 1 ≠ 0 ∧
    (boundaryCayleyNormalized blockA).eval 0 = 1 ∧
    ∀ z : ℂ, (boundaryCayleyReverse blockA).eval z = 0 → ‖z‖ = 1 :=
  geometry_from_execution inputA blockA inputA_recognized
example : 0 < boundaryCayleyOriginSq blockB ∧
    (boundaryCayleyReverse blockB).eval 1 ≠ 0 ∧
    (boundaryCayleyNormalized blockB).eval 0 = 1 ∧
    ∀ z : ℂ, (boundaryCayleyReverse blockB).eval z = 0 → ‖z‖ = 1 :=
  geometry_from_execution inputB blockB inputB_recognized
example : 0 < boundaryCayleyOriginSq blockC ∧
    (boundaryCayleyReverse blockC).eval 1 ≠ 0 ∧
    (boundaryCayleyNormalized blockC).eval 0 = 1 ∧
    ∀ z : ℂ, (boundaryCayleyReverse blockC).eval z = 0 → ‖z‖ = 1 :=
  geometry_from_execution inputC blockC inputC_recognized

-- Each original input calls the COMPLETE G4 with its own actual producer
-- result. No roots, exact complement, or circle certificate is an input.
example : ComplementFacts inputA blockA :=
  boundary_cayley_complement_certificate inputA blockA inputA_recognized
example : ComplementFacts inputB blockB :=
  boundary_cayley_complement_certificate inputB blockB inputB_recognized
example : ComplementFacts inputC blockC :=
  boundary_cayley_complement_certificate inputC blockC inputC_recognized
example : ComplementFacts inputD blockD :=
  boundary_cayley_complement_certificate inputD blockD inputD_recognized

-- z=1 is an actual all-circle endpoint, not an unhandled Cayley-coordinate
-- exception. The same original complex input and same actual block are used.
example : ‖(boundaryCayleyInputPolynomial inputB).eval 1‖^2 +
    ‖(boundaryCayleyComplement inputB blockB).eval 1‖^2 = 1 :=
  (boundary_cayley_complement_certificate inputB blockB inputB_recognized).2.2.2.2.1 1
    (by simp)

-- Unsupported A=0 / Cayley-pole branch is explicitly rejected on original P.
example : boundaryCayleyRecognize ⟨1, 0, 0, 0, 1, 0, 2⟩ = none := by decide
-- A zero denominator is checked by the executable producer itself.
example : boundaryCayleyRecognize ⟨-12, 0, 48, 0, 27, 0, 0⟩ = none := by decide
-- A nonsquare with nonnegative discriminant fails an exact equality test.
example : boundaryCayleySquare? ⟨1, 0, -1, 0, 1⟩ = none := by decide
-- A perfect quartic square with no real Cayley roots is not accepted.
example : boundaryCayleySquare? ⟨1, 0, 2, 0, 1⟩ = none := by decide
-- The original zero input has that last unsupported defect, and is rejected.
example : boundaryCayleyRecognize ⟨0, 0, 0, 0, 0, 0, 1⟩ = none := by decide

end Qatlib.Tests.QSPBoundaryCayleyRegression

namespace Qatlib.Tests.QSPBoundaryCayleyRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation Polynomial

-- Finite execution uses an integer quotient and Nat.sqrt, not a real sqrt oracle.
example : boundaryCayleySqrtRun 1 1 0 = ⟨5, 1024, 32⟩ := by decide +kernel
example : boundaryCayleySqrtRun 2 1 0 = ⟨5, 2048, 45⟩ := by decide +kernel
example : boundaryCayleySqrtRun 9 4 0 = ⟨7, 36864, 192⟩ := by decide +kernel
-- A tiny positive ratio on a denominator whose VALUE, not bit length, is huge.
example : boundaryCayleySqrtRun 1 (2^120+1) 0 =
    ⟨125, 2^130-1024, 2^65-1⟩ := by decide +kernel

private def finiteA (s : ℕ) : BoundaryCayleyFiniteResult :=
  boundaryCayleyFiniteBuild inputA blockA s
private def finiteB (s : ℕ) : BoundaryCayleyFiniteResult :=
  boundaryCayleyFiniteBuild inputB blockB s
private def finiteC (s : ℕ) : BoundaryCayleyFiniteResult :=
  boundaryCayleyFiniteBuild inputC blockC s
private def finiteD (s : ℕ) : BoundaryCayleyFiniteResult :=
  boundaryCayleyFiniteBuild inputD blockD s

private theorem finiteA_from_run (s : ℕ) :
    boundaryCayleyFiniteRun inputA s = some (finiteA s) := by
  simp only [boundaryCayleyFiniteRun, inputA_recognized, finiteA]
private theorem finiteB_from_run (s : ℕ) :
    boundaryCayleyFiniteRun inputB s = some (finiteB s) := by
  simp only [boundaryCayleyFiniteRun, inputB_recognized, finiteB]
private theorem finiteC_from_run (s : ℕ) :
    boundaryCayleyFiniteRun inputC s = some (finiteC s) := by
  simp only [boundaryCayleyFiniteRun, inputC_recognized, finiteC]
private theorem finiteD_from_run (s : ℕ) :
    boundaryCayleyFiniteRun inputD s = some (finiteD s) := by
  simp only [boundaryCayleyFiniteRun, inputD_recognized, finiteD]

-- Ground words were independently computed with Python's integer isqrt; Lean
-- checks the actual program, including the shared scale of all coefficients.
example : (finiteA 0).root =
    ⟨101, 15909176333508701630254930875617770, 126131583409979840⟩ := by decide +kernel
example : (finiteA 0).output = ⟨101, #v[
    (702083409357173206373829181440, 0),
    (-780092677063525784859810201600, 0),
    (702083409357173206373829181440, 0)]⟩ := by decide +kernel
example : (finiteB 0).root =
    ⟨105, 279877189872505087727070462990413686, 529034204822812083⟩ := by decide +kernel
example : (finiteB 0).output = ⟨105, #v[
    (11233334549714771305562112000000, 0),
    (0, -12481482833016412561735680000000),
    (-11233334549714771305562112000000, 0)]⟩ := by decide +kernel
example : (finiteC 0).root =
    ⟨103, 119360814816567690993463346256226635, 345486345340257537⟩ := by decide +kernel
example : (finiteC 0).output = ⟨103, #v[
    (2433889152438200448385724448768, 0),
    (4867778304876400896771448897536, 0),
    (2433889152438200448385724448768, 0)]⟩ := by decide +kernel
example : (finiteD 0).root =
    ⟨71, 2264179312821911796797666, 1504719014574⟩ := by decide +kernel
example : (finiteD 0).output = ⟨71, #v[
    (511211167518006706176, 0),
    (1022422335036013412352, 0),
    (511211167518006706176, 0)]⟩ := by decide +kernel

-- Invalid and unsupported original inputs still fail before square-root work.
example (s : ℕ) : boundaryCayleyFiniteRun ⟨1, 0, 0, 0, 1, 0, 2⟩ s = none := by
  have h : boundaryCayleyRecognize ⟨1, 0, 0, 0, 1, 0, 2⟩ = none := by decide
  simp only [boundaryCayleyFiniteRun, h]
example (s : ℕ) : boundaryCayleyFiniteRun ⟨-12, 0, 48, 0, 27, 0, 0⟩ s = none := by
  have h : boundaryCayleyRecognize ⟨-12, 0, 48, 0, 27, 0, 0⟩ = none := by decide
  simp only [boundaryCayleyFiniteRun, h]
example (s : ℕ) : boundaryCayleyFiniteRun ⟨0, 0, 0, 0, 0, 0, 1⟩ s = none := by
  have h : boundaryCayleyRecognize ⟨0, 0, 0, 0, 0, 0, 1⟩ = none := by decide
  simp only [boundaryCayleyFiniteRun, h]
-- Degree-loss / nonsquare and a square with negative discriminant also fail.
example (s : ℕ) : boundaryCayleyFiniteRun ⟨1, 0, -1, 0, 0, 0, 2⟩ s = none := by
  have h : boundaryCayleyRecognize ⟨1, 0, -1, 0, 0, 0, 2⟩ = none := by decide
  simp only [boundaryCayleyFiniteRun, h]
example (s : ℕ) : boundaryCayleyFiniteRun ⟨-3, 0, 24, 0, 27, 0, 50⟩ s = none := by
  have h : boundaryCayleyRecognize ⟨-3, 0, 24, 0, 27, 0, 50⟩ = none := by decide
  simp only [boundaryCayleyFiniteRun, h]

-- Independent literal expectations for the distinct, frozen finite-output contracts.
example :
  ∀ n d s : ℕ, 0 < n → 0 < d →
    let r := boundaryCayleySqrtRun n d s
    r.precision = s+d.size+4 ∧
    0 < r.word ∧
    r.word^2*d ≤ n*2^(2*r.precision) ∧
    n*2^(2*r.precision) < (r.word+1)^2*d ∧
    0 < boundaryCayleySqrtValue r ∧
    boundaryCayleySqrtValue r ≤ Real.sqrt ((n : ℝ)/d) ∧
    Real.sqrt ((n : ℝ)/d)-boundaryCayleySqrtValue r <
      Real.sqrt ((n : ℝ)/d)/(2:ℝ)^(s+4) :=
  boundary_cayley_sqrt_certificate
#print axioms boundary_cayley_sqrt_certificate

example :
  ∀ b : BoundaryCayleyBlock, 0 < boundaryCayleyOriginSq b →
    boundaryCayleyWordPolynomial b =
      C (boundaryCayleyOriginSq b : ℂ)*boundaryCayleyNormalized b ∧
    (boundaryCayleyWordPolynomial b).roots = (boundaryCayleyReverse b).roots :=
  boundary_cayley_words_certificate
#print axioms boundary_cayley_words_certificate

example :
  ∀ (p : BoundaryCayleyInput) (b : BoundaryCayleyBlock),
    boundaryCayleyRecognize p = some b →
      0 < boundaryCayleySqrtNumerator p ∧
      0 < boundaryCayleySqrtDenominator p b ∧
      C (Real.sqrt ((boundaryCayleySqrtNumerator p : ℝ)/
        (boundaryCayleySqrtDenominator p b : ℝ)) : ℂ)*boundaryCayleyWordPolynomial b =
          boundaryCayleyComplement p b :=
  boundary_cayley_scale_certificate
#print axioms boundary_cayley_scale_certificate

example :
  ∀ (p : BoundaryCayleyInput) (s : ℕ) (r : BoundaryCayleyFiniteResult),
    boundaryCayleyFiniteRun p s = some r →
      boundaryCayleyRecognize p = some r.block ∧
      r.root = boundaryCayleySqrtRun (boundaryCayleySqrtNumerator p)
        (boundaryCayleySqrtDenominator p r.block) s ∧
      r.output.precision = s+(boundaryCayleySqrtDenominator p r.block).size+4 ∧
      0 < r.root.word ∧
      (boundaryCayleyArrayPolynomial r.output).natDegree ≤ 2 ∧
      ((boundaryCayleyArrayPolynomial r.output).eval 0).im = 0 ∧
      0 < ((boundaryCayleyArrayPolynomial r.output).eval 0).re ∧
      (boundaryCayleyArrayPolynomial r.output).roots =
        (boundaryCayleyReverse r.block).roots ∧
      (∀ z : ℂ, (boundaryCayleyArrayPolynomial r.output).eval z = 0 → ‖z‖ = 1) ∧
      (∀ z : ℂ, ‖z‖ = 1 →
        circleResidual (boundaryCayleyInputPolynomial p)
          (boundaryCayleyArrayPolynomial r.output) z ≤ 1/(2:ℝ)^s) :=
  boundary_cayley_finite_certificate
#print axioms boundary_cayley_finite_certificate

-- This is the COMPLETE finite G4 conclusion, including exact root multiplicities.
private def FiniteFacts (p : BoundaryCayleyInput) (s : ℕ)
    (r : BoundaryCayleyFiniteResult) : Prop :=
  boundaryCayleyRecognize p = some r.block ∧
  r.root = boundaryCayleySqrtRun (boundaryCayleySqrtNumerator p)
    (boundaryCayleySqrtDenominator p r.block) s ∧
  r.output.precision = s+(boundaryCayleySqrtDenominator p r.block).size+4 ∧
  0 < r.root.word ∧
  (boundaryCayleyArrayPolynomial r.output).natDegree ≤ 2 ∧
  ((boundaryCayleyArrayPolynomial r.output).eval 0).im = 0 ∧
  0 < ((boundaryCayleyArrayPolynomial r.output).eval 0).re ∧
  (boundaryCayleyArrayPolynomial r.output).roots =
    (boundaryCayleyReverse r.block).roots ∧
  (∀ z : ℂ, (boundaryCayleyArrayPolynomial r.output).eval z = 0 → ‖z‖ = 1) ∧
  (∀ z : ℂ, ‖z‖ = 1 →
    circleResidual (boundaryCayleyInputPolynomial p)
      (boundaryCayleyArrayPolynomial r.output) z ≤ 1/(2:ℝ)^s)

-- Each same exact original input drives an actual dyadic output at EVERY s.
example : ∀ s : ℕ, FiniteFacts inputA s (finiteA s) :=
  fun s => boundary_cayley_finite_certificate inputA s (finiteA s) (finiteA_from_run s)
example : ∀ s : ℕ, FiniteFacts inputB s (finiteB s) :=
  fun s => boundary_cayley_finite_certificate inputB s (finiteB s) (finiteB_from_run s)
example : ∀ s : ℕ, FiniteFacts inputC s (finiteC s) :=
  fun s => boundary_cayley_finite_certificate inputC s (finiteC s) (finiteC_from_run s)
example : ∀ s : ℕ, FiniteFacts inputD s (finiteD s) :=
  fun s => boundary_cayley_finite_certificate inputD s (finiteD s) (finiteD_from_run s)

-- The actual complex dyadic output includes the omitted Cayley-coordinate pole.
example (s : ℕ) : circleResidual (boundaryCayleyInputPolynomial inputB)
    (boundaryCayleyArrayPolynomial (finiteB s).output) 1 ≤ 1/(2:ℝ)^s := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hres⟩ :=
    boundary_cayley_finite_certificate inputB s (finiteB s) (finiteB_from_run s)
  exact hres 1 (by simp)

end Qatlib.Tests.QSPBoundaryCayleyRegression

namespace Qatlib.Tests.QSPBoundaryCayleyRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation Polynomial

-- The omitted Cayley-pole branches use their OWN positive scale packet.
private def poleSimpleInput : BoundaryCayleyInput := ⟨1, 0, 0, 0, 1, 0, 2⟩
private def poleDoubleInput : BoundaryCayleyInput := ⟨-1, 0, 6, 0, 3, 0, 8⟩
private def poleComplexInput : BoundaryCayleyInput := ⟨256, -144, 288, 288, 81, -144, 625⟩
private def poleSimplePacket : BoundaryCayleyPolePacket :=
  ⟨.quadratic, ⟨0, 32, 0⟩, 1, 4194304⟩
private def poleDoublePacket : BoundaryCayleyPolePacket :=
  ⟨.constant, ⟨0, 0, 1⟩, 48, 1024⟩
private def poleComplexPacket : BoundaryCayleyPolePacket :=
  ⟨.quadratic, ⟨0, 1440000, -403200⟩, 1, 40251064320000000000000000⟩

example : boundaryCayleyDefect poleSimpleInput = ⟨0, 0, 16, 0, 0⟩ := by decide
example : boundaryCayleyDefect poleDoubleInput = ⟨48, 0, 0, 0, 0⟩ := by decide
example : boundaryCayleyDefect poleComplexInput = ⟨56448, -403200, 720000, 0, 0⟩ := by decide
example : boundaryCayleyOriginSq poleComplexPacket.block = 2236170240000 := by decide

private theorem poleSimple_recognized :
    boundaryCayleyPoleRecognize poleSimpleInput = some poleSimplePacket := by decide
private theorem poleDouble_recognized :
    boundaryCayleyPoleRecognize poleDoubleInput = some poleDoublePacket := by decide
private theorem poleComplex_recognized :
    boundaryCayleyPoleRecognize poleComplexInput = some poleComplexPacket := by decide

private def poleSimpleFinite (s : ℕ) : BoundaryCayleyPoleFiniteResult :=
  boundaryCayleyPoleFiniteBuild poleSimplePacket s
private def poleDoubleFinite (s : ℕ) : BoundaryCayleyPoleFiniteResult :=
  boundaryCayleyPoleFiniteBuild poleDoublePacket s
private def poleComplexFinite (s : ℕ) : BoundaryCayleyPoleFiniteResult :=
  boundaryCayleyPoleFiniteBuild poleComplexPacket s
private theorem poleSimple_from_run (s : ℕ) :
    boundaryCayleyPoleFiniteRun poleSimpleInput s = some (poleSimpleFinite s) := by
  simp only [boundaryCayleyPoleFiniteRun, poleSimple_recognized, poleSimpleFinite]
private theorem poleDouble_from_run (s : ℕ) :
    boundaryCayleyPoleFiniteRun poleDoubleInput s = some (poleDoubleFinite s) := by
  simp only [boundaryCayleyPoleFiniteRun, poleDouble_recognized, poleDoubleFinite]
private theorem poleComplex_from_run (s : ℕ) :
    boundaryCayleyPoleFiniteRun poleComplexInput s = some (poleComplexFinite s) := by
  simp only [boundaryCayleyPoleFiniteRun, poleComplex_recognized, poleComplexFinite]

-- Python integer isqrt supplied independent expected words; kernel reduction
-- checks the ACTUAL new packet, sqrt, and complete uniformly scaled arrays.
example : (poleSimpleFinite 0).root = ⟨27, 4294967296, 65536⟩ := by decide +kernel
example : (poleSimpleFinite 0).output =
    ⟨27, #v[(67108864, 0), (0, 0), (-67108864, 0)]⟩ := by decide +kernel
example : (poleDoubleFinite 0).root = ⟨15, 50331648, 7094⟩ := by decide +kernel
example : (poleDoubleFinite 0).output =
    ⟨15, #v[(7094, 0), (-14188, 0), (7094, 0)]⟩ := by decide +kernel
example : (poleComplexFinite 0).root =
    ⟨90, 38073416610363282397754669537, 195124105661917⟩ := by decide +kernel
example : (poleComplexFinite 0).output = ⟨90, #v[
    (436330718187794296750080000, 0),
    (-63442745374486411100160000, -226581233480308611072000000),
    (-372887972813307885649920000, 226581233480308611072000000)]⟩ := by decide +kernel

-- No invalid denominator, old A>0 branch, saturated zero complement,
-- nonsquare quadratic defect, or negative quadratic leading coefficient leaks in.
example (s : ℕ) : boundaryCayleyPoleFiniteRun ⟨1, 0, 0, 0, 1, 0, 0⟩ s = none := by
  have h : boundaryCayleyPoleRecognize ⟨1, 0, 0, 0, 1, 0, 0⟩ = none := by decide
  simp only [boundaryCayleyPoleFiniteRun, h]
example (s : ℕ) : boundaryCayleyPoleFiniteRun inputA s = none := by
  have h : boundaryCayleyPoleRecognize inputA = none := by decide
  simp only [boundaryCayleyPoleFiniteRun, h]
example (s : ℕ) : boundaryCayleyPoleFiniteRun ⟨1, 0, 0, 0, 0, 0, 1⟩ s = none := by
  have h : boundaryCayleyPoleRecognize ⟨1, 0, 0, 0, 0, 0, 1⟩ = none := by decide
  simp only [boundaryCayleyPoleFiniteRun, h]
example (s : ℕ) : boundaryCayleyPoleFiniteRun ⟨1, 0, 1, 0, 0, 0, 2⟩ s = none := by
  have h : boundaryCayleyPoleRecognize ⟨1, 0, 1, 0, 0, 0, 2⟩ = none := by decide
  simp only [boundaryCayleyPoleFiniteRun, h]
example (s : ℕ) : boundaryCayleyPoleFiniteRun ⟨3, 0, 0, 0, -1, 0, 2⟩ s = none := by
  have h : boundaryCayleyPoleRecognize ⟨3, 0, 0, 0, -1, 0, 2⟩ = none := by decide
  simp only [boundaryCayleyPoleFiniteRun, h]

-- Complete literal expectations for the distinct frozen pole G1-G4.
example :
  ∀ (p : BoundaryCayleyInput) (a : BoundaryCayleyPolePacket),
    boundaryCayleyPoleRecognize p = some a →
      0 < p.denominator ∧
      (boundaryCayleyDefect p).c4 = 0 ∧
      (boundaryCayleyDefect p).c3 = 0 ∧
      ((0 < (boundaryCayleyDefect p).c2 ∧
        (boundaryCayleyDefect p).c1^2 =
          4*(boundaryCayleyDefect p).c2*(boundaryCayleyDefect p).c0 ∧
        a = boundaryCayleyPoleQuadraticPacket p) ∨
       ((boundaryCayleyDefect p).c2 = 0 ∧
        (boundaryCayleyDefect p).c1 = 0 ∧
        0 < (boundaryCayleyDefect p).c0 ∧
        a = boundaryCayleyPoleConstantPacket p)) ∧
      a.block.u = 0 ∧
      0 < boundaryCayleyOriginSq a.block ∧
      0 < a.numerator ∧ 0 < a.denominator :=
  boundary_cayley_pole_recognize_certificate
#print axioms boundary_cayley_pole_recognize_certificate

example :
  ∀ b : BoundaryCayleyBlock, b.u = 0 → 0 < boundaryCayleyOriginSq b →
    (boundaryCayleyReverse b).eval 1 = 0 ∧
    (boundaryCayleyNormalized b).eval 0 = 1 ∧
    ‖boundaryCayleyPoleRoot b‖ = 1 ∧
    (boundaryCayleyReverse b).roots =
      ({(1 : ℂ)} : Multiset ℂ)+{boundaryCayleyPoleRoot b} ∧
    ∀ z : ℂ, (boundaryCayleyReverse b).eval z = 0 → ‖z‖ = 1 :=
  boundary_cayley_pole_geometry_certificate
#print axioms boundary_cayley_pole_geometry_certificate

example :
  ∀ (p : BoundaryCayleyInput) (a : BoundaryCayleyPolePacket),
    boundaryCayleyPoleRecognize p = some a →
      (boundaryCayleyPoleComplement a).natDegree ≤ 2 ∧
      ((boundaryCayleyPoleComplement a).eval 0).im = 0 ∧
      0 < ((boundaryCayleyPoleComplement a).eval 0).re ∧
      (boundaryCayleyPoleComplement a).roots = (boundaryCayleyReverse a.block).roots ∧
      (∀ z : ℂ, ‖z‖ = 1 →
        ‖(boundaryCayleyInputPolynomial p).eval z‖^2 +
          ‖(boundaryCayleyPoleComplement a).eval z‖^2 = 1) ∧
      (∀ z : ℂ, (boundaryCayleyPoleComplement a).eval z = 0 → ‖z‖ = 1) :=
  boundary_cayley_pole_complement_certificate
#print axioms boundary_cayley_pole_complement_certificate

example :
  ∀ (p : BoundaryCayleyInput) (s : ℕ) (r : BoundaryCayleyPoleFiniteResult),
    boundaryCayleyPoleFiniteRun p s = some r →
      boundaryCayleyPoleRecognize p = some r.packet ∧
      r.root = boundaryCayleySqrtRun r.packet.numerator r.packet.denominator s ∧
      r.output.precision = s+r.packet.denominator.size+4 ∧
      0 < r.root.word ∧
      (boundaryCayleyArrayPolynomial r.output).natDegree ≤ 2 ∧
      ((boundaryCayleyArrayPolynomial r.output).eval 0).im = 0 ∧
      0 < ((boundaryCayleyArrayPolynomial r.output).eval 0).re ∧
      (boundaryCayleyArrayPolynomial r.output).roots =
        (boundaryCayleyReverse r.packet.block).roots ∧
      (∀ z : ℂ, (boundaryCayleyArrayPolynomial r.output).eval z = 0 → ‖z‖ = 1) ∧
      (∀ z : ℂ, ‖z‖ = 1 →
        circleResidual (boundaryCayleyInputPolynomial p)
          (boundaryCayleyArrayPolynomial r.output) z ≤ 1/(2:ℝ)^s) :=
  boundary_cayley_pole_finite_certificate
#print axioms boundary_cayley_pole_finite_certificate

private def PoleComplementFacts (p : BoundaryCayleyInput)
    (a : BoundaryCayleyPolePacket) : Prop :=
  (boundaryCayleyPoleComplement a).natDegree ≤ 2 ∧
  ((boundaryCayleyPoleComplement a).eval 0).im = 0 ∧
  0 < ((boundaryCayleyPoleComplement a).eval 0).re ∧
  (boundaryCayleyPoleComplement a).roots = (boundaryCayleyReverse a.block).roots ∧
  (∀ z : ℂ, ‖z‖ = 1 →
    ‖(boundaryCayleyInputPolynomial p).eval z‖^2 +
      ‖(boundaryCayleyPoleComplement a).eval z‖^2 = 1) ∧
  (∀ z : ℂ, (boundaryCayleyPoleComplement a).eval z = 0 → ‖z‖ = 1)

private def PoleFiniteFacts (p : BoundaryCayleyInput) (s : ℕ)
    (r : BoundaryCayleyPoleFiniteResult) : Prop :=
  boundaryCayleyPoleRecognize p = some r.packet ∧
  r.root = boundaryCayleySqrtRun r.packet.numerator r.packet.denominator s ∧
  r.output.precision = s+r.packet.denominator.size+4 ∧
  0 < r.root.word ∧
  (boundaryCayleyArrayPolynomial r.output).natDegree ≤ 2 ∧
  ((boundaryCayleyArrayPolynomial r.output).eval 0).im = 0 ∧
  0 < ((boundaryCayleyArrayPolynomial r.output).eval 0).re ∧
  (boundaryCayleyArrayPolynomial r.output).roots =
    (boundaryCayleyReverse r.packet.block).roots ∧
  (∀ z : ℂ, (boundaryCayleyArrayPolynomial r.output).eval z = 0 → ‖z‖ = 1) ∧
  (∀ z : ℂ, ‖z‖ = 1 →
    circleResidual (boundaryCayleyInputPolynomial p)
      (boundaryCayleyArrayPolynomial r.output) z ≤ 1/(2:ℝ)^s)

example : PoleComplementFacts poleSimpleInput poleSimplePacket :=
  boundary_cayley_pole_complement_certificate poleSimpleInput poleSimplePacket poleSimple_recognized
example : PoleComplementFacts poleDoubleInput poleDoublePacket :=
  boundary_cayley_pole_complement_certificate poleDoubleInput poleDoublePacket poleDouble_recognized
example : PoleComplementFacts poleComplexInput poleComplexPacket :=
  boundary_cayley_pole_complement_certificate poleComplexInput poleComplexPacket poleComplex_recognized

-- Every s is generated from the same original input, not a hand-supplied Q or roots.
example : ∀ s : ℕ, PoleFiniteFacts poleSimpleInput s (poleSimpleFinite s) :=
  fun s => boundary_cayley_pole_finite_certificate poleSimpleInput s (poleSimpleFinite s) (poleSimple_from_run s)
example : ∀ s : ℕ, PoleFiniteFacts poleDoubleInput s (poleDoubleFinite s) :=
  fun s => boundary_cayley_pole_finite_certificate poleDoubleInput s (poleDoubleFinite s) (poleDouble_from_run s)
example : ∀ s : ℕ, PoleFiniteFacts poleComplexInput s (poleComplexFinite s) :=
  fun s => boundary_cayley_pole_finite_certificate poleComplexInput s (poleComplexFinite s) (poleComplex_from_run s)

private def poleRho : ℂ := ((-288:ℂ)-175*Complex.I)/337
private theorem poleSimple_root : boundaryCayleyPoleRoot poleSimplePacket.block = -1 := by
  apply Complex.ext <;> norm_num [boundaryCayleyPoleRoot, poleSimplePacket, Complex.div_re, Complex.div_im, Complex.normSq_apply]
private theorem poleDouble_root : boundaryCayleyPoleRoot poleDoublePacket.block = 1 := by
  apply Complex.ext <;> norm_num [boundaryCayleyPoleRoot, poleDoublePacket, Complex.div_re, Complex.div_im, Complex.normSq_apply]
private theorem poleComplex_root : boundaryCayleyPoleRoot poleComplexPacket.block = poleRho := by
  apply Complex.ext <;> norm_num [boundaryCayleyPoleRoot, poleComplexPacket, poleRho, Complex.div_re, Complex.div_im, Complex.normSq_apply]

private theorem pole_roots_from_recognition (p : BoundaryCayleyInput)
    (a : BoundaryCayleyPolePacket) (h : boundaryCayleyPoleRecognize p = some a) :
    (boundaryCayleyReverse a.block).roots =
      ({(1 : ℂ)} : Multiset ℂ)+{boundaryCayleyPoleRoot a.block} := by
  obtain ⟨_, _, _, _, hu, hS, _, _⟩ := boundary_cayley_pole_recognize_certificate p a h
  obtain ⟨_, _, _, hroots, _⟩ := boundary_cayley_pole_geometry_certificate a.block hu hS
  exact hroots

private theorem poleSimple_roots : (boundaryCayleyReverse poleSimplePacket.block).roots =
    ({(1 : ℂ)} : Multiset ℂ)+{(-1 : ℂ)} := by
  simpa only [poleSimple_root] using
    pole_roots_from_recognition poleSimpleInput poleSimplePacket poleSimple_recognized
private theorem poleDouble_roots : (boundaryCayleyReverse poleDoublePacket.block).roots =
    ({(1 : ℂ)} : Multiset ℂ)+{(1 : ℂ)} := by
  simpa only [poleDouble_root] using
    pole_roots_from_recognition poleDoubleInput poleDoublePacket poleDouble_recognized
private theorem poleComplex_roots : (boundaryCayleyReverse poleComplexPacket.block).roots =
    ({(1 : ℂ)} : Multiset ℂ)+{poleRho} := by
  simpa only [poleComplex_root] using
    pole_roots_from_recognition poleComplexInput poleComplexPacket poleComplex_recognized

-- These are exact MULTISET identities of the actual finite outputs, not root sets.
example (s : ℕ) : (boundaryCayleyArrayPolynomial (poleSimpleFinite s).output).roots =
    ({(1 : ℂ)} : Multiset ℂ)+{(-1 : ℂ)} := by
  obtain ⟨_, _, _, _, _, _, _, hroots, _, _⟩ :=
    boundary_cayley_pole_finite_certificate poleSimpleInput s (poleSimpleFinite s) (poleSimple_from_run s)
  exact hroots.trans poleSimple_roots
example (s : ℕ) : (boundaryCayleyArrayPolynomial (poleDoubleFinite s).output).roots =
    ({(1 : ℂ)} : Multiset ℂ)+{(1 : ℂ)} := by
  obtain ⟨_, _, _, _, _, _, _, hroots, _, _⟩ :=
    boundary_cayley_pole_finite_certificate poleDoubleInput s (poleDoubleFinite s) (poleDouble_from_run s)
  exact hroots.trans poleDouble_roots
example (s : ℕ) : (boundaryCayleyArrayPolynomial (poleComplexFinite s).output).roots =
    ({(1 : ℂ)} : Multiset ℂ)+{poleRho} := by
  obtain ⟨_, _, _, _, _, _, _, hroots, _, _⟩ :=
    boundary_cayley_pole_finite_certificate poleComplexInput s (poleComplexFinite s) (poleComplex_from_run s)
  exact hroots.trans poleComplex_roots

-- The actual complex comparison and every actual finite output include z=1.
example : ‖(boundaryCayleyInputPolynomial poleComplexInput).eval 1‖^2 +
    ‖(boundaryCayleyPoleComplement poleComplexPacket).eval 1‖^2 = 1 := by
  obtain ⟨_, _, _, _, hcircle, _⟩ :=
    boundary_cayley_pole_complement_certificate poleComplexInput poleComplexPacket poleComplex_recognized
  exact hcircle 1 (by simp)
example (s : ℕ) : circleResidual (boundaryCayleyInputPolynomial poleComplexInput)
    (boundaryCayleyArrayPolynomial (poleComplexFinite s).output) 1 ≤ 1/(2:ℝ)^s := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hres⟩ :=
    boundary_cayley_pole_finite_certificate poleComplexInput s (poleComplexFinite s) (poleComplex_from_run s)
  exact hres 1 (by simp)

end Qatlib.Tests.QSPBoundaryCayleyRegression

namespace Qatlib.Tests.QSPBoundaryCayleyRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation Polynomial

-- At the pole the INPUT VALUE need not be 1: only its norm is saturated.
private def poleRotInput : BoundaryCayleyInput := ⟨3, 4, 0, 0, 3, 4, 10⟩
private def poleRotPacket : BoundaryCayleyPolePacket :=
  ⟨.quadratic, ⟨0, 800, 0⟩, 1, 1638400000000⟩
example : boundaryCayleyDefect poleRotInput = ⟨0, 0, 400, 0, 0⟩ := by decide
private theorem poleRot_recognized :
    boundaryCayleyPoleRecognize poleRotInput = some poleRotPacket := by decide
private def poleRotFinite (s : ℕ) : BoundaryCayleyPoleFiniteResult :=
  boundaryCayleyPoleFiniteBuild poleRotPacket s
private theorem poleRot_from_run (s : ℕ) :
    boundaryCayleyPoleFiniteRun poleRotInput s = some (poleRotFinite s) := by
  simp only [boundaryCayleyPoleFiniteRun, poleRot_recognized, poleRotFinite]

private theorem poleRot_eval_one : (boundaryCayleyInputPolynomial poleRotInput).eval 1 =
    ((3:ℂ)+4*Complex.I)/5 := by
  norm_num [boundaryCayleyInputPolynomial, poleRotInput]; ring
example : ‖(boundaryCayleyInputPolynomial poleRotInput).eval 1‖ = 1 ∧
    (boundaryCayleyInputPolynomial poleRotInput).eval 1 ≠ 1 := by
  rw [poleRot_eval_one]
  constructor
  · apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [Complex.sq_norm]
    norm_num [Complex.normSq_apply, Complex.div_re, Complex.div_im]
  · intro h
    have hi := congrArg Complex.im h
    norm_num at hi

-- Independently calculated Python integer sqrt and complete actual dyadic array.
example : (poleRotFinite 0).root = ⟨45, 755578637259143, 27487790⟩ := by decide +kernel
example : (poleRotFinite 0).output =
    ⟨45, #v[(17592185600000, 0), (0, 0), (-17592185600000, 0)]⟩ := by decide +kernel
example : PoleComplementFacts poleRotInput poleRotPacket :=
  boundary_cayley_pole_complement_certificate poleRotInput poleRotPacket poleRot_recognized
example : ∀ s : ℕ, PoleFiniteFacts poleRotInput s (poleRotFinite s) :=
  fun s => boundary_cayley_pole_finite_certificate poleRotInput s (poleRotFinite s) (poleRot_from_run s)

-- These are consequences of the EXISTING complete contracts, not new algorithm
-- assumptions. The generic statement includes inputs with P(1) != 1.
private theorem pole_output_zero_at_one (p : BoundaryCayleyInput) (s : ℕ)
    (r : BoundaryCayleyPoleFiniteResult) (hr : boundaryCayleyPoleFiniteRun p s = some r) :
    (boundaryCayleyArrayPolynomial r.output).eval 1 = 0 ∧
    circleResidual (boundaryCayleyInputPolynomial p) (boundaryCayleyArrayPolynomial r.output) 1 = 0 := by
  obtain ⟨hrec, _, _, _, _, _, _, hroots, _, _⟩ :=
    boundary_cayley_pole_finite_certificate p s r hr
  have hH := pole_roots_from_recognition p r.packet hrec
  have hmemH : (1:ℂ) ∈ (boundaryCayleyReverse r.packet.block).roots := by
    rw [hH]
    simp
  have hmemOut : (1:ℂ) ∈ (boundaryCayleyArrayPolynomial r.output).roots := by
    rw [hroots]
    exact hmemH
  have hout : (boundaryCayleyArrayPolynomial r.output).eval 1 = 0 :=
    Polynomial.isRoot_of_mem_roots hmemOut
  obtain ⟨_, _, _, hQroots, hcircle, _⟩ :=
    boundary_cayley_pole_complement_certificate p r.packet hrec
  have hQ : (boundaryCayleyPoleComplement r.packet).eval 1 = 0 := by
    apply Polynomial.isRoot_of_mem_roots
    rw [hQroots]
    exact hmemH
  have hP : ‖(boundaryCayleyInputPolynomial p).eval 1‖^2 = 1 := by
    simpa [hQ] using hcircle 1 (by simp)
  refine ⟨hout, ?_⟩
  simp [circleResidual, hout, hP]

example (s : ℕ) : (boundaryCayleyArrayPolynomial (poleSimpleFinite s).output).eval 1 = 0 ∧
    circleResidual (boundaryCayleyInputPolynomial poleSimpleInput)
      (boundaryCayleyArrayPolynomial (poleSimpleFinite s).output) 1 = 0 :=
  pole_output_zero_at_one poleSimpleInput s (poleSimpleFinite s) (poleSimple_from_run s)
example (s : ℕ) : (boundaryCayleyArrayPolynomial (poleDoubleFinite s).output).eval 1 = 0 ∧
    circleResidual (boundaryCayleyInputPolynomial poleDoubleInput)
      (boundaryCayleyArrayPolynomial (poleDoubleFinite s).output) 1 = 0 :=
  pole_output_zero_at_one poleDoubleInput s (poleDoubleFinite s) (poleDouble_from_run s)
example (s : ℕ) : (boundaryCayleyArrayPolynomial (poleComplexFinite s).output).eval 1 = 0 ∧
    circleResidual (boundaryCayleyInputPolynomial poleComplexInput)
      (boundaryCayleyArrayPolynomial (poleComplexFinite s).output) 1 = 0 :=
  pole_output_zero_at_one poleComplexInput s (poleComplexFinite s) (poleComplex_from_run s)
example (s : ℕ) : (boundaryCayleyArrayPolynomial (poleRotFinite s).output).eval 1 = 0 ∧
    circleResidual (boundaryCayleyInputPolynomial poleRotInput)
      (boundaryCayleyArrayPolynomial (poleRotFinite s).output) 1 = 0 :=
  pole_output_zero_at_one poleRotInput s (poleRotFinite s) (poleRot_from_run s)

-- Canonical reference: independent complete literal expectations. The S below
-- is ONLY a universally quantified mathematical comparison, not a program input.
example :
  ∀ (p : BoundaryCayleyInput) (b : BoundaryCayleyBlock),
    boundaryCayleyRecognize p = some b →
      BoundaryCanonical (boundaryCayleyInputPolynomial p) (boundaryCayleyComplement p b) 2 ∧
      ∀ S : Polynomial ℂ, BoundaryCanonical (boundaryCayleyInputPolynomial p) S 2 →
        S = boundaryCayleyComplement p b :=
  boundary_cayley_canonical_certificate
#print axioms boundary_cayley_canonical_certificate

example :
  ∀ (p : BoundaryCayleyInput) (a : BoundaryCayleyPolePacket),
    boundaryCayleyPoleRecognize p = some a →
      BoundaryCanonical (boundaryCayleyInputPolynomial p) (boundaryCayleyPoleComplement a) 2 ∧
      ∀ S : Polynomial ℂ, BoundaryCanonical (boundaryCayleyInputPolynomial p) S 2 →
        S = boundaryCayleyPoleComplement a :=
  boundary_cayley_pole_canonical_certificate
#print axioms boundary_cayley_pole_canonical_certificate

example :
  ∀ (p : BoundaryCayleyInput) (s : ℕ) (r : BoundaryCayleyFiniteResult),
    boundaryCayleyFiniteRun p s = some r →
      ∀ S : Polynomial ℂ, BoundaryCanonical (boundaryCayleyInputPolynomial p) S 2 →
        (boundaryCayleyArrayPolynomial r.output).roots = S.roots :=
  boundary_cayley_finite_canonical_roots
#print axioms boundary_cayley_finite_canonical_roots

example :
  ∀ (p : BoundaryCayleyInput) (s : ℕ) (r : BoundaryCayleyPoleFiniteResult),
    boundaryCayleyPoleFiniteRun p s = some r →
      ∀ S : Polynomial ℂ, BoundaryCanonical (boundaryCayleyInputPolynomial p) S 2 →
        (boundaryCayleyArrayPolynomial r.output).roots = S.roots :=
  boundary_cayley_pole_finite_canonical_roots
#print axioms boundary_cayley_pole_finite_canonical_roots

private def CanonicalFacts (p : BoundaryCayleyInput) (Q : Polynomial ℂ) : Prop :=
  BoundaryCanonical (boundaryCayleyInputPolynomial p) Q 2 ∧
  ∀ S : Polynomial ℂ, BoundaryCanonical (boundaryCayleyInputPolynomial p) S 2 → S = Q

-- Four positive-leading-term originals retain their SAME unique exact reference.
example : CanonicalFacts inputA (boundaryCayleyComplement inputA blockA) :=
  boundary_cayley_canonical_certificate inputA blockA inputA_recognized
example : CanonicalFacts inputB (boundaryCayleyComplement inputB blockB) :=
  boundary_cayley_canonical_certificate inputB blockB inputB_recognized
example : CanonicalFacts inputC (boundaryCayleyComplement inputC blockC) :=
  boundary_cayley_canonical_certificate inputC blockC inputC_recognized
example : CanonicalFacts inputD (boundaryCayleyComplement inputD blockD) :=
  boundary_cayley_canonical_certificate inputD blockD inputD_recognized

-- The simple-pole, double-pole, and genuinely complex pole originals have their
-- OWN new comparisons, not the old u-squared zero-scale expression.
example : CanonicalFacts poleSimpleInput (boundaryCayleyPoleComplement poleSimplePacket) :=
  boundary_cayley_pole_canonical_certificate poleSimpleInput poleSimplePacket poleSimple_recognized
example : CanonicalFacts poleDoubleInput (boundaryCayleyPoleComplement poleDoublePacket) :=
  boundary_cayley_pole_canonical_certificate poleDoubleInput poleDoublePacket poleDouble_recognized
example : CanonicalFacts poleComplexInput (boundaryCayleyPoleComplement poleComplexPacket) :=
  boundary_cayley_pole_canonical_certificate poleComplexInput poleComplexPacket poleComplex_recognized

-- Actual finite outputs remain approximate: only their roots are identified
-- EXACTLY with the entire canonical root multiset, for all s and all such S.
example : ∀ (s : ℕ) (S : Polynomial ℂ),
    BoundaryCanonical (boundaryCayleyInputPolynomial inputA) S 2 →
    (boundaryCayleyArrayPolynomial (finiteA s).output).roots = S.roots :=
  fun s S hS => boundary_cayley_finite_canonical_roots inputA s (finiteA s) (finiteA_from_run s) S hS
example : ∀ (s : ℕ) (S : Polynomial ℂ),
    BoundaryCanonical (boundaryCayleyInputPolynomial inputB) S 2 →
    (boundaryCayleyArrayPolynomial (finiteB s).output).roots = S.roots :=
  fun s S hS => boundary_cayley_finite_canonical_roots inputB s (finiteB s) (finiteB_from_run s) S hS
example : ∀ (s : ℕ) (S : Polynomial ℂ),
    BoundaryCanonical (boundaryCayleyInputPolynomial inputC) S 2 →
    (boundaryCayleyArrayPolynomial (finiteC s).output).roots = S.roots :=
  fun s S hS => boundary_cayley_finite_canonical_roots inputC s (finiteC s) (finiteC_from_run s) S hS
example : ∀ (s : ℕ) (S : Polynomial ℂ),
    BoundaryCanonical (boundaryCayleyInputPolynomial inputD) S 2 →
    (boundaryCayleyArrayPolynomial (finiteD s).output).roots = S.roots :=
  fun s S hS => boundary_cayley_finite_canonical_roots inputD s (finiteD s) (finiteD_from_run s) S hS
example : ∀ (s : ℕ) (S : Polynomial ℂ),
    BoundaryCanonical (boundaryCayleyInputPolynomial poleSimpleInput) S 2 →
    (boundaryCayleyArrayPolynomial (poleSimpleFinite s).output).roots = S.roots :=
  fun s S hS => boundary_cayley_pole_finite_canonical_roots poleSimpleInput s (poleSimpleFinite s) (poleSimple_from_run s) S hS
example : ∀ (s : ℕ) (S : Polynomial ℂ),
    BoundaryCanonical (boundaryCayleyInputPolynomial poleDoubleInput) S 2 →
    (boundaryCayleyArrayPolynomial (poleDoubleFinite s).output).roots = S.roots :=
  fun s S hS => boundary_cayley_pole_finite_canonical_roots poleDoubleInput s (poleDoubleFinite s) (poleDouble_from_run s) S hS
example : ∀ (s : ℕ) (S : Polynomial ℂ),
    BoundaryCanonical (boundaryCayleyInputPolynomial poleComplexInput) S 2 →
    (boundaryCayleyArrayPolynomial (poleComplexFinite s).output).roots = S.roots :=
  fun s S hS => boundary_cayley_pole_finite_canonical_roots poleComplexInput s (poleComplexFinite s) (poleComplex_from_run s) S hS

-- A nontrivial global phase at P(1) does not change the canonical comparison.
example : CanonicalFacts poleRotInput (boundaryCayleyPoleComplement poleRotPacket) :=
  boundary_cayley_pole_canonical_certificate poleRotInput poleRotPacket poleRot_recognized
example : ∀ (s : ℕ) (S : Polynomial ℂ),
    BoundaryCanonical (boundaryCayleyInputPolynomial poleRotInput) S 2 →
    (boundaryCayleyArrayPolynomial (poleRotFinite s).output).roots = S.roots :=
  fun s S hS => boundary_cayley_pole_finite_canonical_roots poleRotInput s (poleRotFinite s) (poleRot_from_run s) S hS

end Qatlib.Tests.QSPBoundaryCayleyRegression
