import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyTailModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyTailRecognize
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyTailExact
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyTailSource
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyTailSqrt
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyTailRounding
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyTailStability
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyTailEndpoint
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Qatlib.Concepts.LaurentPolys.CircleComplement
import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentCircleFactorization
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon

/-! Strict affine tails at the known boundary pole: complete literal contracts
and actual encoded inputs. Only BOUNDARY root multisets are preserved exactly;
outer roots may move. The legal affine tail may be constant. -/
set_option autoImplicit false
noncomputable section
namespace Qatlib.Tests.QSPBoundaryCayleyTailRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation Polynomial
open scoped Classical

private def constTailInput : BoundaryCayleyInput := ⟨1, 0, 1, 0, 0, 0, 2⟩
private def irrationalInput : BoundaryCayleyInput := ⟨2, -1, 4, 2, 2, -1, 8⟩
private def negativeImagInput : BoundaryCayleyInput := ⟨5, -2, 8, 4, 3, -2, 16⟩
private def rotatedInput : BoundaryCayleyInput := ⟨23, 14, 8, 44, 17, 6, 80⟩
private def constTailPacket : BoundaryCayleyTailPacket := ⟨2, 4, 0, 4⟩
private def irrationalPacket : BoundaryCayleyTailPacket := ⟨8, 128, 0, 48⟩
private def negativeImagPacket : BoundaryCayleyTailPacket := ⟨16, 496, -64, 192⟩
private def rotatedPacket : BoundaryCayleyTailPacket := ⟨80, 12400, -1600, 4800⟩

-- Actual integer source coefficients and full computed packets, not supplied factors.
example : boundaryCayleyDefect constTailInput = ⟨4, 0, 4, 0, 0⟩ := by decide
example : boundaryCayleyDefect irrationalInput = ⟨48, 0, 128, 0, 0⟩ := by decide
example : boundaryCayleyDefect negativeImagInput = ⟨192, -64, 496, 0, 0⟩ := by decide
example : boundaryCayleyDefect rotatedInput = ⟨4800, -1600, 12400, 0, 0⟩ := by decide +kernel
example : boundaryCayleyTailDelta constTailPacket = 64 := by decide
example : boundaryCayleyTailDelta irrationalPacket = 24576 := by decide
example : boundaryCayleyTailDelta negativeImagPacket = 376832 := by decide
example : boundaryCayleyTailDelta rotatedPacket = 235520000 := by decide

private theorem constTail_recognized :
    boundaryCayleyTailRecognize constTailInput = some constTailPacket := by decide
private theorem irrational_recognized :
    boundaryCayleyTailRecognize irrationalInput = some irrationalPacket := by decide
private theorem negativeImag_recognized :
    boundaryCayleyTailRecognize negativeImagInput = some negativeImagPacket := by decide
private theorem rotated_recognized :
    boundaryCayleyTailRecognize rotatedInput = some rotatedPacket := by decide +kernel

private def constTailFinite (s : ℕ) : BoundaryCayleyTailResult :=
  boundaryCayleyTailBuild constTailPacket s
private def irrationalFinite (s : ℕ) : BoundaryCayleyTailResult :=
  boundaryCayleyTailBuild irrationalPacket s
private def negativeImagFinite (s : ℕ) : BoundaryCayleyTailResult :=
  boundaryCayleyTailBuild negativeImagPacket s
private def rotatedFinite (s : ℕ) : BoundaryCayleyTailResult :=
  boundaryCayleyTailBuild rotatedPacket s
private theorem constTail_from_run (s : ℕ) :
    boundaryCayleyTailRun constTailInput s = some (constTailFinite s) := by
  simp only [boundaryCayleyTailRun, constTail_recognized, constTailFinite]
private theorem irrational_from_run (s : ℕ) :
    boundaryCayleyTailRun irrationalInput s = some (irrationalFinite s) := by
  simp only [boundaryCayleyTailRun, irrational_recognized, irrationalFinite]
private theorem negativeImag_from_run (s : ℕ) :
    boundaryCayleyTailRun negativeImagInput s = some (negativeImagFinite s) := by
  simp only [boundaryCayleyTailRun, negativeImag_recognized, negativeImagFinite]
private theorem rotated_from_run (s : ℕ) :
    boundaryCayleyTailRun rotatedInput s = some (rotatedFinite s) := by
  simp only [boundaryCayleyTailRun, rotated_recognized, rotatedFinite]

-- Independently computed stdlib isqrt / signed // expectations. Both sqrt calls
-- include their ACTUAL natural quotient; no native evaluator or added resources.
example : (constTailFinite 0).deltaRoot =
    ⟨31, 295147905179352825856, 17179869184⟩ := by decide +kernel
example : (constTailFinite 0).alphaRoot =
    ⟨68, 21778071482940061661655974875633165533184, 147573952589676412928⟩ := by decide +kernel
example : (irrationalFinite 0).deltaRoot =
    ⟨50, 31153781151208965771182977975320576, 176504337485538767⟩ := by decide +kernel
example : (irrationalFinite 0).alphaRoot =
    ⟨110, 547570180319653435566308972386956120899355172152991194013096738816,
      739979851293029083085427773933448⟩ := by decide +kernel
example : (negativeImagFinite 0).deltaRoot =
    ⟨59, 125223911026905354554521855534890701815808, 353869906924713442147⟩ := by decide +kernel
example : (negativeImagFinite 0).alphaRoot =
    ⟨130, 588850915682567518699209988187088148074527376931961066354053101738649863585792,
      767366220055696430510133672430562553991⟩ := by decide +kernel
example : (rotatedFinite 0).deltaRoot =
    ⟨80, 344212865624174255295331851801338976789365232521707520000, 18552974576174416115668950583⟩ := by decide +kernel
example : (rotatedFinite 0).alphaRoot =
    ⟨176, 2915848502773239127645296433307515019146877441274546478202131543251151969560056308292309283789828746714808,
      53998597229680319980278812124176601319441958231964066⟩ := by decide +kernel

-- Negative imaginary words are genuine FLOOR results, not truncations to zero.
example : ((constTailFinite 0).betaRealWord, (constTailFinite 0).betaImagWord) =
    (0, 0) := by decide +kernel
example : ((irrationalFinite 0).betaRealWord, (irrationalFinite 0).betaImagWord) =
    (177897228357867032873105619085712, 0) := by decide +kernel
example : ((negativeImagFinite 0).betaRealWord, (negativeImagFinite 0).betaImagWord) =
    (179188374957830212009368848121369407699, -37723868412174781475656599604498822674) := by decide +kernel
example : ((rotatedFinite 0).betaRealWord, (rotatedFinite 0).betaImagWord) =
    (12609260917018888432855770595484210244230506183986182,
      -2654581245688187038495951704312465314574843407154986) := by decide +kernel

-- Full finite tails and finished outputs: precision, all signed pairs and padding.
example : (constTailFinite 0).tail =
    ⟨68, #v[(147573952589676412928, 0), (0, 0)]⟩ := by decide +kernel
example : (constTailFinite 0).output =
    ⟨74, #v[(9297159013149614014464, 0), (-9297159013149614014464, 0), (0, 0)]⟩ := by decide +kernel
example : (irrationalFinite 0).tail = ⟨110, #v[
    (739979851293029083085427773933448, 0),
    (177897228357867032873105619085712, 0)]⟩ := by decide +kernel
example : (irrationalFinite 0).output = ⟨116, #v[
    (46618730631460832234381949757807224, 0),
    (-35411205244915209163376295755407368, 0),
    (-11207525386545623071005654002399856, 0)]⟩ := by decide +kernel
example : (negativeImagFinite 0).tail = ⟨130, #v[
    (767366220055696430510133672430562553991, 0),
    (179188374957830212009368848121369407699, -37723868412174781475656599604498822674)]⟩ := by decide +kernel
example : (negativeImagFinite 0).output = ⟨136, #v[
    (48344071863508875122138421363125440901433, 0),
    (-37055204241165571765548183931479168216396, -2376603709967011232966365775083425828462),
    (-11288867622343303356590237431646272685037, 2376603709967011232966365775083425828462)]⟩ := by decide +kernel
example : (rotatedFinite 0).tail = ⟨176, #v[
    (53998597229680319980278812124176601319441958231964066, 0),
    (12609260917018888432855770595484210244230506183986182, -2654581245688187038495951704312465314574843407154986)]⟩ := by decide +kernel
example : (rotatedFinite 0).output = ⟨182, #v[
    (3401911625469860158757565163823125883124843368613736158, 0),
    (-2607528187697670187487651616307620637738321479022606692, -167238618478355783425244957371685314818215134650764118),
    (-794383437772189971269913547515505245386521889591129466, 167238618478355783425244957371685314818215134650764118)]⟩ := by decide +kernel

-- The exact affine tail is legally CONSTANT in the first accepted example.
example : boundaryCayleyTailBeta constTailPacket = 0 := by
  apply Complex.ext <;> simp [boundaryCayleyTailBeta, boundaryCayleyTailDiff, constTailPacket]

-- These rejection fixtures isolate c3 and K: all the other guard tests hold.
example : boundaryCayleyDefect ⟨2, 1, 2, -1, 0, 0, 4⟩ = ⟨12, 16, 12, 16, 0⟩ ∧
    boundaryCayleyTailDelta (boundaryCayleyTailPacketOf ⟨2, 1, 2, -1, 0, 0, 4⟩) = 320 := by decide
example : boundaryCayleyDefect ⟨2, 0, -1, 0, 0, 0, 1⟩ = ⟨-8, 0, -8, 0, 0⟩ ∧
    boundaryCayleyTailDelta (boundaryCayleyTailPacketOf ⟨2, 0, -1, 0, 0, 0, 1⟩) = 256 := by decide

-- Bad denominator, c4, c3, delta=0, old whole-pole constant case, negative K,
-- negative delta and the saturated zero complement all stop before sqrt work.
example (s : ℕ) : boundaryCayleyTailRun ⟨1, 0, 1, 0, 0, 0, 0⟩ s = none := by
  have h : boundaryCayleyTailRecognize ⟨1, 0, 1, 0, 0, 0, 0⟩ = none := by decide
  simp only [boundaryCayleyTailRun, h]
example (s : ℕ) : boundaryCayleyTailRun ⟨0, 0, 0, 0, 0, 0, 1⟩ s = none := by
  have h : boundaryCayleyTailRecognize ⟨0, 0, 0, 0, 0, 0, 1⟩ = none := by decide
  simp only [boundaryCayleyTailRun, h]
example (s : ℕ) : boundaryCayleyTailRun ⟨2, 1, 2, -1, 0, 0, 4⟩ s = none := by
  have h : boundaryCayleyTailRecognize ⟨2, 1, 2, -1, 0, 0, 4⟩ = none := by decide
  simp only [boundaryCayleyTailRun, h]
example (s : ℕ) : boundaryCayleyTailRun ⟨1, 0, 0, 0, 1, 0, 2⟩ s = none := by
  have h : boundaryCayleyTailRecognize ⟨1, 0, 0, 0, 1, 0, 2⟩ = none := by decide
  simp only [boundaryCayleyTailRun, h]
example (s : ℕ) : boundaryCayleyTailRun ⟨-1, 0, 6, 0, 3, 0, 8⟩ s = none := by
  have h : boundaryCayleyTailRecognize ⟨-1, 0, 6, 0, 3, 0, 8⟩ = none := by decide
  simp only [boundaryCayleyTailRun, h]
example (s : ℕ) : boundaryCayleyTailRun ⟨2, 0, -1, 0, 0, 0, 1⟩ s = none := by
  have h : boundaryCayleyTailRecognize ⟨2, 0, -1, 0, 0, 0, 1⟩ = none := by decide
  simp only [boundaryCayleyTailRun, h]
example (s : ℕ) : boundaryCayleyTailRun ⟨2, 0, -2, 0, 1, 0, 1⟩ s = none := by
  have h : boundaryCayleyTailRecognize ⟨2, 0, -2, 0, 1, 0, 1⟩ = none := by decide
  simp only [boundaryCayleyTailRun, h]
example (s : ℕ) : boundaryCayleyTailRun ⟨1, 0, 0, 0, 0, 0, 1⟩ s = none := by
  have h : boundaryCayleyTailRecognize ⟨1, 0, 0, 0, 0, 0, 1⟩ = none := by decide
  simp only [boundaryCayleyTailRun, h]

-- A concrete legal output has degree ONE; no degree-exactly-two premise is allowed.
private theorem constTail_output_polynomial :
    boundaryCayleyArrayPolynomial (constTailFinite 0).output = C (63/128 : ℂ)*(1-X) := by
  have h : (constTailFinite 0).output =
      ⟨74, #v[(9297159013149614014464, 0), (-9297159013149614014464, 0), (0, 0)]⟩ := by decide +kernel
  rw [h]
  apply Polynomial.funext
  intro z
  norm_num [boundaryCayleyArrayPolynomial, generalFloorInput,
    Qatlib.Concepts.OrderedOracle.TiSdpBridge.laurentCoefficientPolynomial_eval,
    gaussianDyadicDecode, gaussianArrayInput, Fin.sum_univ_succ]
  apply Complex.ext <;>
    norm_num [Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]
  ring
example : (boundaryCayleyArrayPolynomial (constTailFinite 0).output).natDegree = 1 := by
  rw [constTail_output_polynomial, natDegree_C_mul (by norm_num : (63/128 : ℂ) ≠ 0)]
  have h : (1-X : Polynomial ℂ) = -(X-C 1) := by simp [sub_eq_add_neg, add_comm]
  rw [h, natDegree_neg, natDegree_X_sub_C]

-- Pole saturation is a NORM statement, not an assumption that the input value is 1.
private theorem rotated_eval_one : (boundaryCayleyInputPolynomial rotatedInput).eval 1 =
    ((3 : ℂ)+4*Complex.I)/5 := by
  norm_num [boundaryCayleyInputPolynomial, rotatedInput]
  ring
example : ‖(boundaryCayleyInputPolynomial rotatedInput).eval 1‖ = 1 ∧
    (boundaryCayleyInputPolynomial rotatedInput).eval 1 ≠ 1 := by
  rw [rotated_eval_one]
  constructor
  · apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [Complex.sq_norm]
    norm_num [Complex.normSq_apply, Complex.div_re, Complex.div_im]
  · intro h
    have hi := congrArg Complex.im h
    norm_num at hi

-- Independent complete literal expectations, not contract aliases (G1-G3).
example :
  ∀ (p : BoundaryCayleyInput) (a : BoundaryCayleyTailPacket),
    boundaryCayleyTailRecognize p = some a →
      a = boundaryCayleyTailPacketOf p ∧
      0 < p.denominator ∧
      (boundaryCayleyDefect p).c4 = 0 ∧ (boundaryCayleyDefect p).c3 = 0 ∧
      boundaryCayleyTailValid a ∧ 0 < a.constant ∧ 0 < boundaryCayleyTailSum a :=
  boundary_cayley_tail_recognize_certificate
#print axioms boundary_cayley_tail_recognize_certificate

example :
  ∀ a : BoundaryCayleyTailPacket, boundaryCayleyTailValid a →
    0 < boundaryCayleyTailAlpha a ∧
    1/(4*(a.denominator:ℝ)) ≤ boundaryCayleyTailAlpha a ∧
    boundaryCayleyTailAlpha a ≤ (boundaryCayleyTailSum a:ℝ) ∧
    ‖boundaryCayleyTailBeta a‖ < boundaryCayleyTailAlpha a ∧
    boundaryCayleyTailGap a ≤ boundaryCayleyTailAlpha a-‖boundaryCayleyTailBeta a‖ ∧
    (∀ z : ℂ, ‖z‖ ≤ 1 → (boundaryCayleyStrictTail a).eval z ≠ 0) :=
  boundary_cayley_tail_exact_certificate
#print axioms boundary_cayley_tail_exact_certificate

example :
  ∀ (p : BoundaryCayleyInput) (a : BoundaryCayleyTailPacket),
    boundaryCayleyTailRecognize p = some a →
      BoundaryCanonical (boundaryCayleyInputPolynomial p) (boundaryCayleyTailComplement a) 2 ∧
      (∀ S : Polynomial ℂ, BoundaryCanonical (boundaryCayleyInputPolynomial p) S 2 →
        S = boundaryCayleyTailComplement a) :=
  boundary_cayley_tail_source_certificate
#print axioms boundary_cayley_tail_source_certificate

-- Complete literal G4: neither sqrt call nor its strong endpoint is omitted.
example :
  ∀ (a : BoundaryCayleyTailPacket) (s : ℕ), boundaryCayleyTailValid a →
    let r := boundaryCayleyTailBuild a s
    r.deltaRoot = boundaryCayleySqrtRun (boundaryCayleyTailDelta a).toNat 1
      (boundaryCayleyTailTarget a s) ∧
    r.alphaRoot = boundaryCayleySqrtRun
      ((boundaryCayleyTailSum a).toNat*2^r.deltaRoot.precision+r.deltaRoot.word)
      (16*a.denominator^2*2^r.deltaRoot.precision) (boundaryCayleyTailTarget a s) ∧
    0 < r.deltaRoot.word ∧ 0 < r.alphaRoot.word ∧
    r.tail.precision = r.alphaRoot.precision ∧
    0 < boundaryCayleyTailAlphaValue r ∧
    1/(8*(a.denominator:ℝ)) ≤ boundaryCayleyTailAlphaValue r ∧
    boundaryCayleyTailAlphaValue r ≤ boundaryCayleyTailAlpha a ∧
    boundaryCayleyTailAlpha a-boundaryCayleyTailAlphaValue r ≤
      (boundaryCayleyTailSum a:ℝ)/(2:ℝ)^(boundaryCayleyTailTarget a s+3) :=
  boundary_cayley_tail_sqrt_certificate
#print axioms boundary_cayley_tail_sqrt_certificate

-- Complete literal G5: actual signed-floor decode and both error conclusions.
example :
  ∀ (a : BoundaryCayleyTailPacket) (s : ℕ), boundaryCayleyTailValid a →
    let r := boundaryCayleyTailBuild a s
    boundaryCayleyTailArrayPolynomial r.tail =
      C (boundaryCayleyTailAlphaValue r:ℂ)+C (boundaryCayleyTailBetaValue r)*X ∧
    ‖boundaryCayleyTailBeta a-boundaryCayleyTailBetaValue r‖ ≤
      3*(a.denominator:ℝ)*(boundaryCayleyTailSum a:ℝ)^2/
        (2:ℝ)^(boundaryCayleyTailTarget a s) ∧
    (∀ z : ℂ, ‖z‖ ≤ 1 →
      ‖(boundaryCayleyTailArrayPolynomial r.tail).eval z-
        (boundaryCayleyStrictTail a).eval z‖ ≤ boundaryCayleyTailError a s) :=
  boundary_cayley_tail_rounding_certificate
#print axioms boundary_cayley_tail_rounding_certificate

-- Complete literal G6: POINTWISE modulus envelope, never global scalar times exact Q.
example :
  ∀ (a : BoundaryCayleyTailPacket) (s : ℕ), boundaryCayleyTailValid a →
    let r := boundaryCayleyTailBuild a s
    r.output.precision = r.alphaRoot.precision+(s+6) ∧
    boundaryCayleyArrayPolynomial r.output =
      (1-X)*C (boundaryCayleyTailGamma s:ℂ)*boundaryCayleyTailArrayPolynomial r.tail ∧
    (∀ z : ℂ, ‖z‖ ≤ 1 → (boundaryCayleyTailArrayPolynomial r.tail).eval z ≠ 0) ∧
    (boundaryCayleyArrayPolynomial r.output).natDegree ≤ 2 ∧
    ((boundaryCayleyArrayPolynomial r.output).eval 0).im = 0 ∧
    0 < ((boundaryCayleyArrayPolynomial r.output).eval 0).re ∧
    (∀ z : ℂ, ‖z‖ < 1 → (boundaryCayleyArrayPolynomial r.output).eval z ≠ 0) ∧
    (boundaryCayleyArrayPolynomial r.output).roots.filter (fun z => ‖z‖ = 1) = {1} ∧
    (∀ z : ℂ, ‖z‖ ≤ 1 →
      (1-2*boundaryCayleyTailSlack s)*‖(boundaryCayleyTailComplement a).eval z‖ ≤
        ‖(boundaryCayleyArrayPolynomial r.output).eval z‖ ∧
      ‖(boundaryCayleyArrayPolynomial r.output).eval z‖ ≤
        ‖(boundaryCayleyTailComplement a).eval z‖) :=
  boundary_cayley_tail_envelope_certificate
#print axioms boundary_cayley_tail_envelope_certificate

-- Complete literal G7: only p,s execute; all thirteen conclusions are retained.
example :
  ∀ (p : BoundaryCayleyInput) (s : ℕ) (r : BoundaryCayleyTailResult),
    boundaryCayleyTailRun p s = some r →
      boundaryCayleyTailRecognize p = some r.packet ∧
      r = boundaryCayleyTailBuild r.packet s ∧
      0 < r.alphaRoot.word ∧
      r.output.precision = r.alphaRoot.precision+(s+6) ∧
      (boundaryCayleyArrayPolynomial r.output).natDegree ≤ 2 ∧
      ((boundaryCayleyArrayPolynomial r.output).eval 0).im = 0 ∧
      0 < ((boundaryCayleyArrayPolynomial r.output).eval 0).re ∧
      (∀ z : ℂ, ‖z‖ < 1 → (boundaryCayleyArrayPolynomial r.output).eval z ≠ 0) ∧
      (boundaryCayleyArrayPolynomial r.output).roots.filter (fun z => ‖z‖ = 1) = {1} ∧
      (∀ S : Polynomial ℂ, BoundaryCanonical (boundaryCayleyInputPolynomial p) S 2 →
        (boundaryCayleyArrayPolynomial r.output).roots.filter (fun z => ‖z‖ = 1) =
          S.roots.filter (fun z => ‖z‖ = 1)) ∧
      (∀ z : ℂ, ‖z‖ = 1 →
        0 ≤ 1-‖(boundaryCayleyInputPolynomial p).eval z‖^2-
          ‖(boundaryCayleyArrayPolynomial r.output).eval z‖^2 ∧
        circleResidual (boundaryCayleyInputPolynomial p)
          (boundaryCayleyArrayPolynomial r.output) z ≤ 1/(2:ℝ)^s) ∧
      (boundaryCayleyArrayPolynomial r.output).eval 1 = 0 ∧
      circleResidual (boundaryCayleyInputPolynomial p)
        (boundaryCayleyArrayPolynomial r.output) 1 = 0 :=
  boundary_cayley_tail_finite_certificate
#print axioms boundary_cayley_tail_finite_certificate

-- Full G7 facts, instantiated below only from successful actual execution.
private def TailFacts (p : BoundaryCayleyInput) (s : ℕ) (r : BoundaryCayleyTailResult) : Prop :=
  boundaryCayleyTailRecognize p = some r.packet ∧
  r = boundaryCayleyTailBuild r.packet s ∧
  0 < r.alphaRoot.word ∧
  r.output.precision = r.alphaRoot.precision+(s+6) ∧
  (boundaryCayleyArrayPolynomial r.output).natDegree ≤ 2 ∧
  ((boundaryCayleyArrayPolynomial r.output).eval 0).im = 0 ∧
  0 < ((boundaryCayleyArrayPolynomial r.output).eval 0).re ∧
  (∀ z : ℂ, ‖z‖ < 1 → (boundaryCayleyArrayPolynomial r.output).eval z ≠ 0) ∧
  (boundaryCayleyArrayPolynomial r.output).roots.filter (fun z => ‖z‖ = 1) = {1} ∧
  (∀ S : Polynomial ℂ, BoundaryCanonical (boundaryCayleyInputPolynomial p) S 2 →
    (boundaryCayleyArrayPolynomial r.output).roots.filter (fun z => ‖z‖ = 1) =
      S.roots.filter (fun z => ‖z‖ = 1)) ∧
  (∀ z : ℂ, ‖z‖ = 1 →
    0 ≤ 1-‖(boundaryCayleyInputPolynomial p).eval z‖^2-
      ‖(boundaryCayleyArrayPolynomial r.output).eval z‖^2 ∧
    circleResidual (boundaryCayleyInputPolynomial p)
      (boundaryCayleyArrayPolynomial r.output) z ≤ 1/(2:ℝ)^s) ∧
  (boundaryCayleyArrayPolynomial r.output).eval 1 = 0 ∧
  circleResidual (boundaryCayleyInputPolynomial p)
    (boundaryCayleyArrayPolynomial r.output) 1 = 0

-- EVERY requested s uses the SAME original p; no exact tail/gap/root/certificate input.
example : ∀ s : ℕ, TailFacts constTailInput s (constTailFinite s) :=
  fun s => boundary_cayley_tail_finite_certificate constTailInput s (constTailFinite s) (constTail_from_run s)
example : ∀ s : ℕ, TailFacts irrationalInput s (irrationalFinite s) :=
  fun s => boundary_cayley_tail_finite_certificate irrationalInput s (irrationalFinite s) (irrational_from_run s)
example : ∀ s : ℕ, TailFacts negativeImagInput s (negativeImagFinite s) :=
  fun s => boundary_cayley_tail_finite_certificate negativeImagInput s (negativeImagFinite s) (negativeImag_from_run s)
example : ∀ s : ℕ, TailFacts rotatedInput s (rotatedFinite s) :=
  fun s => boundary_cayley_tail_finite_certificate rotatedInput s (rotatedFinite s) (rotated_from_run s)

-- The exact canonical comparison exists; the universally quantified S below is
-- mathematical only, never a runtime argument or an assumed input certificate.
private def CanonicalFacts (p : BoundaryCayleyInput) (a : BoundaryCayleyTailPacket) : Prop :=
  BoundaryCanonical (boundaryCayleyInputPolynomial p) (boundaryCayleyTailComplement a) 2 ∧
  ∀ S : Polynomial ℂ, BoundaryCanonical (boundaryCayleyInputPolynomial p) S 2 →
    S = boundaryCayleyTailComplement a
example : CanonicalFacts constTailInput constTailPacket :=
  boundary_cayley_tail_source_certificate constTailInput constTailPacket constTail_recognized
example : CanonicalFacts irrationalInput irrationalPacket :=
  boundary_cayley_tail_source_certificate irrationalInput irrationalPacket irrational_recognized
example : CanonicalFacts negativeImagInput negativeImagPacket :=
  boundary_cayley_tail_source_certificate negativeImagInput negativeImagPacket negativeImag_recognized
example : CanonicalFacts rotatedInput rotatedPacket :=
  boundary_cayley_tail_source_certificate rotatedInput rotatedPacket rotated_recognized

private theorem boundary_roots_from_execution (p : BoundaryCayleyInput) (s : ℕ)
    (r : BoundaryCayleyTailResult) (hr : boundaryCayleyTailRun p s = some r)
    (S : Polynomial ℂ) (hS : BoundaryCanonical (boundaryCayleyInputPolynomial p) S 2) :
    (boundaryCayleyArrayPolynomial r.output).roots.filter (fun z => ‖z‖ = 1) = {1} ∧
    (boundaryCayleyArrayPolynomial r.output).roots.filter (fun z => ‖z‖ = 1) =
      S.roots.filter (fun z => ‖z‖ = 1) ∧
    S.roots.filter (fun z => ‖z‖ = 1) = {1} := by
  obtain ⟨_, _, _, _, _, _, _, _, hroots, hcanonical, _, _, _⟩ :=
    boundary_cayley_tail_finite_certificate p s r hr
  exact ⟨hroots, hcanonical S hS, (hcanonical S hS).symm.trans hroots⟩

-- ONLY the boundary-root MULTISET is exact. No total-root or all-zero-norm1 assertion.
example : ∀ (s : ℕ) (S : Polynomial ℂ),
    BoundaryCanonical (boundaryCayleyInputPolynomial constTailInput) S 2 →
    (boundaryCayleyArrayPolynomial (constTailFinite s).output).roots.filter (fun z => ‖z‖ = 1) = {1} ∧
    (boundaryCayleyArrayPolynomial (constTailFinite s).output).roots.filter (fun z => ‖z‖ = 1) =
      S.roots.filter (fun z => ‖z‖ = 1) ∧
    S.roots.filter (fun z => ‖z‖ = 1) = {1} :=
  fun s S hS => boundary_roots_from_execution constTailInput s (constTailFinite s) (constTail_from_run s) S hS
example : ∀ (s : ℕ) (S : Polynomial ℂ),
    BoundaryCanonical (boundaryCayleyInputPolynomial irrationalInput) S 2 →
    (boundaryCayleyArrayPolynomial (irrationalFinite s).output).roots.filter (fun z => ‖z‖ = 1) = {1} ∧
    (boundaryCayleyArrayPolynomial (irrationalFinite s).output).roots.filter (fun z => ‖z‖ = 1) =
      S.roots.filter (fun z => ‖z‖ = 1) ∧
    S.roots.filter (fun z => ‖z‖ = 1) = {1} :=
  fun s S hS => boundary_roots_from_execution irrationalInput s (irrationalFinite s) (irrational_from_run s) S hS
example : ∀ (s : ℕ) (S : Polynomial ℂ),
    BoundaryCanonical (boundaryCayleyInputPolynomial negativeImagInput) S 2 →
    (boundaryCayleyArrayPolynomial (negativeImagFinite s).output).roots.filter (fun z => ‖z‖ = 1) = {1} ∧
    (boundaryCayleyArrayPolynomial (negativeImagFinite s).output).roots.filter (fun z => ‖z‖ = 1) =
      S.roots.filter (fun z => ‖z‖ = 1) ∧
    S.roots.filter (fun z => ‖z‖ = 1) = {1} :=
  fun s S hS => boundary_roots_from_execution negativeImagInput s (negativeImagFinite s) (negativeImag_from_run s) S hS
example : ∀ (s : ℕ) (S : Polynomial ℂ),
    BoundaryCanonical (boundaryCayleyInputPolynomial rotatedInput) S 2 →
    (boundaryCayleyArrayPolynomial (rotatedFinite s).output).roots.filter (fun z => ‖z‖ = 1) = {1} ∧
    (boundaryCayleyArrayPolynomial (rotatedFinite s).output).roots.filter (fun z => ‖z‖ = 1) =
      S.roots.filter (fun z => ‖z‖ = 1) ∧
    S.roots.filter (fun z => ‖z‖ = 1) = {1} :=
  fun s S hS => boundary_roots_from_execution rotatedInput s (rotatedFinite s) (rotated_from_run s) S hS

-- Existing G7 supplies the signed, one-sided circle Gram defect as well as
-- the absolute residual. Pole zero is exact for every requested precision.
private def PoleCircleFacts (p : BoundaryCayleyInput) (s : ℕ)
    (r : BoundaryCayleyTailResult) : Prop :=
  (boundaryCayleyArrayPolynomial r.output).eval 1 = 0 ∧
  circleResidual (boundaryCayleyInputPolynomial p)
    (boundaryCayleyArrayPolynomial r.output) 1 = 0 ∧
  ∀ z : ℂ, ‖z‖ = 1 →
    0 ≤ 1-‖(boundaryCayleyInputPolynomial p).eval z‖^2-
      ‖(boundaryCayleyArrayPolynomial r.output).eval z‖^2 ∧
    circleResidual (boundaryCayleyInputPolynomial p)
      (boundaryCayleyArrayPolynomial r.output) z ≤ 1/(2:ℝ)^s

private theorem pole_circle_from_execution (p : BoundaryCayleyInput) (s : ℕ)
    (r : BoundaryCayleyTailResult) (hr : boundaryCayleyTailRun p s = some r) :
    PoleCircleFacts p s r := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hcircle, hpole, hres⟩ :=
    boundary_cayley_tail_finite_certificate p s r hr
  exact ⟨hpole, hres, hcircle⟩

example : ∀ s : ℕ, PoleCircleFacts constTailInput s (constTailFinite s) :=
  fun s => pole_circle_from_execution constTailInput s (constTailFinite s) (constTail_from_run s)
example : ∀ s : ℕ, PoleCircleFacts irrationalInput s (irrationalFinite s) :=
  fun s => pole_circle_from_execution irrationalInput s (irrationalFinite s) (irrational_from_run s)
example : ∀ s : ℕ, PoleCircleFacts negativeImagInput s (negativeImagFinite s) :=
  fun s => pole_circle_from_execution negativeImagInput s (negativeImagFinite s) (negativeImag_from_run s)
example : ∀ s : ℕ, PoleCircleFacts rotatedInput s (rotatedFinite s) :=
  fun s => pole_circle_from_execution rotatedInput s (rotatedFinite s) (rotated_from_run s)

end Qatlib.Tests.QSPBoundaryCayleyTailRegression
