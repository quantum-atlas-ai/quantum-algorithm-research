import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleySignedEndpoint
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyDyadicRepresentation
import Qatlib.Concepts.LaurentPolys.CircleComplement
import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentCircleFactorization
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon

/-! Independent full signed contracts, actual zero/whole/tail executions, and
original dyadic E=5 source. No Contracts import/alias or cross-test private API.
The rotation result retains all twenty old fields plus signed lower/upper error;
root claims are canonical BOUNDARY multisets, not singleton or whole-root claims.
No enlarged source class, bit/heap fees, or phase backend is asserted. -/
set_option autoImplicit false
noncomputable section
namespace Qatlib.Tests.QSPBoundaryCayleySignedRegression
open Polynomial
open QuantumAlgorithmResearch.QSPZeroMarginDeflation

-- Literal ENTIRE new G1, with actual success as its only input premise.
theorem FULLG1 :
    ∀ (p : BoundaryCayleyInput) (s : ℕ) (r : BoundaryCayleyKnownPoleResult),
      boundaryCayleyKnownPoleRun p s = some r →
      ∀ z : ℂ, ‖z‖ = 1 →
        0 ≤ 1-‖(boundaryCayleyInputPolynomial p).eval z‖^2-
          ‖(boundaryCayleyArrayPolynomial (boundaryCayleyKnownPoleOutput r)).eval z‖^2 :=
  boundary_cayley_known_pole_underfit_certificate

-- Literal ENTIRE new G2: all twenty previous fields, then the signed two-sided bound.
theorem FULLG2 : ∀ (p : BoundaryCayleyInput) (s : ℕ) (r : BoundaryCayleyRotationResult),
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
      1-‖(boundaryCayleyInputPolynomial p).eval z‖^2-‖W.eval z‖^2 ≤ 1/(2:ℝ)^s) :=
  boundary_cayley_rotation_signed_certificate

-- Full literal producer/consumer: source promise produces the SAME actual r,
-- and no old trace/canonical/normalization/multiplicity/error field is discarded.
theorem FULL_ACTUAL_PRODUCER_CONSUMER (p : BoundaryCayleyInput)
    (promise : boundaryCayleyLinearSourcePromise p)
    (bound : ∀ z : ℂ, ‖z‖ = 1 → ‖(boundaryCayleyInputPolynomial p).eval z‖ ≤ 1) :
    ∀ s : ℕ, ∃ r : BoundaryCayleyRotationResult,
    boundaryCayleyRotationRun p s = some r ∧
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
      1-‖(boundaryCayleyInputPolynomial p).eval z‖^2-‖W.eval z‖^2 ≤ 1/(2:ℝ)^s) :=
  boundary_cayley_rotation_signed_source_endpoint p promise bound

private def zeroInput : BoundaryCayleyInput := ⟨1,0,0,0,0,0,1⟩
private def zeroResult : BoundaryCayleyKnownPoleResult := .zero boundaryCayleyZeroArray

theorem zero_actual (s : ℕ) : boundaryCayleyKnownPoleRun zeroInput s = some zeroResult := by
  have hs : boundaryCayleySaturatedTest zeroInput := by decide +kernel
  simp only [boundaryCayleyKnownPoleRun,ite_eq_left hs,zeroResult]

theorem zero_polynomial : boundaryCayleyArrayPolynomial (boundaryCayleyKnownPoleOutput zeroResult) = 0 := by
  apply Polynomial.funext
  intro z
  simp [zeroResult,boundaryCayleyKnownPoleOutput,boundaryCayleyArrayPolynomial,
    boundaryCayleyZeroArray,generalFloorInput,
    Qatlib.Concepts.OrderedOracle.TiSdpBridge.laurentCoefficientPolynomial_eval,
    gaussianDyadicDecode,gaussianArrayInput,Fin.sum_univ_succ,Complex.mk_eq_add_mul_I]

theorem zero_signed_exact (z : ℂ) :
    1-‖(boundaryCayleyInputPolynomial zeroInput).eval z‖^2-
      ‖(boundaryCayleyArrayPolynomial (boundaryCayleyKnownPoleOutput zeroResult)).eval z‖^2 = 0 := by
  rw [zero_polynomial]
  norm_num [zeroInput,boundaryCayleyInputPolynomial]

theorem zero_underfit (s : ℕ) (z : ℂ) (hz : ‖z‖ = 1) :
    0 ≤ 1-‖(boundaryCayleyInputPolynomial zeroInput).eval z‖^2-
      ‖(boundaryCayleyArrayPolynomial (boundaryCayleyKnownPoleOutput zeroResult)).eval z‖^2 :=
  FULLG1 zeroInput s zeroResult (zero_actual s) z hz

private def wholeInput : BoundaryCayleyInput := ⟨3,0,6,0,-1,0,8⟩
private def wholePacket : BoundaryCayleyPolePacket := ⟨.constant,⟨0,0,1⟩,48,1024⟩
private def wholeResult (s : ℕ) : BoundaryCayleyKnownPoleResult :=
  .whole (boundaryCayleyPoleFiniteBuild wholePacket s)

theorem whole_defect : boundaryCayleyDefect wholeInput = ⟨48,0,0,0,0⟩ := by decide +kernel

theorem whole_actual (s : ℕ) : boundaryCayleyKnownPoleRun wholeInput s = some (wholeResult s) := by
  have hs : ¬ boundaryCayleySaturatedTest wholeInput := by decide +kernel
  have hw : boundaryCayleyPoleRecognize wholeInput = some wholePacket := by decide +kernel
  simp only [boundaryCayleyKnownPoleRun,ite_eq_right hs,boundaryCayleyPoleFiniteRun,hw,wholeResult]

theorem whole_output : boundaryCayleyKnownPoleOutput (wholeResult 0) =
    ⟨15,#v[(7094,0),(-14188,0),(7094,0)]⟩ := by decide +kernel

theorem whole_underfit (s : ℕ) (z : ℂ) (hz : ‖z‖ = 1) :
    0 ≤ 1-‖(boundaryCayleyInputPolynomial wholeInput).eval z‖^2-
      ‖(boundaryCayleyArrayPolynomial (boundaryCayleyKnownPoleOutput (wholeResult s))).eval z‖^2 :=
  FULLG1 wholeInput s (wholeResult s) (whole_actual s) z hz

private def tailInput : BoundaryCayleyInput := ⟨1,0,1,0,0,0,2⟩
private def tailPacket : BoundaryCayleyTailPacket := ⟨2,4,0,4⟩
private def tailResult (s : ℕ) : BoundaryCayleyKnownPoleResult :=
  .tail (boundaryCayleyTailBuild tailPacket s)

theorem tail_actual (s : ℕ) : boundaryCayleyKnownPoleRun tailInput s = some (tailResult s) := by
  have hs : ¬ boundaryCayleySaturatedTest tailInput := by decide +kernel
  have hw : boundaryCayleyPoleRecognize tailInput = none := by decide +kernel
  have ht : boundaryCayleyTailRecognize tailInput = some tailPacket := by decide +kernel
  simp only [boundaryCayleyKnownPoleRun,ite_eq_right hs,boundaryCayleyPoleFiniteRun,hw,
    boundaryCayleyTailRun,ht,Option.map_some,tailResult]

theorem tail_output : boundaryCayleyKnownPoleOutput (tailResult 0) =
    ⟨74,#v[(9297159013149614014464,0),(-9297159013149614014464,0),(0,0)]⟩ := by decide +kernel

theorem tail_underfit (s : ℕ) (z : ℂ) (hz : ‖z‖ = 1) :
    0 ≤ 1-‖(boundaryCayleyInputPolynomial tailInput).eval z‖^2-
      ‖(boundaryCayleyArrayPolynomial (boundaryCayleyKnownPoleOutput (tailResult s))).eval z‖^2 :=
  FULLG1 tailInput s (tailResult s) (tail_actual s) z hz

-- The original dyadic source (3+4i+3z)/8 has a genuinely non-dyadic E=5 contact.
private def e5Array : GaussianDyadicArray 2 := ⟨3,#v[(3,4),(3,0),(0,0)]⟩
private def e5Input : BoundaryCayleyInput := ⟨3,4,3,0,0,0,8⟩
private def e5GCD : List ℚ := [1200,600]
private def e5Contact : BoundaryCayleyContactResult := ⟨e5GCD,-2,3,4,5⟩

theorem e5_original_dyadic : boundaryCayleyFromDyadic e5Array = e5Input := by decide +kernel

theorem e5_actual_gcd : boundaryCayleyRatEuclidRun (boundaryCayleyRatSource e5Input)
    (boundaryCayleyRatDerivativeSource e5Input) = some e5GCD := by decide +kernel

theorem e5_actual_contact : boundaryCayleyContactRun e5Input = some e5Contact := by decide +kernel

theorem e5_source_promise : boundaryCayleyLinearSourcePromise e5Input := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  rw [← boundary_cayley_linear_source_gcd_degree e5Input e5GCD e5_actual_gcd]
  exact Polynomial.natDegree_eq_of_degree_eq_some
    (boundary_cayley_rat_normalized_degree _ (by decide +kernel) (by decide +kernel))

theorem e5_circle_bound (z : ℂ) (hz : ‖z‖ = 1) :
    ‖(boundaryCayleyInputPolynomial e5Input).eval z‖ ≤ 1 := by
  have he : (boundaryCayleyInputPolynomial e5Input).eval z =
      (8 : ℂ)⁻¹ * ((3+4*Complex.I)+3*z) := by
    simp [e5Input,boundaryCayleyInputPolynomial]
  have hn : ‖(3+4*Complex.I : ℂ)‖ = 5 := by
    rw [Complex.norm_def]
    norm_num [Complex.normSq_apply]
    exact (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  rw [he,norm_mul]
  have hh := norm_add_le (3+4*Complex.I : ℂ) (3*z)
  rw [hn,norm_mul,hz] at hh
  norm_num at hh ⊢
  linarith

theorem e5_actual_isSome : (boundaryCayleyRotationRun e5Input 0).isSome = true := by decide +kernel

private def e5Result : BoundaryCayleyRotationResult :=
  (boundaryCayleyRotationRun e5Input 0).get (by exact e5_actual_isSome)

theorem e5_actual_execution : boundaryCayleyRotationRun e5Input 0 = some e5Result := by
  exact (Option.some_get _).symm

theorem e5_actual_trace : e5Result.contact = e5Contact ∧
    e5Result.shift = 10 ∧ e5Result.quotient = 40 ∧ e5Result.contact.etaDen = 5 := by decide +kernel

theorem e5_gamma_strict : boundaryCayleyRotationGamma e5Contact 0 = 1000/1024 ∧
    boundaryCayleyRotationGamma e5Contact 0 < 1 := by
  have hk : boundaryCayleyRotationShift e5Contact 0 = 10 := by decide +kernel
  have hh : boundaryCayleyRotationQuotient e5Contact 0 = 40 := by decide +kernel
  rw [boundaryCayleyRotationGamma,hk,hh]
  norm_num [e5Contact]

-- Instantiates the ENTIRE 21-field contract at the actual original source for ALL s.
theorem e5_all_targets : ∀ s : ℕ, ∃ r : BoundaryCayleyRotationResult,
    boundaryCayleyRotationRun e5Input s = some r ∧
    let W := boundaryCayleyArrayPolynomial r.output
    boundaryCayleyContactRun e5Input = some r.contact ∧
    boundaryCayleyKnownPoleRun (boundaryCayleyRotateInput e5Input r.contact) (s+2) = some r.rotated ∧
    r.shift = boundaryCayleyRotationShift r.contact s ∧
    r.quotient = boundaryCayleyRotationQuotient r.contact s ∧
    r.output = boundaryCayleyClearRotate r.contact (boundaryCayleyKnownPoleOutput r.rotated) s ∧
    BoundaryCanonical (boundaryCayleyInputPolynomial e5Input) (boundaryCayleyRotationReference e5Input) 2 ∧
    W.natDegree ≤ 2 ∧ (W.eval 0).im = 0 ∧ 0 < (W.eval 0).re ∧
    (∀ z : ℂ, ‖z‖ < 1 → W.eval z ≠ 0) ∧
    (W = 0 ↔ boundaryCayleyRotationReference e5Input = 0) ∧
    W.roots.filter (fun z => ‖z‖ = 1) =
      (boundaryCayleyRotationReference e5Input).roots.filter (fun z => ‖z‖ = 1) ∧
    (∀ S : Polynomial ℂ, BoundaryCanonical (boundaryCayleyInputPolynomial e5Input) S 2 →
      S = boundaryCayleyRotationReference e5Input) ∧
    (∀ z : ℂ, ‖z‖ = 1 → circleResidual (boundaryCayleyInputPolynomial e5Input) W z ≤ 1/(2:ℝ)^s) ∧
    0 < r.contact.etaDen ∧ boundaryCayleyContactPoint r.contact ≠ 1 ∧
    ‖boundaryCayleyContactPoint r.contact‖ = 1 ∧
    ‖(boundaryCayleyInputPolynomial e5Input).eval (boundaryCayleyContactPoint r.contact)‖ = 1 ∧
    W.eval (boundaryCayleyContactPoint r.contact) = 0 ∧
    circleResidual (boundaryCayleyInputPolynomial e5Input) W (boundaryCayleyContactPoint r.contact) = 0 ∧
    (∀ z : ℂ, ‖z‖ = 1 →
      0 ≤ 1-‖(boundaryCayleyInputPolynomial e5Input).eval z‖^2-‖W.eval z‖^2 ∧
      1-‖(boundaryCayleyInputPolynomial e5Input).eval z‖^2-‖W.eval z‖^2 ≤ 1/(2:ℝ)^s) :=
  FULL_ACTUAL_PRODUCER_CONSUMER e5Input e5_source_promise e5_circle_bound

-- Direct actual-success application has no source promise or circle-bound premise.
theorem e5_actual_signed (z : ℂ) (hz : ‖z‖ = 1) :
    0 ≤ 1-‖(boundaryCayleyInputPolynomial e5Input).eval z‖^2-
      ‖(boundaryCayleyArrayPolynomial e5Result.output).eval z‖^2 ∧
    1-‖(boundaryCayleyInputPolynomial e5Input).eval z‖^2-
      ‖(boundaryCayleyArrayPolynomial e5Result.output).eval z‖^2 ≤ 1/(2:ℝ)^0 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hsigned⟩ :=
    FULLG2 e5Input 0 e5Result e5_actual_execution
  exact hsigned z hz

theorem e5_actual_root_and_signed_at_contact :
    (boundaryCayleyArrayPolynomial e5Result.output).eval (boundaryCayleyContactPoint e5Contact) = 0 ∧
    1-‖(boundaryCayleyInputPolynomial e5Input).eval (boundaryCayleyContactPoint e5Contact)‖^2-
      ‖(boundaryCayleyArrayPolynomial e5Result.output).eval (boundaryCayleyContactPoint e5Contact)‖^2 = 0 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hp,hroot,_,_⟩ :=
    FULLG2 e5Input 0 e5Result e5_actual_execution
  rw [e5_actual_trace.1] at hp hroot
  exact ⟨hroot,by rw [hp,hroot]; norm_num⟩

private def e2Input : BoundaryCayleyInput := ⟨1,0,0,1,0,0,2⟩
private def e2Contact : BoundaryCayleyContactResult := ⟨[-64,64],1,0,-2,2⟩

theorem e2_actual_contact : boundaryCayleyContactRun e2Input = some e2Contact := by decide +kernel

theorem e2_gamma_one : boundaryCayleyRotationGamma e2Contact 0 = 1 := by
  have hk : boundaryCayleyRotationShift e2Contact 0 = 8 := by decide +kernel
  have hh : boundaryCayleyRotationQuotient e2Contact 0 = 64 := by decide +kernel
  rw [boundaryCayleyRotationGamma,hk,hh]
  norm_num [e2Contact]

theorem e2_actual_isSome : (boundaryCayleyRotationRun e2Input 0).isSome = true := by decide +kernel

private def e2Result : BoundaryCayleyRotationResult :=
  (boundaryCayleyRotationRun e2Input 0).get (by exact e2_actual_isSome)

theorem e2_actual_execution : boundaryCayleyRotationRun e2Input 0 = some e2Result := by
  exact (Option.some_get _).symm

theorem e2_actual_signed (z : ℂ) (hz : ‖z‖ = 1) :
    0 ≤ 1-‖(boundaryCayleyInputPolynomial e2Input).eval z‖^2-
      ‖(boundaryCayleyArrayPolynomial e2Result.output).eval z‖^2 ∧
    1-‖(boundaryCayleyInputPolynomial e2Input).eval z‖^2-
      ‖(boundaryCayleyArrayPolynomial e2Result.output).eval z‖^2 ≤ 1/(2:ℝ)^0 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hsigned⟩ :=
    FULLG2 e2Input 0 e2Result e2_actual_execution
  exact hsigned z hz

-- Hard transitive std3 whitelist for all three public production FQNs AND every named test.
run_cmd do
  for target in #[
      ``boundary_cayley_known_pole_underfit_certificate,
      ``boundary_cayley_rotation_signed_certificate,
      ``boundary_cayley_rotation_signed_source_endpoint,
      ``FULLG1, ``FULLG2, ``FULL_ACTUAL_PRODUCER_CONSUMER,
      ``zero_actual, ``zero_polynomial, ``zero_signed_exact, ``zero_underfit,
      ``whole_defect, ``whole_actual, ``whole_output, ``whole_underfit,
      ``tail_actual, ``tail_output, ``tail_underfit,
      ``e5_original_dyadic, ``e5_actual_gcd, ``e5_actual_contact, ``e5_source_promise,
      ``e5_circle_bound, ``e5_actual_isSome, ``e5_actual_execution, ``e5_actual_trace,
      ``e5_gamma_strict, ``e5_all_targets, ``e5_actual_signed, ``e5_actual_root_and_signed_at_contact,
      ``e2_actual_contact, ``e2_gamma_one, ``e2_actual_isSome, ``e2_actual_execution,
      ``e2_actual_signed] do
    for axiomName in (← Lean.collectAxioms target) do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "unexpected axiom {axiomName} in {target}"
end Qatlib.Tests.QSPBoundaryCayleySignedRegression
end
