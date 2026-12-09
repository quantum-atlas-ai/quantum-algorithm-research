import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyRotationEndpoint
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyDyadicRepresentation
import Qatlib.Concepts.LaurentPolys.CircleComplement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon

/-! Independent literal G1–G4 and original-coordinate ACTUAL dyadic regressions.
No Contracts import/alias; the unscaled reference is fixed before all targets.
Only canonical boundary-root multisets and absolute residuals are asserted. -/
set_option autoImplicit false
noncomputable section
namespace Qatlib.Tests.QSPBoundaryCayleyRotationRegression
open Polynomial
open QuantumAlgorithmResearch.QSPZeroMarginDeflation

-- Both representations, including every shared-scalar/decoder clause. No unit premise.
theorem FULLG1 :
    (∀ (p : BoundaryCayleyInput) (r : BoundaryCayleyContactResult),
      0 < p.denominator → 0 < r.etaDen →
      (boundaryCayleyRotateInput p r).denominator = p.denominator*r.etaDen^2 ∧
      0 < (boundaryCayleyRotateInput p r).denominator ∧
      boundaryCayleyInputPolynomial (boundaryCayleyRotateInput p r) =
        (boundaryCayleyInputPolynomial p).comp (C (boundaryCayleyContactPoint r)*X)) ∧
    (∀ (r : BoundaryCayleyContactResult) (a : GaussianDyadicArray 2) (s : ℕ),
      0 < r.etaDen →
      let k := boundaryCayleyRotationShift r s
      let h := boundaryCayleyRotationQuotient r s
      let γ := boundaryCayleyRotationGamma r s
      0 < h ∧ r.etaDen^2*h ≤ 2^k ∧ 2^k-r.etaDen^2*h < r.etaDen^2 ∧
      0 < γ ∧ γ ≤ 1 ∧ 0 ≤ 1-γ ∧ 1-γ < 1/(2:ℝ)^(s+4) ∧
      (boundaryCayleyClearRotate r a s).precision = a.precision+k ∧
      boundaryCayleyArrayPolynomial (boundaryCayleyClearRotate r a s) =
        C (γ : ℂ) * boundaryCayleyRotationPullback r (boundaryCayleyArrayPolynomial a)) :=
  boundary_cayley_rotation_representation_certificate

theorem FULLG2 : ∀ (p : BoundaryCayleyInput) (r : BoundaryCayleyContactResult),
    boundaryCayleyContactRun p = some r →
    (∀ S : Polynomial ℂ,
      BoundaryCanonical (boundaryCayleyInputPolynomial (boundaryCayleyRotateInput p r)) S 2 →
      BoundaryCanonical (boundaryCayleyInputPolynomial p) (boundaryCayleyRotationPullback r S) 2) ∧
    (∀ (a : GaussianDyadicArray 2) (S : Polynomial ℂ) (s : ℕ),
      (boundaryCayleyArrayPolynomial a).roots.filter (fun z => ‖z‖ = 1) =
        S.roots.filter (fun z => ‖z‖ = 1) →
      (boundaryCayleyArrayPolynomial (boundaryCayleyClearRotate r a s)).roots.filter (fun z => ‖z‖ = 1) =
        (boundaryCayleyRotationPullback r S).roots.filter (fun z => ‖z‖ = 1)) :=
  boundary_cayley_rotation_transport_certificate

-- All twenty actual-success clauses; NO SourcePromise or Bound premise.
theorem FULLG3 : ∀ (p : BoundaryCayleyInput) (s : ℕ) (r : BoundaryCayleyRotationResult),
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
    circleResidual (boundaryCayleyInputPolynomial p) W (boundaryCayleyContactPoint r.contact) = 0 :=
  boundary_cayley_rotation_soundness_certificate

theorem FULLG4 : ∀ p : BoundaryCayleyInput, boundaryCayleyLinearSourcePromise p →
    (∀ z : ℂ, ‖z‖ = 1 → ‖(boundaryCayleyInputPolynomial p).eval z‖ ≤ 1) →
    ∀ s : ℕ, ∃ r : BoundaryCayleyRotationResult, boundaryCayleyRotationRun p s = some r :=
  boundary_cayley_rotation_complete_certificate

-- Producer first, then consumer of ALL G3 clauses; never a caller-supplied packet.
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
    circleResidual (boundaryCayleyInputPolynomial p) W (boundaryCayleyContactPoint r.contact) = 0 := by
  intro s
  obtain ⟨r,hr⟩ := FULLG4 p promise bound s
  exact ⟨r,hr,FULLG3 p s r hr⟩

-- Main fixture is an ORIGINAL Gaussian dyadic array, not a denominator-200 input.
private def e5Array : GaussianDyadicArray 2 := ⟨3,#v[(3,4),(3,0),(0,0)]⟩
private def e5Input : BoundaryCayleyInput := ⟨3,4,3,0,0,0,8⟩

theorem e5_original_dyadic : boundaryCayleyFromDyadic e5Array = e5Input := by decide +kernel

theorem e5_original_decoder : boundaryCayleyInputPolynomial e5Input =
    boundaryCayleyArrayPolynomial e5Array := by
  rw [← e5_original_dyadic]
  exact boundary_cayley_from_dyadic_polynomial e5Array

-- Filled from the independent executable Euclidean probe, not a spec gcd oracle.
private def e5GCD : List ℚ := [1200,600]
private def e5Contact : BoundaryCayleyContactResult := ⟨e5GCD,-2,3,4,5⟩

theorem e5_actual_gcd : boundaryCayleyRatEuclidRun (boundaryCayleyRatSource e5Input)
    (boundaryCayleyRatDerivativeSource e5Input) = some e5GCD := by decide +kernel

theorem e5_actual_contact : boundaryCayleyContactRun e5Input = some e5Contact := by decide +kernel

theorem e5_source_promise : boundaryCayleyLinearSourcePromise e5Input := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  rw [← boundary_cayley_linear_source_gcd_degree e5Input e5GCD e5_actual_gcd]
  exact Polynomial.natDegree_eq_of_degree_eq_some
    (boundary_cayley_rat_normalized_degree _ (by decide +kernel) (by decide +kernel))

theorem e5_source_factorization : boundaryCayleyRatSourcePolynomial e5Input =
    C 12 * (X+C 2)^2 * (X^2+1) := by
  rw [boundary_cayley_rat_source_polynomial]
  norm_num [e5Input,boundaryCayleyDefect,boundaryCayleyQuarticPolynomial,Polynomial.C_ofNat]
  ring

theorem e5_non_dyadic_contact :
    (boundaryCayleyContactPoint e5Contact).re = 3/5 ∧
    (boundaryCayleyContactPoint e5Contact).im = 4/5 ∧ e5Contact.coordinate = -2 := by
  norm_num [boundaryCayleyContactPoint,e5Contact]

theorem e5_rotated_input : boundaryCayleyRotateInput e5Input e5Contact =
    ⟨75,100,45,60,0,0,200⟩ := by decide +kernel

theorem e5_shared_integer_scale : boundaryCayleyRotationShift e5Contact 0 = 10 ∧
    boundaryCayleyRotationQuotient e5Contact 0 = 40 ∧
    e5Contact.etaDen^2 * boundaryCayleyRotationQuotient e5Contact 0 = 1000 := by decide +kernel

theorem e5_gamma : boundaryCayleyRotationGamma e5Contact 0 = 1000/1024 := by
  rw [boundaryCayleyRotationGamma,e5_shared_integer_scale.1,e5_shared_integer_scale.2.1]
  norm_num [e5Contact]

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

-- Named actual run: existence is kernel computation, independent of completeness.
theorem e5_actual_isSome : (boundaryCayleyRotationRun e5Input 0).isSome = true := by decide +kernel

private def e5Result : BoundaryCayleyRotationResult :=
  (boundaryCayleyRotationRun e5Input 0).get (by exact e5_actual_isSome)

theorem e5_actual_execution : boundaryCayleyRotationRun e5Input 0 = some e5Result := by
  exact (Option.some_get _).symm

-- Integer relations show shared denominator-clearing, not independent rounding.
theorem e5_actual_output_relations :
    e5Result.contact = e5Contact ∧ e5Result.shift = 10 ∧ e5Result.quotient = 40 ∧
    e5Result.output.coefficients[0].2 = 0 ∧
    5*e5Result.output.coefficients[1].1 = -3*e5Result.output.coefficients[0].1 ∧
    5*e5Result.output.coefficients[1].2 = 4*e5Result.output.coefficients[0].1 ∧
    e5Result.output.coefficients[2] = (0,0) := by decide +kernel

-- Actual non-dyadic contact is an exact root of the DYADIC output via full G3.
theorem e5_actual_exact_root :
    (boundaryCayleyArrayPolynomial e5Result.output).eval (boundaryCayleyContactPoint e5Contact) = 0 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hroot,_⟩ :=
    FULLG3 e5Input 0 e5Result e5_actual_execution
  simpa only [e5_actual_output_relations.1] using hroot

-- The complete all-clause consumer is instantiated at the ORIGINAL dyadic source.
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
    circleResidual (boundaryCayleyInputPolynomial e5Input) W (boundaryCayleyContactPoint r.contact) = 0 :=
  FULL_ACTUAL_PRODUCER_CONSUMER e5Input e5_source_promise e5_circle_bound

private def smallInput : BoundaryCayleyInput := ⟨1,0,0,1,0,0,2⟩
private def smallContact : BoundaryCayleyContactResult := ⟨[-64,64],1,0,-2,2⟩

theorem small_actual_contact : boundaryCayleyContactRun smallInput = some smallContact := by decide +kernel

theorem small_gamma_one : boundaryCayleyRotationGamma smallContact 0 = 1 := by
  have hk : boundaryCayleyRotationShift smallContact 0 = 8 := by decide +kernel
  have hh : boundaryCayleyRotationQuotient smallContact 0 = 64 := by decide +kernel
  rw [boundaryCayleyRotationGamma,hk,hh]
  norm_num [smallContact]

theorem small_point : boundaryCayleyContactPoint smallContact = -Complex.I := by
  apply Complex.ext <;> norm_num [boundaryCayleyContactPoint,smallContact]

theorem small_actual_isSome : (boundaryCayleyRotationRun smallInput 0).isSome = true := by
  decide +kernel

-- E=1, target zero, and a deliberately NON-unit eta: algebraic G1 needs no unit premise.
private def nonunitContact : BoundaryCayleyContactResult := ⟨[],0,2,3,1⟩

theorem e1_target_zero : boundaryCayleyRotationShift nonunitContact 0 = 6 ∧
    boundaryCayleyRotationQuotient nonunitContact 0 = 64 ∧
    boundaryCayleyRotationGamma nonunitContact 0 = 1 := by
  norm_num [boundaryCayleyRotationShift,boundaryCayleyRotationQuotient,
    boundaryCayleyRotationGamma,nonunitContact]

theorem arbitrary_zero_array (r : BoundaryCayleyContactResult) (s b : ℕ) (hE : 0 < r.etaDen) :
    boundaryCayleyArrayPolynomial (boundaryCayleyClearRotate r ⟨b,#v[(0,0),(0,0),(0,0)]⟩ s) =
      C (boundaryCayleyRotationGamma r s : ℂ) *
        boundaryCayleyRotationPullback r
          (boundaryCayleyArrayPolynomial ⟨b,#v[(0,0),(0,0),(0,0)]⟩) :=
  (FULLG1.2 r _ s hE).2.2.2.2.2.2.2.2

theorem pole_c4_zero : (boundaryCayleyDefect ⟨1,0,0,0,1,0,2⟩).c4 = 0 := by decide +kernel

theorem pole_actual_rejected (s : ℕ) : boundaryCayleyRotationRun ⟨1,0,0,0,1,0,2⟩ s = none := by
  have hc : boundaryCayleyContactRun ⟨1,0,0,0,1,0,2⟩ = none := by decide +kernel
  simp only [boundaryCayleyRotationRun,hc]

-- Full source promise alone is insufficient for G4: known-pole K is negative.
private def unboundedInput : BoundaryCayleyInput := ⟨4,0,-3,0,-3,0,4⟩

theorem unbounded_source_promise : boundaryCayleyLinearSourcePromise unboundedInput := by
  have hg : boundaryCayleyRatEuclidRun (boundaryCayleyRatSource unboundedInput)
      (boundaryCayleyRatDerivativeSource unboundedInput) = some [0,-360] := by decide +kernel
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  rw [← boundary_cayley_linear_source_gcd_degree unboundedInput _ hg]
  exact Polynomial.natDegree_eq_of_degree_eq_some
    (boundary_cayley_rat_normalized_degree _ (by decide +kernel) (by decide +kernel))

theorem unbounded_actual_rejected : boundaryCayleyRotationRun unboundedInput 0 = none := by decide +kernel

-- Hard transitive standard-three guards cover production endpoints and named tests.
run_cmd do
  for target in #[
      ``boundary_cayley_rotation_representation_certificate,
      ``boundary_cayley_rotation_transport_certificate,
      ``boundary_cayley_rotation_soundness_certificate,
      ``boundary_cayley_rotation_complete_certificate,
      ``boundary_cayley_rotation_source_endpoint,
      ``FULLG1, ``FULLG2, ``FULLG3, ``FULLG4, ``FULL_ACTUAL_PRODUCER_CONSUMER,
      ``e5_original_dyadic, ``e5_original_decoder, ``e5_actual_gcd, ``e5_actual_contact, ``e5_source_promise,
      ``e5_source_factorization, ``e5_non_dyadic_contact, ``e5_rotated_input,
      ``e5_shared_integer_scale, ``e5_gamma, ``e5_circle_bound, ``e5_actual_isSome,
      ``e5_actual_execution, ``e5_actual_output_relations, ``e5_actual_exact_root,
      ``e5_all_targets, ``small_actual_contact, ``small_gamma_one, ``small_point,
      ``small_actual_isSome, ``e1_target_zero,
      ``arbitrary_zero_array, ``pole_c4_zero, ``pole_actual_rejected,
      ``unbounded_source_promise, ``unbounded_actual_rejected] do
    for axiomName in (← Lean.collectAxioms target) do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "unexpected axiom {axiomName} in {target}"
end Qatlib.Tests.QSPBoundaryCayleyRotationRegression
end
