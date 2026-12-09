import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyDyadicModel
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyDyadicRepresentation
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyDyadicBounds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
set_option backward.isDefEq.respectTransparency false
/-! Independent full local G1–G3 and original-polynomial consumers.

Only explicit unsigned denominator / signed coefficient word sizes are measured.
These are NOT executed-power, division, rational-arithmetic, integer-square-root,
FFT, allocation, peak-memory, runtime, or root-locator certificates. Contact is
proved about the ORIGINAL polynomial; it is not a complement-zero promise or
an executable contact oracle. No research-contract module is imported. -/
set_option autoImplicit false
noncomputable section
namespace Qatlib.Tests.QSPBoundaryCayleyDyadicRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation Polynomial

-- Literal FULL G1: every representation identity, for all original arrays.
theorem FULLG1 : ∀ a : GaussianDyadicArray 2,
    (boundaryCayleyFromDyadic a).denominator = 2^a.precision ∧
    0 < (boundaryCayleyFromDyadic a).denominator ∧
    boundaryCayleyInputPolynomial (boundaryCayleyFromDyadic a) = boundaryCayleyArrayPolynomial a ∧
    (boundaryCayleyFromDyadic a).denominator.size = a.precision + 1 ∧
    gaussianArrayPayload a = a.precision.size + boundaryCayleyDyadicNumeratorBits a + 6 ∧
    boundaryCayleyExplicitInputBits (boundaryCayleyFromDyadic a) =
      (boundaryCayleyFromDyadic a).denominator.size + boundaryCayleyDyadicNumeratorBits a + 6 :=
  QuantumAlgorithmResearch.QSPZeroMarginDeflation.boundary_cayley_dyadic_representation_certificate

-- Literal FULL G2: exactly one original contact, with all four conclusions.
-- In particular no full-circle bound, exact-degree or canonicality premise.
theorem FULLG2 : ∀ a : GaussianDyadicArray 2,
    (∃ z : ℂ, ‖z‖ = 1 ∧ ‖(boundaryCayleyArrayPolynomial a).eval z‖ = 1) →
    2^a.precision ≤ boundaryCayleyDyadicMass a ∧
    (boundaryCayleyFromDyadic a).denominator.size ≤ boundaryCayleyDyadicNumeratorBits a ∧
    (boundaryCayleyFromDyadic a).denominator.size ≤ gaussianArrayPayload a ∧
    boundaryCayleyExplicitInputBits (boundaryCayleyFromDyadic a) ≤ 2*gaussianArrayPayload a :=
  QuantumAlgorithmResearch.QSPZeroMarginDeflation.boundary_cayley_dyadic_contact_size_certificate

-- Literal FULL G3, including the exact norm at EVERY complex argument.
theorem FULLG3 :
    let a : GaussianDyadicArray 2 := ⟨16,#v[(1,0),(0,0),(0,0)]⟩
    gaussianArrayPayload a = 12 ∧
    (boundaryCayleyFromDyadic a).denominator.size = 17 ∧
    (∀ z : ℂ, ‖(boundaryCayleyArrayPolynomial a).eval z‖ = 1/(65536:ℝ)) ∧
    ¬ (∃ z : ℂ, ‖z‖ = 1 ∧ ‖(boundaryCayleyArrayPolynomial a).eval z‖ = 1) :=
  QuantumAlgorithmResearch.QSPZeroMarginDeflation.boundary_cayley_dyadic_no_contact_counterexample

-- Exactly the complete G2 conclusion, reused by concrete consumers below.
private def PayloadBounds (a : GaussianDyadicArray 2) : Prop :=
  2^a.precision ≤ boundaryCayleyDyadicMass a ∧
  (boundaryCayleyFromDyadic a).denominator.size ≤ boundaryCayleyDyadicNumeratorBits a ∧
  (boundaryCayleyFromDyadic a).denominator.size ≤ gaussianArrayPayload a ∧
  boundaryCayleyExplicitInputBits (boundaryCayleyFromDyadic a) ≤ 2*gaussianArrayPayload a

-- A consumer starts with contact of the original boundary-input polynomial,
-- not a hand-supplied bound on the coefficient mass or the output words.
theorem payload_from_original_contact (a : GaussianDyadicArray 2)
    (h : ∃ z : ℂ, ‖z‖ = 1 ∧
      ‖(boundaryCayleyInputPolynomial (boundaryCayleyFromDyadic a)).eval z‖ = 1) :
    PayloadBounds a := by
  apply FULLG2 a
  obtain ⟨z, hz, hp⟩ := h
  exact ⟨z, hz, by simpa only [(FULLG1 a).2.2.1] using hp⟩

-- Deliberately redundant precision: P=1, precision=8, numerator=256.
-- This is legal input, and denominator bits ≤ numerator bits is SHARP.
private def one : GaussianDyadicArray 2 := ⟨8, #v[(256,0),(0,0),(0,0)]⟩
private def oneOriginal : BoundaryCayleyInput := ⟨256,0,0,0,0,0,256⟩
private theorem one_adapter : boundaryCayleyFromDyadic one = oneOriginal := by decide +kernel

theorem one_original_eval (z : ℂ) : (boundaryCayleyInputPolynomial oneOriginal).eval z = 1 := by
  norm_num [boundaryCayleyInputPolynomial, oneOriginal]

theorem one_array_eval (z : ℂ) : (boundaryCayleyArrayPolynomial one).eval z = 1 := by
  rw [← (FULLG1 one).2.2.1, one_adapter]
  exact one_original_eval z

theorem one_original_contact : ∃ z : ℂ, ‖z‖ = 1 ∧
    ‖(boundaryCayleyInputPolynomial (boundaryCayleyFromDyadic one)).eval z‖ = 1 := by
  refine ⟨1, by simp, ?_⟩
  rw [one_adapter, one_original_eval]
  simp

theorem one_payload_bounds : PayloadBounds one :=
  payload_from_original_contact one one_original_contact

theorem one_sharp_words :
    (boundaryCayleyFromDyadic one).denominator = 256 ∧
    boundaryCayleyDyadicMass one = 256 ∧
    boundaryCayleyDyadicNumeratorBits one = 9 ∧
    (boundaryCayleyFromDyadic one).denominator.size = 9 ∧
    gaussianArrayPayload one = 19 ∧
    boundaryCayleyExplicitInputBits (boundaryCayleyFromDyadic one) = 24 := by decide +kernel

theorem one_sharp_equality : (boundaryCayleyFromDyadic one).denominator.size =
    boundaryCayleyDyadicNumeratorBits one := by decide +kernel

-- Actual real nonconstant input P=(1+X)/2, with contact at z=1.
private def realHalf : GaussianDyadicArray 2 := ⟨1, #v[(1,0),(1,0),(0,0)]⟩
private def realOriginal : BoundaryCayleyInput := ⟨1,0,1,0,0,0,2⟩
private theorem real_adapter : boundaryCayleyFromDyadic realHalf = realOriginal := by decide +kernel

theorem real_original_eval (z : ℂ) :
    (boundaryCayleyInputPolynomial realOriginal).eval z = (1+z)/2 := by
  norm_num [boundaryCayleyInputPolynomial, realOriginal]
  ring

theorem real_array_eval (z : ℂ) : (boundaryCayleyArrayPolynomial realHalf).eval z = (1+z)/2 := by
  rw [← (FULLG1 realHalf).2.2.1, real_adapter]
  exact real_original_eval z

theorem real_original_contact : ∃ z : ℂ, ‖z‖ = 1 ∧
    ‖(boundaryCayleyInputPolynomial (boundaryCayleyFromDyadic realHalf)).eval z‖ = 1 := by
  refine ⟨1, by simp, ?_⟩
  rw [real_adapter, real_original_eval]
  norm_num

theorem real_payload_bounds : PayloadBounds realHalf :=
  payload_from_original_contact realHalf real_original_contact

-- (3+4i)/5 is NOT a dyadic coefficient; it is intentionally not encoded.
-- Instead this genuine mixed real/imaginary dyadic input is P=(1+iX)/2.
-- Its contact is at -i, away from the Cayley pole z=1; denominator is 2.
private def mixed : GaussianDyadicArray 2 := ⟨1, #v[(1,0),(0,1),(0,0)]⟩
private def mixedOriginal : BoundaryCayleyInput := ⟨1,0,0,1,0,0,2⟩
private theorem mixed_adapter : boundaryCayleyFromDyadic mixed = mixedOriginal := by decide +kernel

theorem mixed_original_eval (z : ℂ) :
    (boundaryCayleyInputPolynomial mixedOriginal).eval z = (1+Complex.I*z)/2 := by
  norm_num [boundaryCayleyInputPolynomial, mixedOriginal]
  ring

theorem mixed_array_eval (z : ℂ) :
    (boundaryCayleyArrayPolynomial mixed).eval z = (1+Complex.I*z)/2 := by
  rw [← (FULLG1 mixed).2.2.1, mixed_adapter]
  exact mixed_original_eval z

theorem mixed_contact_value : (boundaryCayleyInputPolynomial mixedOriginal).eval (-Complex.I) = 1 := by
  rw [mixed_original_eval]
  norm_num

theorem mixed_original_contact : ∃ z : ℂ, ‖z‖ = 1 ∧
    ‖(boundaryCayleyInputPolynomial (boundaryCayleyFromDyadic mixed)).eval z‖ = 1 := by
  refine ⟨-Complex.I, by simp, ?_⟩
  rw [mixed_adapter, mixed_contact_value]
  simp

theorem mixed_payload_bounds : PayloadBounds mixed :=
  payload_from_original_contact mixed mixed_original_contact

theorem mixed_words : (boundaryCayleyFromDyadic mixed).denominator = 2 ∧
    boundaryCayleyDyadicMass mixed = 2 ∧
    boundaryCayleyDyadicNumeratorBits mixed = 2 ∧
    (boundaryCayleyFromDyadic mixed).denominator.size = 2 ∧
    gaussianArrayPayload mixed = 9 ∧
    boundaryCayleyExplicitInputBits (boundaryCayleyFromDyadic mixed) = 10 := by decide +kernel

-- G2 really needs no full-circle upper bound: P=1+2X contacts at -1,
-- but its norm at 1 is 3. The premise is proved from the original source.
private def unbounded : GaussianDyadicArray 2 := ⟨0,#v[(1,0),(2,0),(0,0)]⟩

theorem unbounded_original_contact : ∃ z : ℂ, ‖z‖ = 1 ∧
    ‖(boundaryCayleyInputPolynomial (boundaryCayleyFromDyadic unbounded)).eval z‖ = 1 := by
  refine ⟨-1, by simp, ?_⟩
  norm_num [boundaryCayleyInputPolynomial, boundaryCayleyFromDyadic, unbounded]

theorem unbounded_payload_bounds : PayloadBounds unbounded :=
  payload_from_original_contact unbounded unbounded_original_contact

theorem unbounded_not_circle_bounded :
    ¬ (∀ z : ℂ, ‖z‖ = 1 → ‖(boundaryCayleyArrayPolynomial unbounded).eval z‖ ≤ 1) := by
  intro h
  have h1 := h 1 (by simp)
  rw [← (FULLG1 unbounded).2.2.1] at h1
  norm_num [boundaryCayleyInputPolynomial, boundaryCayleyFromDyadic, unbounded] at h1

-- FULL G3 consumed on the exact concrete noncontact array. Boundedness is
-- true, but the 17-bit explicit denominator exceeds the 12-bit input payload.
private def tiny : GaussianDyadicArray 2 := ⟨16, #v[(1,0),(0,0),(0,0)]⟩
theorem tiny_facts : gaussianArrayPayload tiny = 12 ∧
    (boundaryCayleyFromDyadic tiny).denominator.size = 17 ∧
    (∀ z : ℂ, ‖(boundaryCayleyArrayPolynomial tiny).eval z‖ = 1/(65536:ℝ)) ∧
    ¬ (∃ z : ℂ, ‖z‖ = 1 ∧ ‖(boundaryCayleyArrayPolynomial tiny).eval z‖ = 1) :=
  FULLG3

theorem tiny_bounded : ∀ z : ℂ, ‖z‖ = 1 → ‖(boundaryCayleyArrayPolynomial tiny).eval z‖ ≤ 1 := by
  intro z _hz
  rw [tiny_facts.2.2.1 z]
  norm_num

theorem tiny_size_failure :
    ¬ (boundaryCayleyFromDyadic tiny).denominator.size ≤ gaussianArrayPayload tiny := by
  rw [tiny_facts.1, tiny_facts.2.1]
  decide

-- The ZERO ORIGINAL polynomial has no contact. This must not be confused
-- with a zero COMPLEMENT of the saturated original P=1 above.
private def zeroOriginalArray : GaussianDyadicArray 2 := ⟨8, #v[(0,0),(0,0),(0,0)]⟩
private def zeroOriginal : BoundaryCayleyInput := ⟨0,0,0,0,0,0,256⟩
private theorem zero_adapter : boundaryCayleyFromDyadic zeroOriginalArray = zeroOriginal := by decide +kernel

theorem zero_original_eval (z : ℂ) : (boundaryCayleyInputPolynomial zeroOriginal).eval z = 0 := by
  simp [boundaryCayleyInputPolynomial, zeroOriginal]

theorem zero_array_eval (z : ℂ) : (boundaryCayleyArrayPolynomial zeroOriginalArray).eval z = 0 := by
  rw [← (FULLG1 zeroOriginalArray).2.2.1, zero_adapter]
  exact zero_original_eval z

theorem zero_original_no_contact : ¬ (∃ z : ℂ, ‖z‖ = 1 ∧
    ‖(boundaryCayleyInputPolynomial (boundaryCayleyFromDyadic zeroOriginalArray)).eval z‖ = 1) := by
  rintro ⟨z, _hz, hp⟩
  rw [zero_adapter, zero_original_eval] at hp
  norm_num at hp

theorem zero_array_no_contact : ¬ (∃ z : ℂ, ‖z‖ = 1 ∧
    ‖(boundaryCayleyArrayPolynomial zeroOriginalArray).eval z‖ = 1) := by
  rintro ⟨z, _hz, hp⟩
  rw [zero_array_eval] at hp
  norm_num at hp

theorem zero_size_failure :
    boundaryCayleyDyadicMass zeroOriginalArray = 0 ∧
    boundaryCayleyDyadicNumeratorBits zeroOriginalArray = 0 ∧
    ¬ (boundaryCayleyFromDyadic zeroOriginalArray).denominator.size ≤
      boundaryCayleyDyadicNumeratorBits zeroOriginalArray := by decide +kernel

#print axioms QuantumAlgorithmResearch.QSPZeroMarginDeflation.boundary_cayley_dyadic_representation_certificate
#print axioms QuantumAlgorithmResearch.QSPZeroMarginDeflation.boundary_cayley_dyadic_contact_size_certificate
#print axioms QuantumAlgorithmResearch.QSPZeroMarginDeflation.boundary_cayley_dyadic_no_contact_counterexample
#print axioms FULLG1
#print axioms FULLG2
#print axioms FULLG3
#print axioms payload_from_original_contact
#print axioms one_original_eval
#print axioms one_array_eval
#print axioms one_original_contact
#print axioms one_payload_bounds
#print axioms one_sharp_words
#print axioms one_sharp_equality
#print axioms real_original_eval
#print axioms real_array_eval
#print axioms real_original_contact
#print axioms real_payload_bounds
#print axioms mixed_original_eval
#print axioms mixed_array_eval
#print axioms mixed_contact_value
#print axioms mixed_original_contact
#print axioms mixed_payload_bounds
#print axioms mixed_words
#print axioms unbounded_original_contact
#print axioms unbounded_payload_bounds
#print axioms unbounded_not_circle_bounded
#print axioms tiny_facts
#print axioms tiny_bounded
#print axioms tiny_size_failure
#print axioms zero_original_eval
#print axioms zero_array_eval
#print axioms zero_original_no_contact
#print axioms zero_array_no_contact
#print axioms zero_size_failure

-- Hard transitive axiom audit, not just informational printed output.
run_cmd do
  for target in #[
      ``QuantumAlgorithmResearch.QSPZeroMarginDeflation.boundary_cayley_dyadic_representation_certificate,
      ``QuantumAlgorithmResearch.QSPZeroMarginDeflation.boundary_cayley_dyadic_contact_size_certificate,
      ``QuantumAlgorithmResearch.QSPZeroMarginDeflation.boundary_cayley_dyadic_no_contact_counterexample,
      ``FULLG1, ``FULLG2, ``FULLG3, ``payload_from_original_contact,
      ``one_original_eval, ``one_array_eval, ``one_original_contact,
      ``one_payload_bounds, ``one_sharp_words, ``one_sharp_equality,
      ``real_original_eval, ``real_array_eval, ``real_original_contact, ``real_payload_bounds,
      ``mixed_original_eval, ``mixed_array_eval, ``mixed_contact_value,
      ``mixed_original_contact, ``mixed_payload_bounds, ``mixed_words,
      ``unbounded_original_contact, ``unbounded_payload_bounds, ``unbounded_not_circle_bounded,
      ``tiny_facts, ``tiny_bounded, ``tiny_size_failure,
      ``zero_original_eval, ``zero_array_eval, ``zero_original_no_contact,
      ``zero_array_no_contact, ``zero_size_failure] do
    for axiomName in (← Lean.collectAxioms target) do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "unexpected axiom {axiomName} in {target}"

end Qatlib.Tests.QSPBoundaryCayleyDyadicRegression
