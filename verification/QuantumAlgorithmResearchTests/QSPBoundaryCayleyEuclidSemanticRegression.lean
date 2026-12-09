import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyRatAlgebra
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyRatDivision
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyRatEuclid
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyRatSource
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyRatContact
set_option backward.isDefEq.respectTransparency false
/-!
Independent full-contract consumers and actual kernel execution regressions.

Independent literal G1–G7 consumers for the complete frozen contracts at
965992a619c60aec3e5e357e45e223568d701974. No contract module is imported and
no contract abbreviation is used as a test expectation. Every public endpoint below is checked against the literal complete type.

The executable producers are exactly the recovered List/Rat model. Ground
execution proofs use only `decide +kernel`; no native reflection, oracle, generic
PDF source, fabricated semantic certificate, or mathematical gcd substitutes for
execution. G4's existential Bezout witnesses are mathematical, not runtime output.

Scope: arithmetic/source correctness and SUCCESS-SOUND contact recognition for
the ORIGINAL input polynomial. NOT unknown-contact completeness, uniqueness,
arbitrary-degree totality, a cost bound, or faithful rotation. In particular,
G3 bounds only the trimmed dividend and excludes a zero polynomial divisor;
G5 includes zero/nonmonic inputs but bounds both trimmed lengths. The actual
Euclid output need not be monic. G6 has NO denominator-positivity premise.
-/
set_option autoImplicit false
set_option warningAsError true

namespace Qatlib.Tests.QSPBoundaryCayleyEuclidSemanticRegression
open QuantumAlgorithmResearch.QSPZeroMarginDeflation Polynomial

-- FULL literal G1, including trim length and the essential zero iff.
theorem FULLG1 :
    (∀ a : BoundaryCayleyRatWords,
      boundaryCayleyRatPolynomial (boundaryCayleyRatTrim a) = boundaryCayleyRatPolynomial a ∧
      boundaryCayleyRatTrim (boundaryCayleyRatTrim a) = boundaryCayleyRatTrim a ∧
      (boundaryCayleyRatTrim a).length ≤ a.length ∧
      (boundaryCayleyRatTrim a = [] ↔ boundaryCayleyRatPolynomial a = 0)) ∧
    (∀ a b : BoundaryCayleyRatWords,
      boundaryCayleyRatPolynomial (boundaryCayleyRatAdd a b) =
        boundaryCayleyRatPolynomial a + boundaryCayleyRatPolynomial b) ∧
    (∀ (c : ℚ) (a : BoundaryCayleyRatWords),
      boundaryCayleyRatPolynomial (boundaryCayleyRatScale c a) =
        C c * boundaryCayleyRatPolynomial a) ∧
    (∀ a b : BoundaryCayleyRatWords,
      boundaryCayleyRatPolynomial (boundaryCayleyRatSub a b) =
        boundaryCayleyRatPolynomial a - boundaryCayleyRatPolynomial b) ∧
    (∀ (k : ℕ) (a : BoundaryCayleyRatWords),
      boundaryCayleyRatPolynomial (boundaryCayleyRatShift k a) =
        X^k * boundaryCayleyRatPolynomial a) :=
  QuantumAlgorithmResearch.QSPZeroMarginDeflation.boundary_cayley_rat_algebra_certificate

-- FULL literal G2: all successful inputs, all five conclusions, no length bound.
theorem FULLG2 : ∀ (a b : BoundaryCayleyRatWords) (d : BoundaryCayleyRatDivision),
    boundaryCayleyRatDivRun a b = some d →
    boundaryCayleyRatPolynomial b ≠ 0 ∧
    boundaryCayleyRatPolynomial a =
      boundaryCayleyRatPolynomial b * boundaryCayleyRatPolynomial d.quotient +
        boundaryCayleyRatPolynomial d.remainder ∧
    boundaryCayleyRatTrim d.remainder = d.remainder ∧
    d.remainder.length < (boundaryCayleyRatTrim b).length ∧
    (boundaryCayleyRatPolynomial d.remainder).degree < (boundaryCayleyRatPolynomial b).degree :=
  QuantumAlgorithmResearch.QSPZeroMarginDeflation.boundary_cayley_rat_division_soundness_certificate

-- FULL literal G3: NO divisor length bound and NO zero-divisor totality claim.
theorem FULLG3 : ∀ a b : BoundaryCayleyRatWords,
    (boundaryCayleyRatTrim a).length ≤ 5 → boundaryCayleyRatPolynomial b ≠ 0 →
    ∃ d : BoundaryCayleyRatDivision, boundaryCayleyRatDivRun a b = some d :=
  QuantumAlgorithmResearch.QSPZeroMarginDeflation.boundary_cayley_rat_division_complete_certificate

-- FULL literal G4: trimmed associate, biconditional for EVERY common divisor,
-- and derived Bezout existence; do not silently replace this by monic gcd.
theorem FULLG4 : ∀ a b g : BoundaryCayleyRatWords,
    boundaryCayleyRatEuclidRun a b = some g →
    boundaryCayleyRatTrim g = g ∧
    (∀ h : Polynomial ℚ, h ∣ boundaryCayleyRatPolynomial g ↔
      h ∣ boundaryCayleyRatPolynomial a ∧ h ∣ boundaryCayleyRatPolynomial b) ∧
    (∃ u v : Polynomial ℚ, boundaryCayleyRatPolynomial g =
      u * boundaryCayleyRatPolynomial a + v * boundaryCayleyRatPolynomial b) :=
  QuantumAlgorithmResearch.QSPZeroMarginDeflation.boundary_cayley_rat_euclid_soundness_certificate

-- FULL literal G5: genuinely quantified totality, INCLUDING both zero inputs.
theorem FULLG5 : ∀ a b : BoundaryCayleyRatWords,
    (boundaryCayleyRatTrim a).length ≤ 5 → (boundaryCayleyRatTrim b).length ≤ 5 →
    ∃ g : BoundaryCayleyRatWords, boundaryCayleyRatEuclidRun a b = some g :=
  QuantumAlgorithmResearch.QSPZeroMarginDeflation.boundary_cayley_rat_euclid_complete_certificate

-- FULL literal G6: actual original defect T, actual T', actual finite execution;
-- every input, including denominator zero, with no recognition assumption.
theorem FULLG6 : ∀ p : BoundaryCayleyInput,
    boundaryCayleyRatSourcePolynomial p =
      (boundaryCayleyQuarticPolynomial (boundaryCayleyDefect p)).map (Int.castRingHom ℚ) ∧
    boundaryCayleyRatPolynomial (boundaryCayleyRatDerivativeSource p) =
      (boundaryCayleyRatSourcePolynomial p).derivative ∧
    (∃ g : BoundaryCayleyRatWords,
      boundaryCayleyRatEuclidRun (boundaryCayleyRatSource p)
        (boundaryCayleyRatDerivativeSource p) = some g) :=
  QuantumAlgorithmResearch.QSPZeroMarginDeflation.boundary_cayley_rat_source_certificate

-- FULL literal G7: retain BOTH guards, actual gcd run, BOTH common-root clauses,
-- positive output denominator, unit circle, and saturation of ORIGINAL p.
theorem FULLG7 : ∀ (p : BoundaryCayleyInput) (r : BoundaryCayleyContactResult),
    boundaryCayleyContactRun p = some r →
    0 < p.denominator ∧ 0 < (boundaryCayleyDefect p).c4 ∧
    boundaryCayleyRatEuclidRun (boundaryCayleyRatSource p)
      (boundaryCayleyRatDerivativeSource p) = some r.gcdWords ∧
    (boundaryCayleyRatSourcePolynomial p).eval r.coordinate = 0 ∧
    (boundaryCayleyRatSourcePolynomial p).derivative.eval r.coordinate = 0 ∧
    0 < r.etaDen ∧ ‖boundaryCayleyContactPoint r‖ = 1 ∧
    ‖(boundaryCayleyInputPolynomial p).eval (boundaryCayleyContactPoint r)‖ = 1 :=
  QuantumAlgorithmResearch.QSPZeroMarginDeflation.boundary_cayley_rat_contact_soundness_certificate

-- Explicit universal projections make these semantic obligations visible too.
theorem zero_iff_for_all_raw_words (a : BoundaryCayleyRatWords) :
    boundaryCayleyRatTrim a = [] ↔ boundaryCayleyRatPolynomial a = 0 :=
  (FULLG1.1 a).2.2.2

theorem quotient_remainder_identity_for_all_successful_inputs
    (a b : BoundaryCayleyRatWords) (d : BoundaryCayleyRatDivision)
    (hd : boundaryCayleyRatDivRun a b = some d) :
    boundaryCayleyRatPolynomial a =
      boundaryCayleyRatPolynomial b * boundaryCayleyRatPolynomial d.quotient +
        boundaryCayleyRatPolynomial d.remainder :=
  (FULLG2 a b d hd).2.1

-- Obtain an ACTUAL execution witness from the producer for every original p,
-- then consume G4; the hypotheses do not assume a certificate or successful run.
theorem original_source_producer (p : BoundaryCayleyInput) :
    boundaryCayleyRatSourcePolynomial p =
      (boundaryCayleyQuarticPolynomial (boundaryCayleyDefect p)).map (Int.castRingHom ℚ) ∧
    boundaryCayleyRatPolynomial (boundaryCayleyRatDerivativeSource p) =
      (boundaryCayleyRatSourcePolynomial p).derivative ∧
    ∃ g : BoundaryCayleyRatWords,
      boundaryCayleyRatEuclidRun (boundaryCayleyRatSource p)
        (boundaryCayleyRatDerivativeSource p) = some g ∧
      boundaryCayleyRatTrim g = g ∧
      (∀ h : Polynomial ℚ, h ∣ boundaryCayleyRatPolynomial g ↔
        h ∣ boundaryCayleyRatPolynomial (boundaryCayleyRatSource p) ∧
          h ∣ boundaryCayleyRatPolynomial (boundaryCayleyRatDerivativeSource p)) ∧
      (∃ u v : Polynomial ℚ, boundaryCayleyRatPolynomial g =
        u * boundaryCayleyRatPolynomial (boundaryCayleyRatSource p) +
          v * boundaryCayleyRatPolynomial (boundaryCayleyRatDerivativeSource p)) := by
  obtain ⟨hT, hTprime, g, hg⟩ := FULLG6 p
  exact ⟨hT, hTprime, g, hg,
    FULLG4 (boundaryCayleyRatSource p) (boundaryCayleyRatDerivativeSource p) g hg⟩

-- Kernel-only ground fixtures. These are execution checks, NOT replacements
-- for any of the universal FULLG1–FULLG7 declarations above.
theorem trim_trailing_zeros : boundaryCayleyRatTrim [0,1,0,0] = [0,1] := by
  decide +kernel
theorem trim_zero : boundaryCayleyRatTrim [0,0] = [] := by decide +kernel
theorem trim_nonmonic : boundaryCayleyRatTrim [2,4,0,0] = [2,4] := by decide +kernel

theorem division_zero_divisor : boundaryCayleyRatDivRun [1,2] [0,0] = none := by
  decide +kernel
theorem division_zero_dividend : boundaryCayleyRatDivRun [0,0] [1] = some ⟨[],[]⟩ := by
  decide +kernel
theorem division_nonmonic_constant :
    boundaryCayleyRatDivRun [2,4] [2] = some ⟨[1,2],[]⟩ := by decide +kernel
theorem division_nonmonic_linear :
    boundaryCayleyRatDivRun [1,3,2] [2,2] = some ⟨[1/2,1],[]⟩ := by decide +kernel
theorem division_nonzero_remainder :
    boundaryCayleyRatDivRun [2,3,2] [2,2] = some ⟨[1/2,1],[1]⟩ := by decide +kernel
theorem division_five_cancellations :
    boundaryCayleyRatDivRun [1,1,1,1,1] [1] = some ⟨[1,1,1,1,1],[]⟩ := by
  decide +kernel
theorem division_four_fuel_insufficient :
    boundaryCayleyRatDivAux 4 [1,1,1,1,1] [1] [] = none := by decide +kernel
theorem division_six_cancellations_rejected :
    boundaryCayleyRatDivRun [1,1,1,1,1,1] [1] = none := by decide +kernel
-- The divisor is LONGER than five; G3 deliberately has no divisor length bound.
theorem division_long_divisor :
    boundaryCayleyRatDivRun [1,1,1,1,1] [1,1,1,1,1,1,1,1] =
      some ⟨[],[1,1,1,1,1]⟩ := by decide +kernel

-- The stop guards run BEFORE matching on fuel; changing this order is a bug.
theorem division_zero_fuel_empty_guard :
    boundaryCayleyRatDivAux 0 [] [1] [7] = some ⟨[7],[]⟩ := by decide +kernel
theorem division_zero_fuel_short_guard :
    boundaryCayleyRatDivAux 0 [3] [1,1] [] = some ⟨[],[3]⟩ := by decide +kernel
theorem division_zero_fuel_needs_step :
    boundaryCayleyRatDivAux 0 [1] [1] [] = none := by decide +kernel
theorem euclid_zero_fuel_stop_guard :
    boundaryCayleyRatEuclidAux 0 [2] [] = some [2] := by decide +kernel
theorem euclid_zero_fuel_needs_step :
    boundaryCayleyRatEuclidAux 0 [] [2] = none := by decide +kernel

theorem euclid_zero_zero : boundaryCayleyRatEuclidRun [] [] = some [] := by decide +kernel
theorem euclid_padded_zero_zero :
    boundaryCayleyRatEuclidRun [0,0] [] = some [] := by decide +kernel
-- Preserve the ACTUAL constant associate 4, not its monic normalization 1.
theorem euclid_nonmonic_constant :
    boundaryCayleyRatEuclidRun [2] [4] = some [4] := by decide +kernel
theorem euclid_tight_five_steps :
    boundaryCayleyRatEuclidRun [0,2,0,1] [1,0,3,0,1] = some [1] := by decide +kernel
theorem euclid_four_fuel_insufficient :
    boundaryCayleyRatEuclidAux 4 [0,2,0,1] [1,0,3,0,1] = none := by decide +kernel

private def denominatorZero : BoundaryCayleyInput := ⟨0,0,0,0,0,0,0⟩
theorem denominator_zero_sources :
    boundaryCayleyRatSource denominatorZero = [0,0,0,0,0] ∧
    boundaryCayleyRatDerivativeSource denominatorZero = [0,0,0,0] := by decide +kernel
theorem denominator_zero_actual_total :
    boundaryCayleyRatEuclidRun (boundaryCayleyRatSource denominatorZero)
      (boundaryCayleyRatDerivativeSource denominatorZero) = some [] := by decide +kernel

-- Recovered ORIGINAL input fixture, copied accurately from the old strict
-- execution regression, not chosen to assume its own desired certificate.
private def originalFixture : BoundaryCayleyInput := ⟨50,-25,100,-50,-38,-41,200⟩
private def originalResult : BoundaryCayleyContactResult :=
  ⟨[33600000/169,16800000/169],-2,3,4,5⟩

theorem original_defect_fixture :
    boundaryCayleyDefect originalFixture = ⟨32000,0,32000,48000,14000⟩ := by
  decide +kernel
theorem original_source_words_fixture :
    boundaryCayleyRatSource originalFixture = [32000,0,32000,48000,14000] ∧
    boundaryCayleyRatDerivativeSource originalFixture = [0,64000,144000,56000] := by
  decide +kernel
theorem original_actual_gcd_fixture :
    boundaryCayleyRatEuclidRun (boundaryCayleyRatSource originalFixture)
      (boundaryCayleyRatDerivativeSource originalFixture) =
        some [33600000/169,16800000/169] := by decide +kernel
theorem original_execution : boundaryCayleyContactRun originalFixture = some originalResult := by
  decide +kernel
theorem original_coordinate_and_eta :
    originalResult.coordinate = -2 ∧ originalResult.etaRe = 3 ∧
      originalResult.etaIm = 4 ∧ originalResult.etaDen = 5 := by decide +kernel

-- Actual successful execution discharges G7's only premise. Retain EVERY
-- output, including original-polynomial saturation, not just a decoded root.
theorem original_success_semantics :
    0 < originalFixture.denominator ∧ 0 < (boundaryCayleyDefect originalFixture).c4 ∧
    boundaryCayleyRatEuclidRun (boundaryCayleyRatSource originalFixture)
      (boundaryCayleyRatDerivativeSource originalFixture) = some originalResult.gcdWords ∧
    (boundaryCayleyRatSourcePolynomial originalFixture).eval originalResult.coordinate = 0 ∧
    (boundaryCayleyRatSourcePolynomial originalFixture).derivative.eval originalResult.coordinate = 0 ∧
    0 < originalResult.etaDen ∧ ‖boundaryCayleyContactPoint originalResult‖ = 1 ∧
    ‖(boundaryCayleyInputPolynomial originalFixture).eval
      (boundaryCayleyContactPoint originalResult)‖ = 1 :=
  FULLG7 originalFixture originalResult original_execution

-- Existing hidden-pole, denominator-zero and rejected-noncontact fixtures.
-- These demonstrate scope guards, NOT domain completeness or uniqueness.
theorem hidden_pole_c4_zero : (boundaryCayleyDefect ⟨1,0,0,0,1,0,2⟩).c4 = 0 := by
  decide +kernel
theorem hidden_pole_rejected : boundaryCayleyContactRun ⟨1,0,0,0,1,0,2⟩ = none := by
  decide +kernel
theorem negative_c4_fixture : (boundaryCayleyDefect ⟨0,0,0,0,2,0,1⟩).c4 = -3 := by
  decide +kernel
theorem negative_c4_rejected : boundaryCayleyContactRun ⟨0,0,0,0,2,0,1⟩ = none := by
  decide +kernel
theorem denominator_zero_contact_rejected :
    boundaryCayleyContactRun ⟨0,0,0,0,0,0,0⟩ = none := by decide +kernel
theorem zero_polynomial_noncontact_rejected :
    boundaryCayleyContactRun ⟨0,0,0,0,0,0,1⟩ = none := by decide +kernel

-- Informational endpoint closure output, alongside the ENFORCED audit below.
#print axioms QuantumAlgorithmResearch.QSPZeroMarginDeflation.boundary_cayley_rat_algebra_certificate
#print axioms QuantumAlgorithmResearch.QSPZeroMarginDeflation.boundary_cayley_rat_division_soundness_certificate
#print axioms QuantumAlgorithmResearch.QSPZeroMarginDeflation.boundary_cayley_rat_division_complete_certificate
#print axioms QuantumAlgorithmResearch.QSPZeroMarginDeflation.boundary_cayley_rat_euclid_soundness_certificate
#print axioms QuantumAlgorithmResearch.QSPZeroMarginDeflation.boundary_cayley_rat_euclid_complete_certificate
#print axioms QuantumAlgorithmResearch.QSPZeroMarginDeflation.boundary_cayley_rat_source_certificate
#print axioms QuantumAlgorithmResearch.QSPZeroMarginDeflation.boundary_cayley_rat_contact_soundness_certificate
#print axioms FULLG1
#print axioms FULLG2
#print axioms FULLG3
#print axioms FULLG4
#print axioms FULLG5
#print axioms FULLG6
#print axioms FULLG7
#print axioms original_source_producer
#print axioms original_success_semantics

-- Hard transitive std3 allowlist. This rejects sorryAx, native reflection
-- axioms and every other nonstandard axiom; printing alone would not enforce it.
run_cmd do
  for target in #[
      ``QuantumAlgorithmResearch.QSPZeroMarginDeflation.boundary_cayley_rat_algebra_certificate,
      ``QuantumAlgorithmResearch.QSPZeroMarginDeflation.boundary_cayley_rat_division_soundness_certificate,
      ``QuantumAlgorithmResearch.QSPZeroMarginDeflation.boundary_cayley_rat_division_complete_certificate,
      ``QuantumAlgorithmResearch.QSPZeroMarginDeflation.boundary_cayley_rat_euclid_soundness_certificate,
      ``QuantumAlgorithmResearch.QSPZeroMarginDeflation.boundary_cayley_rat_euclid_complete_certificate,
      ``QuantumAlgorithmResearch.QSPZeroMarginDeflation.boundary_cayley_rat_source_certificate,
      ``QuantumAlgorithmResearch.QSPZeroMarginDeflation.boundary_cayley_rat_contact_soundness_certificate,
      ``FULLG1, ``FULLG2, ``FULLG3, ``FULLG4, ``FULLG5, ``FULLG6, ``FULLG7,
      ``zero_iff_for_all_raw_words, ``quotient_remainder_identity_for_all_successful_inputs,
      ``original_source_producer,
      ``trim_trailing_zeros, ``trim_zero, ``trim_nonmonic,
      ``division_zero_divisor, ``division_zero_dividend,
      ``division_nonmonic_constant, ``division_nonmonic_linear, ``division_nonzero_remainder,
      ``division_five_cancellations, ``division_four_fuel_insufficient,
      ``division_six_cancellations_rejected, ``division_long_divisor,
      ``division_zero_fuel_empty_guard, ``division_zero_fuel_short_guard,
      ``division_zero_fuel_needs_step, ``euclid_zero_fuel_stop_guard,
      ``euclid_zero_fuel_needs_step, ``euclid_zero_zero, ``euclid_padded_zero_zero,
      ``euclid_nonmonic_constant, ``euclid_tight_five_steps, ``euclid_four_fuel_insufficient,
      ``denominator_zero_sources, ``denominator_zero_actual_total,
      ``original_defect_fixture, ``original_source_words_fixture,
      ``original_actual_gcd_fixture, ``original_execution, ``original_coordinate_and_eta,
      ``original_success_semantics, ``hidden_pole_c4_zero, ``hidden_pole_rejected,
      ``negative_c4_fixture, ``negative_c4_rejected,
      ``denominator_zero_contact_rejected, ``zero_polynomial_noncontact_rejected] do
    for axiomName in (← Lean.collectAxioms target) do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "unexpected axiom {axiomName} in {target}"

end Qatlib.Tests.QSPBoundaryCayleyEuclidSemanticRegression
