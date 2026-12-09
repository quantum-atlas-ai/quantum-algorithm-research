import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoisyContactProfile
import Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.NativeNumerics.PhaseSynthesis

set_option autoImplicit false
namespace Qatlib.Tests.QSPNoisyContactProfileRegression
open Polynomial
open QuantumAlgorithmResearch.QSPZeroMarginDeflation

-- Independent complete source/run contract; no supplied root, profile, Gamma,
-- error/correctness certificate or zero-remainder premise appears as input.
example : ∀ (d m : ℕ) (xs : List GaussianRat) (κ B ρ : ℚ),
    xs.length = d + 1 → m ≤ d →
    let loc := countedNoisyContactLocator xs κ B ρ
    let σ := gaussianRatComplex loc.selected
    let p := dataPolynomial xs
    let f := X ^ d - p * (p.map (starRingEnd ℂ)).reflect d
    let q := f /ₘ ((X - C σ) ^ (2 * m))
    let j := C ((-σ) ^ m) * q
    let n := d - m
    let out := noisyContactProfile xs d m κ B ρ
    out.locator = loc ∧
    0 < out.encodedSelected.denominator ∧ gaussianPointValue out.encodedSelected = σ ∧
    0 < out.source.denominator ∧ out.source.coefficients.length = 2 * d + 1 ∧
    boundaryReinsertionPolynomial out.source = f ∧
    0 < out.quotient.denominator ∧ out.quotient.coefficients.length = 2 * n + 1 ∧
    boundaryReinsertionPolynomial out.quotient = q ∧
    out.phased.length = 2 * n + 1 ∧ dataPolynomial out.phased = j ∧
    0 < out.profile.denominator ∧ out.profile.coefficients.length = 2 * n + 1 ∧
    boundaryReinsertionPolynomial out.profile =
      C (1 / 2) * (j + (j.map (starRingEnd ℂ)).reflect (2 * n)) ∧
    out.half.length = n + 1 ∧
    (∀ k : Fin (n + 1), gaussianRatComplex (out.half.getD k.val gzero) =
      (boundaryReinsertionPolynomial out.profile).coeff (n + k.val)) ∧
    (gaussianRatComplex (out.half.getD 0 gzero)).im = 0 := noisy_contact_profile_algebra

-- Fixed divisions cover arbitrary counts/nominal degrees and nonzero remainders.
example : ∀ (s : GaussianIntegerFraction) (k : ℕ) (a : BoundaryReinsertionPacket),
    0 < a.denominator → 0 < s.denominator →
    (noisyFixedQuotient s k a).coefficients.length = a.coefficients.length - k ∧
    0 < (noisyFixedQuotient s k a).denominator ∧
    boundaryReinsertionPolynomial (noisyFixedQuotient s k a) =
      boundaryReinsertionPolynomial a /ₘ ((X - C (gaussianPointValue s)) ^ k) :=
  noisy_fixed_quotient_correct

-- Padding is at the declared cap, not at the actual trimmed degree.
example : ∀ (xs : List GaussianRat) (d : ℕ), xs.length = d + 1 →
    dataPolynomial (xs.reverse.map gconj) =
      ((dataPolynomial xs).map (starRingEnd ℂ)).reflect d := noisy_reverse_conj_decode

example : ∀ (xs : List GaussianRat),
    0 < (noisySourcePacket xs).denominator ∧
    (noisySourcePacket xs).coefficients.length = xs.length ∧
    boundaryReinsertionPolynomial (noisySourcePacket xs) = dataPolynomial xs := by
  intro xs
  exact ⟨noisy_source_packet_positive xs, noisy_source_packet_length xs, noisy_source_packet_decode xs⟩

-- Odd denominators are encoded exactly, not coerced into a dyadic input type.
example :
    gaussianPointValue (noisyPointPacket (1 / 3, -2 / 5)) =
      gaussianRatComplex (1 / 3, -2 / 5) := noisy_point_packet_decode _

example : noisySourcePacket [(1 / 3, 2 / 5), (0, -7 / 11)] =
    ⟨165, [(55, 66), (0, -105)]⟩ := by decide +kernel

-- Arbitrary repeated counts can run past the nominal degree without root tests.
example :
    let q := noisyFixedQuotient ⟨(1, 0), 1⟩ 5 (noisySourcePacket [(1, 0), (0, 0), (1, 0)])
    q.coefficients = [] ∧ 0 < q.denominator := by decide +kernel

-- Actual wrapper, constant tail n=0, including a nonreal rational contact.
example :
    let r := noisyContactProfile [(1 / 2, 0), (1 / 2, 0)] 1 1 (1 / 4) (1 / 4) (1 / 2)
    r.locator.selected = (1, 0) ∧ r.quotient.coefficients.length = 1 ∧
      r.half = [(1 / 4, 0)] := by decide +kernel

example :
    let r := noisyContactProfile [(1 / 2, 0), (3 / 10, -2 / 5)] 1 1 (1 / 4) (1 / 4) (1 / 2)
    r.locator.selected = (3 / 5, 4 / 5) ∧ r.quotient.coefficients.length = 1 ∧
      r.half = [(1 / 4, 0)] := by decide +kernel

example :
    let r := noisyContactProfile [(1 / 3, 0), (2 / 3, 0)] 1 1 (2 / 9) (2 / 9) (1 / 2)
    r.half = [(2 / 9, 0)] := by decide +kernel

-- An approximate NONREAL locator return leaves a nonzero remainder and a genuinely
-- complex n=0 phased coefficient: projection must retain only its real part.
-- This checks algebra/execution, not a Gamma/positive-profile budget.
example :
    let r := noisyContactProfile [(1 / 2, 0), (5 / 26, -6 / 13)] 1 1 (1 / 4) (1 / 4) 1
    r.locator.selected = (3 / 5, 4 / 5) ∧ r.locator.score = 1 / 65 ∧
      (boundaryDeflationDivide r.source r.encodedSelected).remainder ≠ (0, 0) ∧
      r.phased = [(63 / 260, -4 / 65)] ∧ r.half = [(63 / 260, 0)] := by decide +kernel

-- Nonzero first remainder must NOT stop the fixed-count producer.
example :
    let r := noisyContactProfile [(513 / 1024, 0), (1 / 2, 0)] 1 1 (1 / 4) (1 / 4) (1 / 2)
    (boundaryDeflationDivide r.source r.encodedSelected).remainder ≠ (0, 0) ∧
      r.quotient.coefficients.length = 1 ∧ r.half = [(513 / 2048, 0)] := by decide +kernel

-- In this EXACT-root fixture, padding changes the clearing power but not the profile.
example :
    let r := noisyContactProfile [(1 / 2, 0), (1 / 2, 0), gzero, gzero] 3 1
      (1 / 4) (1 / 4) (1 / 2)
    r.quotient.coefficients.length = 5 ∧ r.profile.coefficients.length = 5 ∧
      r.half = [(1 / 4, 0), gzero, gzero] := by decide +kernel

-- Approximate points with nonzero remainder are NOT generally padding-invariant:
-- the same represented noisy polynomial/selected point at cap d=2 give a new positive bin.
example :
    let r := noisyContactProfile [(1 / 2, 0), (5 / 26, -6 / 13), gzero] 2 1
      (1 / 4) (1 / 4) 1
    r.locator.selected = (3 / 5, 4 / 5) ∧
      r.half = [(63 / 260, 0), (29 / 650, 14 / 325)] := by decide +kernel

#print axioms noisy_contact_profile_algebra
#print axioms noisy_fixed_quotient_correct
#print axioms noisy_reverse_conj_decode
end Qatlib.Tests.QSPNoisyContactProfileRegression
