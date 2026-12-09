import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoisyProfileBounds
import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentCircleFactorization
import Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Qatlib.Concepts.NativeNumerics.PhaseSynthesis

set_option autoImplicit false
namespace Qatlib.Tests.QSPNoisyProfileBoundsRegression
open Polynomial
open QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators

-- Independent original-source type. Expand coefficient SUM mass, not a sup norm,
-- and expand the packet-derived U rather than assuming a true-source norm oracle.
example : ∀ (d m : ℕ) (xs : List GaussianRat) (κ B ρ δ : ℚ) (P : Polynomial ℂ),
    xs.length = d + 1 → P.natDegree ≤ d → 0 ≤ δ →
    (∑ i : Fin (d + 1), ‖P.coeff i.val - gaussianRatComplex (xs.getD i.val gzero)‖) ≤ (δ : ℝ) →
    let out := noisyContactProfile xs d m κ B ρ
    let F := X ^ d - P * (P.map (starRingEnd ℂ)).reflect d
    ∑ j ∈ (boundaryReinsertionPolynomial out.source - F).support,
      ‖(boundaryReinsertionPolynomial out.source - F).coeff j‖ ≤
        (((2 * ((∑ i : Fin (d + 1),
          (|(xs.getD i.val gzero).1| + |(xs.getD i.val gzero).2|)) + δ) + δ) * δ : ℚ) : ℝ) := by
  intro d m xs κ B ρ δ P hlen hP hδ hdist
  exact noisy_profile_source_coefficient_noise d m xs κ B ρ δ P hlen hP hδ hdist

-- Bind the ACTUAL returned half-array and polynomial on ALL nonzero arguments;
-- the real-part interpretation is deliberately ONLY on the unit circle.
example : ∀ (d m : ℕ) (xs : List GaussianRat) (κ B ρ : ℚ),
    xs.length = d + 1 → m ≤ d →
    let out := noisyContactProfile xs d m κ B ρ
    let n := d - m
    let c := fun i : Fin (n + 1) => gaussianRatComplex (out.half.getD i.val gzero)
    (∀ z : ℂ, z ≠ 0 → z ^ n * complexLaurentEval c z =
      (boundaryReinsertionPolynomial out.profile).eval z) ∧
    (∀ z : ℂ, ‖z‖ = 1 → complexLaurentEval c z =
      (((((z ^ n)⁻¹ * (dataPolynomial out.phased).eval z).re) : ℝ) : ℂ)) :=
  noisy_profile_centered_evaluation

-- Native profile constant-tail case is included in the generic consumer.
example (xs : List GaussianRat) (d : ℕ) (κ B ρ : ℚ) (hlen : xs.length = d + 1) :
    let out := noisyContactProfile xs d d κ B ρ
    let c := fun i : Fin (d - d + 1) => gaussianRatComplex (out.half.getD i.val gzero)
    ∀ z : ℂ, z ≠ 0 → complexLaurentEval c z =
      (boundaryReinsertionPolynomial out.profile).eval z := by
  have h := (noisy_profile_centered_evaluation d d xs κ B ρ hlen (le_refl d)).1
  simpa only [Nat.sub_self, pow_zero, one_mul] using h

-- Hermitian pairing does NOT imply a real value off the unit circle.
-- This explicit finite value prevents silently replacing the circle hypothesis
-- by z!=0 in the second conclusion.
example :
    complexLaurentEval (fun i : Fin 2 => if i.val = 0 then (0 : ℂ) else 1 / 2)
      (2 * Complex.I) = (3 / 4 : ℂ) * Complex.I := by
  rw [complex_laurent_pair_eval (m := 1), Fin.sum_univ_two]
  norm_num [zpow_neg, mul_inv_rev]
  ring

#print axioms noisy_profile_source_coefficient_noise
#print axioms noisy_profile_centered_evaluation
end Qatlib.Tests.QSPNoisyProfileBoundsRegression
