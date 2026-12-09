import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoisyProfileGamma
import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentCircleFactorization
import Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.OrderedOracle.TiSdpBridge
open Qatlib.Concepts.NativeNumerics.PhaseSynthesis

set_option autoImplicit false
namespace Qatlib.Tests.QSPNoisyProfileGammaRegression
open Polynomial

open QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators

-- Original finite-Hermitian factorization promise, NOT a supplied ideal quotient
-- or exact-root/remainder-zero certificate. Includes m=0 and n=0 algebra.
example : ∀ (d m : ℕ) (P : Polynomial ℂ) (τ : ℂ) (h : Fin (d - m + 1) → ℂ),
    m ≤ d → P.natDegree ≤ d → ‖τ‖ = 1 → (h 0).im = 0 →
    (∀ z : ℂ, ‖z‖ = 1 → ‖P.eval z‖ ^ 2 +
      ‖z - τ‖ ^ (2 * m) * (complexLaurentEval h z).re = 1) →
    let F := X ^ d - P * (P.map (starRingEnd ℂ)).reflect d
    let η := (-τ) ^ m
    C η * F = (X - C τ) ^ (2 * m) * noisyClearedProfile h ∧
    C η * (F /ₘ ((X - C τ) ^ (2 * m))) = noisyClearedProfile h :=
  noisy_finite_profile_ideal_quotient

-- Independent complete original-input consumer, with TRUE coefficients h only
-- in theorem hypotheses. Execution remains the old noisyContactProfile xs d m κ B ρ.
-- Neither desired Gamma error nor positive returned profile is a premise.
example : ∀ (d m : ℕ) (xs : List GaussianRat) (κ B ρ δ : ℚ)
    (P : Polynomial ℂ) (τ : ℂ) (h : Fin (d - m + 1) → ℂ),
    xs.length = d + 1 → 1 ≤ m → m ≤ d →
    0 < κ → κ ≤ B → 0 < ρ → ρ ≤ 1 → 0 ≤ δ → P.natDegree ≤ d → ‖τ‖ = 1 → (h 0).im = 0 →
    (∑ i : Fin (d + 1), ‖P.coeff i.val - gaussianRatComplex (xs.getD i.val gzero)‖) ≤ (δ : ℝ) →
    (∀ z : ℂ, ‖z‖ = 1 → ‖P.eval z‖ ^ 2 + ‖z - τ‖ ^ (2 * m) * (complexLaurentEval h z).re = 1) →
    (∀ z : ℂ, ‖z‖ = 1 → (κ : ℝ) ≤ (complexLaurentEval h z).re ∧ (complexLaurentEval h z).re ≤ (B : ℝ)) →
    (2 * (noisyPacketMass d xs + δ) + δ) * δ ≤ κ * ρ ^ (2 * m) / 4 →
    let U := noisyPacketMass d xs + δ
    let ν := (2 * U + δ) * δ
    let Γ : ℚ := ((2 * d).choose (2 * m) : ℚ) * (ν + (2 * d - m : ℕ) * (1 + U ^ 2) * ρ)
    let out := noisyContactProfile xs d m κ B ρ
    let s := fun i : Fin (d - m + 1) => gaussianRatComplex (out.half.getD i.val gzero)
    ‖gaussianRatComplex out.locator.selected‖ = 1 ∧
    ‖gaussianRatComplex out.locator.selected - τ‖ < (ρ : ℝ) ∧
    noisyCoefficientMass (boundaryReinsertionPolynomial out.profile - noisyClearedProfile h) ≤ (Γ : ℝ) ∧
    hermitianProfileMass (fun i => s i - h i) ≤ (Γ : ℝ) ∧
    (∀ z : ℂ, ‖z‖ = 1 → (complexLaurentEval s z).im = 0 ∧
      (κ : ℝ) - (Γ : ℝ) ≤ (complexLaurentEval s z).re ∧
      (complexLaurentEval s z).re ≤ (B : ℝ) + (Γ : ℝ)) ∧
    (Γ ≤ κ / 2 → ∀ z : ℂ, ‖z‖ = 1 → (κ : ℝ) / 2 ≤ (complexLaurentEval s z).re) :=
  noisy_profile_gamma_correct

-- Contraction with both actual nominal caps; no gratuitous factor two.
example : ∀ (n : ℕ) (P Q : Polynomial ℂ), P.natDegree ≤ 2 * n → Q.natDegree ≤ 2 * n →
    noisyCoefficientMass (noisyProfileProjection n P - noisyProfileProjection n Q) ≤
      noisyCoefficientMass (P - Q) := noisy_projection_mass_difference

-- DC once and every nonzero frequency twice: half error and full cleared error agree.
example : ∀ (R : Polynomial ℂ) (n : ℕ), R.natDegree ≤ 2 * n →
    (∀ k : ℕ, k ≤ 2 * n → R.coeff (2 * n - k) = star (R.coeff k)) →
    hermitianProfileMass (fun i : Fin (n + 1) => R.coeff (n + i.val)) = noisyCoefficientMass R :=
  noisy_centered_profile_mass

example : ∀ (n : ℕ) (h : Fin (n + 1) → ℂ) (z : ℂ), z ≠ 0 →
    (noisyClearedProfile h).eval z = z ^ n * complexLaurentEval h z :=
  @noisy_cleared_profile_eval

-- Native nonconstant, nonreal positive-frequency profile: P=(1-i z)^2/4,
-- selected contact i. This is execution/algebra only, not a claimed small-Gamma
-- full validation for these loose mesh controls.
example :
    let out := noisyContactProfile [(1 / 4, 0), (0, -1 / 2), (-1 / 4, 0)] 2 1 (1 / 4) (1 / 2) 1
    out.locator.selected = (0, 1) ∧ out.half = [(3 / 8, 0), (0, -1 / 16)] := by decide +kernel

#print axioms noisy_finite_profile_ideal_quotient
#print axioms noisy_profile_gamma_correct
#print axioms noisy_projection_mass_difference
#print axioms noisy_centered_profile_mass
end Qatlib.Tests.QSPNoisyProfileGammaRegression
