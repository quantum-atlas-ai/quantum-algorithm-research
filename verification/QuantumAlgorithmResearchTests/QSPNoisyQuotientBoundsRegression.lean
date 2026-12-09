import QuantumAlgorithmResearch.QSPZeroMarginDeflation.NoisyQuotientBounds
import Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.NativeNumerics.PhaseSynthesis

set_option autoImplicit false
namespace Qatlib.Tests.QSPNoisyQuotientBoundsRegression
open Polynomial
open QuantumAlgorithmResearch.QSPZeroMarginDeflation
open scoped BigOperators

-- Fixed literal BINOMIAL budget, not an unspecified constant, D^r or falling factorial.
example : ∀ (P : Polynomial ℂ) (D r : ℕ) (a : ℂ), P.natDegree ≤ D → ‖a‖ = 1 →
    noisyCoefficientMass (P /ₘ ((X - C a) ^ r)) ≤
      (D.choose r : ℝ) * noisyCoefficientMass P := noisy_power_quotient_mass

-- Natural subtraction is intentionally retained, including r>D and r=D.
example : ∀ (P : Polynomial ℂ) (D r : ℕ) (σ τ : ℂ), P.natDegree ≤ D → ‖σ‖ = 1 → ‖τ‖ = 1 →
    noisyCoefficientMass (P /ₘ ((X - C σ) ^ r) - P /ₘ ((X - C τ) ^ r)) ≤
      (((D - r) * D.choose r : ℕ) : ℝ) * ‖σ - τ‖ * noisyCoefficientMass P :=
  noisy_power_quotient_lipschitz

-- Complete original input: the theorem must obtain its own locator result.
-- No selected-point accuracy, root list, quotient error or true-profile packet is input.
example : ∀ (d m : ℕ) (xs : List GaussianRat) (κ B ρ δ : ℚ)
    (P : Polynomial ℂ) (τ : ℂ) (H : ℂ → ℝ),
    xs.length = d + 1 → 1 ≤ m → m ≤ d →
    0 < κ → κ ≤ B → 0 < ρ → ρ ≤ 1 → 0 ≤ δ → P.natDegree ≤ d → ‖τ‖ = 1 →
    (∑ i : Fin (d + 1), ‖P.coeff i.val - gaussianRatComplex (xs.getD i.val gzero)‖) ≤ (δ : ℝ) →
    (∀ z : ℂ, ‖z‖ = 1 → ‖P.eval z‖ ^ 2 + ‖z - τ‖ ^ (2 * m) * H z = 1) →
    (∀ z : ℂ, ‖z‖ = 1 → (κ : ℝ) ≤ H z ∧ H z ≤ (B : ℝ)) →
    (2 * (noisyPacketMass d xs + δ) + δ) * δ ≤ κ * ρ ^ (2 * m) / 4 →
    let U := noisyPacketMass d xs + δ
    let ν := (2 * U + δ) * δ
    let out := noisyContactProfile xs d m κ B ρ
    let σ := gaussianRatComplex out.locator.selected
    let F := X ^ d - P * (P.map (starRingEnd ℂ)).reflect d
    ‖σ‖ = 1 ∧ ‖σ - τ‖ < (ρ : ℝ) ∧
    noisyCoefficientMass (boundaryReinsertionPolynomial out.quotient - F /ₘ ((X - C τ) ^ (2 * m))) ≤
      ((2 * d).choose (2 * m) : ℝ) * ((ν : ℝ) + ((2 * d - 2 * m : ℕ) : ℝ) *
        (1 + (U : ℝ) ^ 2) * (ρ : ℝ)) := noisy_profile_quotient_source_error

-- The true defect operand is bounded from the same packet/error premises.
example : ∀ (d : ℕ) (xs : List GaussianRat) (δ : ℚ) (P : Polynomial ℂ),
    xs.length = d + 1 → P.natDegree ≤ d → 0 ≤ δ →
    (∑ i : Fin (d + 1), ‖P.coeff i.val - gaussianRatComplex (xs.getD i.val gzero)‖) ≤ (δ : ℝ) →
    noisyCoefficientMass (X ^ d - P * (P.map (starRingEnd ℂ)).reflect d) ≤
      1 + ((noisyPacketMass d xs + δ : ℚ) : ℝ) ^ 2 := noisy_original_defect_mass

-- At and beyond the cap, location cannot affect the quotient.
example (P : Polynomial ℂ) (D : ℕ) (σ τ : ℂ) (hD : P.natDegree ≤ D)
    (hσ : ‖σ‖ = 1) (hτ : ‖τ‖ = 1) :
    noisyCoefficientMass (P /ₘ ((X - C σ) ^ D) - P /ₘ ((X - C τ) ^ D)) ≤ 0 := by
  simpa using noisy_power_quotient_lipschitz P D D σ τ hD hσ hτ

example (P : Polynomial ℂ) (D : ℕ) (σ : ℂ) (hD : P.natDegree ≤ D) (hσ : ‖σ‖ = 1) :
    noisyCoefficientMass (P /ₘ ((X - C σ) ^ (D + 1))) ≤ 0 := by
  simpa using noisy_power_quotient_mass P D (D + 1) σ hD hσ

-- Actual native X^4/(X-1)^2 has positive coefficients [3,2,1], attaining
-- column mass 6=choose(4,2). First remainder 1 is nonzero: never stop extraction.
example :
    let p : BoundaryReinsertionPacket := ⟨1, [(0, 0), (0, 0), (0, 0), (0, 0), (1, 0)]⟩
    let a : GaussianIntegerFraction := ⟨(1, 0), 1⟩
    let q := noisyFixedQuotient a 2 p
    (boundaryDeflationDivide p a).remainder = (1, 0) ∧
      q.denominator = 1 ∧ q.coefficients = [(3, 0), (2, 0), (1, 0)] ∧
      q.coefficients.foldl (fun n c => n + c.1.natAbs + c.2.natAbs) 0 = Nat.choose 4 2 := by decide +kernel

example :
    let p : BoundaryReinsertionPacket := ⟨1, [(0, 0), (0, 0), (0, 0), (0, 0), (1, 0)]⟩
    (noisyFixedQuotient ⟨(1, 0), 1⟩ 5 p).coefficients = [] := by decide +kernel

#print axioms noisy_power_quotient_mass
#print axioms noisy_power_quotient_lipschitz
#print axioms noisy_profile_quotient_source_error
end Qatlib.Tests.QSPNoisyQuotientBoundsRegression
