module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GramCauchyModel
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GeneralFloorModel
public import Mathlib.Analysis.Fourier.AddCircle
public import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentCircleFactorization

/-! The degree-only annulus of the original finite-correlation floor profile.
No new producer, grid, supplied factor, or coefficient sequence is introduced.
The radius is independent of the normalization mass, not always larger than
previous certified radii. Positive-degree assertions are separate from these
total definitions. -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- Radial logarithmic width, derived only from degree and floor tolerance. -/
def gramCauchyAnnulusWidth (d : ℕ) (η : ℝ) : ℝ := Real.sqrt η / (4 * (d : ℝ))

/-- The reciprocal-annulus radius. No coefficient mass is read. -/
def gramCauchyAnnulusRadius (d : ℕ) (η : ℝ) : ℝ := Real.exp (gramCauchyAnnulusWidth d η)

/-- Both boundary circles belong to the certified domain. -/
def gramCauchyAnnulusDomain (d : ℕ) (η : ℝ) : Set ℂ :=
  {ζ | (gramCauchyAnnulusRadius d η)⁻¹ ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ gramCauchyAnnulusRadius d η}

/-- The actual old finite-correlation profile, not an analytic surrogate. -/
def gramCauchyAnnulusProfile {d : ℕ} (p : Fin (d + 1) → ℂ) (η : ℝ) (ζ : ℂ) : ℂ :=
  Qatlib.Concepts.OrderedOracle.TiSdpBridge.complexLaurentEval (generalFloorProfile p η) ζ

/-- The old logarithm envelope; the mass remains inside its logarithm. -/
def gramCauchyAnnulusLogBound {d : ℕ} (p : Fin (d + 1) → ℂ) (η : ℝ) : ℝ :=
  Real.log (2 / (η / generalFloorScale p)) + Real.pi / 2

/-- Actual signed Fourier coefficients of the same principal logarithm. -/
def gramCauchyAnnulusFourier {d : ℕ} (p : Fin (d + 1) → ℂ) (η : ℝ) (n : ℤ) : ℂ :=
  fourierCoeff (T := 2 * Real.pi)
    (fun θ : AddCircle (2 * Real.pi) => Complex.log (gramCauchyAnnulusProfile p η (θ.toCircle : ℂ))) n

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
