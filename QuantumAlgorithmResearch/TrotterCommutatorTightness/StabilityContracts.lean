import QuantumAlgorithmResearch.TrotterDissipation.DarkStateModel
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Eigenspace.Matrix
/-! Complete G41 sufficient-direction types. Existing dark-state contracts remain unchanged. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.TrotterDissipation.StabilityContracts
open QuantumAlgorithmResearch.TrotterDissipation Matrix
open scoped ComplexOrder

def imaginary_eigenvector : Prop :=
  ∀ {n : Type*} [Fintype n] (H L : Matrix n n ℂ),
    H.IsHermitian → L.PosSemidef → ∀ (v : n → ℂ) (ω : ℝ),
      ((Complex.I • H - L) *ᵥ v = (Complex.I * (ω : ℂ)) • v) ↔
        (L *ᵥ v = 0 ∧ H *ᵥ v = (ω : ℂ) • v)

def half_plane : Prop :=
  ∀ {n : Type*} [Fintype n] (H L : Matrix n n ℂ),
    H.IsHermitian → L.PosSemidef → ∀ (v : n → ℂ) (z : ℂ), v ≠ 0 →
      (Complex.I • H - L) *ᵥ v = z • v → z.re ≤ 0

def strict_spectrum : Prop :=
  ∀ {n : Type*} [Fintype n] [DecidableEq n] (H L : Matrix n n ℂ),
    H.IsHermitian → L.PosSemidef → ¬ HasDarkState H L →
      ∀ z ∈ spectrum ℂ (Complex.I • H - L), z.re < 0

def sufficient : Prop :=
  ∀ {n : Type*} [Fintype n] [DecidableEq n] (H L : Matrix n n ℂ),
    H.IsHermitian → L.PosSemidef → ¬ HasDarkState H L → ExponentiallyStable H L

def stability_iff : Prop :=
  ∀ {n : Type*} [Fintype n] [DecidableEq n] (H L : Matrix n n ℂ),
    H.IsHermitian → L.PosSemidef → (ExponentiallyStable H L ↔ ¬ HasDarkState H L)

end QuantumAlgorithmResearch.TrotterDissipation.StabilityContracts
