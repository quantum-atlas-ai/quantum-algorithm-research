import QuantumAlgorithmResearch.TrotterDissipation.DarkStateModel
set_option autoImplicit false
namespace QuantumAlgorithmResearch.TrotterDissipation.DarkStateContracts
open QuantumAlgorithmResearch.TrotterDissipation Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]

def phase : Prop :=
  ∀ (H L : Matrix n n ℂ) (v : n → ℂ) (ω t : ℝ),
    H *ᵥ v = (ω : ℂ) • v → L *ᵥ v = 0 →
    NormedSpace.exp (t • (Complex.I • H - L)) *ᵥ v =
      Complex.exp (Complex.I * (ω * t : ℝ)) • v

def norm_obstruction : Prop :=
  ∀ (H L : Matrix n n ℂ), HasDarkState H L →
    ∀ t : ℝ, 1 ≤ ‖dissipativeEvolution H L t‖

def necessary : Prop :=
  ∀ (H L : Matrix n n ℂ), ExponentiallyStable H L → ¬ HasDarkState H L

end QuantumAlgorithmResearch.TrotterDissipation.DarkStateContracts
