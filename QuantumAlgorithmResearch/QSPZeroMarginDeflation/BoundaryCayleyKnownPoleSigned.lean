import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyPoleSigned
import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyKnownPoleSoundness
set_option backward.isDefEq.respectTransparency false
/-! A signed postcondition for all three unchanged actual known-pole routes.
No boundedness, canonical comparison, or recognition promise is caller-supplied. -/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial

/-- Full signed G1: every actual dispatcher success underfits its original input. -/
theorem boundary_cayley_known_pole_underfit_certificate :
    ∀ (p : BoundaryCayleyInput) (s : ℕ) (r : BoundaryCayleyKnownPoleResult),
      boundaryCayleyKnownPoleRun p s = some r →
      ∀ z : ℂ, ‖z‖ = 1 →
        0 ≤ 1-‖(boundaryCayleyInputPolynomial p).eval z‖^2-
          ‖(boundaryCayleyArrayPolynomial (boundaryCayleyKnownPoleOutput r)).eval z‖^2 := by
  intro p s r hr
  rcases boundary_cayley_known_pole_run_success p s r hr with
    ⟨hs,rfl⟩ | ⟨_,w,hw,rfl⟩ | ⟨_,_,t,ht,rfl⟩
  · intro z hz
    dsimp only [boundaryCayleyKnownPoleOutput]
    rw [boundary_cayley_zero_array_polynomial]
    simp [boundary_cayley_saturated_circle_norm p hs z hz]
  · intro z hz
    exact boundary_cayley_pole_finite_underfit p s w hw z hz
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, hres, _, _⟩ :=
      boundary_cayley_tail_finite_certificate p s t ht
    intro z hz
    exact (hres z hz).1

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
