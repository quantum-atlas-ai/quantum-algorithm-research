import QuantumAlgorithmResearch.QSPZeroMarginDeflation.BoundaryCayleyKnownPoleSoundness
import Qatlib.Concepts.LaurentPolys.BoundaryCanon.BoundaryCanonicalComplement
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.LaurentPolys.BoundaryCanon

/-! Zero-output semantics for actual known-pole execution. The zero output
is equivalent to full original-input saturation and to every mathematical
canonical comparison being zero. No zero-free or positive-origin property
is imposed on the zero polynomial, and no admissibility proof is added. -/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial

/-- Complete frozen KnownPole G6, transported from actual-output soundness and
the existing canonical-zero characterization. -/
theorem boundary_cayley_known_pole_saturation_certificate :
    ∀ (p : BoundaryCayleyInput) (s : ℕ) (r : BoundaryCayleyKnownPoleResult),
      boundaryCayleyKnownPoleRun p s = some r →
      let W := boundaryCayleyArrayPolynomial (boundaryCayleyKnownPoleOutput r)
      (W = 0 ↔ ∀ z : ℂ, ‖z‖ = 1 → ‖(boundaryCayleyInputPolynomial p).eval z‖ = 1) ∧
      (∀ S : Polynomial ℂ, BoundaryCanonical (boundaryCayleyInputPolynomial p) S 2 →
        (W = 0 ↔ S = 0)) := by
  intro p s r hr
  obtain ⟨hcanon, _, _, hzero, _, hunique, _, _, _⟩ :=
    boundary_cayley_known_pole_soundness_certificate p s r hr
  refine ⟨hzero.trans (Qatlib.Concepts.LaurentPolys.BoundaryCanon.boundaryCanonical_zero_iff
    (boundaryCayleyInputPolynomial p) (boundaryCayleyKnownPoleReference p) 2 hcanon), ?_⟩
  intro S hS
  rw [hunique S hS]
  exact hzero

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
