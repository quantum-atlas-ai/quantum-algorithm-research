import QuantumAlgorithmResearch.MultivarNorm.QuadraticMixedPhysical
import QuantumAlgorithmResearch.MultivarNorm.QuadraticMixedNorm
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.Execution.WorkspaceCP

/-! Independently restated full types for the physical mixed-word contracts. -/
namespace Tests.MultivarNormMixedContracts
open Matrix QuantumAlgorithmResearch.MultivarNorm
open scoped Matrix.Norms.L2Operator

example : ∀ neg : Bool,
    ‖packingJointBlock quadraticF (quadraticMixedTuple neg)‖ ≤ 1 ∧
    ∃ U : Matrix (QuadraticAux × Fin 2) (QuadraticAux × Fin 2) ℂ,
      U ∈ Matrix.unitaryGroup (QuadraticAux × Fin 2) ℂ ∧
      (quadraticFrame.kronecker (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ * U *
        quadraticFrame.kronecker (1 : Matrix (Fin 2) (Fin 2) ℂ) =
          packingJointBlock quadraticF (quadraticMixedTuple neg) := quadratic_mixed_physical

example : ∀ (neg : Bool) (lam mu : ℂ),
    ‖lam • (quadraticMixedTuple neg false * quadraticMixedTuple neg true) +
      mu • (quadraticMixedTuple neg true * quadraticMixedTuple neg false)‖ =
        ‖quadraticMixedAmplitude neg lam mu‖ := quadratic_mixed_norm

example : ∀ (neg : Bool) (H : Type) [Fintype H] [DecidableEq H]
    (lam mu : ℂ) (a : ℝ), 0 < a →
    ∀ (W : Matrix H H ℂ) (L R : Matrix H (Fin 2) ℂ),
      ProjectedUnitaryEncoding ((a : ℂ)⁻¹ •
        (lam • (quadraticMixedTuple neg false * quadraticMixedTuple neg true) +
         mu • (quadraticMixedTuple neg true * quadraticMixedTuple neg false))) W L R →
      ‖quadraticMixedAmplitude neg lam mu‖ ≤ a := quadratic_mixed_normalization_floor

#print axioms QuantumAlgorithmResearch.MultivarNorm.quadratic_mixed_physical
#print axioms QuantumAlgorithmResearch.MultivarNorm.quadratic_mixed_norm
#print axioms QuantumAlgorithmResearch.MultivarNorm.quadratic_mixed_normalization_floor

end Tests.MultivarNormMixedContracts
