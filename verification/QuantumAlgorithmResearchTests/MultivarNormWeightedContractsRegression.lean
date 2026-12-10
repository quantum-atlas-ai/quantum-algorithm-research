import QuantumAlgorithmResearch.MultivarNorm.QuadraticWeightedObstruction
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.Execution.WorkspaceCP

/-! Complete independent restatements of the frozen G139--G141 types. -/
namespace Tests.MultivarNormWeightedContracts
open Matrix QuantumAlgorithmResearch.MultivarNorm
open scoped Matrix.Norms.L2Operator

example : ∀ lam mu : ℂ,
  ‖packingJointBlock quadraticF (quadraticWeightedTuple lam mu)‖ ≤ 1 ∧
  (∃ U : Matrix (QuadraticAux × Fin 3) (QuadraticAux × Fin 3) ℂ,
    U ∈ Matrix.unitaryGroup (QuadraticAux × Fin 3) ℂ ∧
    (quadraticFrame.kronecker (1 : Matrix (Fin 3) (Fin 3) ℂ))ᴴ * U *
      quadraticFrame.kronecker (1 : Matrix (Fin 3) (Fin 3) ℂ) =
        packingJointBlock quadraticF (quadraticWeightedTuple lam mu)) ∧
  ‖lam • (quadraticWeightedTuple lam mu false * quadraticWeightedTuple lam mu true) +
    mu • (quadraticWeightedTuple lam mu true * quadraticWeightedTuple lam mu false)‖ =
      quadraticMixedBound lam mu := quadratic_weighted_physical

example : ∀ (lam mu : ℂ) (B : ℝ),
  (∀ (S : Type) [Fintype S] [DecidableEq S] (A : Bool → Matrix S S ℂ),
    ‖packingJointBlock quadraticF A‖ ≤ 1 →
    ‖lam • (A false * A true) + mu • (A true * A false)‖ ≤ B) ↔
  quadraticMixedBound lam mu ≤ B := quadratic_weighted_uniform_iff

example : ∀ (lam mu : ℂ) (H : Type) [Fintype H] [DecidableEq H]
    (a ε : ℝ), 0 < a →
  ∀ (W : Matrix H H ℂ) (L R : Matrix H (Fin 3) ℂ),
    Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry L → W ∈ Matrix.unitaryGroup H ℂ → Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry R →
    ‖(a : ℂ)⁻¹ •
      (lam • (quadraticWeightedTuple lam mu false * quadraticWeightedTuple lam mu true) +
       mu • (quadraticWeightedTuple lam mu true * quadraticWeightedTuple lam mu false)) -
      compress L W R‖ ≤ ε → quadraticMixedBound lam mu ≤ a * (1 + ε) :=
  quadratic_weighted_approximation_floor

#print axioms quadratic_weighted_physical
#print axioms quadratic_weighted_uniform_iff
#print axioms quadratic_weighted_approximation_floor
#print axioms quadratic_weighted_normalization_floor
#print axioms quadratic_weighted_eigenvector

end Tests.MultivarNormWeightedContracts
