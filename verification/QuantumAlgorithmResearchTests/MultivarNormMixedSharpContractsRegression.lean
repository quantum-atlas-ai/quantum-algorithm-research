import QuantumAlgorithmResearch.MultivarNorm.QuadraticMixedSharpObstruction
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
open Qatlib.Foundations.PureStateMath.BornBridge
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! Independently restated complete types of the frozen G135--G138 contracts. -/
namespace Tests.MultivarNormMixedSharpContracts
open Matrix QuantumAlgorithmResearch.MultivarNorm
open scoped Matrix.Norms.L2Operator

example : ∀ (S : Type) [Fintype S] [DecidableEq S]
    (A : Bool → Matrix S S ℂ), ‖packingJointBlock quadraticF A‖ ≤ 1 →
  ∀ v : S → ℂ,
    ‖toEuclidean_fromVec (A false *ᵥ v)‖^2 +
    ‖toEuclidean_fromVec (A true *ᵥ v)‖^2 ≤ ‖toEuclidean_fromVec v‖^2 := by
  intro S _ _ A hM v
  exact quadratic_column_energy A hM v

example : ∀ (S : Type) [Fintype S] [DecidableEq S]
    (A : Bool → Matrix S S ℂ), ‖packingJointBlock quadraticF A‖ ≤ 1 →
  ∀ lam mu : ℂ, ‖lam • (A false * A true) + mu • (A true * A false)‖ ≤
    quadraticMixedBound lam mu := by
  intro S _ _ A hM lam mu
  exact quadratic_mixed_bound A hM lam mu

example : ∀ neg : Bool,
  ‖packingJointBlock quadraticF (quadraticMixedSharpTuple neg)‖ ≤ 1 ∧
  (∃ U : Matrix (QuadraticAux × Fin 3) (QuadraticAux × Fin 3) ℂ,
    U ∈ Matrix.unitaryGroup (QuadraticAux × Fin 3) ℂ ∧
    (quadraticFrame.kronecker (1 : Matrix (Fin 3) (Fin 3) ℂ))ᴴ * U *
      quadraticFrame.kronecker (1 : Matrix (Fin 3) (Fin 3) ℂ) =
        packingJointBlock quadraticF (quadraticMixedSharpTuple neg)) ∧
  ‖quadraticMixedSharpTuple neg false * quadraticMixedSharpTuple neg true +
    (if neg then (-1 : ℂ) else 1) •
      (quadraticMixedSharpTuple neg true * quadraticMixedSharpTuple neg false)‖ =
    Real.sqrt 7 / 4 := quadratic_mixed_sharp_physical

example : ∀ (neg : Bool) (B : ℝ),
  (∀ (S : Type) [Fintype S] [DecidableEq S] (A : Bool → Matrix S S ℂ),
    ‖packingJointBlock quadraticF A‖ ≤ 1 →
    ‖A false * A true + (if neg then (-1 : ℂ) else 1) • (A true * A false)‖ ≤ B) ↔
  Real.sqrt 7 / 4 ≤ B := quadratic_mixed_uniform_iff

#print axioms QuantumAlgorithmResearch.MultivarNorm.quadratic_column_energy
#print axioms QuantumAlgorithmResearch.MultivarNorm.quadratic_mixed_bound
#print axioms QuantumAlgorithmResearch.MultivarNorm.quadratic_mixed_sharp_physical
#print axioms QuantumAlgorithmResearch.MultivarNorm.quadratic_mixed_uniform_iff
#print axioms QuantumAlgorithmResearch.MultivarNorm.quadratic_mixed_sharp_normalization_floor
#print axioms QuantumAlgorithmResearch.MultivarNorm.quadratic_mixed_sharp_approximation_floor

end Tests.MultivarNormMixedSharpContracts
