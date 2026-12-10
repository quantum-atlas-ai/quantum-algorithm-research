import QuantumAlgorithmResearch.MultivarNorm.QuadraticWeightedObstruction
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.Execution.WorkspaceCP

/-! Phase orientation, zero weights, the coefficient boundary and approximate scale consumers. -/
namespace Tests.MultivarNormWeighted
open Matrix QuantumAlgorithmResearch.MultivarNorm
open scoped Matrix.Norms.L2Operator

private noncomputable def target (lam mu : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  lam • (quadraticWeightedTuple lam mu false * quadraticWeightedTuple lam mu true) +
    mu • (quadraticWeightedTuple lam mu true * quadraticWeightedTuple lam mu false)

example : ‖packingJointBlock quadraticF (quadraticWeightedTuple 0 0)‖ ≤ 1 ∧
    ‖target 0 0‖ = 0 := by
  exact ⟨quadratic_weighted_contraction 0 0, by simp [target]⟩

example : target (-1) 0 *ᵥ ![1,0,0] = (1/2 : ℂ) • ![1,0,0] := by
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h := quadratic_weighted_eigenvector (-1) 0
  norm_num [target, quadraticMixedBound, h4] at h ⊢
  exact h

example : target 0 Complex.I *ᵥ ![1,0,0] = (1/2 : ℂ) • ![1,0,0] := by
  have h := quadratic_weighted_eigenvector 0 Complex.I
  norm_num [target, quadraticMixedBound] at h ⊢
  exact h

example : target Complex.I 1 *ᵥ ![1,0,0] =
    ((Real.sqrt 7 / 4 : ℝ) : ℂ) • ![1,0,0] := by
  have h := quadratic_weighted_eigenvector Complex.I 1
  norm_num [target, quadraticMixedBound] at h ⊢
  exact h

example : target 1 (2*Complex.I) *ᵥ ![1,0,0] = ![1,0,0] := by
  have h16 : Real.sqrt 16 = 4 := by
    rw [show (16 : ℝ) = 4^2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h := quadratic_weighted_eigenvector 1 (2*Complex.I)
  norm_num [target, quadraticMixedBound, norm_mul, h16] at h ⊢
  exact h

example : ‖target 0 Complex.I‖ = 1/2 := by
  have h := quadratic_weighted_norm 0 Complex.I
  norm_num [target, quadraticMixedBound] at h ⊢
  exact h

example : ¬ (∀ (S : Type) [Fintype S] [DecidableEq S] (A : Bool → Matrix S S ℂ),
    ‖packingJointBlock quadraticF A‖ ≤ 1 →
    ‖(0 : ℂ) • (A false * A true) + (0 : ℂ) • (A true * A false)‖ ≤ (-1 : ℝ)) := by
  rw [quadratic_weighted_uniform_iff]
  norm_num [quadraticMixedBound]

example (H : Type) [Fintype H] [DecidableEq H]
    (W : Matrix H H ℂ) (L R : Matrix H (Fin 3) ℂ)
    (hL : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry L) (hW : W ∈ Matrix.unitaryGroup H ℂ) (hR : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry R)
    (herr : ‖(4 : ℂ) • target 0 Complex.I - compress L W R‖ ≤ 1/2) : False := by
  have h := quadratic_weighted_approximation_floor 0 Complex.I H (1/4) (1/2)
    (by norm_num) W L R hL hW hR (by simpa [target] using herr)
  norm_num [quadraticMixedBound] at h

end Tests.MultivarNormWeighted
