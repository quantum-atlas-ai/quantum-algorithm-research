import QuantumAlgorithmResearch.MultivarNorm.QuadraticMixedSharpObstruction
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.Execution.WorkspaceCP

/-! Weighted branches, physical extremality, and a robust normalization obstruction. -/
namespace Tests.MultivarNormMixedSharp
open Matrix QuantumAlgorithmResearch.MultivarNorm
open scoped Matrix.Norms.L2Operator

example {S : Type} [Fintype S] [DecidableEq S] (A : Bool → Matrix S S ℂ)
    (hM : ‖packingJointBlock quadraticF A‖ ≤ 1) :
    ‖A false * A true‖ ≤ 1/2 := by
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h := quadratic_mixed_bound A hM 1 0
  norm_num [quadraticMixedBound, h4] at h
  exact h

example {S : Type} [Fintype S] [DecidableEq S] (A : Bool → Matrix S S ℂ)
    (hM : ‖packingJointBlock quadraticF A‖ ≤ 1) :
    ‖Complex.I • (A true * A false)‖ ≤ 1/2 := by
  have h := quadratic_mixed_bound A hM 0 Complex.I
  norm_num [quadraticMixedBound] at h
  exact h

example {S : Type} [Fintype S] [DecidableEq S] (A : Bool → Matrix S S ℂ)
    (hM : ‖packingJointBlock quadraticF A‖ ≤ 1) :
    ‖A false * A true + (2 : ℂ) • (A true * A false)‖ ≤ 1 := by
  have h16 : Real.sqrt 16 = 4 := by
    rw [show (16 : ℝ) = 4^2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h := quadratic_mixed_bound A hM 1 2
  norm_num [quadraticMixedBound, h16] at h
  exact h

example : quadraticMixedBound 0 0 = 0 := by norm_num [quadraticMixedBound]

example (neg : Bool) :
    ‖quadraticMixedSharpTuple neg false * quadraticMixedSharpTuple neg true +
      (if neg then (-1 : ℂ) else 1) •
        (quadraticMixedSharpTuple neg true * quadraticMixedSharpTuple neg false)‖ =
      Real.sqrt 7 / 4 := quadratic_mixed_sharp_norm neg

/-- The earlier 3/5 witness value cannot itself serve as a uniform upper bound. -/
example (neg : Bool) :
    ¬ (∀ (S : Type) [Fintype S] [DecidableEq S] (A : Bool → Matrix S S ℂ),
      ‖packingJointBlock quadraticF A‖ ≤ 1 →
      ‖A false * A true + (if neg then (-1 : ℂ) else 1) • (A true * A false)‖ ≤
        (3/5 : ℝ)) := by
  intro h
  have hf := (quadratic_mixed_uniform_iff neg (3/5)).mp h
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7), Real.sqrt_nonneg 7]

/-- Half-scale remains impossible even with normalized operator error one quarter. -/
example (neg : Bool) (H : Type) [Fintype H] [DecidableEq H]
    (W : Matrix H H ℂ) (L R : Matrix H (Fin 3) ℂ)
    (hL : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry L) (hW : W ∈ Matrix.unitaryGroup H ℂ) (hR : Qatlib.Concepts.Execution.WorkspaceCP.IsIsometry R)
    (herr : ‖(2 : ℂ) •
      (quadraticMixedSharpTuple neg false * quadraticMixedSharpTuple neg true +
        (if neg then (-1 : ℂ) else 1) •
          (quadraticMixedSharpTuple neg true * quadraticMixedSharpTuple neg false)) -
      compress L W R‖ ≤ (1/4 : ℝ)) : False := by
  have hf := quadratic_mixed_sharp_approximation_floor neg H (1/2) (1/4)
    (by norm_num) W L R hL hW hR (by norm_num at herr ⊢; exact herr)
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7), Real.sqrt_nonneg 7]

example (neg : Bool) (H : Type) [Fintype H] [DecidableEq H]
    (a : ℝ) (ha : 0 < a) (W : Matrix H H ℂ) (L R : Matrix H (Fin 3) ℂ)
    (he : ProjectedUnitaryEncoding ((a : ℂ)⁻¹ •
      (quadraticMixedSharpTuple neg false * quadraticMixedSharpTuple neg true +
        (if neg then (-1 : ℂ) else 1) •
          (quadraticMixedSharpTuple neg true * quadraticMixedSharpTuple neg false))) W L R) :
    Real.sqrt 7 / 4 ≤ a := quadratic_mixed_sharp_normalization_floor neg H a ha W L R he

end Tests.MultivarNormMixedSharp
