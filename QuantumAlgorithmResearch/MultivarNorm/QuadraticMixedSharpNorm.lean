module

public import QuantumAlgorithmResearch.MultivarNorm.QuadraticMixedBound
public import QuantumAlgorithmResearch.MultivarNorm.QuadraticMixedSharpPhysical
public import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge

@[expose] public section

open Qatlib.Foundations.PureStateMath.BornBridge
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! # Sharp uniform norms of both mixed signs
The analytic source is the sharp mixed-norm analysis; this file formalizes
its unweighted sharpness in the unchanged raw domain.
-/
namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix
open scoped Matrix.Norms.L2Operator

/-- Both signs obey the same dimension-free sharp upper bound. -/
theorem quadratic_mixed_sign_bound {S : Type} [Fintype S] [DecidableEq S]
    (A : Bool → Matrix S S ℂ) (hM : ‖packingJointBlock quadraticF A‖ ≤ 1) (neg : Bool) :
    ‖A false * A true + (if neg then (-1 : ℂ) else 1) • (A true * A false)‖ ≤
      Real.sqrt 7 / 4 := by
  have h := quadratic_mixed_bound A hM 1 (if neg then (-1 : ℂ) else 1)
  cases neg <;> norm_num [quadraticMixedBound] at h ⊢ <;> exact h

/-- The selected basis vector attains the bound; the full polynomial is not rank one. -/
theorem quadratic_mixed_sharp_eigenvector (neg : Bool) :
    (quadraticMixedSharpTuple neg false * quadraticMixedSharpTuple neg true +
      (if neg then (-1 : ℂ) else 1) •
        (quadraticMixedSharpTuple neg true * quadraticMixedSharpTuple neg false)) *ᵥ
      ![1,0,0] = ((Real.sqrt 7 / 4 : ℝ) : ℂ) • ![1,0,0] := by
  have hs3 : ((Real.sqrt 3 : ℝ) : ℂ)^2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  ext i
  cases neg <;> fin_cases i <;>
    norm_num [quadraticMixedSharpTuple, Matrix.mulVec, dotProduct, Matrix.mul_apply,
      Fin.sum_univ_succ, Matrix.cons_val_two] <;>
    linear_combination ((Real.sqrt 7 : ℂ) / 28) * hs3

/-- The two physical tuples attain exactly sqrt(7)/4. -/
theorem quadratic_mixed_sharp_norm (neg : Bool) :
    ‖quadraticMixedSharpTuple neg false * quadraticMixedSharpTuple neg true +
      (if neg then (-1 : ℂ) else 1) •
        (quadraticMixedSharpTuple neg true * quadraticMixedSharpTuple neg false)‖ =
      Real.sqrt 7 / 4 := by
  apply le_antisymm (quadratic_mixed_sign_bound _ (quadratic_mixed_sharp_contraction neg) neg)
  have he : ‖toEuclidean_fromVec (![1,0,0] : Fin 3 → ℂ)‖ = 1 := by
    have hs := norm_toEuclidean_fromVec_sq (![1,0,0] : Fin 3 → ℂ)
    norm_num [Fin.sum_univ_succ] at hs
    rcases hs with hs | hs
    · exact hs
    · nlinarith [norm_nonneg (toEuclidean_fromVec (![1,0,0] : Fin 3 → ℂ))]
  have hv : ‖toEuclidean_fromVec
      ((quadraticMixedSharpTuple neg false * quadraticMixedSharpTuple neg true +
        (if neg then (-1 : ℂ) else 1) •
          (quadraticMixedSharpTuple neg true * quadraticMixedSharpTuple neg false)) *ᵥ
        ![1,0,0])‖ = Real.sqrt 7 / 4 := by
    rw [quadratic_mixed_sharp_eigenvector]
    change ‖((Real.sqrt 7 / 4 : ℝ) : ℂ) • toEuclidean_fromVec (![1,0,0] : Fin 3 → ℂ)‖ = _
    rw [norm_smul, he, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ Real.sqrt 7 / 4)]
  have h := l2_norm_mulVec_fromVec_le
    (quadraticMixedSharpTuple neg false * quadraticMixedSharpTuple neg true +
      (if neg then (-1 : ℂ) else 1) •
        (quadraticMixedSharpTuple neg true * quadraticMixedSharpTuple neg false)) (![1,0,0])
  simpa only [hv, he, mul_one] using h

/-- G137: sharp norms and actual completions on the original eight-port raw space. -/
theorem quadratic_mixed_sharp_physical : ∀ neg : Bool,
    ‖packingJointBlock quadraticF (quadraticMixedSharpTuple neg)‖ ≤ 1 ∧
    (∃ U : Matrix (QuadraticAux × Fin 3) (QuadraticAux × Fin 3) ℂ,
      U ∈ Matrix.unitaryGroup (QuadraticAux × Fin 3) ℂ ∧
      (quadraticFrame.kronecker (1 : Matrix (Fin 3) (Fin 3) ℂ))ᴴ * U *
        quadraticFrame.kronecker (1 : Matrix (Fin 3) (Fin 3) ℂ) =
          packingJointBlock quadraticF (quadraticMixedSharpTuple neg)) ∧
    ‖quadraticMixedSharpTuple neg false * quadraticMixedSharpTuple neg true +
      (if neg then (-1 : ℂ) else 1) •
        (quadraticMixedSharpTuple neg true * quadraticMixedSharpTuple neg false)‖ =
      Real.sqrt 7 / 4 := by
  intro neg
  exact ⟨quadratic_mixed_sharp_contraction neg,
    quadratic_raw_of_contraction _ (quadratic_mixed_sharp_contraction neg),
    quadratic_mixed_sharp_norm neg⟩

/-- G138: a bound works uniformly for one sign exactly when it is at least sqrt(7)/4. -/
theorem quadratic_mixed_uniform_iff (neg : Bool) (B : ℝ) :
    (∀ (S : Type) [Fintype S] [DecidableEq S] (A : Bool → Matrix S S ℂ),
      ‖packingJointBlock quadraticF A‖ ≤ 1 →
      ‖A false * A true + (if neg then (-1 : ℂ) else 1) • (A true * A false)‖ ≤ B) ↔
    Real.sqrt 7 / 4 ≤ B := by
  constructor
  · intro h
    have hw := h (Fin 3) (quadraticMixedSharpTuple neg) (quadratic_mixed_sharp_contraction neg)
    simpa only [quadratic_mixed_sharp_norm] using hw
  · intro h S _ _ A hM
    exact (quadratic_mixed_sign_bound A hM neg).trans h

end QuantumAlgorithmResearch.MultivarNorm
