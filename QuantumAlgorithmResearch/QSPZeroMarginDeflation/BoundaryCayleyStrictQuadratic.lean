module

public import Mathlib.RingTheory.Coprime.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

/-! Positive quadratic with negative discriminant: positivity and an explicit
polynomial Bezout identity. No root oracle or executable selector is introduced. -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial

theorem boundary_cayley_strict_quadratic_certificate : ∀ (A B C : ℝ),
    let K : Polynomial ℝ := Polynomial.C A*X^2+Polynomial.C B*X+Polynomial.C C
    0 < A → 0 < 4*A*C-B^2 →
    (∀ x : ℝ, 0 < K.eval x) ∧ IsCoprime K K.derivative := by
  intro A B C
  dsimp only
  intro hA hδ
  let K : Polynomial ℝ := Polynomial.C A*X^2+Polynomial.C B*X+Polynomial.C C
  change (∀ x : ℝ, 0 < K.eval x) ∧ IsCoprime K K.derivative
  constructor
  · intro x
    have hid : 4*A*(A*x^2+B*x+C) = (2*A*x+B)^2+(4*A*C-B^2) := by ring
    have hprod : 0 < 4*A*(A*x^2+B*x+C) := by
      rw [hid]
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) hδ
    have hval : 0 < A*x^2+B*x+C := by
      nlinarith only [hA,hprod]
    simpa only [K,eval_add,eval_mul,eval_pow,eval_C,eval_X] using hval
  · have hd : K.derivative = Polynomial.C (2*A)*X+Polynomial.C B := by
      simp [K,Polynomial.C_ofNat]
      ring
    have hbez : Polynomial.C (4*A)*K-K.derivative^2 = Polynomial.C (4*A*C-B^2) := by
      rw [hd]
      simp only [K,Polynomial.C_sub,Polynomial.C_mul,Polynomial.C_pow,Polynomial.C_ofNat]
      ring
    refine ⟨Polynomial.C ((4*A*C-B^2)⁻¹)*Polynomial.C (4*A),
      -(Polynomial.C ((4*A*C-B^2)⁻¹)*K.derivative), ?_⟩
    calc
      _ = Polynomial.C ((4*A*C-B^2)⁻¹) *
          (Polynomial.C (4*A)*K-K.derivative^2) := by ring
      _ = Polynomial.C ((4*A*C-B^2)⁻¹)*Polynomial.C (4*A*C-B^2) := by rw [hbez]
      _ = 1 := by
        rw [← Polynomial.C_mul,inv_mul_cancel₀ (ne_of_gt hδ),Polynomial.C_1]

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
end
