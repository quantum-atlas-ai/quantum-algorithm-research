module

public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Topology.Order.DenselyOrdered
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! An explicit nonnegative quadratic quotient at a real zero of a nonnegative
quartic. The real root is a mathematical witness, not a runtime input. -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial
open scoped Topology

/-- Full classification G1: nonnegativity supplies derivative vanishing and the
explicit quadratic quotient, including nonnegativity at the removed root. -/
theorem boundary_cayley_quartic_factor_certificate : ∀ (A B C D E r : ℝ),
  let F : Polynomial ℝ := Polynomial.C E + Polynomial.C D*X + Polynomial.C C*X^2 +
    Polynomial.C B*X^3 + Polynomial.C A*X^4
  let K : Polynomial ℝ := Polynomial.C (C+2*B*r+3*A*r^2) +
    Polynomial.C (B+2*A*r)*X + Polynomial.C A*X^2
  0 < A → (∀ x : ℝ, 0 ≤ F.eval x) → F.eval r = 0 →
  F.derivative.eval r = 0 ∧ F = (X-Polynomial.C r)^2*K ∧
    (∀ x : ℝ, 0 ≤ K.eval x) := by
  intro A B C D E r F K _hA hnonneg hroot
  have hmin : IsLocalMin (fun x : ℝ => F.eval x) r := by
    exact Filter.Eventually.of_forall (fun x => by
      change F.eval r ≤ F.eval x
      rw [hroot]
      exact hnonneg x)
  have hderiv : F.derivative.eval r = 0 := hmin.hasDerivAt_eq_zero (F.hasDerivAt r)
  have hd : D+2*C*r+3*B*r^2+4*A*r^3 = 0 := by
    have h := hderiv
    simp [F, derivative_add, derivative_mul] at h
    nlinarith only [h]
  have he : E+D*r+C*r^2+B*r^3+A*r^4 = 0 := by
    simpa [F] using hroot
  have hD : D = -4*A*r^3-3*B*r^2-2*C*r := by
    linarith only [hd]
  have hE : E = 3*A*r^4+2*B*r^3+C*r^2 := by
    rw [hD] at he
    nlinarith only [he]
  have hfactor : F = (X-Polynomial.C r)^2*K := by
    dsimp only [F, K]
    rw [hD, hE]
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_neg]
    ring
  have haway (x : ℝ) (hx : x ≠ r) : 0 ≤ K.eval x := by
    have hpos : 0 < (x-r)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hx)
    have hprod := hnonneg x
    rw [hfactor, eval_mul, eval_pow, eval_sub, eval_X, eval_C] at hprod
    exact nonneg_of_mul_nonneg_right hprod hpos
  refine ⟨hderiv, hfactor, ?_⟩
  intro x
  by_cases hx : x = r
  · subst x
    have hclosure : r ∈ closure (Set.Ioi r) := by
      rw [closure_Ioi]
      exact Set.mem_Ici.mpr le_rfl
    exact ContinuousWithinAt.closure_le hclosure continuousWithinAt_const
      K.continuousWithinAt (fun y hy => haway y (ne_of_gt hy))
  · exact haway x hx

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
