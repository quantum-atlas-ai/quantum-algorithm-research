module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import QuantumAlgorithmResearch.LCHSCommutatorScaling.MeasuredMPFReciprocalSimplex

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

public section

set_option autoImplicit false

open Polynomial
open QuantumAlgorithmResearch.LCHSCommutatorScaling.MeasuredMPFReciprocalSimplex

namespace QuantumAlgorithmResearchTests.LCHSJointBreakthrough

private theorem return_integral_boundary (c : ℂ) (hc : c ≠ 0) :
    (∫ x : ℝ in 0..1, (1 - (x : ℂ)) * Complex.exp (c * x)) =
      ((∫ x : ℝ in 0..1, Complex.exp (c * x)) - 1) / c := by
  let primitive (x : ℝ) : ℂ :=
    Complex.exp (c * x) * ((1 - (x : ℂ)) / c + 1 / c ^ 2)
  have hderiv (x : ℝ) :
      HasDerivAt primitive ((1 - (x : ℂ)) * Complex.exp (c * x)) x := by
    have hx : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x :=
      (hasDerivAt_id (x : ℂ)).comp_ofReal
    have he := (Complex.hasDerivAt_exp (c * x)).comp x (hx.const_mul c)
    have hlinear := (((hx.const_sub (1 : ℂ)).div_const c).add_const (1 / c ^ 2))
    have hproduct : HasDerivAt primitive
        (Complex.exp (c * x) * (c * 1) * ((1 - (x : ℂ)) / c + 1 / c ^ 2) +
          Complex.exp (c * x) * ((-1 : ℂ) / c)) x :=
      he.mul hlinear
    have hs :
        Complex.exp (c * x) * (c * 1) * ((1 - (x : ℂ)) / c + 1 / c ^ 2) +
          Complex.exp (c * x) * ((-1 : ℂ) / c) =
        (1 - (x : ℂ)) * Complex.exp (c * x) := by
      field_simp [hc]
      ring
    rwa [hs] at hproduct
  calc
    _ = primitive 1 - primitive 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x)
        ((by fun_prop : Continuous (fun x : ℝ =>
          (1 - (x : ℂ)) * Complex.exp (c * x))).intervalIntegrable 0 1)
    _ = _ := by
      rw [integral_exp_mul_complex hc]
      simp [primitive]
      field_simp [hc]
      ring

private inductive QuadratureHeatPath
  | ground
  | excited
  | oneFlip
  | returnFlip

private def quadratureHeatOrder : QuadratureHeatPath → ℕ
  | .ground => 0
  | .excited => 0
  | .oneFlip => 1
  | .returnFlip => 2

private noncomputable def quadratureHeatValue (rate : ℂ) : QuadratureHeatPath → ℂ
  | .ground => 1
  | .excited => Complex.exp rate
  | .oneFlip => ∫ x : ℝ in 0..1, Complex.exp (rate * x)
  | .returnFlip => ∫ x : ℝ in 0..1, (1 - (x : ℂ)) * Complex.exp (rate * x)

/-- The actual ordered time integral along a returning two-flip path,
with the same loss at both endpoints, is a polynomial in the reciprocal
gap exponent of degree at most two on the resonant family. -/
theorem resonant_return_integral_polynomial («λ» d : ℝ) (hLambda : 0 < «λ») (hd : 0 < d) :
    let rate (j : ℕ) : ℂ := -((«λ» * d : ℝ) : ℂ) - (((2 * Real.pi * j : ℝ) : ℂ) * Complex.I)
    ∃ f : Polynomial ℂ, f.natDegree ≤ 2 ∧
      ∀ j : ℕ, (∫ x : ℝ in 0..1, (1 - (x : ℂ)) * Complex.exp (rate j * x)) =
        f.eval ((rate j)⁻¹) := by
  intro rate
  have hrate (j : ℕ) : rate j ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    have hz : -(«λ» * d) = 0 := by
      simpa only [rate, Complex.sub_re, Complex.neg_re, Complex.ofReal_re,
        Complex.mul_re, Complex.I_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero,
        Complex.zero_re] using hr
    exact (mul_pos hLambda hd).ne' (neg_eq_zero.mp hz)
  have hphase (j : ℕ) :
      Complex.exp (rate j) = Complex.exp (-((«λ» * d : ℝ) : ℂ)) := by
    have hturn :
        (((2 * Real.pi * j : ℝ) : ℂ) * Complex.I) =
          (j : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      push_cast
      ring
    simp only [rate, Complex.exp_sub, hturn, Complex.exp_nat_mul_two_pi_mul_I, div_one]
  have hboundary (path : QuadratureHeatPath) :
      (∃ a : ℂ, ∀ k : ℕ, quadratureHeatValue (rate k) path = a) ∨
      ∃ left right : QuadratureHeatPath, ∃ a : ℂ,
        quadratureHeatOrder left < quadratureHeatOrder path ∧
        quadratureHeatOrder right < quadratureHeatOrder path ∧
        ∀ k : ℕ, quadratureHeatValue (rate k) path =
          a * (rate k)⁻¹ * (quadratureHeatValue (rate k) right -
            quadratureHeatValue (rate k) left) := by
    cases path with
    | ground => exact Or.inl ⟨1, fun _ => rfl⟩
    | excited => exact Or.inl ⟨_, hphase⟩
    | oneFlip =>
      refine Or.inr ⟨.ground, .excited, 1, by decide, by decide, ?_⟩
      intro k
      dsimp only [quadratureHeatValue]
      rw [integral_exp_mul_complex (hrate k)]
      simp [div_eq_mul_inv, mul_comm]
    | returnFlip =>
      refine Or.inr ⟨.ground, .oneFlip, 1, by decide, by decide, ?_⟩
      intro k
      dsimp only [quadratureHeatValue]
      rw [return_integral_boundary (rate k) (hrate k)]
      simp [div_eq_mul_inv, mul_comm]
  exact polynomial_of_simplex_boundary quadratureHeatOrder
    (fun j => (rate j)⁻¹) (fun path j => quadratureHeatValue (rate j) path)
    hboundary .returnFlip

end QuantumAlgorithmResearchTests.LCHSJointBreakthrough
