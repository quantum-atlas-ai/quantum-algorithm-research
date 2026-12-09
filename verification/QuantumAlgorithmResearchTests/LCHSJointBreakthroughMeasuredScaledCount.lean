module

public import QuantumAlgorithmResearch.LCHSCommutatorScaling.MeasuredMPFScaledCount
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Data.Matrix.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section

set_option autoImplicit false

open scoped BigOperators
open QuantumAlgorithmResearch.LCHSCommutatorScaling.MeasuredMPFScaledCount

namespace QuantumAlgorithmResearchTests.LCHSJointBreakthrough

/-- The centered trapezoid slope of one calibrated edge step. -/
noncomputable def edgeTrapezoidSlope (z : ℝ) : ℝ :=
  z * (Real.exp (2 * z) + 1) / (Real.exp (2 * z) - 1) - 1

/-- In the even spin-flip sector of a two-site edge, two actual order-one
counts have distinct positive first-field right-relative slopes. Any
mass-one complex mixture canceling their matrix jets pays the displayed
absolute mass. The unrotated first-field coefficients use the loss gap two. -/
theorem actual_edge_two_count_slope_mass (n : ℕ) (hn : 0 < n) (w : Fin 2 → ℂ) :
    let L := Real.log 2
    let T := (n : ℝ) * L
    let a := (3 / 2 : ℝ) * L - 1
    let b := (5 / 3 : ℝ) * L - 1
    let slope (j : Fin 2) : ℝ := if j = 0 then edgeTrapezoidSlope L else edgeTrapezoidSlope (L / 2)
    let R : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun r c =>
      if r = c then 0
      else if r = 1 then (-Complex.I) * ((1 - Real.exp (-2 * T) : ℝ) : ℂ)
      else (-Complex.I) * ((Real.exp (2 * T) - 1 : ℝ) : ℂ)
    let D := fun j => (slope j : ℂ) • R
    (∑ j, w j) = 1 →
    (∑ j, w j • D j) = 0 →
    0 < a ∧ (a + b) / (b - a) ≤ ∑ j, ‖w j‖ := by
  intro L T a b slope R D hone hcancel
  have ha : 0 < a := by
    dsimp only [a, L]
    linarith [Real.log_two_gt_d9]
  have hlog : 0 < L := Real.log_pos (by norm_num)
  have hT : 0 < T := mul_pos (Nat.cast_pos.mpr hn) hlog
  have hab : a < b := by
    dsimp only [a, b]
    linarith
  have he : Real.exp L = 2 := Real.exp_log (by norm_num)
  have he2 : Real.exp (2 * L) = 4 := by
    norm_num [two_mul, Real.exp_add, he]
  have hehalf : Real.exp (2 * (L / 2)) = 2 := by
    rw [show 2 * (L / 2) = L by ring, he]
  have hs₀ : edgeTrapezoidSlope L = b := by
    dsimp only [edgeTrapezoidSlope, b]
    rw [he2]
    ring
  have hs₁ : edgeTrapezoidSlope (L / 2) = a := by
    dsimp only [edgeTrapezoidSlope, a]
    rw [hehalf]
    ring
  have hwindow : ∀ j ∈ (Finset.univ : Finset (Fin 2)), a ≤ slope j ∧ slope j ≤ b := by
    intro j _
    by_cases hj : j = 0
    · have h : slope j = b := by simp [slope, hj, hs₀]
      rw [h]
      exact ⟨hab.le, le_rfl⟩
    · have h : slope j = a := by simp [slope, hj, hs₁]
      rw [h]
      exact ⟨le_rfl, hab.le⟩
  let c : ℂ := (-Complex.I) * ((1 - Real.exp (-2 * T) : ℝ) : ℂ)
  have hentry : R 1 0 = c := by
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp [R, c, h10]
  have hsmall : Real.exp (-2 * T) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by linarith)
  have hc : c ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr (ne_of_gt (sub_pos.mpr hsmall)))
  have hv := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 0) hcancel
  have hscalar : (∑ j, w j * (slope j : ℂ)) * c = 0 := by
    simp only [D, Matrix.sum_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul,
      hentry, ← mul_assoc, ← Finset.sum_mul] at hv
    exact hv
  exact ⟨ha, absMass_ge_of_complex_slope_cancel Finset.univ w slope a b hab hwindow hone
    ((mul_eq_zero.mp hscalar).resolve_right hc)⟩

end QuantumAlgorithmResearchTests.LCHSJointBreakthrough
