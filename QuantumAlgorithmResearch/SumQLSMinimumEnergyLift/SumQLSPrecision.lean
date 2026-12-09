module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!

# Finite spectral energy and readout inequalities

The regularization estimates operate on nonnegative eigenvalues and masses.
The witness estimate takes scalar bounds for the projected component and
physical readout errors as hypotheses.
-/

set_option autoImplicit false
set_option warningAsError true

public section

open scoped BigOperators

namespace SumQLSRound2

/-- A single eigenmode loses at most one quarter of the regularization scale in squared energy. -/
theorem regularized_error_weight (lambda tau : ℝ) (hlambda : 0 ≤ lambda) (htau : 0 < tau) :
    lambda * (tau / (lambda + tau)) ^ 2 ≤ tau / 4 := by
  have hp : 0 < (lambda + tau) ^ 2 := sq_pos_of_pos (add_pos_of_nonneg_of_pos hlambda htau)
  rw [div_pow, ← mul_div_assoc, div_le_iff₀ hp]
  nlinarith only [mul_nonneg htau.le (sq_nonneg (lambda - tau))]

/-- The squared Gram energy of the discarded regularization tail has a uniform spectral bound. -/
theorem regularized_tail_energy {ι : Type*} [Fintype ι] (lambda mass : ι → ℝ) (tau : ℝ)
    (hlambda : ∀ i, 0 ≤ lambda i) (hmass : ∀ i, 0 ≤ mass i) (htau : 0 < tau) :
    (∑ i, (lambda i * (tau / (lambda i + tau)) ^ 2) * mass i) ≤
      (tau / 4) * ∑ i, mass i := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (regularized_error_weight (lambda i) tau (hlambda i) htau) (hmass i)

/-- The added direction gives a squared energy floor despite a controlled negative cross term. -/
theorem anchor_energy_floor (own anchor cross tau h d r : ℝ)
    (hown : 0 ≤ own) (hanchor : d ≤ anchor) (hcross : -(tau * r) ≤ cross)
    (hh : 0 ≤ h) (hr : 0 ≤ r) (htau : tau ≤ h * d / 4) :
    h ^ 2 * d * r ^ 2 / 2 ≤ own + 2 * h * r * cross + h ^ 2 * r ^ 2 * anchor := by
  have hhr : 0 ≤ 2 * h * r := mul_nonneg (mul_nonneg (by norm_num) hh) hr
  have h₁ := mul_le_mul_of_nonneg_left hcross hhr
  have h₂ := mul_le_mul_of_nonneg_left hanchor (mul_nonneg (sq_nonneg h) (sq_nonneg r))
  have h₃ := mul_le_mul_of_nonneg_left htau (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hh)
    (sq_nonneg r))
  nlinarith only [hown, h₁, h₂, h₃]

/-- Rescaling the regularized component and inserting the anchor spend less than the residual budget. -/
theorem scaled_anchor_residual (eta h r x : ℝ) (heta : 0 ≤ eta) (heta1 : eta ≤ 1)
    (hh : h = eta / 4) (hr : r ≤ x) (hx : 0 ≤ x) :
    h * x + h * (r + h * x) ≤ eta * x := by
  have hh0 : 0 ≤ h := by linarith
  have hh4 : h ≤ 1 / 4 := by linarith
  have h₁ := mul_le_mul_of_nonneg_left hr hh0
  have h₂ := mul_le_mul_of_nonneg_right hh4 (mul_nonneg hh0 hx)
  have h₃ : h * x = eta * x / 4 := by rw [hh]; ring
  nlinarith only [h₁, h₂, h₃, mul_nonneg heta hx]

/-- The stated regularization scale hides the tail after rescaling the visible component. -/
theorem hidden_tail_relative_energy (tail visible eta h d x : ℝ)
    (htail : tail ≤ d * h ^ 4 * eta ^ 2 * x ^ 2 / 256)
    (hvisible : d * h ^ 4 * x ^ 2 / 2 ≤ visible) :
    tail ≤ eta ^ 2 / 128 * visible := by
  calc
    tail ≤ d * h ^ 4 * eta ^ 2 * x ^ 2 / 256 := htail
    _ = eta ^ 2 / 128 * (d * h ^ 4 * x ^ 2 / 2) := by ring
    _ ≤ eta ^ 2 / 128 * visible :=
      mul_le_mul_of_nonneg_left hvisible (div_nonneg (sq_nonneg eta) (by norm_num))

/-- A two-mode perturbation can suppress the witness probability at any positive precision. -/
theorem two_mode_witness_suppressed (epsilon W eta : ℝ)
    (hε : 0 < epsilon) (hW : 0 < W) (hη : 0 < eta) :
    let a := epsilon * (W * eta ^ 2)
    0 < a ∧ a / (a + W * eta ^ 2) < epsilon := by
  dsimp
  have h₁ : 0 < W * eta ^ 2 := mul_pos hW (sq_pos_of_pos hη)
  have h₂ : 0 < epsilon * (W * eta ^ 2) := mul_pos hε h₁
  refine ⟨h₂, (div_lt_iff₀ (add_pos h₂ h₁)).2 ?_⟩
  nlinarith only [mul_pos hε h₂]

/-- The high-precision relative error preserves the Round-1 bad-norm bound. -/
theorem bad_norm_bound (energyNorm liftedNorm badNorm perturbation : ℝ)
    (hpert : perturbation ≤ energyNorm / 32)
    (hlift : energyNorm - perturbation ≤ liftedNorm)
    (hbad : badNorm ≤ energyNorm / 16 + perturbation) :
    badNorm ≤ (3 / 31 : ℝ) * liftedNorm := by
  linarith

/-- The witness survives both physical readout errors and the allowed kernel fraction. -/
theorem witness_probability_gt (g q p prepErr decodeErr : ℝ)
    (hg : 1 / 4 ≤ g) (hq : 1 - 9 / 961 ≤ q)
    (hprep : prepErr ≤ 1 / 64) (hdecode : decodeErr ≤ 1 / 64)
    (hp : g * q - prepErr - decodeErr ≤ p) : 1 / 5 < p := by
  have hq0 : 0 ≤ q := by linarith
  have hmul : (1 / 4 : ℝ) * q ≤ g * q := mul_le_mul_of_nonneg_right hg hq0
  linarith

end SumQLSRound2
