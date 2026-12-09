module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import QuantumAlgorithmResearch.LCHSCommutatorScaling.MeasuredMPFPrimitiveCorrection

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

set_option autoImplicit false

open QuantumAlgorithmResearch.LCHSCommutatorScaling.MeasuredMPFPrimitiveCorrection

namespace QuantumAlgorithmResearchTests.LCHSJointBreakthrough

private noncomputable def lossPhase (q s : ℝ) : ℂ :=
  Complex.exp (((-q * s : ℝ) : ℂ) * Complex.I)

private theorem loss_phase_alias (h k : ℝ) (hh : 0 < h) (r m : ℕ) :
    lossPhase (k + (r : ℝ) * (2 * Real.pi / h)) (h * (m : ℝ)) =
      lossPhase k (h * (m : ℝ)) := by
  unfold lossPhase
  have hangle :
      -(k + (r : ℝ) * (2 * Real.pi / h)) * (h * (m : ℝ)) =
        -k * (h * (m : ℝ)) - ((r * m : ℕ) : ℝ) * (2 * Real.pi) := by
    have hperiod : (2 * Real.pi / h) * h = 2 * Real.pi :=
      div_mul_cancel₀ _ hh.ne'
    push_cast
    calc
      _ = -k * (h * (m : ℝ)) - (r : ℝ) * (m : ℝ) * ((2 * Real.pi / h) * h) := by
        ring
      _ = _ := by rw [hperiod]
  rw [hangle]
  have hsplit :
      (((-k * (h * (m : ℝ)) - ((r * m : ℕ) : ℝ) * (2 * Real.pi) : ℝ) : ℂ)
        * Complex.I) =
      (((-k * (h * (m : ℝ)) : ℝ) : ℂ) * Complex.I) -
        ((r * m : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [hsplit, Complex.exp_sub, Complex.exp_nat_mul_two_pi_mul_I, div_one]

private theorem inverse_frequency_ne (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (hxy : x ≠ y) :
    Complex.I / (x : ℂ) ≠ Complex.I / (y : ℂ) := by
  intro heq
  have hx' : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hy' : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have hm := (div_eq_div_iff hx' hy').mp heq
  have he : (y : ℂ) = (x : ℂ) := mul_left_cancel₀ Complex.I_ne_zero hm
  exact hxy (Complex.ofReal_injective he.symm)

/-- Three physical frequency aliases match the transfer and both
reciprocal-frequency primitives on every integer loss level. -/
theorem actual_loss_lattice_primitive_correction (h k : ℝ) (hh : 0 < h) (hk : 0 < k)
    (c₀ c₁ c₂ : ℂ) (m : ℕ) :
    let d := 2 * Real.pi / h
    let x := Complex.I / (k : ℂ)
    let y := Complex.I / ((k + d : ℝ) : ℂ)
    let z := Complex.I / ((k + 2 * d : ℝ) : ℂ)
    let a := primitiveMomentWeight c₀ c₁ c₂ x y z
    let b := primitiveMomentWeight c₀ c₁ c₂ y x z
    let c := primitiveMomentWeight c₀ c₁ c₂ z x y
    let p := Complex.exp (((-k * (h * (m : ℝ)) : ℝ) : ℂ) * Complex.I)
    let q := Complex.exp (((-(k + d) * (h * (m : ℝ)) : ℝ) : ℂ) * Complex.I)
    let r := Complex.exp (((-(k + 2 * d) * (h * (m : ℝ)) : ℝ) : ℂ) * Complex.I)
    a * p + b * q + c * r = c₀ * p ∧
      (a * x) * p + (b * y) * q + (c * z) * r = c₁ * p ∧
      (a * x ^ 2) * p + (b * y ^ 2) * q + (c * z ^ 2) * r = c₂ * p := by
  intro d x y z a b c p q r
  have hd : 0 < d := div_pos (mul_pos (by norm_num) Real.pi_pos) hh
  have hxy : x ≠ y := inverse_frequency_ne k (k + d) hk (by linarith) (by linarith)
  have hxz : x ≠ z := inverse_frequency_ne k (k + 2 * d) hk (by linarith) (by linarith)
  have hyz : y ≠ z :=
    inverse_frequency_ne (k + d) (k + 2 * d) (by linarith) (by linarith) (by linarith)
  have hq : q = p := by
    change lossPhase (k + d) (h * (m : ℝ)) = lossPhase k (h * (m : ℝ))
    simpa only [Nat.cast_one, one_mul] using loss_phase_alias h k hh 1 m
  have hr : r = p := by
    change lossPhase (k + 2 * d) (h * (m : ℝ)) = lossPhase k (h * (m : ℝ))
    simpa only [Nat.cast_ofNat] using loss_phase_alias h k hh 2 m
  obtain ⟨h₀, h₁, h₂⟩ := primitive_three_moments c₀ c₁ c₂ x y z hxy hxz hyz
  rw [hq, hr]
  exact ⟨by simpa only [add_mul] using congrArg (· * p) h₀,
    by simpa only [add_mul] using congrArg (· * p) h₁,
    by simpa only [add_mul] using congrArg (· * p) h₂⟩

private theorem norm_inverse_frequency (q : ℝ) (hq : 0 < q) :
    ‖Complex.I / (q : ℂ)‖ = 1 / q := by
  rw [Complex.norm_div, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg hq.le]

private theorem norm_inverse_frequency_gap (q r : ℝ) (hq : 0 < q) (hqr : q ≤ r) :
    ‖Complex.I / (q : ℂ) - Complex.I / (r : ℂ)‖ = (r - q) / (q * r) := by
  have hr := hq.trans_le hqr
  have hq' : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hvalue :
      Complex.I / (q : ℂ) - Complex.I / (r : ℂ) =
        Complex.I * (((r - q) / (q * r) : ℝ) : ℂ) := by
    rw [div_sub_div _ _ hq' hr', mul_comm (q : ℂ) Complex.I, ← mul_sub, mul_div_assoc]
    simp only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_mul]
  rw [hvalue, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (div_nonneg (sub_nonneg.mpr hqr) (mul_nonneg hq.le hr.le))]

/-- The first correction weight for actual equally spaced aliases is
controlled by the lowest frequency and the width of the three aliases. -/
theorem actual_loss_lattice_first_alias_weight_le (h k : ℝ) (hh : 0 < h) (hk : 0 < k)
    (c₀ c₁ c₂ : ℂ) :
    let d := 2 * Real.pi / h
    let x := Complex.I / (k : ℂ)
    let y := Complex.I / ((k + d : ℝ) : ℂ)
    let z := Complex.I / ((k + 2 * d : ℝ) : ℂ)
    ‖primitiveMomentWeight c₀ c₁ c₂ x y z‖ ≤
      (‖c₂‖ + 2 * (1 / k) * ‖c₁‖ + (1 / k) ^ 2 * ‖c₀‖) /
        (d / (k + 2 * d) ^ 2) ^ 2 := by
  intro d x y z
  have hd : 0 < d := div_pos (mul_pos (by norm_num) Real.pi_pos) hh
  have hky : k ≤ k + d := by linarith
  have hkz : k ≤ k + 2 * d := by linarith
  have hyz : k + d ≤ k + 2 * d := by linarith
  have hy : ‖y‖ ≤ 1 / k := by
    change ‖Complex.I / ((k + d : ℝ) : ℂ)‖ ≤ 1 / k
    rw [norm_inverse_frequency _ (hk.trans_le hky)]
    exact div_le_div_of_nonneg_left zero_le_one hk hky
  have hz : ‖z‖ ≤ 1 / k := by
    change ‖Complex.I / ((k + 2 * d : ℝ) : ℂ)‖ ≤ 1 / k
    rw [norm_inverse_frequency _ (hk.trans_le hkz)]
    exact div_le_div_of_nonneg_left zero_le_one hk hkz
  have hη : 0 < d / (k + 2 * d) ^ 2 := div_pos hd (pow_pos (hk.trans_le hkz) _)
  have hxy : d / (k + 2 * d) ^ 2 ≤ ‖x - y‖ := by
    change d / (k + 2 * d) ^ 2 ≤ ‖Complex.I / (k : ℂ) - Complex.I / ((k + d : ℝ) : ℂ)‖
    rw [norm_inverse_frequency_gap _ _ hk hky, add_sub_cancel_left]
    apply div_le_div_of_nonneg_left hd.le (mul_pos hk (hk.trans_le hky))
    rw [pow_two]
    exact mul_le_mul hkz hyz (hk.trans_le hky).le (hk.trans_le hkz).le
  have hxz : d / (k + 2 * d) ^ 2 ≤ ‖x - z‖ := by
    change d / (k + 2 * d) ^ 2 ≤ ‖Complex.I / (k : ℂ) - Complex.I / ((k + 2 * d : ℝ) : ℂ)‖
    rw [norm_inverse_frequency_gap _ _ hk hkz, add_sub_cancel_left]
    calc
      _ ≤ d / (k * (k + 2 * d)) := by
        apply div_le_div_of_nonneg_left hd.le (mul_pos hk (hk.trans_le hkz))
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right hkz (hk.trans_le hkz).le
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith) (mul_nonneg hk.le (hk.trans_le hkz).le)
  exact norm_primitiveMomentWeight_le c₀ c₁ c₂ x y z _ _ (div_nonneg zero_le_one hk.le)
    hη hy hz hxy hxz

end QuantumAlgorithmResearchTests.LCHSJointBreakthrough
