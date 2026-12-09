import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
/-!
Fresh-device overlap lower bounds, with actual evolving Hilbert states.

This module does not implement the attaining protocol, final
measurement, or the physical reflection-device instantiation. Its structural
cross-Gram hypothesis is an operator identity, not the desired distance bound.
The distinct Hilbert space at each step permits new flags and environments.
-/

set_option autoImplicit false

noncomputable section

namespace QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDevice

open scoped InnerProductSpace

def overlapFloor (c : ℝ) (n : ℕ) : ℝ := max 0 (2 * ((1 + c) / 2) ^ n - 1)

theorem overlapFloor_zero (c : ℝ) : overlapFloor c 0 = 1 := by
  norm_num [overlapFloor]

theorem overlapFloor_nonneg (c : ℝ) (n : ℕ) : 0 ≤ overlapFloor c n :=
  le_max_left _ _

theorem overlapFloor_eq_zero_iff (c : ℝ) (n : ℕ) :
    overlapFloor c n = 0 ↔ ((1 + c) / 2) ^ n ≤ 1 / 2 := by
  simp only [overlapFloor, max_eq_left_iff]
  constructor <;> intro h <;> linarith

theorem overlapFloor_succ (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (n : ℕ) :
    overlapFloor c (n + 1) =
      max 0 (((1 + c) / 2) * overlapFloor c n - (1 - c) / 2) := by
  have ha : 0 ≤ (1 + c) / 2 := by linarith
  have hb : 0 ≤ (1 - c) / 2 := by linarith
  have hexpand :
      2 * ((1 + c) / 2) ^ (n + 1) - 1 =
        ((1 + c) / 2) * (2 * ((1 + c) / 2) ^ n - 1) - (1 - c) / 2 := by
    rw [pow_succ]
    ring
  unfold overlapFloor
  rw [hexpand]
  by_cases h : 0 ≤ 2 * ((1 + c) / 2) ^ n - 1
  · rw [max_eq_right h]
  · have hneg : 2 * ((1 + c) / 2) ^ n - 1 ≤ 0 := le_of_not_ge h
    have hmul := mul_nonpos_of_nonneg_of_nonpos ha hneg
    rw [max_eq_left hneg, mul_zero, zero_sub]
    rw [max_eq_left (by linarith), max_eq_left (by linarith)]

theorem overlapFloor_le_sequence (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (r : ℕ → ℝ) (hzero : 1 ≤ r 0)
    (hstep : ∀ n, max 0 (((1 + c) / 2) * r n - (1 - c) / 2) ≤ r (n + 1))
    (n : ℕ) : overlapFloor c n ≤ r n := by
  induction n with
  | zero => simpa only [overlapFloor_zero] using hzero
  | succ n ih =>
      rw [overlapFloor_succ c hc0 hc1]
      apply le_trans _ (hstep n)
      apply max_le_max (le_refl 0)
      exact sub_le_sub_right (mul_le_mul_of_nonneg_left ih (by linarith)) _

section OneStep

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- A two-band cross Gram yields a lower bound on the actual next-state overlap. -/
theorem cross_overlap_lower
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (W₀ W₁ : E →ₗᵢ[ℂ] F) (J : E →ₗᵢ[ℂ] E)
    (hcross : ∀ x y : E, inner ℂ (W₀ x) (W₁ y) =
      (a : ℂ) * inner ℂ x y - (b : ℂ) * inner ℂ x (J y))
    (x y : E) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    max 0 (a * ‖inner ℂ x y‖ - b) ≤ ‖inner ℂ (W₀ x) (W₁ y)‖ := by
  have hJ : ‖inner ℂ x (J y)‖ ≤ 1 := by
    calc
      ‖inner ℂ x (J y)‖ ≤ ‖x‖ * ‖J y‖ := norm_inner_le_norm _ _
      _ = 1 := by rw [hx, J.norm_map, hy, mul_one]
  have hbound : ‖(b : ℂ) * inner ℂ x (J y)‖ ≤ b := by
    simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hb,
      mul_one] using mul_le_mul_of_nonneg_left hJ hb
  have htriangle := norm_add_le (inner ℂ (W₀ x) (W₁ y))
    ((b : ℂ) * inner ℂ x (J y))
  have hid : inner ℂ (W₀ x) (W₁ y) + (b : ℂ) * inner ℂ x (J y) =
      (a : ℂ) * inner ℂ x y := by rw [hcross]; ring
  rw [hid, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha] at htriangle
  exact max_le (norm_nonneg _) (by linarith)

end OneStep

section Protocol

universe u

variable {E : ℕ → Type u} [∀ n, NormedAddCommGroup (E n)]
  [∀ n, InnerProductSpace ℂ (E n)]

/-- Every step applies one device isometry after the same known operation in both worlds. -/
def queryRun (W : ∀ n, E n →ₗᵢ[ℂ] E (n + 1))
    (control : ∀ n, E n →ₗᵢ[ℂ] E n) (initial : E 0) : ∀ n, E n
  | 0 => initial
  | n + 1 => W n (control n (queryRun W control initial n))

theorem queryRun_norm (W : ∀ n, E n →ₗᵢ[ℂ] E (n + 1))
    (control : ∀ n, E n →ₗᵢ[ℂ] E n) (initial : E 0) (n : ℕ) :
    ‖queryRun W control initial n‖ = ‖initial‖ := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [queryRun, LinearIsometry.norm_map] using ih

/-- Lower bound for the actual states produced by all the specified common controls. -/
theorem queryRun_overlap_lower
    (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (W₀ W₁ : ∀ n, E n →ₗᵢ[ℂ] E (n + 1))
    (J : ∀ n, E n →ₗᵢ[ℂ] E n)
    (hcross : ∀ (n : ℕ) (x y : E n), inner ℂ (W₀ n x) (W₁ n y) =
      (((1 + c) / 2 : ℝ) : ℂ) * inner ℂ x y -
        (((1 - c) / 2 : ℝ) : ℂ) * inner ℂ x (J n y))
    (control : ∀ n, E n →ₗᵢ[ℂ] E n)
    (initial : E 0) (hnorm : ‖initial‖ = 1) (T : ℕ) :
    overlapFloor c T ≤
      ‖inner ℂ (queryRun W₀ control initial T) (queryRun W₁ control initial T)‖ := by
  apply overlapFloor_le_sequence c hc0 hc1
    (fun n => ‖inner ℂ (queryRun W₀ control initial n) (queryRun W₁ control initial n)‖)
  · simp only [queryRun]
    rw [inner_self_eq_norm_sq_to_K]
    simp [hnorm]
  · intro n
    have h₀ : ‖control n (queryRun W₀ control initial n)‖ = 1 := by
      rw [LinearIsometry.norm_map, queryRun_norm, hnorm]
    have h₁ : ‖control n (queryRun W₁ control initial n)‖ = 1 := by
      rw [LinearIsometry.norm_map, queryRun_norm, hnorm]
    have h := cross_overlap_lower ((1 + c) / 2) ((1 - c) / 2)
      (by linarith) (by linarith) (W₀ n) (W₁ n) (J n) (hcross n)
      (control n (queryRun W₀ control initial n))
      (control n (queryRun W₁ control initial n)) h₀ h₁
    simpa only [queryRun, LinearIsometry.inner_map_map] using h

/-- Before the exact clipping threshold, the actual two outputs cannot be orthogonal. -/
theorem queryRun_nonorthogonal_before_threshold
    (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (W₀ W₁ : ∀ n, E n →ₗᵢ[ℂ] E (n + 1))
    (J : ∀ n, E n →ₗᵢ[ℂ] E n)
    (hcross : ∀ (n : ℕ) (x y : E n), inner ℂ (W₀ n x) (W₁ n y) =
      (((1 + c) / 2 : ℝ) : ℂ) * inner ℂ x y -
        (((1 - c) / 2 : ℝ) : ℂ) * inner ℂ x (J n y))
    (control : ∀ n, E n →ₗᵢ[ℂ] E n)
    (initial : E 0) (hnorm : ‖initial‖ = 1) (T : ℕ)
    (hbefore : 1 / 2 < ((1 + c) / 2) ^ T) :
    inner ℂ (queryRun W₀ control initial T) (queryRun W₁ control initial T) ≠ 0 := by
  intro hzero
  have h := queryRun_overlap_lower c hc0 hc1 W₀ W₁ J hcross control initial hnorm T
  rw [hzero, norm_zero] at h
  have hpos : 0 < overlapFloor c T := by
    exact lt_max_iff.mpr (Or.inr (by linarith))
  linarith

/-- A scalar cross Gram gives an exact overlap for every common-control sequence. -/
theorem queryRun_inner_eq_scalar_pow
    (c : ℝ) (W₀ W₁ : ∀ n, E n →ₗᵢ[ℂ] E (n + 1))
    (hcross : ∀ (n : ℕ) (x y : E n),
      inner ℂ (W₀ n x) (W₁ n y) = (c : ℂ) * inner ℂ x y)
    (control : ∀ n, E n →ₗᵢ[ℂ] E n)
    (initial : E 0) (hnorm : ‖initial‖ = 1) (T : ℕ) :
    inner ℂ (queryRun W₀ control initial T) (queryRun W₁ control initial T) = (c : ℂ) ^ T := by
  induction T with
  | zero => simp [queryRun, inner_self_eq_norm_sq_to_K, hnorm]
  | succ T ih =>
      simp only [queryRun, hcross, LinearIsometry.inner_map_map, ih, pow_succ]
      ring

/-- A positive scalar cross Gram forbids orthogonal outputs at every finite budget. -/
theorem queryRun_nonorthogonal_scalar
    (c : ℝ) (hc : 0 < c) (W₀ W₁ : ∀ n, E n →ₗᵢ[ℂ] E (n + 1))
    (hcross : ∀ (n : ℕ) (x y : E n),
      inner ℂ (W₀ n x) (W₁ n y) = (c : ℂ) * inner ℂ x y)
    (control : ∀ n, E n →ₗᵢ[ℂ] E n)
    (initial : E 0) (hnorm : ‖initial‖ = 1) (T : ℕ) :
    inner ℂ (queryRun W₀ control initial T) (queryRun W₁ control initial T) ≠ 0 := by
  rw [queryRun_inner_eq_scalar_pow c W₀ W₁ hcross control initial hnorm T]
  apply pow_ne_zero
  exact_mod_cast (ne_of_gt hc)

end Protocol

end QuantumAlgorithmResearch.InverseFreeAmplitudeEstimation.FreshDevice
