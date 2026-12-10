module

public import QuantumAlgorithmResearch.TrotterDissipation.DeterministicQubitFamilyBasic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! # Exact scalar residual for the full diagonal qubit approximation family -/

set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.TrotterDissipation.DeterministicQubitFamily

theorem scalar_error_factor (κ a : ℝ) (hd : κ ^ 2 - (κ ^ 2 - 1) * a ≠ 0)
    (hq : Real.sqrt 2 * κ + 1 ≠ 0) :
    ((1 - sharpError κ) * a - a / (κ ^ 2 - (κ ^ 2 - 1) * a)) ^ 2 +
      a * (1 - a) * (keepAmplitude κ - κ / (κ ^ 2 - (κ ^ 2 - 1) * a)) ^ 2 =
      sharpError κ ^ 2 - (κ ^ 2 - 1) ^ 2 * (1 - a) *
        ((κ + Real.sqrt 2) * a - κ) ^ 2 /
          ((κ ^ 2 - (κ ^ 2 - 1) * a) * (Real.sqrt 2 * κ + 1) ^ 4) := by
  have hs2 : Real.sqrt 2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hs3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by
    calc
      Real.sqrt 2 ^ 3 = Real.sqrt 2 * Real.sqrt 2 ^ 2 := by ring
      _ = 2 * Real.sqrt 2 := by rw [hs2]; ring
  have hs4 : Real.sqrt 2 ^ 4 = (4 : ℝ) := by
    calc
      Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 := by ring
      _ = 4 := by rw [hs2]; norm_num
  unfold sharpError keepAmplitude
  generalize hQ : Real.sqrt 2 * κ + 1 = q at *
  generalize hD : κ ^ 2 - (κ ^ 2 - 1) * a = d at *
  field_simp [hd, hq]
  subst q d
  ring_nf
  simp only [hs2, hs3, hs4]
  ring

theorem scalar_error_sq_le (κ a : ℝ) (hκ : 1 ≤ κ) (_ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    ((1 - sharpError κ) * a - a / (κ ^ 2 - (κ ^ 2 - 1) * a)) ^ 2 +
      a * (1 - a) * (keepAmplitude κ - κ / (κ ^ 2 - (κ ^ 2 - 1) * a)) ^ 2 ≤
        sharpError κ ^ 2 := by
  have hk0 : 0 < κ := by linarith
  have hk2 : 0 ≤ κ ^ 2 - 1 := by nlinarith
  have hd : 0 < κ ^ 2 - (κ ^ 2 - 1) * a := by
    have hp := mul_nonneg hk2 (sub_nonneg.mpr ha1)
    nlinarith
  have hq : 0 < Real.sqrt 2 * κ + 1 := by positivity
  rw [scalar_error_factor κ a (ne_of_gt hd) (ne_of_gt hq)]
  have hr : 0 ≤ (κ ^ 2 - 1) ^ 2 * (1 - a) *
      ((κ + Real.sqrt 2) * a - κ) ^ 2 /
        ((κ ^ 2 - (κ ^ 2 - 1) * a) * (Real.sqrt 2 * κ + 1) ^ 4) := by positivity
  linarith

end QuantumAlgorithmResearch.TrotterDissipation.DeterministicQubitFamily
