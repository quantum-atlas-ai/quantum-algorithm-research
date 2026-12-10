module

public import QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification.BlochCell
public import QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification.BlochTail

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

# Cross-tested continuous modes

The modal energy is the pairing of the actual source with its weak solution.
Cross testing uses both solutions against the opposite weak equation.
-/

set_option autoImplicit false
set_option warningAsError true

open MeasureTheory

namespace QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification

/-- The source of the separated normal ODE at a positive mode. -/
@[expose] public noncomputable def modeSource (α β : ℝ) (q : ℝ → ℝ) : ℝ → ℝ :=
  fun y => α * q y - β

/-- The exact modal energy pairing over one period. -/
@[expose] public noncomputable def modeEnergy (α β : ℝ) (q v : ℝ → ℝ) : ℝ :=
  ∫ y, modeSource α β q y * v y ∂cellMeasure

/-- The bilinear energy integrand tested across marked and empty modes. -/
@[expose] public noncomputable def modeCross (κ : ℝ) (v₀ v₁ grad₀ grad₁ : ℝ → ℝ) : ℝ → ℝ :=
  fun y => grad₁ y * grad₀ y + κ^2 * v₁ y * v₀ y

/-- The two opposite weak tests give an exact difference formula for the
continuous modal energies, supported where the actual coefficient changes. -/
public theorem modeEnergy_cross_identity (α β κ : ℝ) (q₀ q₁ v₀ v₁ grad₀ grad₁ : ℝ → ℝ)
    (hf : ∀ (q v : ℝ → ℝ), (q = q₀ ∨ q = q₁) → (v = v₀ ∨ v = v₁) →
      Integrable (fun y => modeSource α β q y * v y) cellMeasure)
    (hform₀ : Integrable (fun y => q₀ y * modeCross κ v₀ v₁ grad₀ grad₁ y) cellMeasure)
    (hform₁ : Integrable (fun y => q₁ y * modeCross κ v₀ v₁ grad₀ grad₁ y) cellMeasure)
    (hcross₀ : (∫ y, modeSource α β q₀ y * v₁ y ∂cellMeasure) =
      ∫ y, q₀ y * modeCross κ v₀ v₁ grad₀ grad₁ y ∂cellMeasure)
    (hcross₁ : (∫ y, modeSource α β q₁ y * v₀ y ∂cellMeasure) =
      ∫ y, q₁ y * modeCross κ v₀ v₁ grad₀ grad₁ y ∂cellMeasure) :
    modeEnergy α β q₁ v₁ - modeEnergy α β q₀ v₀ =
      ∫ y, (q₁ y - q₀ y) * (α * (v₁ y + v₀ y) - modeCross κ v₀ v₁ grad₀ grad₁ y) ∂cellMeasure := by
  let f₀ := modeSource α β q₀
  let f₁ := modeSource α β q₁
  let cross := modeCross κ v₀ v₁ grad₀ grad₁
  let u := (fun y => f₁ y * v₁ y) - (fun y => f₀ y * v₁ y)
  let v := (fun y => f₁ y * v₀ y) - (fun y => f₀ y * v₀ y)
  let w := (fun y => q₁ y * cross y) - (fun y => q₀ y * cross y)
  have he : (fun y => (q₁ y - q₀ y) * (α * (v₁ y + v₀ y) - cross y)) =
      u + v - w := by
    funext y
    simp only [u, v, w, f₀, f₁, modeSource, Pi.add_apply, Pi.sub_apply]
    ring
  rw [he]
  have hu := (hf q₁ v₁ (.inr rfl) (.inr rfl)).sub (hf q₀ v₁ (.inl rfl) (.inr rfl))
  have hv := (hf q₁ v₀ (.inr rfl) (.inl rfl)).sub (hf q₀ v₀ (.inl rfl) (.inl rfl))
  rw [integral_sub' (hu.add hv) (hform₁.sub hform₀), integral_add' hu hv]
  unfold modeEnergy
  rw [integral_sub' (hf q₁ v₁ (.inr rfl) (.inr rfl)) (hf q₀ v₁ (.inl rfl) (.inr rfl)),
    integral_sub' (hf q₁ v₀ (.inr rfl) (.inl rfl)) (hf q₀ v₀ (.inl rfl) (.inl rfl)),
    integral_sub' hform₁ hform₀]
  change _ = ((∫ y, f₁ y * v₁ y ∂cellMeasure) - (∫ y, f₀ y * v₁ y ∂cellMeasure)) +
      ((∫ y, f₁ y * v₀ y ∂cellMeasure) - (∫ y, f₀ y * v₀ y ∂cellMeasure)) -
      ((∫ y, q₁ y * cross y ∂cellMeasure) - (∫ y, q₀ y * cross y ∂cellMeasure))
  change (∫ y, f₀ y * v₁ y ∂cellMeasure) = _ at hcross₀
  change (∫ y, f₁ y * v₀ y ∂cellMeasure) = _ at hcross₁
  rw [hcross₀, hcross₁]
  ring

private theorem abs_sub_triangle (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le a 0 b

/-- Once the ODE value and flux bounds hold, the cross-tested integrand has
the explicit factor 51. The estimate uses the actual conductivity difference. -/
public theorem modeCross_envelope (α κ G v₀ v₁ grad₀ grad₁ : ℝ)
    (hκ : 0 < κ) (hG : 0 ≤ G) (hα : |α| ≤ G / 2)
    (hv₀ : |v₀| ≤ G / κ^2) (hv₁ : |v₁| ≤ G / κ^2)
    (hg₀ : |grad₀| ≤ 7 * G / κ) (hg₁ : |grad₁| ≤ 7 * G / κ) :
    |α * (v₁ + v₀) - (grad₁ * grad₀ + κ^2 * v₁ * v₀)| ≤ 51 * G^2 / κ^2 := by
  have hv : |v₁ + v₀| ≤ 2 * (G / κ^2) := by
    have h := (abs_add_le v₁ v₀).trans (add_le_add hv₁ hv₀)
    linarith only [h]
  have h₁ : |α * (v₁ + v₀)| ≤ (G / 2) * (2 * (G / κ^2)) := by
    rw [abs_mul]
    exact mul_le_mul hα hv (abs_nonneg _) (by positivity)
  have h₂ : |grad₁ * grad₀| ≤ (7 * G / κ) * (7 * G / κ) := by
    rw [abs_mul]
    exact mul_le_mul hg₁ hg₀ (abs_nonneg _) (by positivity)
  have h₃ : |κ^2 * v₁ * v₀| ≤ κ^2 * ((G / κ^2) * (G / κ^2)) := by
    rw [mul_assoc, abs_mul, abs_of_nonneg (sq_nonneg κ), abs_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hv₁ hv₀ (abs_nonneg _) (by positivity)) (sq_nonneg κ)
  refine (abs_sub_triangle _ _).trans ((add_le_add h₁ ((abs_add_le _ _).trans (add_le_add h₂ h₃))).trans ?_)
  apply le_of_eq
  field_simp [hκ.ne']
  ring

/-- Integrating the actual cross-tested coefficient difference gives a
certified modal energy envelope, linear in the mass of the exchanged strips. -/
public theorem modeEnergy_envelope (α β κ G mass : ℝ) (q₀ q₁ v₀ v₁ grad₀ grad₁ : ℝ → ℝ)
    (hκ : 0 < κ) (hG : 0 ≤ G) (hα : |α| ≤ G / 2)
    (hq : Integrable (fun y => |q₁ y - q₀ y|) cellMeasure)
    (hmass : (∫ y, |q₁ y - q₀ y| ∂cellMeasure) ≤ mass)
    (hval : ∀ y, |v₀ y| ≤ G / κ^2 ∧ |v₁ y| ≤ G / κ^2)
    (hgrad : ∀ y, |grad₀ y| ≤ 7 * G / κ ∧ |grad₁ y| ≤ 7 * G / κ)
    (hf : ∀ (q v : ℝ → ℝ), (q = q₀ ∨ q = q₁) → (v = v₀ ∨ v = v₁) →
      Integrable (fun y => modeSource α β q y * v y) cellMeasure)
    (hform₀ : Integrable (fun y => q₀ y * modeCross κ v₀ v₁ grad₀ grad₁ y) cellMeasure)
    (hform₁ : Integrable (fun y => q₁ y * modeCross κ v₀ v₁ grad₀ grad₁ y) cellMeasure)
    (hcross₀ : (∫ y, modeSource α β q₀ y * v₁ y ∂cellMeasure) =
      ∫ y, q₀ y * modeCross κ v₀ v₁ grad₀ grad₁ y ∂cellMeasure)
    (hcross₁ : (∫ y, modeSource α β q₁ y * v₀ y ∂cellMeasure) =
      ∫ y, q₁ y * modeCross κ v₀ v₁ grad₀ grad₁ y ∂cellMeasure) :
    |modeEnergy α β q₁ v₁ - modeEnergy α β q₀ v₀| ≤ mass * (51 * G^2 / κ^2) := by
  rw [modeEnergy_cross_identity α β κ q₀ q₁ v₀ v₁ grad₀ grad₁ hf hform₀ hform₁ hcross₀ hcross₁]
  let integrand := fun y => (q₁ y - q₀ y) *
    (α * (v₁ y + v₀ y) - modeCross κ v₀ v₁ grad₀ grad₁ y)
  have majorant (y : ℝ) : |integrand y| ≤ |q₁ y - q₀ y| * (51 * G^2 / κ^2) := by
    unfold integrand
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left
      (modeCross_envelope α κ G (v₀ y) (v₁ y) (grad₀ y) (grad₁ y)
        hκ hG hα (hval y).1 (hval y).2 (hgrad y).1 (hgrad y).2) (abs_nonneg _)
  calc
    _ ≤ ∫ y, |integrand y| ∂cellMeasure := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := cellMeasure) integrand
    _ ≤ ∫ y, |q₁ y - q₀ y| * (51 * G^2 / κ^2) ∂cellMeasure :=
      integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (hq.mul_const _) (ae_of_all _ majorant)
    _ = (∫ y, |q₁ y - q₀ y| ∂cellMeasure) * (51 * G^2 / κ^2) := integral_mul_const _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right hmass (by positivity)

/-- Convert the actual cross-test majorant to a summable quartic modal bound. -/
public theorem modal_quartic_from_cross (j : ℕ) (κ δ h G dif : ℝ)
    (hj : 0 < j) (hκ : 6 * (j : ℝ) ≤ κ) (hh : 0 ≤ h)
    (hG : 0 ≤ G) (hsource : G ≤ 76 * δ / κ)
    (hcross : |dif| ≤ (4 * h) * (51 * G^2 / κ^2)) :
    |dif| ≤ 912 * h * δ^2 / (j : ℝ)^4 := by
  have hjr : 0 < (j : ℝ) := Nat.cast_pos.mpr hj
  have hκp : 0 < κ := lt_of_lt_of_le (by positivity) hκ
  have hs : G^2 ≤ (76 * δ / κ)^2 := pow_le_pow_left₀ hG hsource 2
  have hnum : (204 : ℝ) * (76 * δ)^2 * h ≤ 912 * h * δ^2 * 6^4 := by
    nlinarith only [mul_nonneg hh (sq_nonneg δ)]
  have hden : (6 * (j : ℝ))^4 ≤ κ^4 := pow_le_pow_left₀ (by positivity) hκ 4
  calc
    _ ≤ (4 * h) * (51 * (76 * δ / κ)^2 / κ^2) := hcross.trans
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hs (by norm_num)) (sq_nonneg κ)) (by positivity))
    _ = 204 * (76 * δ)^2 * h / κ^4 := by ring
    _ ≤ 204 * (76 * δ)^2 * h / (6 * (j : ℝ))^4 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    _ ≤ (912 * h * δ^2 * 6^4) / (6 * (j : ℝ))^4 :=
      div_le_div_of_nonneg_right hnum (by positivity)
    _ = _ := by ring

end QuantumAlgorithmResearch.BlochDispersionQuantumPhaseCertification
