module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GramSharpAnnulusModel
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GramCauchyAnnulus

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial
open scoped BigOperators

/-- R80/G465: explicit all-small-eta radial parameter. -/
theorem gram_sharp_parameter_certificate :
    ∀ η : ℝ, 0 < η → η ≤ 1 / 8 →
  0 < gramSharpStep η ∧ gramSharpStep η ≤ 1 ∧
    (gramSharpStep η) ^ 2 = 4 * η * (1 + gramSharpStep η) := by
  intro η hη hη1
  have hs := Real.sqrt_nonneg (η + η ^ 2)
  have he := Real.sq_sqrt (by positivity : 0 ≤ η + η ^ 2)
  have hp : 0 < gramSharpStep η := by unfold gramSharpStep; nlinarith
  have hEq : (gramSharpStep η) ^ 2 = 4 * η * (1 + gramSharpStep η) := by unfold gramSharpStep; nlinarith only [he]
  have hm := mul_le_mul_of_nonneg_right hη1 (by linarith : 0 ≤ 4 * (1 + gramSharpStep η))
  have hu : gramSharpStep η ≤ 1 := by
    by_contra hn
    have hgt : 1 < gramSharpStep η := lt_of_not_ge hn
    have hh := mul_pos (sub_pos.mpr hgt) (by linarith : 0 < gramSharpStep η + 1 / 2)
    nlinarith only [hm, hEq, hh]
  exact ⟨hp, hu, hEq⟩

private theorem sharp_log_bounds (h : ℝ) (hp : 0 < h) (hu : h ≤ 1) :
    h / 2 ≤ Real.log (1 + h) ∧ Real.log (1 + h) ≤ h := by
  have hq : 0 < 1 + h := by linarith
  have hl := Real.one_sub_inv_le_log_of_pos hq
  have he : 1 - (1 + h)⁻¹ = h / (1 + h) := by field_simp; ring
  rw [he] at hl
  have hc : h / 2 ≤ h / (1 + h) := div_le_div_of_nonneg_left hp.le hq (by linarith)
  exact ⟨hc.trans hl, (Real.log_le_sub_one_of_pos hq).trans_eq (by ring)⟩

/-- R80/G467: the actual zero radius has the sqrt(eta)/degree scale. -/
theorem gram_sharp_width_bounds :
    ∀ (d : ℕ) (η : ℝ), 0 < d → 0 < η → η ≤ 1 / 8 →
  Real.sqrt η / d ≤ gramSharpWidth d η ∧
    gramSharpWidth d η ≤ 4 * Real.sqrt η / d := by
  intro d η _hd hη hη1
  obtain ⟨hp, hu, he⟩ := gram_sharp_parameter_certificate η hη hη1
  have hs := Real.sqrt_nonneg η
  have hs2 := Real.sq_sqrt hη.le
  have hprod : 0 ≤ η * gramSharpStep η := mul_nonneg hη.le hp.le
  have hlowSq : (2 * Real.sqrt η) ^ 2 ≤ (gramSharpStep η) ^ 2 := by nlinarith only [he, hs2, hprod]
  have hlow : 2 * Real.sqrt η ≤ gramSharpStep η := (sq_le_sq₀ (by positivity) hp.le).mp hlowSq
  have hm := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 4 * η)
  have huppSq : (gramSharpStep η) ^ 2 ≤ (4 * Real.sqrt η) ^ 2 := by nlinarith only [he, hs2, hm, hη]
  have hupp : gramSharpStep η ≤ 4 * Real.sqrt η := (sq_le_sq₀ hp.le (by positivity)).mp huppSq
  obtain ⟨hl, hh⟩ := sharp_log_bounds (gramSharpStep η) hp hu
  have hdl : Real.sqrt η ≤ Real.log (1 + gramSharpStep η) := by linarith
  have hdu : Real.log (1 + gramSharpStep η) ≤ 4 * Real.sqrt η := hh.trans hupp
  have hd0 : 0 ≤ (d : ℝ) := by positivity
  exact ⟨div_le_div_of_nonneg_right hdl hd0, div_le_div_of_nonneg_right hdu hd0⟩


end QuantumAlgorithmResearch.QSPZeroMarginDeflation
