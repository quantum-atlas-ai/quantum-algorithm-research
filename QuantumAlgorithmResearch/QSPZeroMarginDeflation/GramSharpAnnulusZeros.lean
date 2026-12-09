module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GramSharpAnnulusFamily
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.GramSharpAnnulusReal

@[expose] public section

set_option backward.isDefEq.respectTransparency false
/-! Actual finite-profile zeros obstruct uniform zero-free annuli; this is not
an algorithm/sample lower bound or a classification of all singularities. -/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

private theorem sharp_radius_props (d : ℕ) (η : ℝ) (hd : 0 < d) (hη : 0 < η) (hη1 : η ≤ 1 / 8) :
    1 < gramSharpRadius d η ∧ (gramSharpRadius d η) ^ d = 1 + gramSharpStep η := by
  have hp := (gram_sharp_parameter_certificate η hη hη1).1
  have hq : 0 < 1 + gramSharpStep η := by linarith
  have hd0 : 0 < (d : ℝ) := by exact_mod_cast hd
  have hw : 0 < gramSharpWidth d η := div_pos (Real.log_pos (by linarith)) hd0
  refine ⟨Real.one_lt_exp_iff.mpr hw, ?_⟩
  unfold gramSharpRadius gramSharpWidth
  rw [← Real.exp_nat_mul]
  have he : (d : ℝ) * (Real.log (1 + gramSharpStep η) / d) = Real.log (1 + gramSharpStep η) := by field_simp
  rw [he, Real.exp_log hq]

private theorem sharp_real_zero (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1 / 8) :
    ((1 + η) - (1 + (1 + gramSharpStep η)) * (1 + (1 + gramSharpStep η)⁻¹) / 4) / 3 = 0 := by
  obtain ⟨hp, _hu, he⟩ := gram_sharp_parameter_certificate η hη hη1
  have hq : 1 + gramSharpStep η ≠ 0 := by linarith
  field_simp
  nlinarith only [he]

private theorem sharp_radius_zero (d : ℕ) (η : ℝ) (hd : 0 < d) (hη : 0 < η) (hη1 : η ≤ 1 / 8) :
    gramCauchyAnnulusProfile (gramSharpCoefficients d) η (gramSharpRadius d η : ℂ) = 0 := by
  have hr := sharp_radius_props d η hd hη hη1
  have hz : (gramSharpRadius d η : ℂ) ≠ 0 := by exact_mod_cast (show gramSharpRadius d η ≠ 0 by linarith [hr.1])
  have hpow : (gramSharpRadius d η : ℂ) ^ d = ((1 + gramSharpStep η : ℝ) : ℂ) := by exact_mod_cast hr.2
  rw [gram_sharp_profile_formula d η _ hz, inv_pow, hpow]
  exact_mod_cast sharp_real_zero η hη hη1

private theorem sharp_profile_inv (d : ℕ) (η : ℝ) (z : ℂ) (hz : z ≠ 0) :
    gramCauchyAnnulusProfile (gramSharpCoefficients d) η z⁻¹ = gramCauchyAnnulusProfile (gramSharpCoefficients d) η z := by
  rw [gram_sharp_profile_formula d η z⁻¹ (inv_ne_zero hz), gram_sharp_profile_formula d η z hz]
  simp only [inv_inv]
  ring


/-- R80/G466: actual positive reciprocal radial zeros, no queried factor. -/
theorem gram_sharp_reciprocal_zeros :
    ∀ (d : ℕ) (η : ℝ), 0 < d → 0 < η → η ≤ 1 / 8 →
  let r := gramSharpRadius d η
  1 < r ∧ r ^ d = 1 + gramSharpStep η ∧
  gramCauchyAnnulusProfile (gramSharpCoefficients d) η (r : ℂ) = 0 ∧
  gramCauchyAnnulusProfile (gramSharpCoefficients d) η (r : ℂ)⁻¹ = 0 := by
  intro d η hd hη hη1
  have hr := sharp_radius_props d η hd hη hη1
  have hz := sharp_radius_zero d η hd hη hη1
  have hn : (gramSharpRadius d η : ℂ) ≠ 0 := by
    exact_mod_cast (show gramSharpRadius d η ≠ 0 by linarith [hr.1])
  refine ⟨hr.1, hr.2, hz, ?_⟩
  rw [sharp_profile_inv d η _ hn]
  exact hz

/-- R80/G468: real legal saturated input and explicit closed-annulus witness. -/
theorem gram_sharp_annulus_obstruction :
    ∀ (d : ℕ) (η ρ : ℝ), 0 < d → 0 < η → η ≤ 1 / 8 →
  16 * gramCauchyAnnulusWidth d η ≤ ρ →
  let p := gramSharpCoefficients d
  (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput p).eval z‖ ≤ 1) ∧
  (generalFloorInput p).eval 1 = 1 ∧
  (∃ z : ℂ, z ≠ 0 ∧ Real.exp (-ρ) ≤ ‖z‖ ∧ ‖z‖ ≤ Real.exp ρ ∧
    gramCauchyAnnulusProfile p η z = 0) ∧
  ¬ (∀ z : ℂ, Real.exp (-ρ) ≤ ‖z‖ ∧ ‖z‖ ≤ Real.exp ρ →
    gramCauchyAnnulusProfile p η z ≠ 0) := by
  intro d η ρ hd hη hη1 hρ
  let r := gramSharpRadius d η
  have hr := gram_sharp_reciprocal_zeros d η hd hη hη1
  have hw := gram_sharp_width_bounds d η hd hη hη1
  have hd0 : 0 < (d : ℝ) := by exact_mod_cast hd
  have he : 16 * gramCauchyAnnulusWidth d η = 4 * Real.sqrt η / d := by
    unfold gramCauchyAnnulusWidth
    field_simp
    norm_num
  have hwr : gramSharpWidth d η ≤ ρ := (hw.2.trans_eq he.symm).trans hρ
  have hwp : 0 < gramSharpWidth d η := (div_pos (Real.sqrt_pos.mpr hη) hd0).trans_le hw.1
  have hρ0 : 0 ≤ ρ := hwp.le.trans hwr
  have hr0 : 0 < r := by dsimp only [r, gramSharpRadius]; exact Real.exp_pos _
  have hn : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  have hnorm : ‖(r : ℂ)‖ = r := by
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
  have hupper : ‖(r : ℂ)‖ ≤ Real.exp ρ := by
    rw [hnorm]
    exact Real.exp_le_exp.mpr hwr
  have hlower : Real.exp (-ρ) ≤ ‖(r : ℂ)‖ := by
    rw [hnorm]
    calc
      _ ≤ 1 := by simpa only [Real.exp_zero] using (Real.exp_le_exp.mpr (neg_nonpos.mpr hρ0))
      _ ≤ r := hr.1.le
  have hz : gramCauchyAnnulusProfile (gramSharpCoefficients d) η (r : ℂ) = 0 := hr.2.2.1
  refine ⟨(gram_sharp_family_certificate d).2.2.1, (gram_sharp_family_certificate d).2.2.2,
    ⟨(r : ℂ), hn, hlower, hupper, hz⟩, ?_⟩
  intro hfree
  exact (hfree (r : ℂ) ⟨hlower, hupper⟩) hz

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
