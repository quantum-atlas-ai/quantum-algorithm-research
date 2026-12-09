module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.StrictGramDyadicGrid

@[expose] public section

set_option backward.isDefEq.respectTransparency false
/-! The selected integer grid controls the original logarithm, not a surrogate
with the enlarged mass used solely to derive the real sampling majorant. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

private theorem error_mass_mono (d k : ℕ) (M V δ : ℝ)
    (hd : 0 < d) (hM : 0 < M) (hV : 0 < V) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hMV : M ≤ V) :
    gramCauchyFFTErrorBound d M δ k ≤ gramCauchyFFTErrorBound d V δ k := by
  have hr := (gram_cauchy_annulus_radius_certificate d δ hd hδ hδ1).1
  have hden : 0 ≤ (gramCauchyAnnulusRadius d δ - 1) *
      gramCauchyAnnulusRadius d δ ^ (2 ^ k / 2) := by positivity
  have hratio : 2 / (δ / M) ≤ 2 / (δ / V) := by
    have hleft : 2 / (δ / M) = 2 * M / δ := by field_simp
    have hright : 2 / (δ / V) = 2 * V / δ := by field_simp
    rw [hleft, hright]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hMV (by norm_num)) hδ.le
  unfold gramCauchyFFTErrorBound
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add (Real.log_le_log (by positivity) hratio)
      (le_refl (Real.pi / 2))) (by norm_num)) hden

/-- G482: domination of the actual-log budget at the fixed Nat grid. -/
theorem strict_gram_dyadic_grid_budget : ∀ (d u t : ℕ) (p : Fin (d + 1) → ℂ), 0 < d →
  (∀ z : ℂ, ‖z‖ = 1 → ‖(generalFloorInput p).eval z‖ ≤ 1) →
  let M := generalFloorScale p
  let δ := 1 / (2 : ℝ) ^ (u + 1)
  let ε := 1 / (2 : ℝ) ^ t
  let k := strictGramDyadicGrid d u t
  gramCauchyFFTSampleBound d (M / ε) δ ≤ ((2 ^ k : ℕ) : ℝ) ∧
  strictGramFFTErrorBound d M δ k ≤ ε / (2 * M) := by
  intro d u t p hd hP
  let δ := 1 / (2 : ℝ) ^ (u + 1)
  let ε := 1 / (2 : ℝ) ^ t
  let M := generalFloorScale p
  let V := M / ε
  let k := strictGramDyadicGrid d u t
  have hmajor : gramCauchyFFTSampleBound d V δ ≤ ((2 ^ k : ℕ) : ℝ) :=
    strict_grid_majorant d u t p hP
  have hM2 : 2 ≤ M := general_floor_scale_two_le p
  have hM : 0 < M := by linarith
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hε1 : ε ≤ 1 := by
    exact (div_le_one (by positivity : 0 < (2 : ℝ)^t)).mpr (one_le_pow₀ (by norm_num))
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hδ1 : δ < 1 := by
    apply (div_lt_one (by positivity : 0 < (2 : ℝ)^(u+1))).mpr
    exact one_lt_pow₀ (by norm_num) (by omega)
  have hMV : M ≤ V := (le_div_iff₀ hε).mpr (mul_le_of_le_one_right hM.le hε1)
  have hV2 : 2 ≤ V := hM2.trans hMV
  have hV : 0 < V := by linarith
  obtain ⟨k0, _hk0, _hfit0, _hceil0, hbudget0, hN0⟩ :=
    gram_cauchy_fft_dyadic_grid_certificate d V δ hd hV2 hδ hδ1
  have hcover : 2 ^ k0 ≤ 2 ^ k := by exact_mod_cast hN0.trans hmajor
  let r := gramCauchyAnnulusRadius d δ
  have hr : 1 < r := (gram_cauchy_annulus_radius_certificate d δ hd hδ hδ1.le).1
  have hpow : r ^ (2 ^ k0 / 2) ≤ r ^ (2 ^ k / 2) :=
    pow_le_pow_right₀ hr.le (Nat.div_le_div_right hcover)
  have hden : (r - 1) * r ^ (2 ^ k0 / 2) ≤ (r - 1) * r ^ (2 ^ k / 2) :=
    mul_le_mul_of_nonneg_left hpow (by linarith)
  have hden0 : 0 < (r - 1) * r ^ (2 ^ k0 / 2) := by positivity
  have hα : 0 < δ / V := div_pos hδ hV
  have hα1 : δ / V ≤ 1 := (div_le_one hV).mpr (by linarith)
  have htwo : 1 ≤ 2 / (δ / V) := (le_div_iff₀ hα).mpr (by linarith)
  have hnum : 0 ≤ 4 * (Real.log (2 / (δ / V)) + Real.pi / 2) := by
    positivity [Real.log_nonneg htwo]
  have he : gramCauchyFFTErrorBound d V δ k ≤ gramCauchyFFTErrorBound d V δ k0 :=
    div_le_div_of_nonneg_left hnum hden0 hden
  have hmono := error_mass_mono d k M V δ hd hM hV hδ hδ1.le hMV
  have htarget : δ / (128 * V * (d + 1 : ℕ)) ≤ ε / (2 * M) := by
    have hD : (1 : ℝ) ≤ (d + 1 : ℕ) := by exact_mod_cast (show 1 ≤ d + 1 by omega)
    have hden : 0 < 128 * V * (d + 1 : ℕ) := by positivity
    apply (div_le_div_iff₀ hden (by positivity : 0 < 2 * M)).mpr
    dsimp only [V]
    field_simp
    nlinarith only [hδ1, hD]
  exact ⟨hmajor, hmono.trans (he.trans (hbudget0.trans htarget))⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
