import QuantumAlgorithmResearch.LCHSCommutatorScaling.CoefficientGeneration
import QuantumAlgorithmResearch.LCHSCommutatorScaling.Frequency
import QuantumAlgorithmResearch.LCHSCommutatorScaling.PhaseSchedule
import Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.MonteCarloMean.PayoffRotation

/-! Automatic finite rational coefficient generation from physical input and
the final requested error. All precision guards are discharged here. -/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling
open QuantumAlgorithmResearch.DenseHistory

/-- G24: every precision and intermediate coefficient is actually computed. -/
theorem rational_generated_coefficient_error (a ω t ε : ℚ)
    (ha : 0 < a) (haω : a < ω) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    let ν := Real.sqrt ((ω : ℝ) ^ 2 - (a : ℝ) ^ 2)
    let R : ℝ := rationalFamilyRadius a ω
    let c := rationalGeneratedCoefficients a ω t ε
    1 ≤ R ∧ 1 + (|(ω : ℝ)| + |(a : ℝ)|) / ν ≤ R ∧
    rationalRescaledCoefficientError (a : ℝ) (ω : ℝ)
      (Real.cos (ν * (t : ℝ))) (Real.sin (ν * (t : ℝ)) / ν)
      c.1 c.2.1 c.2.2 ≤ (ε : ℝ) / (8 * R) := by
  let L := rationalFrequencyLower a ω
  let R := rationalFamilyRadius a ω
  let F := rationalFrequencySensitivity a ω t
  let ν := Real.sqrt ((ω : ℝ) ^ 2 - (a : ℝ) ^ 2)
  let k := rationalCoefficientFrequencyBits a ω t ε
  let u := rationalCoefficientFrequency a ω t ε
  let h := rationalPrecisionBits (16 * R ^ 2 / ε)
  let s := rationalCoefficientPhaseScale a ω t ε
  let z := rationalGeneratedPhase a ω t ε
  obtain ⟨_, _, hL, hν, _, hLν, hupper, _⟩ :=
    rational_frequency_actual_bounds_and_precision a ω ha haω
  have hω : 0 < ω := ha.trans haω
  have hR1 : 1 ≤ R := by
    change 1 ≤ 1 + (|ω| + |a|) / L
    have : 0 ≤ (|ω| + |a|) / L := by positivity
    linarith
  have hR : 0 < R := lt_of_lt_of_le (by norm_num) hR1
  have hF : 0 < F := by
    change 0 < |t| + (|ω| + |a|) * (|t| / L + 1 / L ^ 2)
    have hw : 0 < |ω| := abs_pos.mpr hω.ne'
    positivity
  have hLR : 0 < (L : ℝ) := by exact_mod_cast hL
  have hRR : 0 < (R : ℝ) := by exact_mod_cast hR
  have hFR : 0 < (F : ℝ) := by exact_mod_cast hF
  have hRcast : (R : ℝ) = 1 + (|(ω : ℝ)| + |(a : ℝ)|) / (L : ℝ) := by
    simp only [R, rationalFamilyRadius, Rat.cast_add, Rat.cast_one, Rat.cast_div,
      Rat.cast_abs]
    rfl
  have hFcast : (F : ℝ) = |(t : ℝ)| + (|(ω : ℝ)| + |(a : ℝ)|) *
      (|(t : ℝ)| / (L : ℝ) + 1 / (L : ℝ) ^ 2) := by
    simp only [F, rationalFrequencySensitivity, Rat.cast_add, Rat.cast_abs,
      Rat.cast_mul, Rat.cast_div, Rat.cast_one, Rat.cast_pow]
    rfl
  have hD : 1 + (|(ω : ℝ)| + |(a : ℝ)|) / ν ≤ (R : ℝ) := by
    rw [hRcast]
    exact add_le_add_right (div_le_div_of_nonneg_left
      (add_nonneg (abs_nonneg _) (abs_nonneg _)) hLR hLν) 1
  have hscaleν : 16 * ω * R * F / ε ≤ (2 : ℚ) ^ k :=
    rational_precision_bits_bound _
  have hbudgetν : ω / (2 : ℚ) ^ k ≤ ε / (16 * R * F) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    have hm := (div_le_iff₀ hε).mp hscaleν
    nlinarith
  have hbudgetνR : (ω : ℝ) / (2 : ℝ) ^ k ≤
      (ε : ℝ) / (16 * (R : ℝ) * (F : ℝ)) := by
    have hh := (Rat.cast_le (K := ℝ)).mpr hbudgetν
    push_cast at hh
    exact hh
  have hfreq : |(u : ℝ) - ν| ≤ (ε : ℝ) / (16 * (R : ℝ) * (F : ℝ)) :=
    (hupper k).2.2.trans hbudgetνR
  have hLu : L ≤ u := by
    have hh : (L : ℝ) ≤ (u : ℝ) := hLν.trans (hupper k).1
    exact_mod_cast hh
  have hscaleφ : |u * t| ≤ (2 : ℚ) ^ s / 2 := by
    have hh : 2 * |u * t| ≤ (2 : ℚ) ^ s := rational_precision_bits_bound _
    linarith
  have hbudgetφ : 1 / (2 : ℚ) ^ h ≤ ε / (16 * R ^ 2) := by
    have hh := rational_precision_bits_bound (16 * R ^ 2 / ε)
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    have hm := (div_le_iff₀ hε).mp hh
    nlinarith
  have hbudgetφR : 1 / (2 : ℝ) ^ h ≤ (ε : ℝ) / (16 * (R : ℝ) ^ 2) := by
    have hh := (Rat.cast_le (K := ℝ)).mpr hbudgetφ
    push_cast at hh
    exact hh
  have hphase : ‖gaussianRatComplex z -
      Complex.exp (((u * t : ℚ) : ℂ) * Complex.I)‖ ≤
      (ε : ℝ) / (16 * (R : ℝ) ^ 2) := by
    have hh := (rational_phase_scheduled_error (u * t) s h hscaleφ).trans hbudgetφR
    rw [mul_comm Complex.I] at hh
    exact hh
  have he := rational_rescaled_coefficient_generation a ω t u L ν
    ((ε : ℝ) / (16 * (R : ℝ) * (F : ℝ)))
    ((ε : ℝ) / (16 * (R : ℝ) ^ 2)) z hL hLν hLu hfreq hphase
  rw [← hRcast, ← hFcast] at he
  have heq : (ε : ℝ) / (16 * (R : ℝ) ^ 2) * (R : ℝ) +
      (ε : ℝ) / (16 * (R : ℝ) * (F : ℝ)) * (F : ℝ) =
      (ε : ℝ) / (8 * (R : ℝ)) := by
    field_simp
    ring
  rw [heq] at he
  exact ⟨by exact_mod_cast hR1, hD, he⟩

end QuantumAlgorithmResearch.LCHSCommutatorScaling
