module

public import QuantumAlgorithmResearch.NsdeWiener.CoherentCheckpointReadout

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Strict consumer for phase-gauged coherent checkpoint readout
-/

public section

namespace QuantumAlgorithmResearchTests.NsdeWienerCoherentCheckpointReadoutRegression

open QuantumAlgorithmResearch.NsdeWiener

/-- The actual constant-amplitude lower bound for the scaled Carleman
lift makes reconstruction robust to a common phase and a joint
amplitude-estimation error, at the physical scale. -/
theorem phase_gauged_carleman_checkpoint_error
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (read : E → F) (hRead : ∀ u v, ‖read u - read v‖ ≤ ‖u - v‖)
    (q shift scale e : ℝ) (N : ℕ) (hq : 0 ≤ q) (hhalf : q ≤ 1 / 2)
    (hshift : shift ≤ 1 / 4) (hscale : 0 ≤ scale) (he : e ≤ 1 / 4)
    (phase a aNew : ℂ) (b bNew : E) (physical : F)
    (hphase : ‖phase‖ = 1)
    (ha : a = (↑(Real.exp (-shift) / Real.sqrt (encodedLiftNormSq q N)) : ℂ))
    (hb : ‖b‖ ≤ 1)
    (hda : ‖aNew - phase * a‖ ≤ e) (hdb : ‖bNew - phase • b‖ ≤ e)
    (hPhysical : scale • read (a⁻¹ • b) = physical) :
    ‖scale • read (aNew⁻¹ • bNew) - physical‖ ≤ 12 * scale * e := by
  have hAnchor := encoded_lift_reference_amplitude_lower q shift N hq hhalf hshift
  have hAnchor0 : 0 ≤ Real.exp (-shift) / Real.sqrt (encodedLiftNormSq q N) :=
    le_trans (by norm_num) hAnchor
  have hNormA : (1 / 2 : ℝ) ≤ ‖a‖ := by
    rw [ha, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hAnchor0]
    exact hAnchor
  have hphase_ne : phase ≠ 0 := by
    intro h
    rw [h, norm_zero] at hphase
    norm_num at hphase
  have hPhaseA : (1 / 2 : ℝ) ≤ ‖phase * a‖ := by
    simpa only [Complex.norm_mul, hphase, one_mul] using hNormA
  have hPhaseB : ‖phase • b‖ ≤ 1 := by
    simpa only [norm_smul, hphase, one_mul] using hb
  have hRatio := checkpoint_ratio_error_le (phase * a) aNew (phase • b) bNew e
    hPhaseA hPhaseB he hda hdb
  rw [checkpoint_ratio_cancel_common_phase phase a b hphase_ne] at hRatio
  rw [← hPhysical, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hscale]
  calc
    _ ≤ scale * ‖aNew⁻¹ • bNew - a⁻¹ • b‖ :=
      mul_le_mul_of_nonneg_left (hRead _ _) hscale
    _ ≤ scale * (12 * e) := mul_le_mul_of_nonneg_left hRatio hscale
    _ = _ := by ring

end QuantumAlgorithmResearchTests.NsdeWienerCoherentCheckpointReadoutRegression
