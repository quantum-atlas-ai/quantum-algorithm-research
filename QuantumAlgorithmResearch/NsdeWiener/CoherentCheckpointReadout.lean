module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import QuantumAlgorithmResearch.NsdeWiener.EncodedCarlemanReadout

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!

# Ratio recovery from selected checkpoint amplitudes

The selected constant coordinate certifies a ratio chart for the
physical vector. The coordinate quotient removes a common phase and
has a uniform error bound in the selected-state tolerance.
-/

namespace QuantumAlgorithmResearch.NsdeWiener

/-- The selected constant coordinate of the scaled local Carleman lift
has a uniform positive lower bound throughout the local damping budget. -/
public theorem encoded_lift_reference_amplitude_lower
    (q shift : ℝ) (N : ℕ) (hq : 0 ≤ q) (hhalf : q ≤ 1 / 2) (hshift : shift ≤ 1 / 4) :
    (1 / 2 : ℝ) ≤ Real.exp (-shift) / Real.sqrt (encodedLiftNormSq q N) := by
  have hB := encoded_lift_norm_sq_bounds q N hq hhalf
  have hBpos : 0 < encodedLiftNormSq q N := lt_of_lt_of_le zero_lt_one hB.1
  have hRoot : Real.sqrt (encodedLiftNormSq q N) ≤ 3 / 2 := by
    calc
      _ ≤ Real.sqrt ((3 / 2 : ℝ) ^ 2) := Real.sqrt_le_sqrt (hB.2.trans (by norm_num))
      _ = _ := Real.sqrt_sq (by norm_num)
  have hExp := Real.add_one_le_exp (-shift)
  apply (le_div_iff₀ (Real.sqrt_pos.2 hBpos)).2
  linarith only [hRoot, hExp, hshift]

/-- Dividing the signal arm by the constant arm cancels any nonzero
common complex scalar, in particular a unit global phase. -/
public theorem checkpoint_ratio_cancel_common_phase
    {E : Type*} [AddCommGroup E] [Module ℂ E]
    (phase a : ℂ) (b : E) (hphase : phase ≠ 0) :
    (phase * a)⁻¹ • (phase • b) = a⁻¹ • b := by
  rw [smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hphase, mul_one]

/-- A constant arm of magnitude at least one half permits stable
Euclidean checkpoint reconstruction from signed complex amplitudes.
Both arm errors are bounded by the same selected-state tolerance. -/
public theorem checkpoint_ratio_error_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (a aNew : ℂ) (b bNew : E) (e : ℝ)
    (ha : (1 / 2 : ℝ) ≤ ‖a‖) (hb : ‖b‖ ≤ 1) (he : e ≤ 1 / 4)
    (hda : ‖aNew - a‖ ≤ e) (hdb : ‖bNew - b‖ ≤ e) :
    ‖aNew⁻¹ • bNew - a⁻¹ • b‖ ≤ 12 * e := by
  have he0 : 0 ≤ e := (norm_nonneg _).trans hda
  have hnear : ‖a‖ ≤ ‖aNew‖ + e := by
    calc
      _ = ‖aNew - (aNew - a)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖aNew‖ + ‖aNew - a‖ := norm_sub_le _ _
      _ ≤ _ := add_le_add le_rfl hda
  have hNew : (1 / 4 : ℝ) ≤ ‖aNew‖ := by linarith only [ha, he, hnear]
  have hOldPos : 0 < ‖a‖ := lt_of_lt_of_le (by norm_num) ha
  have hNewPos : 0 < ‖aNew‖ := lt_of_lt_of_le (by norm_num) hNew
  have hOldInv : ‖a⁻¹‖ ≤ 2 := by
    rw [norm_inv, ← one_div]
    calc
      1 / ‖a‖ ≤ 1 / (1 / 2 : ℝ) := one_div_le_one_div_of_le (by norm_num) ha
      _ = _ := by norm_num
  have hNewInv : ‖aNew⁻¹‖ ≤ 4 := by
    rw [norm_inv, ← one_div]
    calc
      1 / ‖aNew‖ ≤ 1 / (1 / 4 : ℝ) := one_div_le_one_div_of_le (by norm_num) hNew
      _ = _ := by norm_num
  have hRev : ‖a - aNew‖ ≤ e := by simpa only [norm_sub_rev] using hda
  have hInv : ‖aNew⁻¹ - a⁻¹‖ ≤ 8 * e := by
    calc
      _ = ‖aNew⁻¹‖ * ‖a - aNew‖ * ‖a⁻¹‖ := by
        rw [inv_sub_inv' (norm_pos_iff.mp hNewPos) (norm_pos_iff.mp hOldPos),
          Complex.norm_mul, Complex.norm_mul]
      _ ≤ (4 * e) * ‖a⁻¹‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        exact (mul_le_mul_of_nonneg_right hNewInv (norm_nonneg (a - aNew))).trans
          (mul_le_mul_of_nonneg_left hRev (by norm_num))
      _ ≤ (4 * e) * 2 :=
        mul_le_mul_of_nonneg_left hOldInv (mul_nonneg (by norm_num) he0)
      _ = _ := by ring
  have hsplit : aNew⁻¹ • bNew - a⁻¹ • b =
      aNew⁻¹ • (bNew - b) + (aNew⁻¹ - a⁻¹) • b := by
    rw [smul_sub, sub_smul]
    abel
  calc
    _ ≤ ‖aNew⁻¹‖ * ‖bNew - b‖ + ‖aNew⁻¹ - a⁻¹‖ * ‖b‖ := by
      rw [hsplit, ← norm_smul, ← norm_smul]
      exact norm_add_le _ _
    _ ≤ 4 * e + 8 * e * 1 :=
      add_le_add (mul_le_mul hNewInv hdb (norm_nonneg _) (by norm_num))
        (mul_le_mul hInv hb (norm_nonneg _) (mul_nonneg (by norm_num) he0))
    _ = _ := by ring

end QuantumAlgorithmResearch.NsdeWiener
