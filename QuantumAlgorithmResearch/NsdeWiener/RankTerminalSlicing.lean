module

public import QuantumAlgorithmResearch.NsdeWiener.StrongOutputSlicing

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!

# Diameter of a terminal slice with several noise directions

The drift estimates from a short terminal window turn a lower bound on
the noise map into a diameter bound in the space of all free innovations.
-/

namespace QuantumAlgorithmResearch.NsdeWiener

/-- If the leading terminal noise displacement dominates the innovation
distance and the drift satisfies the window bounds, two endpoints in a
common norm ball bound the innovation distance by its radius divided
by the terminal gain and the lower bound for the noise map. -/
public theorem capped_terminal_rank_slice_width
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    (x y b : E) (z z' : F) (gain sigma q M u : ℝ)
    (hgain : 0 < gain) (hsigma : 0 < sigma) (hq : q ≤ 1 / 3) (hM : 0 ≤ M)
    (hnoise : sigma * ‖z' - z‖ ≤ ‖b‖)
    (hsup : M ≤ gain * ‖b‖ + q * M)
    (hend : ‖y - x - gain • b‖ ≤ q * M)
    (hx : ‖x‖ ≤ u) (hy : ‖y‖ ≤ u) :
    ‖z' - z‖ ≤ 4 * u / (gain * sigma) := by
  have hraw : ‖b‖ ≤ 4 * u / gain := by
    by_cases hzero : ‖b‖ = 0
    · rw [hzero]
      exact div_nonneg (mul_nonneg (by norm_num) ((norm_nonneg x).trans hx)) hgain.le
    · have hpos : 0 < ‖b‖ := lt_of_le_of_ne (norm_nonneg b) (Ne.symm hzero)
      let e : E := ‖b‖⁻¹ • b
      have he : ‖e‖ = 1 := by
        dsimp only [e]
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hpos.le),
          inv_mul_cancel₀ hzero]
      have hscale : (gain * ‖b‖) • e = gain • b := by
        dsimp only [e]
        rw [smul_smul, mul_assoc, mul_inv_cancel₀ hzero, mul_one]
      have hsup' : M ≤ gain * (‖b‖ - 0) + q * M := by simpa only [sub_zero] using hsup
      have hend' : ‖y - x - (gain * (‖b‖ - 0)) • e‖ ≤ q * M := by
        simpa only [sub_zero, hscale] using hend
      simpa only [sub_zero] using
        capped_terminal_slice_width e x y gain 0 ‖b‖ q M u he hgain (norm_nonneg b)
          hq hM hsup' hend' hx hy
  apply (le_div_iff₀ (mul_pos hgain hsigma)).2
  calc
    ‖z' - z‖ * (gain * sigma) = gain * (sigma * ‖z' - z‖) := by ring
    _ ≤ gain * ‖b‖ := mul_le_mul_of_nonneg_left hnoise hgain.le
    _ ≤ 4 * u := by
      simpa only [mul_comm gain ‖b‖] using (le_div_iff₀ hgain).1 hraw

end QuantumAlgorithmResearch.NsdeWiener
