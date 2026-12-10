module

public import Qatlib.Foundations.CbmdAnalysis.Residue.TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

import Mathlib.Tactic.Ring

/-!

# Integration against a projected noise-curvature transfer
-/

namespace QuantumAlgorithmResearch.NsdeWiener

open MeasureTheory Set

/-- A transfer that vanishes at the terminal time controls the integral
against a centered absolutely continuous path by its displacement bound.
The estimate involves no bound on the path derivative, so it also applies
to finite polygonal Wiener paths with steep individual cells. -/
public theorem projected_curvature_integral_le
    (h L D : ℝ) (f f' w w' : ℝ → ℝ)
    (hh : 0 ≤ h) (hL : 0 ≤ L)
    (hf : AbsolutelyContinuousOnInterval f 0 h)
    (hw : AbsolutelyContinuousOnInterval w 0 h)
    (hdf : ∀ᵐ s, s ∈ uIoc 0 h → HasDerivAt f (f' s) s)
    (hdw : ∀ᵐ s, s ∈ uIoc 0 h → HasDerivAt w (w' s) s)
    (hf₀ : f 0 = 0) (hDf : ∀ s ∈ Icc 0 h, |f' s| ≤ L)
    (hW : ∀ s ∈ Icc 0 h, |w s| ≤ D) :
    |∫ s in 0..h, f s * w' s| ≤ 2 * L * D * h := by
  have hDh : |w h| ≤ D := hW h ⟨hh, le_rfl⟩
  have hfi :=
    Qatlib.Foundations.CbmdAnalysis.Residue.AbsolutelyContinuousOnInterval.intervalIntegrable_of_ae_hasDerivAt
      hf hdf
  have hFTC :=
    Qatlib.Foundations.CbmdAnalysis.Residue.AbsolutelyContinuousOnInterval.integral_eq_sub_of_ae_hasDerivAt
      hf hdf
  rw [hf₀, sub_zero] at hFTC
  have hEnd : |f h| ≤ L * h := by
    rw [← hFTC]
    calc
      _ ≤ ∫ s in 0..h, |f' s| := intervalIntegral.abs_integral_le_integral_abs hh
      _ ≤ ∫ _ in 0..h, L :=
        intervalIntegral.integral_mono_on hh hfi.abs intervalIntegrable_const hDf
      _ = _ := by
        simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] using mul_comm h L
  have hProduct : IntervalIntegrable (fun s => f' s * w s) volume 0 h :=
    hfi.mul_continuousOn hw.continuousOn
  have hIntegral : |∫ s in 0..h, f' s * w s| ≤ L * D * h := by
    calc
      _ ≤ ∫ s in 0..h, |f' s * w s| := intervalIntegral.abs_integral_le_integral_abs hh
      _ ≤ ∫ _ in 0..h, L * D := by
        apply intervalIntegral.integral_mono_on hh hProduct.abs intervalIntegrable_const
        intro s hs
        rw [abs_mul]
        exact mul_le_mul (hDf s hs) (hW s hs) (abs_nonneg _) hL
      _ = _ := by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        exact mul_comm h (L * D)
  have hEndpoint : |f h * w h| ≤ L * h * D := by
    rw [abs_mul]
    exact mul_le_mul hEnd hDh (abs_nonneg _) (mul_nonneg hL hh)
  have hParts :=
    Qatlib.Foundations.CbmdAnalysis.Residue.AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt
      hf hw hdf hdw
  rw [hParts, hf₀, zero_mul, sub_zero]
  calc
    _ ≤ |f h * w h| + |∫ s in 0..h, f' s * w s| := by
      simpa only [sub_eq_add_neg, abs_neg] using
        abs_add_le (f h * w h) (-(∫ s in 0..h, f' s * w s))
    _ ≤ L * h * D + L * D * h := add_le_add hEndpoint hIntegral
    _ = _ := by ring

end QuantumAlgorithmResearch.NsdeWiener
