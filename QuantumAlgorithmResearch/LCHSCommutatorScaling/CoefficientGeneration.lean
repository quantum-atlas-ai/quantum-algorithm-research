import QuantumAlgorithmResearch.LCHSCommutatorScaling.ParameterModel
import Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.PhaseGeometry.RationalCayleyPhase
open Qatlib.Concepts.MonteCarloMean.PayoffRotation

/-! # Certified rational coefficient generation

A rational frequency and a Gaussian-rational phase give the actual three
rational coefficients used by PREPARE. The error bound retains both the
frequency sensitivity and the positive denominator lower bound. No unit-circle
promise about the numerical phase is needed.
-/
set_option autoImplicit false
namespace QuantumAlgorithmResearch.LCHSCommutatorScaling

private theorem generation_reciprocal_error (ℓ u v e : ℝ)
    (hℓ : 0 < ℓ) (hu : ℓ ≤ u) (hv : ℓ ≤ v) (he : |u - v| ≤ e) :
    |u⁻¹ - v⁻¹| ≤ e / ℓ ^ 2 := by
  have hu0 : 0 < u := hℓ.trans_le hu
  have hv0 : 0 < v := hℓ.trans_le hv
  have he0 : 0 ≤ e := (abs_nonneg _).trans he
  have hden : ℓ ^ 2 ≤ u * v := by
    simpa only [pow_two] using mul_le_mul hu hv hℓ.le hu0.le
  have hid : u⁻¹ - v⁻¹ = (v - u) / (u * v) := by
    field_simp [hu0.ne', hv0.ne']
  rw [hid, abs_div, abs_of_pos (mul_pos hu0 hv0), abs_sub_comm v u]
  exact (div_le_div_of_nonneg_right he (mul_pos hu0 hv0).le).trans
    (div_le_div_of_nonneg_left he0 (pow_pos hℓ 2) hden)

private theorem generation_quotient_error (ℓ u v q s E e : ℝ)
    (hℓ : 0 < ℓ) (hu : ℓ ≤ u) (hv : ℓ ≤ v)
    (hq : |q - s| ≤ E) (hs : |s| ≤ 1) (he : |u - v| ≤ e) :
    |q / u - s / v| ≤ E / ℓ + e / ℓ ^ 2 := by
  have hu0 : 0 < u := hℓ.trans_le hu
  have hE0 : 0 ≤ E := (abs_nonneg _).trans hq
  have hinv := generation_reciprocal_error ℓ u v e hℓ hu hv he
  have hfirst : |q - s| / u ≤ E / ℓ :=
    (div_le_div_of_nonneg_right hq hu0.le).trans
      (div_le_div_of_nonneg_left hE0 hℓ hu)
  have hsecond : |s| * |u⁻¹ - v⁻¹| ≤ e / ℓ ^ 2 := by
    calc
      |s| * |u⁻¹ - v⁻¹| ≤ 1 * |u⁻¹ - v⁻¹| :=
        mul_le_mul_of_nonneg_right hs (abs_nonneg _)
      _ ≤ e / ℓ ^ 2 := by simpa only [one_mul] using hinv
  calc
    |q / u - s / v| = |(q - s) / u + s * (u⁻¹ - v⁻¹)| := by
      congr 1
      simp only [div_eq_mul_inv]
      ring
    _ ≤ |(q - s) / u| + |s * (u⁻¹ - v⁻¹)| := abs_add_le _ _
    _ = |q - s| / u + |s| * |u⁻¹ - v⁻¹| := by
      rw [abs_div, abs_of_pos hu0, abs_mul]
    _ ≤ E / ℓ + e / ℓ ^ 2 := add_le_add hfirst hsecond

/-- G22: the actual rational coefficient data inherit certified phase and
frequency errors, including every inverse-frequency sensitivity factor. -/
theorem rational_rescaled_coefficient_generation
    (a ω t νhat ℓ : ℚ) (ν eν eφ : ℝ) (z : GaussianRat)
    (hℓ : 0 < ℓ) (hℓν : (ℓ : ℝ) ≤ ν) (hℓhat : ℓ ≤ νhat)
    (hfreq : |(νhat : ℝ) - ν| ≤ eν)
    (hphase : ‖gaussianRatComplex z -
      Complex.exp (((νhat * t : ℚ) : ℂ) * Complex.I)‖ ≤ eφ) :
    rationalRescaledCoefficientError (a : ℝ) (ω : ℝ)
      (Real.cos (ν * (t : ℝ))) (Real.sin (ν * (t : ℝ)) / ν)
      z.1 (ω * z.2 / νhat) (a * z.2 / νhat) ≤
      eφ * (1 + (|(ω : ℝ)| + |(a : ℝ)|) / (ℓ : ℝ)) +
      eν * (|(t : ℝ)| + (|(ω : ℝ)| + |(a : ℝ)|) *
        (|(t : ℝ)| / (ℓ : ℝ) + 1 / (ℓ : ℝ) ^ 2)) := by
  have hℓR : 0 < (ℓ : ℝ) := by exact_mod_cast hℓ
  have hℓhatR : (ℓ : ℝ) ≤ (νhat : ℝ) := by exact_mod_cast hℓhat
  let E := eφ + eν * |(t : ℝ)|
  let θ : ℝ := ν * (t : ℝ)
  let θhat : ℝ := (νhat : ℝ) * (t : ℝ)
  have hphase' : ‖gaussianRatComplex z -
      Complex.exp ((θhat : ℂ) * Complex.I)‖ ≤ eφ := by
    dsimp only [θhat]
    simpa only [Rat.cast_mul, Complex.ofReal_mul, Complex.ofReal_ratCast] using hphase
  have hangle : |θhat - θ| ≤ eν * |(t : ℝ)| := by
    dsimp only [θhat, θ]
    rw [← sub_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right hfreq (abs_nonneg _)
  have htrue : ‖gaussianRatComplex z -
      Complex.exp ((θ : ℂ) * Complex.I)‖ ≤ E := by
    calc
      _ ≤ ‖gaussianRatComplex z -
            Complex.exp ((θhat : ℂ) * Complex.I)‖ +
          ‖Complex.exp ((θhat : ℂ) * Complex.I) -
            Complex.exp ((θ : ℂ) * Complex.I)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ eφ + eν * |(t : ℝ)| := add_le_add hphase'
        ((norm_exp_mul_I_sub_le θhat θ).trans hangle)
  have hc : |(z.1 : ℝ) - Real.cos (ν * (t : ℝ))| ≤ E := by
    change |(z.1 : ℝ) - Real.cos θ| ≤ E
    simpa [gaussianRatComplex] using
      (Complex.abs_re_le_norm (gaussianRatComplex z -
        Complex.exp ((θ : ℂ) * Complex.I))).trans htrue
  have hs : |(z.2 : ℝ) - Real.sin (ν * (t : ℝ))| ≤ E := by
    change |(z.2 : ℝ) - Real.sin θ| ≤ E
    simpa [gaussianRatComplex] using
      (Complex.abs_im_le_norm (gaussianRatComplex z -
        Complex.exp ((θ : ℂ) * Complex.I))).trans htrue
  have hquot := generation_quotient_error (ℓ : ℝ) (νhat : ℝ) ν (z.2 : ℝ)
    (Real.sin (ν * (t : ℝ))) E eν hℓR hℓhatR hℓν hs
    (Real.abs_sin_le_one _) hfreq
  have hscaled (r : ℝ) :
      |r * (z.2 : ℝ) / (νhat : ℝ) - r * (Real.sin (ν * (t : ℝ)) / ν)| ≤
        |r| * (E / (ℓ : ℝ) + eν / (ℓ : ℝ) ^ 2) := by
    have heq : r * (z.2 : ℝ) / (νhat : ℝ) - r * (Real.sin (ν * (t : ℝ)) / ν) =
        r * ((z.2 : ℝ) / (νhat : ℝ) - Real.sin (ν * (t : ℝ)) / ν) := by ring
    rw [heq, abs_mul]
    exact mul_le_mul_of_nonneg_left hquot (abs_nonneg r)
  unfold rationalRescaledCoefficientError
  push_cast
  calc
    _ ≤ E + |(ω : ℝ)| * (E / (ℓ : ℝ) + eν / (ℓ : ℝ) ^ 2) +
        |(a : ℝ)| * (E / (ℓ : ℝ) + eν / (ℓ : ℝ) ^ 2) :=
      add_le_add (add_le_add hc (hscaled (ω : ℝ))) (hscaled (a : ℝ))
    _ = _ := by dsimp [E]; ring

end QuantumAlgorithmResearch.LCHSCommutatorScaling
