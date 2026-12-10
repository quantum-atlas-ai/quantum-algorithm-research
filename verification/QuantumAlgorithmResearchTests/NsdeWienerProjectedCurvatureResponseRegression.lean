module

public import QuantumAlgorithmResearch.NsdeWiener.ProjectedCurvatureResponse

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Strict consumer for the projected transfer of a curved Itô input
-/

public section

namespace QuantumAlgorithmResearchTests.NsdeWienerProjectedCurvatureResponseRegression

open MeasureTheory Set
open QuantumAlgorithmResearch.NsdeWiener

private theorem projected_profile_derivative (s : ℝ) :
    HasDerivAt (fun t => t * Real.exp (-2 * t)) ((1 - 2 * s) * Real.exp (-2 * s)) s := by
  have hArgument : HasDerivAt (fun t : ℝ => (-2) * t) (-2) s :=
    hasDerivAt_const_mul (-2)
  have hExp : HasDerivAt (fun t => Real.exp (-2 * t)) (Real.exp (-2 * s) * (-2)) s :=
    (Real.hasDerivAt_exp (-2 * s)).comp s hArgument
  have hRaw : HasDerivAt (fun t => t * Real.exp (-2 * t))
      (1 * Real.exp (-2 * s) + s * (Real.exp (-2 * s) * (-2))) s :=
    (hasDerivAt_id s).mul hExp
  have hCoefficient :
      1 * Real.exp (-2 * s) + s * (Real.exp (-2 * s) * (-2)) =
        (1 - 2 * s) * Real.exp (-2 * s) := by ring
  rw [hCoefficient] at hRaw
  exact hRaw

/-- With drift `-2I + e₂ e₁ᵀ + e₁ e₃ᵀ` and quadratic part
`(-x₁*x₃, 0, x₁²)`, the curvature of the first noise column is
`e₃`. Its propagated first-coordinate coefficient is
`t * exp (-2*t)` at the frozen origin. This actual coefficient
absorbs arbitrary polygonal slopes through the displacement bound. -/
theorem curved_ito_first_coordinate_integral_le
    (h D : ℝ) (w w' : ℝ → ℝ) (hh : 0 ≤ h) (hSmall : h ≤ 1 / 2)
    (hw : AbsolutelyContinuousOnInterval w 0 h)
    (hdw : ∀ᵐ s, s ∈ uIoc 0 h → HasDerivAt w (w' s) s)
    (hDisplacement : ∀ s ∈ Icc 0 h, |w s| ≤ D) :
    |∫ s in 0..h, (s * Real.exp (-2 * s)) * w' s| ≤ 2 * D * h := by
  have hSmooth : ContDiff ℝ 1 (fun s : ℝ => s * Real.exp (-2 * s)) :=
    contDiff_id.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  have hBound (s : ℝ) (hs : s ∈ Icc 0 h) : |(1 - 2 * s) * Real.exp (-2 * s)| ≤ 1 := by
    have hCoeff : 0 ≤ 1 - 2 * s := by linarith only [hs.2, hSmall]
    have hCoeffUpper : 1 - 2 * s ≤ 1 := by linarith only [hs.1]
    have hExp : Real.exp (-2 * s) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith only [hs.1])
    rw [abs_of_nonneg (mul_nonneg hCoeff (Real.exp_nonneg _))]
    calc
      _ ≤ (1 : ℝ) * 1 := mul_le_mul hCoeffUpper hExp (Real.exp_nonneg _) zero_le_one
      _ = _ := one_mul _
  have hResult := projected_curvature_integral_le h 1 D
    (fun s => s * Real.exp (-2 * s)) (fun s => (1 - 2 * s) * Real.exp (-2 * s))
    w w' hh zero_le_one hSmooth.contDiffOn.absolutelyContinuousOnInterval hw
    (Filter.Eventually.of_forall (fun s _ => projected_profile_derivative s))
    hdw (by norm_num) hBound hDisplacement
  simpa only [mul_one] using hResult

end QuantumAlgorithmResearchTests.NsdeWienerProjectedCurvatureResponseRegression
