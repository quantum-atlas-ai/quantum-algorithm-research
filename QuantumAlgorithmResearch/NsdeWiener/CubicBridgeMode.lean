module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!

# The first hidden mode beyond the three observed grid moments

A Rodrigues identity relates the unobserved cubic mode to a signed
third derivative against the nonnegative beta envelope on a unit cell.
-/

namespace QuantumAlgorithmResearch.NsdeWiener

/-- The shifted, unnormalized cubic Legendre mode on a unit cell. -/
@[expose] public def cubicBridgeMode (u : ℝ) : ℝ :=
  20 * u ^ 3 - 30 * u ^ 2 + 12 * u - 1

/-- The nonnegative third-order Rodrigues envelope of the cubic mode. -/
@[expose] public def cubicBridgeEnvelope (u : ℝ) : ℝ :=
  u ^ 3 * (1 - u) ^ 3

private def envelopeSlope (u : ℝ) : ℝ :=
  3 * u ^ 2 - 12 * u ^ 3 + 15 * u ^ 4 - 6 * u ^ 5

private def envelopeCurvature (u : ℝ) : ℝ :=
  6 * u - 36 * u ^ 2 + 60 * u ^ 3 - 30 * u ^ 4

private theorem envelope_hasDerivAt (u : ℝ) :
    HasDerivAt cubicBridgeEnvelope (envelopeSlope u) u := by
  have hExpand : cubicBridgeEnvelope =
      (fun x : ℝ => x ^ 3 - 3 * x ^ 4 + 3 * x ^ 5 - x ^ 6) := by
    funext x
    unfold cubicBridgeEnvelope
    ring
  rw [hExpand]
  have h3 : HasDerivAt (fun x : ℝ => x ^ 3) (3 * u ^ 2) u := by
    simpa using hasDerivAt_pow 3 u
  have h4 : HasDerivAt (fun x : ℝ => x ^ 4) (4 * u ^ 3) u := by
    simpa using hasDerivAt_pow 4 u
  have h5 : HasDerivAt (fun x : ℝ => x ^ 5) (5 * u ^ 4) u := by
    simpa using hasDerivAt_pow 5 u
  have h6 : HasDerivAt (fun x : ℝ => x ^ 6) (6 * u ^ 5) u := by
    simpa using hasDerivAt_pow 6 u
  exact (((h3.sub (h4.const_mul 3)).add (h5.const_mul 3)).sub h6).congr_deriv
    (by unfold envelopeSlope; ring)

private theorem envelopeSlope_hasDerivAt (u : ℝ) :
    HasDerivAt envelopeSlope (envelopeCurvature u) u := by
  unfold envelopeSlope envelopeCurvature
  have hDeriv := ((((hasDerivAt_pow 2 u).const_mul 3).sub
    ((hasDerivAt_pow 3 u).const_mul 12)).add ((hasDerivAt_pow 4 u).const_mul 15)).sub
    ((hasDerivAt_pow 5 u).const_mul 6)
  exact hDeriv.congr_deriv (by ring)

private theorem envelopeCurvature_hasDerivAt (u : ℝ) :
    HasDerivAt envelopeCurvature (-6 * cubicBridgeMode u) u := by
  unfold envelopeCurvature cubicBridgeMode
  have hDeriv := ((((hasDerivAt_id' u).const_mul 6).sub
    ((hasDerivAt_pow 2 u).const_mul 36)).add ((hasDerivAt_pow 3 u).const_mul 60)).sub
    ((hasDerivAt_pow 4 u).const_mul 30)
  exact hDeriv.congr_deriv (by ring)

private theorem unit_cell_integral_mul_deriv_of_zero_endpoints
    (f df g dg : ℝ → ℝ) (hF : ∀ u, HasDerivAt f (df u) u)
    (hG : ∀ u, HasDerivAt g (dg u) u) (hdf : Continuous df) (hdg : Continuous dg)
    (hZero : g 0 = 0) (hOne : g 1 = 0) :
    (∫ u in (0 : ℝ)..1, f u * dg u) = -(∫ u in (0 : ℝ)..1, df u * g u) := by
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := (0 : ℝ)) (b := (1 : ℝ)) (fun u _ => hF u) (fun u _ => hG u)
    (hdf.intervalIntegrable 0 1) (hdg.intervalIntegrable 0 1)
  simpa only [hZero, hOne, mul_zero, sub_zero, zero_sub] using h

/-- The Rodrigues envelope has exact mass on the unit cell. -/
public theorem cubic_bridge_envelope_integral :
    (∫ u in (0 : ℝ)..1, cubicBridgeEnvelope u) = 1 / 140 := by
  let primitive (u : ℝ) :=
    (1 / 4) * u ^ 4 - (3 / 5) * u ^ 5 + (1 / 2) * u ^ 6 - (1 / 7) * u ^ 7
  have hDerivative (u : ℝ) : HasDerivAt primitive (cubicBridgeEnvelope u) u := by
    dsimp only [primitive, cubicBridgeEnvelope]
    have hDeriv := ((((hasDerivAt_pow 4 u).const_mul (1 / 4)).sub
      ((hasDerivAt_pow 5 u).const_mul (3 / 5))).add ((hasDerivAt_pow 6 u).const_mul (1 / 2))).sub
      ((hasDerivAt_pow 7 u).const_mul (1 / 7))
    exact hDeriv.congr_deriv (by ring)
  have hContinuous : Continuous cubicBridgeEnvelope := by
    unfold cubicBridgeEnvelope
    fun_prop
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hDerivative u)
    (hContinuous.intervalIntegrable 0 1)).trans (by norm_num [primitive])

/-- The cubic Legendre overlap equals the third derivative of the signal
integrated against the beta envelope, with all three boundary pairs zero. -/
public theorem integral_cubic_bridge_mode_eq
    (f f₁ f₂ f₃ : ℝ → ℝ)
    (h₁ : ∀ u, HasDerivAt f (f₁ u) u)
    (h₂ : ∀ u, HasDerivAt f₁ (f₂ u) u)
    (h₃ : ∀ u, HasDerivAt f₂ (f₃ u) u)
    (hContinuous : Continuous f₃) :
    (∫ u in (0 : ℝ)..1, f u * cubicBridgeMode u) =
      (∫ u in (0 : ℝ)..1, f₃ u * cubicBridgeEnvelope u) / 6 := by
  have hFirstContinuous : Continuous f₁ :=
    continuous_iff_continuousAt.mpr (fun u => (h₂ u).continuousAt)
  have hSecondContinuous : Continuous f₂ :=
    continuous_iff_continuousAt.mpr (fun u => (h₃ u).continuousAt)
  have hMode : Continuous (fun u => -6 * cubicBridgeMode u) := by
    unfold cubicBridgeMode
    fun_prop
  have hCurvature : Continuous envelopeCurvature := by
    unfold envelopeCurvature
    fun_prop
  have hSlope : Continuous envelopeSlope := by
    unfold envelopeSlope
    fun_prop
  have hFirst := unit_cell_integral_mul_deriv_of_zero_endpoints f f₁ envelopeCurvature
    (fun u => -6 * cubicBridgeMode u) h₁ envelopeCurvature_hasDerivAt hFirstContinuous hMode
    (by norm_num [envelopeCurvature]) (by norm_num [envelopeCurvature])
  have hSecond := unit_cell_integral_mul_deriv_of_zero_endpoints f₁ f₂ envelopeSlope
    envelopeCurvature h₂ envelopeSlope_hasDerivAt hSecondContinuous hCurvature
    (by norm_num [envelopeSlope]) (by norm_num [envelopeSlope])
  have hThird := unit_cell_integral_mul_deriv_of_zero_endpoints f₂ f₃ cubicBridgeEnvelope
    envelopeSlope h₃ envelope_hasDerivAt hContinuous hSlope
    (by norm_num [cubicBridgeEnvelope]) (by norm_num [cubicBridgeEnvelope])
  have hFactor : (∫ u in (0 : ℝ)..1, f u * (-6 * cubicBridgeMode u)) =
      -6 * (∫ u in (0 : ℝ)..1, f u * cubicBridgeMode u) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr (fun u _ => by ring)
  rw [hFactor, hSecond, hThird] at hFirst
  linarith only [hFirst]

/-- A uniform signed bound on the third derivative gives a bound on the
actual cubic overlap with exact constant one over eight hundred forty. -/
public theorem cubic_bridge_overlap_le_of_third_derivative_le
    (f f₁ f₂ f₃ : ℝ → ℝ) (cap : ℝ)
    (h₁ : ∀ u, HasDerivAt f (f₁ u) u)
    (h₂ : ∀ u, HasDerivAt f₁ (f₂ u) u)
    (h₃ : ∀ u, HasDerivAt f₂ (f₃ u) u)
    (hContinuous : Continuous f₃)
    (hCap : ∀ u ∈ Set.Icc (0 : ℝ) 1, f₃ u ≤ cap) :
    (∫ u in (0 : ℝ)..1, f u * cubicBridgeMode u) ≤ cap / 840 := by
  have hEnvelope : Continuous cubicBridgeEnvelope := by
    unfold cubicBridgeEnvelope
    fun_prop
  have hIntegral :
      (∫ u in (0 : ℝ)..1, f₃ u * cubicBridgeEnvelope u) ≤
        ∫ u in (0 : ℝ)..1, cap * cubicBridgeEnvelope u := by
    apply intervalIntegral.integral_mono_on (by norm_num)
      ((hContinuous.mul hEnvelope).intervalIntegrable 0 1)
      ((continuous_const.mul hEnvelope).intervalIntegrable 0 1)
    intro u hu
    exact mul_le_mul_of_nonneg_right (hCap u hu)
      (mul_nonneg (pow_nonneg hu.1 _) (pow_nonneg (sub_nonneg.mpr hu.2) _))
  rw [intervalIntegral.integral_const_mul, cubic_bridge_envelope_integral] at hIntegral
  rw [integral_cubic_bridge_mode_eq f f₁ f₂ f₃ h₁ h₂ h₃ hContinuous]
  linarith only [hIntegral]

/-- The cubic bridge mode cancels all observed quadratic polynomial
terms. Its overlap with a cubic polynomial is exactly the leading
coefficient divided by one hundred forty. -/
public theorem integral_cubic_polynomial_bridge_mode (c₀ c₁ c₂ c₃ : ℝ) :
    (∫ u in (0 : ℝ)..1, (c₀ + c₁ * u + c₂ * u ^ 2 + c₃ * u ^ 3) * cubicBridgeMode u) =
      c₃ / 140 := by
  let f (u : ℝ) := c₀ + c₁ * u + c₂ * u ^ 2 + c₃ * u ^ 3
  let f₁ (u : ℝ) := c₁ + 2 * c₂ * u + 3 * c₃ * u ^ 2
  let f₂ (u : ℝ) := 2 * c₂ + 6 * c₃ * u
  let f₃ (_ : ℝ) := 6 * c₃
  have h₁ (u : ℝ) : HasDerivAt f (f₁ u) u := by
    dsimp only [f, f₁]
    have hDeriv := (((hasDerivAt_const u c₀).add ((hasDerivAt_id' u).const_mul c₁)).add
      ((hasDerivAt_pow 2 u).const_mul c₂)).add ((hasDerivAt_pow 3 u).const_mul c₃)
    exact hDeriv.congr_deriv (by ring)
  have h₂ (u : ℝ) : HasDerivAt f₁ (f₂ u) u := by
    dsimp only [f₁, f₂]
    have hDeriv := ((hasDerivAt_const u c₁).add ((hasDerivAt_id' u).const_mul (2 * c₂))).add
      ((hasDerivAt_pow 2 u).const_mul (3 * c₃))
    exact hDeriv.congr_deriv (by ring)
  have h₃ (u : ℝ) : HasDerivAt f₂ (f₃ u) u := by
    dsimp only [f₂, f₃]
    have hDeriv := (hasDerivAt_const u (2 * c₂)).add ((hasDerivAt_id' u).const_mul (6 * c₃))
    exact hDeriv.congr_deriv (by ring)
  change (∫ u in (0 : ℝ)..1, f u * cubicBridgeMode u) = _
  rw [integral_cubic_bridge_mode_eq f f₁ f₂ f₃ h₁ h₂ h₃ continuous_const]
  dsimp only [f₃]
  rw [intervalIntegral.integral_const_mul, cubic_bridge_envelope_integral]
  ring

/-- The unnormalized cubic bridge mode has squared norm one seventh. -/
public theorem cubic_bridge_mode_unit_energy :
    (∫ u in (0 : ℝ)..1, cubicBridgeMode u ^ 2) = 1 / 7 := by
  calc
    _ = ∫ u in (0 : ℝ)..1, (-1 + 12 * u - 30 * u ^ 2 + 20 * u ^ 3) * cubicBridgeMode u := by
      exact intervalIntegral.integral_congr (fun u _ => by unfold cubicBridgeMode; ring)
    _ = ∫ u in (0 : ℝ)..1, (-1 + 12 * u + (-30) * u ^ 2 + 20 * u ^ 3) * cubicBridgeMode u :=
      intervalIntegral.integral_congr (fun u _ => by ring)
    _ = 20 / 140 := integral_cubic_polynomial_bridge_mode (-1) 12 (-30) 20
    _ = _ := by norm_num

end QuantumAlgorithmResearch.NsdeWiener
