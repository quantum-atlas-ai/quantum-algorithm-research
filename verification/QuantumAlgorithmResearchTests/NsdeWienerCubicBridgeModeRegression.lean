module

public import QuantumAlgorithmResearch.NsdeWiener.CubicBridgeMode

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact cubic overlap of the random-forcing terminal kernel
-/

public section

namespace QuantumAlgorithmResearchTests.NsdeWienerCubicBridgeModeRegression

open QuantumAlgorithmResearch.NsdeWiener

/-- The actual terminal Wiener kernel for random forcing has a negative
cubic overlap over a cell of length `h` with positive damping and noise.
Here `lag` is the time from the start of the cell to the terminal point. -/
theorem random_forcing_terminal_cubic_overlap_le
    (a sigma h lag : ℝ) (ha : 0 < a) (hsigma : 0 < sigma) (hh : 0 < h) :
    (∫ u in (0 : ℝ)..1, (sigma / a * (1 - Real.exp (-a * (lag - h * u)))) *
      cubicBridgeMode u) ≤ -(sigma * a ^ 2 * h ^ 3 * Real.exp (-a * lag)) / 840 := by
  let e (u : ℝ) := Real.exp (-a * (lag - h * u))
  let f (u : ℝ) := sigma / a * (1 - e u)
  let f₁ (u : ℝ) := (-sigma * h) * e u
  let f₂ (u : ℝ) := (-sigma * a * h ^ 2) * e u
  let f₃ (u : ℝ) := (-sigma * a ^ 2 * h ^ 3) * e u
  have hExp (u : ℝ) : HasDerivAt e (a * h * e u) u := by
    dsimp only [e]
    have hDeriv := (((hasDerivAt_const u lag).sub ((hasDerivAt_id' u).const_mul h)).const_mul (-a)).exp
    apply hDeriv.congr_deriv
    change Real.exp (-a * (lag - h * u)) * (-a * (0 - h * 1)) =
      a * h * Real.exp (-a * (lag - h * u))
    ring
  have h₁ (u : ℝ) : HasDerivAt f (f₁ u) u := by
    dsimp only [f, f₁]
    have hDeriv := ((hasDerivAt_const u (1 : ℝ)).sub (hExp u)).const_mul (sigma / a)
    exact hDeriv.congr_deriv (by field_simp [ha.ne']; ring)
  have h₂ (u : ℝ) : HasDerivAt f₁ (f₂ u) u := by
    dsimp only [f₁, f₂]
    exact ((hExp u).const_mul (-sigma * h)).congr_deriv (by ring)
  have h₃ (u : ℝ) : HasDerivAt f₂ (f₃ u) u := by
    dsimp only [f₂, f₃]
    exact ((hExp u).const_mul (-sigma * a * h ^ 2)).congr_deriv (by ring)
  have hContinuous : Continuous f₃ := by
    dsimp only [f₃, e]
    fun_prop
  apply cubic_bridge_overlap_le_of_third_derivative_le f f₁ f₂ f₃ _ h₁ h₂ h₃ hContinuous
  intro u hu
  have hExpMono : Real.exp (-a * lag) ≤ e u := by
    dsimp only [e]
    apply Real.exp_le_exp.mpr
    have hNonneg : 0 ≤ a * (h * u) := mul_nonneg ha.le (mul_nonneg hh.le hu.1)
    nlinarith only [hNonneg]
  have hScale : 0 ≤ sigma * a ^ 2 * h ^ 3 := by positivity
  calc
    f₃ u = -(sigma * a ^ 2 * h ^ 3 * e u) := by dsimp only [f₃]; ring
    _ ≤ -(sigma * a ^ 2 * h ^ 3 * Real.exp (-a * lag)) :=
      neg_le_neg (mul_le_mul_of_nonneg_left hExpMono hScale)

/-- Dividing by the actual cubic mode energy gives a positive squared
coefficient of the terminal random-forcing kernel for each unit cell. -/
theorem random_forcing_terminal_cubic_projection_energy_ge
    (a sigma h lag : ℝ) (ha : 0 < a) (hsigma : 0 < sigma) (hh : 0 < h) :
    7 * (sigma * a ^ 2 * h ^ 3 * Real.exp (-a * lag) / 840) ^ 2 ≤
      (∫ u in (0 : ℝ)..1, (sigma / a * (1 - Real.exp (-a * (lag - h * u)))) *
        cubicBridgeMode u) ^ 2 / (∫ u in (0 : ℝ)..1, cubicBridgeMode u ^ 2) := by
  let coefficient := ∫ u in (0 : ℝ)..1,
    (sigma / a * (1 - Real.exp (-a * (lag - h * u)))) * cubicBridgeMode u
  let lower := sigma * a ^ 2 * h ^ 3 * Real.exp (-a * lag) / 840
  have hLower : 0 ≤ lower := by
    dsimp only [lower]
    positivity
  have hSigned : coefficient ≤ -lower := by
    have hOverlap := random_forcing_terminal_cubic_overlap_le a sigma h lag ha hsigma hh
    simpa only [coefficient, lower, neg_div] using hOverlap
  have hMagnitude : lower ≤ -coefficient := by
    linarith only [hSigned]
  have hSquare : lower ^ 2 ≤ coefficient ^ 2 := by
    simpa only [neg_sq] using pow_le_pow_left₀ hLower hMagnitude 2
  change 7 * lower ^ 2 ≤ coefficient ^ 2 / _
  rw [cubic_bridge_mode_unit_energy]
  nlinarith only [hSquare]

end QuantumAlgorithmResearchTests.NsdeWienerCubicBridgeModeRegression
