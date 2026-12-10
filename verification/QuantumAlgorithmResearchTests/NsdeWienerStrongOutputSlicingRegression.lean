module

public import QuantumAlgorithmResearch.NsdeWiener.StrongOutputSlicing

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strict consumers for the two Brownian endpoint gains
-/

public section

namespace QuantumAlgorithmResearchTests.NsdeWienerStrongOutputSlicingRegression

open QuantumAlgorithmResearch.NsdeWiener

/-- An ODE forced by a Brownian ramp integrates the ramp once more, so its
capped terminal slice has the width associated with the power three halves. -/
theorem integrated_brownian_ramp_slice_width
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e x y : E) (sigma h g₁ g₂ L M u : ℝ)
    (he : ‖e‖ = 1) (hsigma : 0 < sigma) (hh : 0 < h) (hg : g₁ ≤ g₂)
    (hL : h * L ≤ 1 / 3) (hM : 0 ≤ M)
    (hsup : M ≤ (sigma * h * Real.sqrt h / 2) * (g₂ - g₁) + (h * L) * M)
    (hend : ‖y - x - ((sigma * h * Real.sqrt h / 2) * (g₂ - g₁)) • e‖ ≤ (h * L) * M)
    (hx : ‖x‖ ≤ u) (hy : ‖y‖ ≤ u) :
    g₂ - g₁ ≤ 8 * u / (sigma * h * Real.sqrt h) := by
  have hgain : 0 < sigma * h * Real.sqrt h / 2 := by positivity
  calc
    _ ≤ 4 * u / (sigma * h * Real.sqrt h / 2) :=
      capped_terminal_slice_width e x y _ g₁ g₂ (h * L) M u he hgain hg hL hM hsup hend hx hy
    _ = _ := by
      rw [div_div_eq_mul_div]
      ring

/-- Constant additive Ito noise contributes the endpoint ramp directly,
giving the square-root time dependence in the terminal slice bound. -/
theorem additive_ito_ramp_slice_width
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e x y : E) (sigma h g₁ g₂ L M u : ℝ)
    (he : ‖e‖ = 1) (hsigma : 0 < sigma) (hh : 0 < h) (hg : g₁ ≤ g₂)
    (hL : h * L ≤ 1 / 3) (hM : 0 ≤ M)
    (hsup : M ≤ (sigma * Real.sqrt h) * (g₂ - g₁) + (h * L) * M)
    (hend : ‖y - x - ((sigma * Real.sqrt h) * (g₂ - g₁)) • e‖ ≤ (h * L) * M)
    (hx : ‖x‖ ≤ u) (hy : ‖y‖ ≤ u) :
    g₂ - g₁ ≤ 4 * u / (sigma * Real.sqrt h) := by
  have hgain : 0 < sigma * Real.sqrt h := by positivity
  exact capped_terminal_slice_width e x y _ g₁ g₂ (h * L) M u he hgain hg hL hM hsup hend hx hy

end QuantumAlgorithmResearchTests.NsdeWienerStrongOutputSlicingRegression
