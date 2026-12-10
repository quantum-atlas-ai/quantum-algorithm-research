module

public import QuantumAlgorithmResearch.NsdeWiener.RankTerminalSlicing

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strict consumers for multivariate Brownian endpoint slicing
-/

public section

namespace QuantumAlgorithmResearchTests.NsdeWienerRankTerminalSlicingRegression

open QuantumAlgorithmResearch.NsdeWiener

/-- With a noise image bounded below on the free innovation subspace, the
actual terminal gains give different diameter bounds for additive Ito noise
and for Brownian forcing integrated in time. -/
theorem brownian_window_rank_slice_widths
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    (xI yI xD yD b : E) (z z' : F) (h sigma L MI MD u : ℝ)
    (hh : 0 < h) (hsigma : 0 < sigma) (hq : h * L ≤ 1 / 3)
    (hMI : 0 ≤ MI) (hMD : 0 ≤ MD) (hnoise : sigma * ‖z' - z‖ ≤ ‖b‖)
    (hsupI : MI ≤ Real.sqrt h * ‖b‖ + (h * L) * MI)
    (hendI : ‖yI - xI - Real.sqrt h • b‖ ≤ (h * L) * MI)
    (hsupD : MD ≤ (h * Real.sqrt h / 2) * ‖b‖ + (h * L) * MD)
    (hendD : ‖yD - xD - (h * Real.sqrt h / 2) • b‖ ≤ (h * L) * MD)
    (hxI : ‖xI‖ ≤ u) (hyI : ‖yI‖ ≤ u) (hxD : ‖xD‖ ≤ u) (hyD : ‖yD‖ ≤ u) :
    ‖z' - z‖ ≤ 4 * u / (Real.sqrt h * sigma) ∧
    ‖z' - z‖ ≤ 8 * u / (h * Real.sqrt h * sigma) := by
  have hsqrt : 0 < Real.sqrt h := Real.sqrt_pos.2 hh
  have hgainD : 0 < h * Real.sqrt h / 2 := by positivity
  refine ⟨capped_terminal_rank_slice_width xI yI b z z' _ sigma _ MI u
    hsqrt hsigma hq hMI hnoise hsupI hendI hxI hyI, ?_⟩
  calc
    ‖z' - z‖ ≤ 4 * u / ((h * Real.sqrt h / 2) * sigma) :=
      capped_terminal_rank_slice_width xD yD b z z' _ sigma _ MD u
        hgainD hsigma hq hMD hnoise hsupD hendD hxD hyD
    _ = 8 * u / (h * Real.sqrt h * sigma) := by
      rw [div_mul_eq_mul_div₀, div_div_eq_mul_div]
      ring

end QuantumAlgorithmResearchTests.NsdeWienerRankTerminalSlicingRegression
