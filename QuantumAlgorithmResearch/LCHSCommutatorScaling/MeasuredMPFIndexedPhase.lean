module

public import Mathlib.Analysis.CStarAlgebra.Matrix

import Mathlib.Tactic.Positivity

public section

/-!

# Integer threshold compression of indexed phases
-/

set_option autoImplicit false

open Matrix
open scoped Matrix.Norms.L2Operator

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.MeasuredMPFIndexedPhase

/-- The fraction of uniform binary labels accepted by an integer threshold. -/
noncomputable def phaseThresholdMean (p t : ℕ) : ℝ :=
  (((Finset.range (2 ^ p)).filter (fun a => a < t)).card : ℝ) / (2 : ℝ) ^ p

/-- An in-range threshold accepts precisely its specified number of labels,
including the top endpoint where all labels are accepted. -/
theorem phaseThresholdMean_eq {p t : ℕ} (ht : t ≤ 2 ^ p) :
    phaseThresholdMean p t = (t : ℝ) / (2 : ℝ) ^ p := by
  have hset : (Finset.range (2 ^ p)).filter (fun a => a < t) = Finset.range t := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨And.right, fun h => ⟨lt_of_lt_of_le h ht, h⟩⟩
  rw [phaseThresholdMean, hset, Finset.card_range]

/-- The real sign supplied by an exact phase sign bit. -/
noncomputable def thresholdPhaseSign (negative : Bool) : ℝ := if negative then -1 else 1

/-- The doubled good block obtained from two Cartesian threshold branches.
The real branch and the imaginary branch each have probability one half. -/
noncomputable def thresholdPhaseDiagonal {I : Type*} [DecidableEq I]
    (p : ℕ) (r s : I → ℕ) (nr ns : I → Bool) : Matrix I I ℂ :=
  Matrix.diagonal fun i =>
    ((thresholdPhaseSign (nr i) * phaseThresholdMean p (r i) : ℝ) : ℂ) +
    ((thresholdPhaseSign (ns i) * phaseThresholdMean p (s i) : ℝ) : ℂ) * Complex.I

/-- Uniform rounding of the two Cartesian components controls the
operator error of the full indexed phase without a dimension factor. -/
theorem thresholdPhaseDiagonal_error {I : Type*} [Fintype I] [DecidableEq I]
    (z : I → ℂ) (p : ℕ) (r s : I → ℕ) (nr ns : I → Bool)
    (hr : ∀ i, r i ≤ 2 ^ p) (hs : ∀ i, s i ≤ 2 ^ p)
    (hre : ∀ i, |(z i).re - thresholdPhaseSign (nr i) * (↑(r i) / (2 : ℝ) ^ p)| ≤
      (1 / 2 : ℝ) ^ p)
    (him : ∀ i, |(z i).im - thresholdPhaseSign (ns i) * (↑(s i) / (2 : ℝ) ^ p)| ≤
      (1 / 2 : ℝ) ^ p) :
    ‖Matrix.diagonal z - thresholdPhaseDiagonal p r s nr ns‖ ≤
      2 * (1 / 2 : ℝ) ^ p := by
  unfold thresholdPhaseDiagonal
  rw [Matrix.diagonal_sub, Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  let a := thresholdPhaseSign (nr i) * phaseThresholdMean p (r i)
  let b := thresholdPhaseSign (ns i) * phaseThresholdMean p (s i)
  change ‖z i - ((a : ℂ) + (b : ℂ) * Complex.I)‖ ≤ 2 * (1 / 2 : ℝ) ^ p
  have hsplit : z i - ((a : ℂ) + (b : ℂ) * Complex.I) =
      (((z i).re - a : ℝ) : ℂ) + (((z i).im - b : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext
    · simp [Complex.mul_re]
    · simp [Complex.mul_im]
  have ha : |(z i).re - a| ≤ (1 / 2 : ℝ) ^ p := by
    simpa only [a, phaseThresholdMean_eq (hr i)] using hre i
  have hb : |(z i).im - b| ≤ (1 / 2 : ℝ) ^ p := by
    simpa only [b, phaseThresholdMean_eq (hs i)] using him i
  rw [hsplit]
  calc
    _ ≤ ‖(((z i).re - a : ℝ) : ℂ)‖ + ‖(((z i).im - b : ℝ) : ℂ) * Complex.I‖ :=
      norm_add_le _ _
    _ = |(z i).re - a| + |(z i).im - b| := by
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
    _ ≤ _ := by simpa only [two_mul] using add_le_add ha hb

end QuantumAlgorithmResearch.LCHSCommutatorScaling.MeasuredMPFIndexedPhase
