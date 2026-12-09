module

public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.RootPerturbation
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.ProfileGap
public import QuantumAlgorithmResearch.QSPZeroMarginDeflation.Sharpness
public import Qatlib.Concepts.LaurentPolys.CircleComplement

@[expose] public section

open Qatlib.Concepts.LaurentPolys.CircleComplement
open Qatlib.Concepts.LaurentPolys.BoundaryCanon
open Qatlib.Concepts.LaurentPolys.ProfileFftBound

/-! # Same-output circle-filter consumers

The root/profile consumer is conditional on the approximation of the computed
smooth profile; it does not implement that approximation.  The endpoint
consumer uses the explicit exact completion, whereas reusing the limiting
factor gives a small Gram defect without giving a comparably small coherent
completion error.  These are actual Bool matrices, not abstract certificates.
-/
set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation
open Polynomial Matrix
open scoped Matrix.Norms.L2Operator

/-- The explicit degree-two profile connects to the same approximate filter.
No division is performed at the exact or perturbed root. -/
theorem profile_family_approximate_filter
    (a : ℝ) (ha : 0 < a) (ha1 : a < 1) (R : Polynomial ℂ)
    (s : ℂ) (hs : ‖s‖ = 1) (ε ρ : ℝ) (hε : 0 ≤ ε) (hρ : 0 ≤ ρ)
    (hroot : ‖s - 1‖ ≤ ρ)
    (happ : ∀ z : ℂ, ‖z‖ = 1 → |‖R.eval z‖ ^ 2 - profileValue a z| ≤ ε)
    (z : ℂ) (hz : ‖z‖ = 1) :
    circleResidual (profileInput a) ((X - C s) * R) z ≤ 4 * ε + 4 * ρ ∧
    ‖(circleCompletion (profileInput a) ((X - C s) * R) z)ᴴ *
      circleCompletion (profileInput a) ((X - C s) * R) z - 1‖ ≤ 4 * ε + 4 * ρ := by
  have hfamily := (profile_gap_obstruction.1 a ha ha1).2
  have hH : ∀ w : ℂ, ‖w‖ = 1 → 0 ≤ profileValue a w ∧ profileValue a w ≤ 1 := by
    intro w hw
    have hx : w.re ≤ 1 := by simpa only [hw] using Complex.re_le_norm w
    refine ⟨(hfamily w hw).2.2.1.le, ?_⟩
    have hmul : (1 - a) * w.re ≤ 1 - a := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hx (by linarith : 0 ≤ 1 - a)
    unfold profileValue
    nlinarith [sq_nonneg a]
  simpa only [mul_one] using root_profile_perturbation
    (profileInput a) R 1 s (profileValue a) 1 ε ρ
    (by simp) hs hroot (by norm_num) hε hρ
    (fun w hw => (hfamily w hw).2.2.2) hH happ z hz

/-- The actual exact unitary completion produces both coherent endpoint coordinates. -/
theorem exact_completion_filter_endpoint (u : ℝ) (hu : 0 ≤ u) (hu1 : u < 1) :
    circleCompletion (sharpInput u) (sharpFactor u) 1 ∈ Matrix.unitaryGroup Bool ℂ ∧
    (circleCompletion (sharpInput u) (sharpFactor u) 1 *ᵥ
      (fun b : Bool => if b then 0 else 1)) =
      (fun b : Bool => if b then (sharpT u : ℂ) else (sharpA u : ℂ)) := by
  have hc := (exact_completion_sharpness.1 u hu hu1).1
  obtain ⟨hU, hy⟩ := circle_complement_actual_filter_consumer
    (sharpInput u) (sharpFactor u) 1 (by simp) (hc.2.1 1 (by simp))
  refine ⟨hU, hy.trans ?_⟩
  funext b
  cases b <;> simp [sharpInput, sharpFactor] <;> ring

/-- A small residual of the reused limiting factor is not a linear coherent
error bound to the specified exact completion. -/
theorem reused_factor_endpoint_defect (u : ℝ) (hu : 0 ≤ u) (hu1 : u < 1) :
    circleResidual (sharpInput u) (sharpFactor 0) 1 = sharpT u ^ 2 ∧
    ‖(circleCompletion (sharpInput u) (sharpFactor 0) 1)ᴴ *
      circleCompletion (sharpInput u) (sharpFactor 0) 1 - 1‖ = sharpT u ^ 2 := by
  have hc := (exact_completion_sharpness.1 u hu hu1).1.2.1 1 (by simp)
  have hP : (sharpInput u).eval 1 = (sharpA u : ℂ) := by
    simp [sharpInput]
    ring
  have hQ : (sharpFactor u).eval 1 = (sharpT u : ℂ) := by
    simp [sharpFactor]
    ring
  rw [hP, hQ, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, sq_abs, sq_abs] at hc
  have he : circleResidual (sharpInput u) (sharpFactor 0) 1 = sharpT u ^ 2 := by
    unfold circleResidual
    rw [hP]
    simp only [sharpFactor, sharpT, eval_sub, eval_C, eval_mul, eval_X]
    norm_num
    change |sharpA u ^ 2 - 1| = sharpT u ^ 2
    rw [show sharpA u ^ 2 - 1 = -(sharpT u ^ 2) by linarith, abs_neg,
      abs_of_nonneg (sq_nonneg _)]
  exact ⟨he, (circleCompletion_unitarity_defect_eq_residual _ _ _).trans he⟩

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
