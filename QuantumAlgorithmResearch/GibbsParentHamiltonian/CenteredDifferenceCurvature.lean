module

public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Tactic

@[expose] public section

/-!
# Recovering curvature from bounds on actual centered differences

A twice continuously differentiable real function has a normalized centered
difference tending to half its second derivative. Thus an eventual bound on
the actual two-sided difference controls curvature at the chosen center.
The step size need only approach zero from the right. No inequality is
differentiated, and the increment-dependent envelope may itself have a limit.
-/

open Set Filter
open scoped Topology

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

private theorem centeredDifference_taylor_two (f : ℝ → ℝ) (t y : ℝ) :
    taylorWithinEval f 2 univ t y =
      f t + (y-t)*iteratedDeriv 1 f t + (y-t)^2*iteratedDeriv 2 f t/2 := by
  rw [taylorWithinEval_succ f 1 univ t y, taylorWithinEval_succ f 0 univ t y]
  norm_num [iteratedDerivWithin_univ, smul_eq_mul]
  ring

/-- The first-order terms cancel at the two reflected arguments. The factor
1/2 in the limit is from using the *average* of the two values. -/
theorem centeredDifference_div_sq_tendsto (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (t : ℝ) :
    Tendsto (fun h : ℝ => ((f (t+h) + f (t-h))/2 - f t)/h^2)
      (𝓝[>] 0) (𝓝 (iteratedDeriv 2 f t / 2)) := by
  let R := fun y : ℝ => (f y - taylorWithinEval f 2 univ t y)/(y-t)^2
  have hR : Tendsto R (𝓝 t) (𝓝 0) :=
    (taylor_isLittleO_univ (x₀ := t) (n := 2) hf).tendsto_div_nhds_zero
  have hid : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hp : Tendsto (fun h : ℝ => t+h) (𝓝[>] 0) (𝓝 t) := by
    simpa using (tendsto_const_nhds (x := t)).add hid
  have hm : Tendsto (fun h : ℝ => t-h) (𝓝[>] 0) (𝓝 t) := by
    simpa using (tendsto_const_nhds (x := t)).sub hid
  have hs : Tendsto (fun h : ℝ => (R (t+h) + R (t-h))/2 + iteratedDeriv 2 f t/2)
      (𝓝[>] 0) (𝓝 (iteratedDeriv 2 f t/2)) := by
    simpa [Function.comp_def] using (((hR.comp hp).add (hR.comp hm)).div_const 2).add
      (tendsto_const_nhds (x := iteratedDeriv 2 f t/2))
  have hpos : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
  apply hs.congr'
  filter_upwards [hpos] with h hh
  dsimp only [R]
  rw [centeredDifference_taylor_two, centeredDifference_taylor_two]
  rw [show t+h-t=h by ring, show t-h-t= -h by ring, neg_sq]
  field_simp [ne_of_gt hh]
  ring

/-- A local bound with a varying coefficient gives the limiting coefficient
in the curvature estimate. Neither a differentiable nor a constant bound is
needed: convergence of its values suffices. -/
theorem centeredDifference_curvature_le_limit (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f)
    (t C : ℝ) (b : ℝ → ℝ) (hb : Tendsto b (𝓝[>] 0) (𝓝 C))
    (he : ∀ᶠ h : ℝ in 𝓝[>] 0, |(f (t+h)+f (t-h))/2-f t| ≤ b h * h^2) :
    |iteratedDeriv 2 f t| ≤ 2*C := by
  have hp : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
  have hd : ∀ᶠ h : ℝ in 𝓝[>] 0, |((f (t+h)+f (t-h))/2-f t)/h^2| ≤ b h := by
    filter_upwards [he, hp] with h hbound hh
    rw [abs_div, abs_of_nonneg (sq_nonneg h)]
    exact (div_le_iff₀ (sq_pos_of_pos hh)).mpr hbound
  have hh := le_of_tendsto_of_tendsto (centeredDifference_div_sq_tendsto f hf t).abs hb hd
  rw [abs_div] at hh
  norm_num at hh
  linarith

/-- A constant local centered-quadratic bound at a fixed center. -/
theorem centeredDifference_curvature_le (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (t C : ℝ)
    (he : ∀ᶠ h : ℝ in 𝓝[>] 0, |(f (t+h)+f (t-h))/2-f t| ≤ C*h^2) :
    |iteratedDeriv 2 f t| ≤ 2*C :=
  centeredDifference_curvature_le_limit f hf t C (fun _ => C) tendsto_const_nhds he

/-- Apply the estimate independently at each center with a weighted local
envelope. Nonnegativity of the envelope need not be passed separately. -/
theorem centeredDifference_curvature_envelope (f w : ℝ → ℝ) (hf : ContDiff ℝ 2 f)
    (C : ℝ) (he : ∀ t, ∀ᶠ h : ℝ in 𝓝[>] 0,
      |(f (t+h)+f (t-h))/2-f t| ≤ (C*w t)*h^2) (t : ℝ) :
    |iteratedDeriv 2 f t| ≤ 2*C*w t := by
  simpa [mul_assoc] using centeredDifference_curvature_le f hf t (C*w t) (he t)

end QuantumAlgorithmResearch.GibbsParentHamiltonian
