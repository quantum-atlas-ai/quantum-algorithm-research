module

public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic

@[expose] public section

/-!
# Limiting coefficient of the physical even-time envelope

The two exponential increments have different quadratic Taylor coefficients.
Keeping both, rather than bounding each uniformly on a time interval, yields
the exact coefficient needed by a centered-difference curvature theorem.
-/

open Set Filter
open scoped Topology

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

private theorem gaussianFrame_taylor_exp_two (a h : ℝ) :
    taylorWithinEval (fun u : ℝ => Real.exp (a*u)) 2 univ 0 h =
      1+a*h+a^2*h^2/2 := by
  rw [taylorWithinEval_succ _ 1 univ 0 h, taylorWithinEval_succ _ 0 univ 0 h]
  simp only [taylor_within_zero_eval, iteratedDerivWithin_univ, iteratedDeriv_exp_const_mul,
    smul_eq_mul]
  norm_num
  ring

private theorem gaussianFrame_exp_remainder_div_sq (a : ℝ) :
    Tendsto (fun h : ℝ => (Real.exp (a*h)-1-a*h)/h^2) (𝓝[>] 0) (𝓝 (a^2/2)) := by
  have hf : ContDiff ℝ 2 (fun u : ℝ => Real.exp (a*u)) := by fun_prop
  have ht := (taylor_isLittleO_univ (x₀ := 0) (n := 2) hf).tendsto_div_nhds_zero
  have hr : Tendsto (fun h : ℝ => (Real.exp (a*h)-(1+a*h+a^2*h^2/2))/h^2)
      (𝓝[>] 0) (𝓝 0) := by
    apply Tendsto.mono_left _ nhdsWithin_le_nhds
    simpa only [gaussianFrame_taylor_exp_two, sub_zero] using ht
  have hc : Tendsto (fun h : ℝ => (Real.exp (a*h)-(1+a*h+a^2*h^2/2))/h^2 + a^2/2)
      (𝓝[>] 0) (𝓝 (a^2/2)) := by
    simpa using hr.add (tendsto_const_nhds (x := a^2/2))
  have hp : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
  apply hc.congr'
  filter_upwards [hp] with h hh
  field_simp [ne_of_gt hh]
  ring

/-- The exact right-hand quadratic coefficient, without dividing by the
rate or assuming it is nonzero. -/
theorem gaussianFrame_even_coefficient_tendsto (B a : ℝ) :
    Tendsto (fun h : ℝ => (B^2*(Real.exp (a*h)-1)^2 +
      2*Real.sqrt 2*B*(Real.exp (a*h)-1-a*h))/h^2)
      (𝓝[>] 0) (𝓝 (a^2*(B^2+Real.sqrt 2*B))) := by
  have h := ((tendsto_const_nhds (x := B^2)).mul
      (gaussianFrame_exp_remainder_div_sq (2*a))).add
    ((tendsto_const_nhds (x := 2*Real.sqrt 2*B-2*B^2)).mul
      (gaussianFrame_exp_remainder_div_sq a))
  have hval : B^2*((2*a)^2/2) + (2*Real.sqrt 2*B-2*B^2)*(a^2/2) =
      a^2*(B^2+Real.sqrt 2*B) := by ring
  rw [hval] at h
  apply h.congr'
  filter_upwards [] with s
  rw [show 2*a*s=a*s+a*s by ring, Real.exp_add]
  ring

/-- Twice the limiting coefficient is bounded by 134 times the square of
the actual locality scale. -/
theorem gaussianFrame_curvature_coefficient_le_134_xsq (B a x : ℝ)
    (hB0 : 0 ≤ B) (hB : B ≤ 21/10) (ha0 : 0 ≤ a) (ha : a ≤ 3*x) :
    2*a^2*(B^2+Real.sqrt 2*B) ≤ 134*x^2 := by
  have hs : Real.sqrt 2 ≤ (10/7:ℝ) := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg (2:ℝ)]
  have hB2 := pow_le_pow_left₀ hB0 hB 2
  have hu := mul_le_mul hs hB hB0 (by norm_num : (0:ℝ) ≤ 10/7)
  have hb' : B^2+Real.sqrt 2*B ≤ (741/100:ℝ) := by linarith
  have hprod := mul_le_mul_of_nonneg_left hb' (show 0 ≤ 2*a^2 by positivity)
  have ha2 := pow_le_pow_left₀ ha0 ha 2
  nlinarith [sq_nonneg x]

end QuantumAlgorithmResearch.GibbsParentHamiltonian
