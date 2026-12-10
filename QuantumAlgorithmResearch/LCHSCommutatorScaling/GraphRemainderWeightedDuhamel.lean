module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

/-!

# Closing a weighted propagation estimate by Duhamel transport
-/

set_option autoImplicit false

open MeasureTheory Set

namespace QuantumAlgorithmResearch.LCHSCommutatorScaling.GraphRemainder

/-- The exponentially damped time integral absorbs a source proportional
to the least global propagation bound, provided its integrated gain is at
most one half. Boundedness may be supplied separately in each finite volume. -/
theorem norm_le_of_exponential_duhamel {ι E : Type*} [Nonempty ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f ref : ι → ℝ → E) (source : ι → ℝ → ℝ → E) (a b k : ℝ)
    (hb : 0 ≤ b) (hk : 0 < k) (hgain : b * k⁻¹ ≤ 1 / 2)
    (hbounded : BddAbove (Set.range (fun p : ι × ℝ => ‖f p.1 p.2‖)))
    (href : ∀ i t, ‖ref i t‖ ≤ a)
    (hidentity : ∀ i t, f i t = ref i t + ∫ s in (0 : ℝ)..|t|, source i t s)
    (hsource : ∀ i t, ∀ s ∈ Ioc (0 : ℝ) |t|,
      ‖source i t s‖ ≤
        b * sSup (Set.range (fun p : ι × ℝ => ‖f p.1 p.2‖)) * Real.exp (-k * s)) :
    ∀ i t, ‖f i t‖ ≤ 2 * a := by
  let S : Set ℝ := Set.range fun p : ι × ℝ => ‖f p.1 p.2‖
  let F : ℝ := sSup S
  have hS : S.Nonempty := Set.range_nonempty _
  have hsup (i : ι) (t : ℝ) : ‖f i t‖ ≤ F := le_csSup hbounded ⟨(i, t), rfl⟩
  have hF : 0 ≤ F := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact (norm_nonneg (f i 0)).trans (hsup i 0)
  have hfull : (∫ s in Ioi (0 : ℝ), Real.exp (-k * s)) = k⁻¹ := by
    rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hk), mul_zero, Real.exp_zero,
      neg_div_neg_eq, one_div]
  have hmass (t : ℝ) : (∫ s in (0 : ℝ)..|t|, Real.exp (-k * s)) ≤ k⁻¹ := by
    rw [intervalIntegral.integral_of_le (abs_nonneg t), ← hfull]
    exact setIntegral_mono_set (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hk) 0)
      (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
      (Ioc_subset_Ioi_self : Ioc (0 : ℝ) |t| ⊆ Ioi 0).eventuallySubset
  have hcont : Continuous (fun s : ℝ => (b * F) * Real.exp (-k * s)) :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hstep (i : ι) (t : ℝ) : ‖f i t‖ ≤ a + b * F * k⁻¹ := by
    have hintegral :=
      intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (f := source i t) (abs_nonneg t)
        (Filter.Eventually.of_forall fun s hs => hsource i t s hs)
        (hcont.intervalIntegrable 0 |t|)
    rw [intervalIntegral.integral_const_mul] at hintegral
    rw [hidentity]
    exact (norm_add_le _ _).trans (add_le_add (href i t)
      (hintegral.trans (mul_le_mul_of_nonneg_left (hmass t) (mul_nonneg hb hF))))
  have hclose : F ≤ a + b * F * k⁻¹ := by
    apply csSup_le hS
    rintro _ ⟨⟨i, t⟩, rfl⟩
    exact hstep i t
  have hh := mul_le_mul_of_nonneg_right hgain hF
  have hrearrange : b * F * k⁻¹ = (b * k⁻¹) * F := by ring
  rw [hrearrange] at hclose
  exact fun i t => (hsup i t).trans (by linarith)

end QuantumAlgorithmResearch.LCHSCommutatorScaling.GraphRemainder
