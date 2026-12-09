module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Tactic

@[expose] public section

/-!
# First-moment drift of a cell evaluated at its arithmetic midpoint

An integrated relative derivative bound for a density supplies the correct
quadratic cell factor, even when the midpoint differs from the centroid.
No division by a cell mass or assumption of a positive minimum is needed.
-/

open Set Filter MeasureTheory
open scoped Interval

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

/-- Bounds the signed first moment about a midpoint. The density is only
required to be continuous on the cell, with an integrable derivative on
its interior. Positivity is implicit in the supplied relative bound. -/
theorem midpointDensityDrift_of_hasDerivAt (p dp : ℝ → ℝ) (a b c : ℝ) (hab : a ≤ b)
    (hp : ContinuousOn p (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt p (dp t) t)
    (hi : IntervalIntegrable dp volume a b)
    (hrel : ∀ t ∈ Icc a b, |dp t| ≤ c*p t) :
    |∫ t in a..b, (t-(a+b)/2)*p t| ≤
      c*(b-a)^2/8 * (∫ t in a..b, p t) := by
  let G := fun t : ℝ => (t-a)*(b-t)/2
  have hgc : Continuous G := by dsimp [G]; fun_prop
  have hg (t : ℝ) : HasDerivAt G ((a+b)/2-t) t := by
    have h' := ((((hasDerivAt_id t).sub_const a).mul
      ((hasDerivAt_const t b).sub (hasDerivAt_id t))).div_const 2)
    convert h' using 1
    · funext u
      simp [G]
    · change (a+b)/2-t = (1*(b-t)+(t-a)*(0-1))/2
      ring
  have hpc : ContinuousOn p (uIcc a b) := by simpa only [uIcc_of_le hab] using hp
  have hdc : Continuous (fun t : ℝ => (a+b)/2-t) := by fun_prop
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := a) (b := b) hgc.continuousOn hpc
    (fun t _ => hg t)
    (fun t ht => hd t (by simpa only [min_eq_left hab, max_eq_right hab] using ht))
    (hdc.intervalIntegrable a b) hi
  have hsign : (fun t => ((a+b)/2-t)*p t) = (fun t => -((t-(a+b)/2)*p t)) := by
    funext t
    ring
  have hGa : G a = 0 := by simp [G]
  have hGb : G b = 0 := by simp [G]
  rw [hGa, hGb, hsign, intervalIntegral.integral_neg] at hparts
  simp only [zero_mul, sub_zero, zero_sub, neg_neg] at hparts
  rw [← hparts]
  have hpMass : IntervalIntegrable (fun t => (c*(b-a)^2/8)*p t) volume a b :=
    (continuousOn_const.mul hpc).intervalIntegrable
  calc
    _ ≤ ∫ t in a..b, (c*(b-a)^2/8)*p t := by
      rw [← Real.norm_eq_abs]
      apply intervalIntegral.norm_integral_le_of_norm_le (f := fun t => G t*dp t) hab _ hpMass
      apply ae_of_all
      intro t ht
      have hta : a ≤ t := ht.1.le
      have htb : t ≤ b := ht.2
      have hgn : 0 ≤ G t := div_nonneg (mul_nonneg (sub_nonneg.mpr hta) (sub_nonneg.mpr htb)) (by norm_num)
      have hgw : G t ≤ (b-a)^2/8 := by
        dsimp [G]; nlinarith [sq_nonneg (2*t-a-b)]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hgn]
      calc
        _ ≤ (b-a)^2/8*(c*p t) :=
          mul_le_mul hgw (hrel t ⟨hta, htb⟩) (abs_nonneg _) (by positivity)
        _ = _ := by ring
    _ = _ := intervalIntegral.integral_const_mul _ _

/-- C1 convenience wrapper for a nonnegative density with the declared
relative derivative estimate on the specified cell. -/
theorem midpointDensityDrift (p : ℝ → ℝ) (hp : ContDiff ℝ 1 p)
    (a b c : ℝ) (hab : a ≤ b) (hrel : ∀ t ∈ Icc a b, |deriv p t| ≤ c*p t) :
    |∫ t in a..b, (t-(a+b)/2)*p t| ≤
      c*(b-a)^2/8 * (∫ t in a..b, p t) :=
  midpointDensityDrift_of_hasDerivAt p (deriv p) a b c hab hp.continuous.continuousOn
    (fun _ _ => (hp.differentiable_one _).hasDerivAt)
    (hp.continuous_deriv_one.intervalIntegrable a b) hrel

end QuantumAlgorithmResearch.GibbsParentHamiltonian
