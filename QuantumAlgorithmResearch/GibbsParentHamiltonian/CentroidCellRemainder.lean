module

public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic

@[expose] public section

/-!
# Bochner quadrature on one compact cell

A positive finite measure may have atoms and need not be normalized. Taylor's
theorem supplies a pointwise quadratic remainder from a curvature bound. The
integral bound retains the signed first moment of the chosen node, and gives
the sharp mass-times-squared-width factor `1 / 8` for an exact centroid.
-/

open MeasureTheory Set

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

/-- First-order Taylor remainder on a compact cell; the second derivative is
bounded only on that cell, even when the observable is smooth globally. -/
theorem centroidCell_taylor_pointwise {f : ℝ → ℝ} {l r z x L : ℝ}
    (hf : ContDiff ℝ 2 f) (hz : z ∈ Icc l r) (hx : x ∈ Icc l r)
    (hL : ∀ y ∈ Icc l r, |iteratedDeriv 2 f y| ≤ L) :
    |f x - f z - deriv f z * (x-z)| ≤ (L/2) * (x-z)^2 := by
  by_cases hzx : z = x
  · subst x
    simp
  have hu : UniqueDiffOn ℝ (uIcc z x) := uniqueDiffOn_Icc (by grind)
  have hd : derivWithin f (uIcc z x) z = deriv f z :=
    (hf.differentiable (by norm_num) z).derivWithin (hu z left_mem_uIcc)
  have ht : taylorWithinEval f 1 (uIcc z x) z x = f z + (x-z)*deriv f z := by
    rw [show (1 : ℕ) = 0+1 by rfl, taylorWithinEval_succ]
    simp [iteratedDerivWithin_one, hd, smul_eq_mul]
  obtain ⟨y, hy, h⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (n := 1) hzx hf.contDiffOn
  have hy' : y ∈ Icc l r := uIcc_subset_Icc hz hx (uIoo_subset_uIcc_self hy)
  have heq : f x - f z - deriv f z * (x-z) = iteratedDeriv 2 f y * (x-z)^2 / 2 := by
    rw [ht] at h
    norm_num at h
    linarith only [h]
  rw [heq, abs_div, abs_mul, abs_of_nonneg (sq_nonneg (x-z)), abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hh := mul_le_mul_of_nonneg_right (hL y hy') (sq_nonneg (x-z))
  linarith only [hh]

private theorem centroidCell_integrable {μ : Measure ℝ} [IsFiniteMeasure μ]
    {l r : ℝ} (hs : ∀ᵐ x ∂μ, x ∈ Icc l r) {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable f μ := by
  have hr : μ.restrict (Icc l r) = μ := Measure.restrict_eq_self_of_ae_mem hs
  rw [← hr]
  exact hf.continuousOn.integrableOn_compact isCompact_Icc

/-- Pay the actual unnormalized first and second moments. This can be much
smaller than the worst-case width bound for a concentrated cell measure. -/
theorem centroidCell_integral_moments {μ : Measure ℝ} [IsFiniteMeasure μ]
    {f : ℝ → ℝ} {l r z L e v : ℝ} (hf : ContDiff ℝ 2 f) (hz : z ∈ Icc l r)
    (hs : ∀ᵐ x ∂μ, x ∈ Icc l r)
    (hL : ∀ y ∈ Icc l r, |iteratedDeriv 2 f y| ≤ L)
    (he : |∫ x, x-z ∂μ| ≤ e) (hv : (∫ x, (x-z)^2 ∂μ) ≤ v) :
    |(∫ x, f x ∂μ) - μ.real univ * f z| ≤ |deriv f z| * e + (L/2)*v := by
  let R := fun x : ℝ => f x - f z - deriv f z * (x-z)
  have hRi : Integrable R μ := centroidCell_integrable hs (by dsimp [R]; fun_prop)
  have hQi : Integrable (fun x : ℝ => (x-z)^2) μ := centroidCell_integrable hs (by fun_prop)
  have hxi : Integrable (fun x : ℝ => x-z) μ := centroidCell_integrable hs (by fun_prop)
  have hfi := centroidCell_integrable hs hf.continuous
  have hL0 := (abs_nonneg _).trans (hL z hz)
  have hN := norm_integral_le_integral_norm (μ := μ) R
  rw [Real.norm_eq_abs] at hN
  have hI := integral_mono_ae hRi.norm (hQi.const_mul (L/2)) (by
    filter_upwards [hs] with x hx
    exact (Real.norm_eq_abs _).le.trans (centroidCell_taylor_pointwise hf hz hx hL))
  rw [integral_const_mul] at hI
  have hR : (∫ x, R x ∂μ) = (∫ x, f x ∂μ) - μ.real univ*f z -
      deriv f z * (∫ x, x-z ∂μ) := by
    dsimp only [R]
    have hsub : Integrable (fun x => f x - f z) μ := hfi.sub (integrable_const _)
    rw [integral_sub hsub (hxi.const_mul (deriv f z)),
      integral_sub hfi (integrable_const _), integral_const, smul_eq_mul, integral_const_mul]
  rw [hR] at hN
  have ht := abs_add_le ((∫ x, f x ∂μ) - μ.real univ*f z - deriv f z*(∫ x, x-z ∂μ))
    (deriv f z*(∫ x, x-z ∂μ))
  rw [sub_add_cancel, abs_mul] at ht
  exact ht.trans ((add_le_add ((hN.trans hI).trans
    (mul_le_mul_of_nonneg_left hv (by positivity))) (mul_le_mul_of_nonneg_left he
      (abs_nonneg _))).trans_eq (add_comm _ _))

/-- A signed first-moment correction yields the exact interval-geometry bound.
Here `b` denotes the actual unnormalized first moment about `z`. -/
theorem centroidCell_integral_signed {μ : Measure ℝ} [IsFiniteMeasure μ]
    {f : ℝ → ℝ} {l r z L b : ℝ} (hf : ContDiff ℝ 2 f) (hz : z ∈ Icc l r)
    (hs : ∀ᵐ x ∂μ, x ∈ Icc l r) (hL0 : 0 ≤ L)
    (hL : ∀ y ∈ Icc l r, |iteratedDeriv 2 f y| ≤ L)
    (hb : ∫ x, x-z ∂μ = b) :
    |(∫ x, f x ∂μ) - μ.real univ * f z - deriv f z * b| ≤
      (L/2) * (μ.real univ * ((z-l)*(r-z)) + (l+r-2*z)*b) := by
  let R : ℝ → ℝ := fun x => f x - f z - deriv f z * (x-z)
  let Q : ℝ → ℝ := fun x => (z-l)*(r-z) + (l+r-2*z)*(x-z)
  have hfc := hf.continuous
  have hRi : Integrable R μ := centroidCell_integrable hs (by dsimp [R]; fun_prop)
  have hQi : Integrable Q μ := centroidCell_integrable hs (by dsimp [Q]; fun_prop)
  have hxI : Integrable (fun x : ℝ => x-z) μ := centroidCell_integrable hs (by fun_prop)
  have hRm : (∫ x, R x ∂μ) = (∫ x, f x ∂μ) - μ.real univ * f z - deriv f z * b := by
    dsimp [R]
    have hsub : Integrable (fun x => f x - f z) μ :=
      (centroidCell_integrable hs hfc).sub (integrable_const (f z))
    rw [integral_sub hsub
      (hxI.const_mul (deriv f z)), integral_sub (centroidCell_integrable hs hfc)
      (integrable_const (f z)), integral_const_mul (deriv f z), hb, integral_const, smul_eq_mul]
  have hQm : (∫ x, Q x ∂μ) = μ.real univ * ((z-l)*(r-z)) + (l+r-2*z)*b := by
    dsimp [Q]
    rw [integral_add (integrable_const ((z-l)*(r-z))) (hxI.const_mul _),
      integral_const_mul (l+r-2*z),
      hb, integral_const, smul_eq_mul]
  have hbnd : ∀ᵐ x ∂μ, ‖R x‖ ≤ (L/2)*Q x := by
    filter_upwards [hs] with x hx
    rw [Real.norm_eq_abs]
    have hgeom : (x-z)^2 ≤ Q x := by
      dsimp [Q]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2)]
    exact (centroidCell_taylor_pointwise hf hz hx hL).trans
      (mul_le_mul_of_nonneg_left hgeom (by positivity))
  have hI := integral_mono_ae hRi.norm (hQi.const_mul (L/2)) hbnd
  have hN := norm_integral_le_integral_norm (μ := μ) R
  rw [Real.norm_eq_abs, hRm] at hN
  rw [integral_const_mul, hQm] at hI
  exact hN.trans hI

/-- For a true centroid, a single node integrates with error at most
the cell mass times the curvature times the squared width divided by eight. -/
theorem centroidCell_integral_exact {μ : Measure ℝ} [IsFiniteMeasure μ]
    {f : ℝ → ℝ} {l r z L : ℝ} (hf : ContDiff ℝ 2 f) (hz : z ∈ Icc l r)
    (hs : ∀ᵐ x ∂μ, x ∈ Icc l r) (hL0 : 0 ≤ L)
    (hL : ∀ y ∈ Icc l r, |iteratedDeriv 2 f y| ≤ L)
    (hb : ∫ x, x-z ∂μ = 0) :
    |(∫ x, f x ∂μ) - μ.real univ * f z| ≤ μ.real univ * L * (r-l)^2/8 := by
  have h := centroidCell_integral_signed hf hz hs hL0 hL hb
  simp only [mul_zero, sub_zero, add_zero] at h
  have hp : (z-l)*(r-z) ≤ (r-l)^2/4 := by nlinarith only [sq_nonneg (2*z-l-r)]
  have hμ : 0 ≤ μ.real univ := ENNReal.toReal_nonneg
  have hbound := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp hμ)
    (by positivity : 0 ≤ L/2)
  exact h.trans (hbound.trans_eq (by ring))

/-- A computable cell bound when the node has an unnormalized first-moment
residual bounded by `e`. No division by mass occurs, even for an empty cell. -/
theorem centroidCell_integral_residual {μ : Measure ℝ} [IsFiniteMeasure μ]
    {f : ℝ → ℝ} {l r z L e : ℝ} (hf : ContDiff ℝ 2 f) (hz : z ∈ Icc l r)
    (hs : ∀ᵐ x ∂μ, x ∈ Icc l r) (hL0 : 0 ≤ L)
    (hL : ∀ y ∈ Icc l r, |iteratedDeriv 2 f y| ≤ L)
    (he : |∫ x, x-z ∂μ| ≤ e) :
    |(∫ x, f x ∂μ) - μ.real univ * f z| ≤ μ.real univ * L * (r-l)^2/8 +
      (|deriv f z| + (L/2) * |l+r-2*z|)*e := by
  let b := ∫ x, x-z ∂μ
  let d := (∫ x, f x ∂μ) - μ.real univ * f z
  have ht : |d - deriv f z * b| ≤
      (L/2)*(μ.real univ * ((z-l)*(r-z)) + (l+r-2*z)*b) :=
    centroidCell_integral_signed hf hz hs hL0 hL rfl
  have htri : |d| ≤ |d - deriv f z * b| + |deriv f z * b| := by
    simpa only [sub_add_cancel] using abs_add_le (d - deriv f z * b) (deriv f z * b)
  have hp : (z-l)*(r-z) ≤ (r-l)^2/4 := by nlinarith only [sq_nonneg (2*z-l-r)]
  have hμ : 0 ≤ μ.real univ := ENNReal.toReal_nonneg
  have hc : (l+r-2*z)*b ≤ |l+r-2*z| * e := by
    calc
      _ ≤ |(l+r-2*z)*b| := le_abs_self _
      _ = |l+r-2*z| * |b| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left he (abs_nonneg _)
  have hdev := mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hp hμ) hc) (by positivity : 0 ≤ L/2)
  have hdr : |deriv f z * b| ≤ |deriv f z| * e := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left he (abs_nonneg _)
  exact htri.trans ((add_le_add (ht.trans hdev) hdr).trans_eq (by ring))

end QuantumAlgorithmResearch.GibbsParentHamiltonian
