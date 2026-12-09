module

public import Qatlib.Concepts.LaurentPolys.ProfileFftBound.ProfileHelpers.PositiveLaurentAnnulus
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentGram

@[expose] public section

open Qatlib.Concepts.OrderedOracle.TiSdpBridge

/-! # Principal logarithms of positive finite Laurent profiles

The logarithm is the principal `Complex.log` of the actual Laurent profile,
not of a spectral factor.  The explicit reciprocal-annulus budget gives a
positive real part; the finite coefficient mass gives the norm bound needed
for the real and imaginary parts of this logarithm.  Zero bandwidth is kept.
No Fourier-tail, FFT-output, or finite-precision assumption is used.
-/

set_option autoImplicit false
noncomputable section

namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

open scoped BigOperators


/-- A finite Laurent profile is analytic at every nonzero argument. -/
theorem laurent_profile_analyticAt {n : ℕ} (c : Fin n → ℝ) {z : ℂ}
    (hz : z ≠ 0) : AnalyticAt ℂ (laurentEval c) z := by
  classical
  unfold laurentEval
  apply Finset.analyticAt_fun_sum
  intro i _
  by_cases hi : i.val = 0
  · simp only [hi, if_true]
    exact analyticAt_const
  · simp only [hi, if_false]
    have hpos : AnalyticAt ℂ (fun w : ℂ => w ^ (i.val : ℤ)) z :=
      (analyticAt_id : AnalyticAt ℂ (fun w : ℂ => w) z).zpow hz
    have hneg : AnalyticAt ℂ (fun w : ℂ => w ^ (-(i.val : ℤ))) z :=
      (analyticAt_id : AnalyticAt ℂ (fun w : ℂ => w) z).zpow hz
    exact analyticAt_const.mul (hpos.add hneg)

/-- Nonnegative finite coefficients bound the profile on a reciprocal annulus
by their literal mass times the largest positive power. -/
theorem laurent_profile_norm_le_mass_mul_pow
    (m : ℕ) (c : Fin (m + 1) → ℝ) (r : ℝ)
    (hc : ∀ i, 0 ≤ c i) (hr : 1 ≤ r) (z : ℂ)
    (hzl : r⁻¹ ≤ ‖z‖) (hzh : ‖z‖ ≤ r) :
    ‖laurentEval c z‖ ≤
      (c 0 + 2 * ∑ i : Fin (m + 1), if i.val = 0 then 0 else c i) * r ^ m := by
  classical
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hz0 : 0 < ‖z‖ := lt_of_lt_of_le (inv_pos.mpr hr0) hzl
  have hzinv : ‖z⁻¹‖ ≤ r := by
    have hi := (inv_le_inv₀ hz0 (inv_pos.mpr hr0)).mpr hzl
    simpa only [norm_inv, inv_inv] using hi
  have hpower (k : ℕ) (hk : k ≤ m) : ‖z ^ k‖ ≤ r ^ m := by
    rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg z) hzh k).trans
      (pow_le_pow_right₀ hr hk)
  have hinvpower (k : ℕ) (hk : k ≤ m) : ‖(z⁻¹) ^ k‖ ≤ r ^ m := by
    rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg z⁻¹) hzinv k).trans
      (pow_le_pow_right₀ hr hk)
  have hterm (i : Fin (m + 1)) :
      ‖(if i.val = 0 then (c i : ℂ)
        else (c i : ℂ) * (z ^ (i.val : ℤ) + z ^ (-(i.val : ℤ))))‖ ≤
        (if i.val = 0 then c i else 2 * c i) * r ^ m := by
    by_cases hi : i.val = 0
    · simp only [hi, if_true, Complex.norm_real, Real.norm_of_nonneg (hc i)]
      simpa only [mul_one] using
        (mul_le_mul_of_nonneg_left (one_le_pow₀ hr) (hc i))
    · simp only [hi, if_false]
      have hik : i.val ≤ m := by have hiLt := i.isLt; omega
      have hpair : ‖z ^ (i.val : ℤ) + z ^ (-(i.val : ℤ))‖ ≤ 2 * r ^ m := by
        simp only [_root_.zpow_neg, zpow_natCast, ← inv_pow]
        calc
          _ ≤ ‖z ^ i.val‖ + ‖(z⁻¹) ^ i.val‖ := norm_add_le _ _
          _ ≤ r ^ m + r ^ m := add_le_add (hpower i.val hik) (hinvpower i.val hik)
          _ = 2 * r ^ m := by ring
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hc i)]
      calc
        _ ≤ c i * (2 * r ^ m) := mul_le_mul_of_nonneg_left hpair (hc i)
        _ = (2 * c i) * r ^ m := by ring
  have hmass :
      (∑ i : Fin (m + 1), if i.val = 0 then c i else 2 * c i) =
        c 0 + 2 * ∑ i : Fin (m + 1), if i.val = 0 then 0 else c i := by
    calc
      _ = (∑ i : Fin (m + 1), if i.val = 0 then c i else 0) +
          2 * ∑ i : Fin (m + 1), if i.val = 0 then 0 else c i := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : i.val = 0 <;> simp [hi]
      _ = _ := by
        simp only [Fin.val_eq_zero_iff, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  unfold laurentEval
  calc
    _ ≤ ∑ i : Fin (m + 1),
        ‖(if i.val = 0 then (c i : ℂ)
          else (c i : ℂ) * (z ^ (i.val : ℤ) + z ^ (-(i.val : ℤ))))‖ :=
      norm_sum_le _ _
    _ ≤ ∑ i : Fin (m + 1), (if i.val = 0 then c i else 2 * c i) * r ^ m :=
      Finset.sum_le_sum (fun i _ => hterm i)
    _ = _ := by rw [← Finset.sum_mul, hmass]

/-- A positive real-part lower bound and reciprocal norm upper bound control
the norm of the principal logarithm.  This helper does not fix an annulus radius. -/
theorem principal_log_norm_le_of_re_and_norm
    (w : ℂ) (a : ℝ) (ha : 0 < a) (hre : a ≤ w.re) (hnorm : ‖w‖ ≤ a⁻¹) :
    ‖Complex.log w‖ ≤ Real.log a⁻¹ + Real.pi / 2 := by
  have hlow : a ≤ ‖w‖ := hre.trans (Complex.re_le_norm w)
  have hnorm0 : 0 < ‖w‖ := lt_of_lt_of_le ha hlow
  have hloglow : -Real.log a⁻¹ ≤ Real.log ‖w‖ := by
    rw [Real.log_inv, neg_neg]
    exact Real.log_le_log ha hlow
  have hloghigh : Real.log ‖w‖ ≤ Real.log a⁻¹ :=
    Real.log_le_log hnorm0 hnorm
  have hlogabs : |Real.log ‖w‖| ≤ Real.log a⁻¹ :=
    abs_le.mpr ⟨hloglow, hloghigh⟩
  have harg : |Complex.arg w| ≤ Real.pi / 2 :=
    Complex.abs_arg_le_pi_div_two_iff.mpr (ha.le.trans hre)
  calc
    ‖Complex.log w‖ ≤ |(Complex.log w).re| + |(Complex.log w).im| :=
      Complex.norm_le_abs_re_add_abs_im _
    _ = |Real.log ‖w‖| + |Complex.arg w| := by rw [Complex.log_re, Complex.log_im]
    _ ≤ Real.log a⁻¹ + Real.pi / 2 := add_le_add hlogabs harg

/-- Generic principal-log analyticity and norm control on any set.  In
particular this can consume sharper annulus estimates without changing G16. -/
theorem principal_log_analyticOnNhd_of_re_and_norm
    (f : ℂ → ℂ) (S : Set ℂ) (a : ℝ) (ha : 0 < a)
    (hf : AnalyticOnNhd ℂ f S)
    (hre : ∀ z ∈ S, a ≤ (f z).re) (hnorm : ∀ z ∈ S, ‖f z‖ ≤ a⁻¹) :
    AnalyticOnNhd ℂ (fun z => Complex.log (f z)) S ∧
      (∀ z ∈ S, ‖Complex.log (f z)‖ ≤ Real.log a⁻¹ + Real.pi / 2) := by
  refine ⟨hf.clog ?_, ?_⟩
  · intro z hz
    exact Complex.mem_slitPlane_iff.mpr (Or.inl (lt_of_lt_of_le ha (hre z hz)))
  · intro z hz
    exact principal_log_norm_le_of_re_and_norm (f z) a ha (hre z hz) (hnorm z hz)

/-- G16: the principal logarithm of the normalized finite real Laurent profile
is analytic on the entire closed reciprocal annulus, with the explicit
`log (2 / α) + π / 2` bound, including `m = 0`. -/
theorem positive_profile_log_analytic
    (m : ℕ) (c : Fin (m + 1) → ℝ) (α r : ℝ)
    (hc : ∀ i, 0 ≤ c i) (hα : 0 < α) (hαone : α ≤ 1) (hr : 1 < r)
    (hmass : (c 0 + 2 * ∑ i : Fin (m + 1), if i.val = 0 then 0 else c i) = 1)
    (hcircle : ∀ z : ℂ, ‖z‖ = 1 → α ≤ (laurentEval c z).re)
    (hbudget : r ^ m - 1 ≤ α / 2) :
    let S : Set ℂ := {z | r⁻¹ ≤ ‖z‖ ∧ ‖z‖ ≤ r}
    AnalyticOnNhd ℂ (fun z => Complex.log (laurentEval c z)) S ∧
      (∀ z ∈ S, ‖Complex.log (laurentEval c z)‖ ≤ Real.log (2 / α) + Real.pi / 2) := by
  classical
  dsimp only
  let S : Set ℂ := {z | r⁻¹ ≤ ‖z‖ ∧ ‖z‖ ≤ r}
  change AnalyticOnNhd ℂ (fun z => Complex.log (laurentEval c z)) S ∧
    (∀ z ∈ S, ‖Complex.log (laurentEval c z)‖ ≤ Real.log (2 / α) + Real.pi / 2)
  have ha : 0 < α / 2 := by linarith
  have hr0 : 0 < r := lt_trans zero_lt_one hr
  have hbudgetMass :
      (c 0 + 2 * ∑ i : Fin (m + 1), if i.val = 0 then 0 else c i) *
        (r ^ m - 1) ≤ α / 2 := by
    simpa only [hmass, one_mul] using hbudget
  have hannulus := Qatlib.Concepts.LaurentPolys.ProfileFftBound.PositiveLaurentAnnulus.positive_profile_annulus m c α r hc hα hr hcircle hbudgetMass
  have hre : ∀ z ∈ S, α / 2 ≤ (laurentEval c z).re := by
    intro z hz
    exact (hannulus z hz.1 hz.2).2
  have hf : AnalyticOnNhd ℂ (laurentEval c) S := by
    intro z hz
    apply laurent_profile_analyticAt c
    exact norm_pos_iff.mp (lt_of_lt_of_le (inv_pos.mpr hr0) hz.1)
  have hpow : r ^ m ≤ (3 : ℝ) / 2 := by linarith
  have hreciprocal : (3 : ℝ) / 2 ≤ 2 / α := by
    apply (le_div_iff₀ hα).mpr
    nlinarith
  have hnorm : ∀ z ∈ S, ‖laurentEval c z‖ ≤ (α / 2)⁻¹ := by
    intro z hz
    have hn := laurent_profile_norm_le_mass_mul_pow m c r hc hr.le z hz.1 hz.2
    rw [hmass, one_mul] at hn
    simpa only [inv_div] using (hn.trans hpow).trans hreciprocal
  simpa only [inv_div] using
    principal_log_analyticOnNhd_of_re_and_norm (laurentEval c) S (α / 2) ha hf hre hnorm

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
