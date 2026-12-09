module

public import Qatlib.Concepts.OrderedOracle.TiSdpBridge.LaurentGram
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Complex.BigOperators
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

@[expose] public section

open Qatlib.Concepts.OrderedOracle.TiSdpBridge

/-! # Second-order real radial control of symmetric Laurent profiles

The paired real coefficients cancel the odd radial contribution to the real
part.  On a reciprocal annulus their exact radial majorant is a hyperbolic
cosine.  This does not give a second-order bound for the complex difference:
that distinct, first-order estimate remains the statement of G11.

The statements retain zero bandwidth and allow an arbitrary real circle gap.
They do not assert an FFT implementation, a finite-bit cost, or novelty.
-/

set_option autoImplicit false
noncomputable section

namespace QuantumAlgorithmResearch.QSPZeroMarginDeflation

open scoped BigOperators


/-- The two reciprocal radial powers form an even hyperbolic cosine. -/
private theorem reciprocal_power_pair_cosh (t : ℝ) (ht : 0 < t) (k : ℕ) :
    t ^ k + (t⁻¹) ^ k = 2 * Real.cosh ((k : ℝ) * Real.log t) := by
  have he := Real.cosh_log (pow_pos ht k)
  rw [Real.log_pow, ← inv_pow] at he
  linarith

/-- A reciprocal annulus controls both signs of the logarithmic radius. -/
private theorem reciprocal_power_pair_bounds {m : ℕ} (r t : ℝ)
    (hr : 1 ≤ r) (ht : 0 < t) (htl : r⁻¹ ≤ t) (htu : t ≤ r)
    (k : ℕ) (hk : k ≤ m) :
    2 ≤ t ^ k + (t⁻¹) ^ k ∧
      t ^ k + (t⁻¹) ^ k ≤ 2 * Real.cosh ((m : ℝ) * Real.log r) := by
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hlr : 0 ≤ Real.log r := Real.log_nonneg hr
  have hll : -Real.log r ≤ Real.log t := by
    simpa only [Real.log_inv] using Real.log_le_log (inv_pos.mpr hr0) htl
  have hlu : Real.log t ≤ Real.log r := Real.log_le_log ht htu
  have hlog : |Real.log t| ≤ Real.log r := abs_le.mpr ⟨hll, hlu⟩
  have harg : |(k : ℝ) * Real.log t| ≤ |(m : ℝ) * Real.log r| := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg k),
      abs_of_nonneg (mul_nonneg (Nat.cast_nonneg m) hlr)]
    calc
      (k : ℝ) * |Real.log t| ≤ (k : ℝ) * Real.log r :=
        mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg k)
      _ ≤ (m : ℝ) * Real.log r :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hlr
  have hcosh := Real.cosh_le_cosh.mpr harg
  rw [reciprocal_power_pair_cosh t ht k]
  constructor
  · linarith [Real.one_le_cosh ((k : ℝ) * Real.log t)]
  · linarith

/-- Inversion preserves the real part of a power of a circle point. -/
private theorem circle_inverse_power_re (u : ℂ) (hu : ‖u‖ = 1) (k : ℕ) :
    ((u⁻¹) ^ k).re = (u ^ k).re := by
  have huk : ‖u ^ k‖ = 1 := by rw [norm_pow, hu, one_pow]
  rw [inv_pow, Complex.inv_eq_conj huk, Complex.conj_re]

/-- Exact real-part identity for a paired radial rescaling. -/
private theorem symmetric_power_radial_re (t : ℝ) (u : ℂ) (hu : ‖u‖ = 1)
    (k : ℕ) :
    (((t : ℂ) * u) ^ k + (((t : ℂ) * u)⁻¹) ^ k).re =
      (t ^ k + (t⁻¹) ^ k) * (u ^ k).re := by
  have hi : ((t : ℂ) * u)⁻¹ = ((t⁻¹ : ℝ) : ℂ) * u⁻¹ := by
    rw [mul_inv, ← Complex.ofReal_inv]
  rw [hi, mul_pow, mul_pow, ← Complex.ofReal_pow, ← Complex.ofReal_pow,
    Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
    circle_inverse_power_re u hu k]
  ring

/-- G17: finite nonnegative real symmetric coefficients have an even,
second-order real radial bias on a reciprocal annulus, transport an arbitrary
circle gap with that bias, and satisfy the matching hyperbolic-cosine norm
majorant.  The coefficient mass is literal and `m = 0` needs no division. -/
theorem symmetric_profile_second_order_annulus
    (m : ℕ) (c : Fin (m + 1) → ℝ) (κ r : ℝ)
    (hc : ∀ i, 0 ≤ c i) (hr : 1 < r)
    (hcircle : ∀ u : ℂ, ‖u‖ = 1 → κ ≤ (laurentEval c u).re) :
    let M := c 0 + 2 * ∑ i : Fin (m + 1), if i.val = 0 then 0 else c i
    ∀ z : ℂ, r⁻¹ ≤ ‖z‖ → ‖z‖ ≤ r →
      |(laurentEval c z).re - (laurentEval c (z / (‖z‖ : ℂ))).re| ≤
        M * (Real.cosh ((m : ℝ) * Real.log r) - 1) ∧
      κ - M * (Real.cosh ((m : ℝ) * Real.log r) - 1) ≤ (laurentEval c z).re ∧
      ‖laurentEval c z‖ ≤ M * Real.cosh ((m : ℝ) * Real.log r) := by
  classical
  dsimp only
  intro z hzl hzh
  let M := c 0 + 2 * ∑ i : Fin (m + 1), if i.val = 0 then 0 else c i
  let C := Real.cosh ((m : ℝ) * Real.log r)
  let D := C - 1
  let t := ‖z‖
  let u := z / (‖z‖ : ℂ)
  let f (i : Fin (m + 1)) (w : ℂ) : ℂ :=
    if i.val = 0 then (c i : ℂ)
      else (c i : ℂ) * (w ^ (i.val : ℤ) + w ^ (-(i.val : ℤ)))
  change |(laurentEval c z).re - (laurentEval c u).re| ≤ M * D ∧
    κ - M * D ≤ (laurentEval c z).re ∧ ‖laurentEval c z‖ ≤ M * C
  have hr0 : 0 < r := lt_trans zero_lt_one hr
  have ht : 0 < t := lt_of_lt_of_le (inv_pos.mpr hr0) hzl
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hu : ‖u‖ = 1 := by
    dsimp only [u]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z)]
    exact div_self ht.ne'
  have hzu : z = (t : ℂ) * u := by
    dsimp only [u, t]
    exact (mul_div_cancel₀ z htC).symm
  have hC : 1 ≤ C := Real.one_le_cosh _
  have hD : 0 ≤ D := sub_nonneg.mpr hC
  have hpair (k : ℕ) (hk : k ≤ m) :
      2 ≤ t ^ k + (t⁻¹) ^ k ∧ t ^ k + (t⁻¹) ^ k ≤ 2 * C :=
    reciprocal_power_pair_bounds r t hr.le ht hzl hzh k hk
  have hzre (k : ℕ) :
      (z ^ (k : ℤ) + z ^ (-(k : ℤ))).re =
        (t ^ k + (t⁻¹) ^ k) * (u ^ k).re := by
    simp only [_root_.zpow_neg, zpow_natCast, ← inv_pow]
    rw [hzu]
    exact symmetric_power_radial_re t u hu k
  have hure (k : ℕ) :
      (u ^ (k : ℤ) + u ^ (-(k : ℤ))).re = 2 * (u ^ k).re := by
    simp only [_root_.zpow_neg, zpow_natCast, ← inv_pow, Complex.add_re,
      circle_inverse_power_re u hu k]
    ring
  have huabs (k : ℕ) : |(u ^ k).re| ≤ 1 := by
    simpa only [norm_pow, hu, one_pow] using Complex.abs_re_le_norm (u ^ k)
  have hmass :
      (∑ i : Fin (m + 1), if i.val = 0 then 0 else 2 * c i) =
        2 * ∑ i : Fin (m + 1), if i.val = 0 then 0 else c i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i.val = 0 <;> simp [hi]
  have hcentral : (∑ i : Fin (m + 1), if i.val = 0 then c i else 0) = c 0 := by
    simp
  have htotal : (∑ i : Fin (m + 1), if i.val = 0 then c i else 2 * c i) = M := by
    calc
      _ = (∑ i : Fin (m + 1), if i.val = 0 then c i else 0) +
          (∑ i : Fin (m + 1), if i.val = 0 then 0 else 2 * c i) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : i.val = 0 <;> simp [hi]
      _ = M := by rw [hcentral, hmass]
  have hterm_re (i : Fin (m + 1)) :
      |(f i z).re - (f i u).re| ≤ (if i.val = 0 then 0 else 2 * c i) * D := by
    dsimp only [f]
    by_cases hi : i.val = 0
    · simp only [hi, if_true, sub_self, abs_zero, zero_mul, le_refl]
    · simp only [hi, if_false, Complex.re_ofReal_mul, hzre, hure]
      have hik : i.val ≤ m := by have hiLt := i.isLt; omega
      have hp := hpair i.val hik
      have hP : 0 ≤ t ^ i.val + (t⁻¹) ^ i.val - 2 := by linarith [hp.1]
      have hPD : t ^ i.val + (t⁻¹) ^ i.val - 2 ≤ 2 * D := by
        dsimp only [D]
        linarith [hp.2]
      have he :
          c i * ((t ^ i.val + (t⁻¹) ^ i.val) * (u ^ i.val).re) -
            c i * (2 * (u ^ i.val).re) =
          (c i * (t ^ i.val + (t⁻¹) ^ i.val - 2)) * (u ^ i.val).re := by ring
      rw [he, abs_mul, abs_mul, abs_of_nonneg (hc i), abs_of_nonneg hP]
      calc
        _ ≤ (c i * (t ^ i.val + (t⁻¹) ^ i.val - 2)) * 1 :=
          mul_le_mul_of_nonneg_left (huabs i.val) (mul_nonneg (hc i) hP)
        _ ≤ (2 * c i) * D := by
          rw [mul_one]
          calc
            _ ≤ c i * (2 * D) := mul_le_mul_of_nonneg_left hPD (hc i)
            _ = _ := by ring
  have hdiff : |(laurentEval c z).re - (laurentEval c u).re| ≤ M * D := by
    change |(∑ i : Fin (m + 1), f i z).re - (∑ i : Fin (m + 1), f i u).re| ≤ _
    rw [Complex.re_sum, Complex.re_sum, ← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ i : Fin (m + 1), |(f i z).re - (f i u).re| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin (m + 1), (if i.val = 0 then 0 else 2 * c i) * D :=
        Finset.sum_le_sum (fun i _ => hterm_re i)
      _ = (2 * ∑ i : Fin (m + 1), if i.val = 0 then 0 else c i) * D := by
        rw [← Finset.sum_mul, hmass]
      _ ≤ M * D := by
        apply mul_le_mul_of_nonneg_right ?_ hD
        dsimp only [M]
        linarith [hc 0]
  have hterm_norm (i : Fin (m + 1)) :
      ‖f i z‖ ≤ (if i.val = 0 then c i else 2 * c i) * C := by
    dsimp only [f]
    by_cases hi : i.val = 0
    · simp only [hi, if_true]
      rw [Complex.norm_real, Real.norm_of_nonneg (hc i)]
      calc
        c i = c i * 1 := by ring
        _ ≤ c i * C := mul_le_mul_of_nonneg_left hC (hc i)
    · simp only [hi, if_false]
      have hik : i.val ≤ m := by have hiLt := i.isLt; omega
      have hp := (hpair i.val hik).2
      have hnp : ‖z ^ (i.val : ℤ) + z ^ (-(i.val : ℤ))‖ ≤ 2 * C := by
        simp only [_root_.zpow_neg, zpow_natCast, ← inv_pow]
        calc
          _ ≤ ‖z ^ i.val‖ + ‖(z⁻¹) ^ i.val‖ := norm_add_le _ _
          _ = t ^ i.val + (t⁻¹) ^ i.val := by rw [norm_pow, norm_pow, norm_inv]
          _ ≤ 2 * C := hp
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hc i)]
      calc
        _ ≤ c i * (2 * C) := mul_le_mul_of_nonneg_left hnp (hc i)
        _ = (2 * c i) * C := by ring
  have hnorm : ‖laurentEval c z‖ ≤ M * C := by
    change ‖∑ i : Fin (m + 1), f i z‖ ≤ _
    calc
      _ ≤ ∑ i : Fin (m + 1), ‖f i z‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin (m + 1), (if i.val = 0 then c i else 2 * c i) * C :=
        Finset.sum_le_sum (fun i _ => hterm_norm i)
      _ = M * C := by rw [← Finset.sum_mul, htotal]
  refine ⟨hdiff, ?_, hnorm⟩
  have hlower := (abs_le.mp hdiff).1
  have hgap := hcircle u hu
  linarith

end QuantumAlgorithmResearch.QSPZeroMarginDeflation
