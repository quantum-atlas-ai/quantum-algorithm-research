module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!

# Joint signed coordinate readout

A shared constant arm interferes with each coordinate at once. The
coordinate outcome has one nonzero entry, and the change in the mean
is controlled by one norm on the complete cross-amplitude vector.
-/

namespace QuantumAlgorithmResearch.NsdeWiener

open scoped BigOperators ComplexConjugate

/-- The unconditional weight of a signed coordinate outcome after splitting
the constant arm with amplitude \(s^{-1}\) and mixing the two arm labels. -/
public noncomputable def jointCoordinateWeight (s : ℝ) (a b : ℂ) (plus : Bool) : ℝ :=
  if plus then ‖(↑(s⁻¹) : ℂ) * a + b‖ ^ 2 / 2
  else ‖(↑(s⁻¹) : ℂ) * a - b‖ ^ 2 / 2

/-- The difference of the two Born weights recovers the signed cross
amplitude. Their sum is the allocated reference mass plus the signal mass. -/
public theorem joint_coordinate_weight_moments
    (s A : ℝ) (hs : 0 < s) (a b : ℂ) :
    A * s * (jointCoordinateWeight s a b true - jointCoordinateWeight s a b false) =
      2 * A * (conj a * b).re ∧
    jointCoordinateWeight s a b true + jointCoordinateWeight s a b false =
      ‖a‖ ^ 2 / s ^ 2 + ‖b‖ ^ 2 := by
  have hSymm : (a * conj b).re = (conj a * b).re := by
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have hRe : (((↑(s⁻¹) : ℂ) * a) * conj b).re = s⁻¹ * (conj a * b).re := by
    rw [mul_assoc, Complex.re_ofReal_mul, hSymm]
  have hMass : Complex.normSq ((↑(s⁻¹) : ℂ) * a) = ‖a‖ ^ 2 / s ^ 2 := by
    rw [← Complex.sq_norm, Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr hs.le), mul_pow, inv_pow, div_eq_mul_inv]
    ring
  constructor
  · change A * s * (‖(↑(s⁻¹) : ℂ) * a + b‖ ^ 2 / 2 - ‖(↑(s⁻¹) : ℂ) * a - b‖ ^ 2 / 2) = _
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_add, Complex.normSq_sub, hRe]
    field_simp [hs.ne']; ring
  · change ‖(↑(s⁻¹) : ℂ) * a + b‖ ^ 2 / 2 + ‖(↑(s⁻¹) : ℂ) * a - b‖ ^ 2 / 2 = _
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_add, Complex.normSq_sub, hMass,
      ← Complex.sq_norm b]
    ring

/-- A successful shot returns one signed coordinate of magnitude
\(A s\). Its unconditional squared Euclidean moment is bounded by
\(A^2\) times the padded number of physical labels. -/
public theorem joint_coordinate_second_moment_le
    {I : Type*} [Fintype I] (s A : ℝ) (hs : 0 < s)
    (hCard : s ^ 2 = (Fintype.card I : ℝ)) (a : ℂ) (b : I → ℂ)
    (hNorm : ‖a‖ ^ 2 + ∑ i, ‖b i‖ ^ 2 ≤ 1) :
    (∑ i, (A * s) ^ 2 *
      (jointCoordinateWeight s a (b i) true + jointCoordinateWeight s a (b i) false)) ≤
      A ^ 2 * (Fintype.card I : ℝ) := by
  have hc : (∑ _ : I, ‖a‖ ^ 2 / s ^ 2) = ‖a‖ ^ 2 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hCard]
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ (pow_ne_zero 2 hs.ne')]
  have hMass :
      (∑ i, (jointCoordinateWeight s a (b i) true + jointCoordinateWeight s a (b i) false)) =
        ‖a‖ ^ 2 + ∑ i, ‖b i‖ ^ 2 := by
    have hPair (i : I) :=
      (joint_coordinate_weight_moments s A hs a (b i)).2
    simp_rw [hPair]
    rw [Finset.sum_add_distrib, hc]
  calc
    _ = (A * s) ^ 2 * (‖a‖ ^ 2 + ∑ i, ‖b i‖ ^ 2) := by
      rw [← Finset.mul_sum, hMass]
    _ ≤ (A * s) ^ 2 * 1 := mul_le_mul_of_nonneg_left hNorm (sq_nonneg _)
    _ = _ := by rw [mul_one, mul_pow, hCard]

/-- Perturbing the selected arm state changes its complete complex
cross-amplitude vector by at most twice the selected-state tolerance. -/
public theorem joint_cross_amplitude_error_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (a aNew : ℂ) (b bNew : E) (xi : ℝ)
    (ha : ‖aNew‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (hda : ‖aNew - a‖ ≤ xi) (hdb : ‖bNew - b‖ ≤ xi) :
    ‖conj aNew • bNew - conj a • b‖ ≤ 2 * xi := by
  have hxi : 0 ≤ xi := (norm_nonneg _).trans hda
  have hsplit :
      conj aNew • bNew - conj a • b =
        conj aNew • (bNew - b) + conj (aNew - a) • b := by
    rw [map_sub, smul_sub, sub_smul]
    abel
  rw [hsplit]
  calc
    _ ≤ ‖conj aNew • (bNew - b)‖ + ‖conj (aNew - a) • b‖ := norm_add_le _ _
    _ = ‖aNew‖ * ‖bNew - b‖ + ‖aNew - a‖ * ‖b‖ := by
      simp only [norm_smul, Complex.norm_conj]
    _ ≤ 1 * xi + xi * 1 :=
      add_le_add (mul_le_mul ha hdb (norm_nonneg _) (by norm_num))
        (mul_le_mul hda hb (norm_nonneg _) hxi)
    _ = _ := by ring

end QuantumAlgorithmResearch.NsdeWiener
