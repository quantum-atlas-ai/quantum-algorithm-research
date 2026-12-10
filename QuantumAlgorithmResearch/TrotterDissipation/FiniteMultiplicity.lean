module

public import QuantumAlgorithmResearch.TrotterDissipation.FiniteMultiplicityModel
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Qatlib.Concepts.MixedFidelity.FidelityMetric.ComplexArrowTraceNorm.BlockDefs

@[expose] public section

/-!
# Finite-error scalar multiplicity elimination

The scalar elimination of Sections 7.1 and the multiplicity appendix.  This
module does not assert the superoperator twirling or matrix trace-norm bridges.
The root used below is obtained by the intermediate value theorem, so the
remaining leakage is chosen once, before the input weight is quantified.
-/

set_option autoImplicit false
noncomputable section
namespace QuantumAlgorithmResearch.TrotterDissipation.FiniteMultiplicity

lemma sqrt_sq_add_le_shift (x y q : ℝ) (hxy : x ≤ y) (hq : 0 ≤ q) :
    Real.sqrt (x ^ 2 + q) ≤ y - x + Real.sqrt (y ^ 2 + q) := by
  have hs := Real.sqrt_nonneg (y ^ 2 + q)
  have hsq := Real.sq_sqrt (show 0 ≤ y ^ 2 + q by positivity)
  have hy : -y ≤ Real.sqrt (y ^ 2 + q) := by
    exact (neg_le_abs y).trans (Real.abs_le_sqrt (by linarith))
  apply (Real.sqrt_le_left (by linarith :
    0 ≤ y - x + Real.sqrt (y ^ 2 + q))).2
  nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (show 0 ≤ Real.sqrt (y ^ 2 + q) + y by linarith)]

lemma errorNumerator_mono_mass (ell mass₁ mass₂ z2 : ℝ)
    (hmass : mass₁ ≤ mass₂) (hz2 : 0 ≤ z2) :
    Qatlib.Concepts.MixedFidelity.FidelityMetric.ComplexArrowTraceNorm.errorNumerator ell mass₁ z2 ≤ Qatlib.Concepts.MixedFidelity.FidelityMetric.ComplexArrowTraceNorm.errorNumerator ell mass₂ z2 := by
  unfold Qatlib.Concepts.MixedFidelity.FidelityMetric.ComplexArrowTraceNorm.errorNumerator
  apply max_le_max hmass
  have h := sqrt_sq_add_le_shift (2 * ell + mass₁) (2 * ell + mass₂)
    (4 * z2) (by linarith) (by positivity)
  linarith

lemma errorNumerator_mono_square (ell₁ ell₂ mass₁ mass₂ z2 : ℝ)
    (hmass : mass₁ ≤ mass₂)
    (hsq : (2 * ell₁ + mass₁) ^ 2 ≤ (2 * ell₂ + mass₂) ^ 2) :
    Qatlib.Concepts.MixedFidelity.FidelityMetric.ComplexArrowTraceNorm.errorNumerator ell₁ mass₁ z2 ≤ Qatlib.Concepts.MixedFidelity.FidelityMetric.ComplexArrowTraceNorm.errorNumerator ell₂ mass₂ z2 := by
  unfold Qatlib.Concepts.MixedFidelity.FidelityMetric.ComplexArrowTraceNorm.errorNumerator
  apply max_le_max hmass
  have h := Real.sqrt_le_sqrt (show
    (2 * ell₁ + mass₁) ^ 2 + 4 * z2 ≤
      (2 * ell₂ + mass₂) ^ 2 + 4 * z2 by linarith)
  linarith

/-- The positive interior root is proved to exist, not supplied as a hypothesis. -/
lemma reverse_root (k A e b : ℝ) (hk : 1 ≤ k) (he : 0 < e) (hb : 0 < b) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧
      2 * A * r * (1 - r) - (k + 1) * e * r + 2 * b * (1 - r) = 0 := by
  let f : ℝ → ℝ := fun r =>
    2 * A * r * (1 - r) - (k + 1) * e * r + 2 * b * (1 - r)
  have hcont : ContinuousOn f (Set.Icc 0 1) := by
    dsimp [f]
    fun_prop
  have hf0 : 0 < f 0 := by dsimp [f]; nlinarith
  have hf1 : f 1 < 0 := by
    dsimp [f]
    nlinarith [mul_pos (show 0 < k + 1 by linarith) he]
  obtain ⟨r, hr, hroot⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1)
    hcont (show (0 : ℝ) ∈ Set.Icc (f 1) (f 0) from ⟨hf1.le, hf0.le⟩)
  refine ⟨r, ?_, ?_, hroot⟩
  · by_contra h
    have : r = 0 := le_antisymm (le_of_not_gt h) hr.1
    subst r
    linarith
  · by_contra h
    have : r = 1 := le_antisymm hr.2 (le_of_not_gt h)
    subst r
    linarith

/-- Pure real-parameter form of reverse-leakage elimination. -/
lemma reverse_leakage_square (k A e b : ℝ) (hk : 1 ≤ k) (hA : 0 ≤ A)
    (he : 0 ≤ e) (hb : 0 ≤ b) :
    ∃ e' : ℝ, 0 ≤ e' ∧ e' ≤ e ∧ ∀ w : ℝ, 0 ≤ w → w ≤ 1 →
      (2 * A * w * (1 - w) - (k + 1) * e' * w) ^ 2 ≤
      (2 * A * w * (1 - w) - (k + 1) * e * w + 2 * b * (1 - w)) ^ 2 := by
  by_cases hb0 : b = 0
  · refine ⟨e, he, le_rfl, ?_⟩
    intro w hw hw1
    simp [hb0]
  by_cases he0 : e = 0
  · refine ⟨0, le_rfl, by simp [he0], ?_⟩
    intro w hw hw1
    have hv : 0 ≤ 1 - w := sub_nonneg.mpr hw1
    have hbase : 0 ≤ 2 * A * w * (1 - w) := by positivity
    have hbterm : 0 ≤ 2 * b * (1 - w) := by positivity
    simp only [he0, mul_zero, zero_mul, sub_zero]
    exact (sq_le_sq₀ hbase (add_nonneg hbase hbterm)).2 (by linarith)
  obtain ⟨r, hr, hr1, hroot⟩ := reverse_root k A e b hk
    (lt_of_le_of_ne he (Ne.symm he0)) (lt_of_le_of_ne hb (Ne.symm hb0))
  have hkpos : 0 < k + 1 := by linarith
  have hrnonneg : 0 ≤ 1 - r := sub_nonneg.mpr hr1.le
  let e' := 2 * A * (1 - r) / (k + 1)
  have he' : 0 ≤ e' := by dsimp [e']; positivity
  have he'eq : (k + 1) * e' = 2 * A * (1 - r) := by
    dsimp [e']
    field_simp [ne_of_gt hkpos]
  have hbr : 0 ≤ b / r := div_nonneg hb hr.le
  have hdiv : (b / r) * r = b := div_mul_cancel₀ b (ne_of_gt hr)
  have hrel : (k + 1) * e = 2 * A * (1 - r) + 2 * (b / r) * (1 - r) := by
    apply (mul_right_cancel₀ (ne_of_gt hr))
    linear_combination -hroot - 2 * (1 - r) * hdiv
  have he'le : e' ≤ e := by
    have hnonneg : 0 ≤ 2 * (b / r) * (1 - r) := by positivity
    apply (mul_le_mul_iff_left₀ hkpos).mp
    linarith [hrel, he'eq]
  refine ⟨e', he', he'le, ?_⟩
  intro w hw hw1
  have hS' : 2 * A * w * (1 - w) - (k + 1) * e' * w =
      (2 * A * w) * (r - w) := by linear_combination -w * he'eq
  have hS : 2 * A * w * (1 - w) - (k + 1) * e * w + 2 * b * (1 - w) =
      (2 * A * w + 2 * (b / r)) * (r - w) := by
    linear_combination -w * hrel + (2 * w - 2) * hdiv
  apply sq_le_sq.mpr
  rw [hS', hS, abs_mul (2 * A * w) (r - w),
    abs_mul (2 * A * w + 2 * (b / r)) (r - w),
    abs_of_nonneg (show 0 ≤ 2 * A * w by positivity),
    abs_of_nonneg (show 0 ≤ 2 * A * w + 2 * (b / r) by positivity)]
  exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg (r - w))

/-- Eliminate both leakage directions in the frozen complete scalar error.
The witness precedes the universal input weight.  No sign of `c` is assumed. -/
theorem finite_elimination (m : ℕ) (hm : 1 ≤ m) (C e b n c : ℝ)
    (hC : 1 ≤ C) (he : 0 ≤ e) (hb : 0 ≤ b) (hn : 0 ≤ n)
    (ha : 0 ≤ C - (m : ℝ) * e)
    (hd : 0 ≤ 1 - b - ((m : ℝ) - 1 / (m : ℝ)) * n)
    (hc : c ^ 2 ≤ (C - (m : ℝ) * e) *
      (1 - b - ((m : ℝ) - 1 / (m : ℝ)) * n)) :
    ∃ e' : ℝ, 0 ≤ e' ∧ e' ≤ e ∧ 0 ≤ C - (m : ℝ) * e' ∧
      c ^ 2 ≤ C - (m : ℝ) * e' ∧ ∀ w : ℝ, 0 ≤ w → w ≤ 1 →
        err m C e' 0 0 c w ≤ err m C e b n c w := by
  have hk : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hkpos : (0 : ℝ) < (m : ℝ) := by linarith
  have hinv : 1 / (m : ℝ) ≤ 1 := (div_le_one hkpos).2 hk
  have hcoef : 0 ≤ (m : ℝ) - 1 / (m : ℝ) := by linarith
  have hdle : 1 - b - ((m : ℝ) - 1 / (m : ℝ)) * n ≤ 1 := by
    nlinarith [mul_nonneg hcoef hn]
  have hd_interval : 1 - b - ((m : ℝ) - 1 / (m : ℝ)) * n ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨hd, hdle⟩
  have hcbase : c ^ 2 ≤ C - (m : ℝ) * e :=
    hc.trans (mul_le_of_le_one_right ha hd_interval.2)
  obtain ⟨e', he', he'le, hsq⟩ := reverse_leakage_square (m : ℝ) (C - 1) e b
    hk (sub_nonneg.mpr hC) he hb
  have hae : C - (m : ℝ) * e ≤ C - (m : ℝ) * e' := by
    nlinarith [mul_nonneg hkpos.le (sub_nonneg.mpr he'le)]
  refine ⟨e', he', he'le, ha.trans hae, hcbase.trans hae, ?_⟩
  intro w hw hw1
  have hv : 0 ≤ 1 - w := sub_nonneg.mpr hw1
  have hQ : 0 < Q C w := by unfold Q; nlinarith [mul_nonneg (sub_nonneg.mpr hC) hw]
  have hz : 0 ≤ (c - Q C w) ^ 2 * w * (1 - w) := by positivity
  have hR : R m e' 0 w ≤ R m e 0 w := by
    simpa [R] using mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right he'le hw)
      (show 0 ≤ (m : ℝ) - 1 by linarith)
  have hRn : R m e 0 w ≤ R m e n w := by
    simpa [R] using mul_le_mul_of_nonneg_left
      (show e * w ≤ e * w + n * (1 - w) by nlinarith [mul_nonneg hn hv])
      (show 0 ≤ (m : ℝ) - 1 by linarith)
  have hS : (2 * L m C e' 0 w + R m e' 0 w) ^ 2 ≤
      (2 * L m C e b w + R m e 0 w) ^ 2 := by
    convert hsq w hw hw1 using 1 <;> congr 1 <;> unfold L R <;> ring
  unfold err
  apply (div_le_div_iff_of_pos_right hQ).2
  exact (errorNumerator_mono_square _ _ _ _ _ hR hS).trans
    (errorNumerator_mono_mass _ _ _ _ hRn hz)

end QuantumAlgorithmResearch.TrotterDissipation.FiniteMultiplicity
