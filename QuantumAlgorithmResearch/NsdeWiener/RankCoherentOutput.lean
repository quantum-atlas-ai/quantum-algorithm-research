module

public import QuantumAlgorithmResearch.NsdeWiener.CoherentPathOutputError
public import Mathlib.Analysis.Normed.Module.Basic

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!

# Signed terminal directions and dyadic shell budgets

The estimates retain vector phases and control the squared error of a
finite path superposition using the masses of its terminal norm shells.
-/

namespace QuantumAlgorithmResearch.NsdeWiener

open scoped BigOperators

/-- Normalizing by positive norms preserves the signed directions. The
direction error is bounded by twice the physical error divided by the
norm of the reference vector. -/
public theorem normalized_direction_error_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x y : E) (hx : 0 < ‖x‖) (hy : 0 < ‖y‖) :
    ‖‖y‖⁻¹ • y - ‖x‖⁻¹ • x‖ ≤ 2 * ‖y - x‖ / ‖x‖ := by
  let yn : E := ‖y‖⁻¹ • y
  have hyn : ‖yn‖ = 1 := by
    dsimp only [yn]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hy.le),
      inv_mul_cancel₀ hy.ne']
  have hxRepr : ‖x‖ • (‖x‖⁻¹ • x) = x := by
    rw [smul_smul, mul_inv_cancel₀ hx.ne', one_smul]
  have hyRepr : ‖y‖ • yn = y := by
    dsimp only [yn]
    rw [smul_smul, mul_inv_cancel₀ hy.ne', one_smul]
  have hscaled :
      ‖x‖ • (yn - ‖x‖⁻¹ • x) = (y - x) + (‖x‖ - ‖y‖) • yn := by
    rw [smul_sub, hxRepr, sub_smul, hyRepr]
    abel
  have hreverse : |‖x‖ - ‖y‖| ≤ ‖y - x‖ := by
    rw [norm_sub_rev]
    exact abs_norm_sub_norm_le _ _
  have hbound : ‖x‖ * ‖yn - ‖x‖⁻¹ • x‖ ≤ 2 * ‖y - x‖ := by
    calc
      _ = ‖‖x‖ • (yn - ‖x‖⁻¹ • x)‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hx.le]
      _ = ‖(y - x) + (‖x‖ - ‖y‖) • yn‖ := by rw [hscaled]
      _ ≤ ‖y - x‖ + ‖(‖x‖ - ‖y‖) • yn‖ := norm_add_le _ _
      _ = ‖y - x‖ + |‖x‖ - ‖y‖| := by
        rw [norm_smul, Real.norm_eq_abs, hyn, mul_one]
      _ ≤ 2 * ‖y - x‖ := by linarith only [hreverse]
  apply (le_div_iff₀ hx).2
  change ‖yn - ‖x‖⁻¹ • x‖ * ‖x‖ ≤ _
  rw [mul_comm]
  exact hbound

/-- After selection, a uniform solver error is multiplied by the square
root of the input gain's second moment. A certified reference norm makes
the actual joint selected vector nonzero and bounds its signed
normalization error without dividing by individual path amplitudes. -/
public theorem normalized_joint_selected_error_le
    {I E F : Type*} [Fintype I] [NormedAddCommGroup E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (weight : I → ℝ) (branchError : I → E) (reference actual : F)
    (d radius moment : ℝ) (hw : ∀ i, 0 ≤ weight i) (hd : 0 ≤ d)
    (hMoment : (∑ i, weight i) ≤ moment) (hMomentNonneg : 0 ≤ moment)
    (hError : ∀ i, ‖branchError i‖ ≤ d)
    (hOrth : ‖actual - reference‖ ^ 2 = ∑ i, weight i * ‖branchError i‖ ^ 2)
    (hRadius : 0 < radius) (hRef : radius ≤ ‖reference‖)
    (hClose : d * Real.sqrt moment < radius) :
    0 < ‖actual‖ ∧
      ‖‖actual‖⁻¹ • actual - ‖reference‖⁻¹ • reference‖ ≤
        2 * d * Real.sqrt moment / radius := by
  have hSq : ‖actual - reference‖ ^ 2 ≤ (d * Real.sqrt moment) ^ 2 := by
    calc
      _ = ∑ i, weight i * ‖branchError i‖ ^ 2 := hOrth
      _ ≤ ∑ i, weight i * d ^ 2 := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (hError i) 2) (hw i)
      _ = (∑ i, weight i) * d ^ 2 := (Finset.sum_mul _ _ _).symm
      _ ≤ moment * d ^ 2 := mul_le_mul_of_nonneg_right hMoment (sq_nonneg d)
      _ = _ := by rw [mul_pow, Real.sq_sqrt hMomentNonneg, mul_comm]
  have hErrorNonneg : 0 ≤ d * Real.sqrt moment := mul_nonneg hd (Real.sqrt_nonneg _)
  have hDiff : ‖actual - reference‖ ≤ d * Real.sqrt moment :=
    (sq_le_sq₀ (norm_nonneg _) hErrorNonneg).mp hSq
  have hTriangle : ‖reference‖ ≤ ‖actual‖ + ‖actual - reference‖ := by
    calc
      _ = ‖actual - (actual - reference)‖ := by rw [sub_sub_cancel]
      _ ≤ _ := norm_sub_le _ _
  have hActual : 0 < ‖actual‖ := by
    linarith only [hTriangle, hRef, hDiff, hClose]
  have hRefPos : 0 < ‖reference‖ := hRadius.trans_le hRef
  refine ⟨hActual, ?_⟩
  calc
    _ ≤ 2 * ‖actual - reference‖ / ‖reference‖ :=
      normalized_direction_error_le reference actual hRefPos hActual
    _ ≤ 2 * (d * Real.sqrt moment) / ‖reference‖ :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hDiff (by norm_num)) hRefPos.le
    _ ≤ 2 * (d * Real.sqrt moment) / radius :=
      div_le_div_of_nonneg_left (mul_nonneg (by norm_num) hErrorNonneg) hRadius hRef
    _ = _ := by rw [mul_assoc]

/-- A signed direction error that doubles at each finer shell has a
squared coherent cost obtained by multiplying the shell mass ratio by
four. The weight outside the controlled shells pays the unit-vector
worst-case squared error. -/
public theorem coherent_dyadic_shell_squared_error_le
    {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
    (w : I → ℝ) (good : Finset I) (band : I → ℕ) (K : ℕ) (actual target : I → E)
    (amp decay delta : ℝ)
    (hw : ∀ i, 0 ≤ w i)
    (hactual : ∀ i, ‖actual i‖ ≤ 1) (htarget : ∀ i, ‖target i‖ ≤ 1)
    (hcover : ∀ i ∈ good, band i < K)
    (hgood : ∀ i ∈ good, ‖actual i - target i‖ ≤ amp * (2 : ℝ) ^ band i)
    (hmass : ∀ k < K, (∑ i ∈ good.filter (fun i => band i = k), w i) ≤ decay ^ k)
    (hbad : (∑ i ∈ Finset.univ \ good, w i) ≤ delta) :
    (∑ i, w i * ‖actual i - target i‖ ^ 2) ≤
      amp ^ 2 * (∑ k ∈ Finset.range K, (4 * decay) ^ k) + 4 * delta := by
  let term (i : I) := w i * ‖actual i - target i‖ ^ 2
  have hmaps : ∀ i ∈ good, band i ∈ Finset.range K :=
    fun i hi => Finset.mem_range.mpr (hcover i hi)
  have hband (k : ℕ) (hk : k ∈ Finset.range K) :
      (∑ i ∈ good.filter (fun i => band i = k), term i) ≤ amp ^ 2 * (4 * decay) ^ k := by
    calc
      _ ≤ ∑ i ∈ good.filter (fun i => band i = k), w i * (amp * (2 : ℝ) ^ k) ^ 2 := by
        apply Finset.sum_le_sum
        intro i hi
        obtain ⟨hig, hik⟩ := Finset.mem_filter.mp hi
        have hdir := hgood i hig
        rw [hik] at hdir
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) hdir 2) (hw i)
      _ = (∑ i ∈ good.filter (fun i => band i = k), w i) * (amp * (2 : ℝ) ^ k) ^ 2 := by
        rw [Finset.sum_mul]
      _ ≤ decay ^ k * (amp * (2 : ℝ) ^ k) ^ 2 :=
        mul_le_mul_of_nonneg_right (hmass k (Finset.mem_range.mp hk)) (sq_nonneg _)
      _ = amp ^ 2 * (4 * decay) ^ k := by
        have hscale : ((2 : ℝ) ^ k) ^ 2 = (4 : ℝ) ^ k := by
          rw [← pow_mul, Nat.mul_comm k 2, pow_mul] <;> norm_num
        rw [mul_pow, hscale, mul_pow]
        ring
  have hGoodSum : (∑ i ∈ good, term i) ≤
      amp ^ 2 * (∑ k ∈ Finset.range K, (4 * decay) ^ k) := by
    calc
      _ = ∑ k ∈ Finset.range K, ∑ i ∈ good.filter (fun i => band i = k), term i :=
        (Finset.sum_fiberwise_of_maps_to hmaps term).symm
      _ ≤ ∑ k ∈ Finset.range K, amp ^ 2 * (4 * decay) ^ k := Finset.sum_le_sum hband
      _ = _ := by rw [Finset.mul_sum]
  have hBadSum : (∑ i ∈ Finset.univ \ good, term i) ≤ 4 * delta := by
    calc
      _ ≤ ∑ i ∈ Finset.univ \ good, w i * 4 := by
        apply Finset.sum_le_sum
        intro i _
        have htwo : ‖actual i - target i‖ ≤ 2 := by
          calc
            _ ≤ ‖actual i‖ + ‖target i‖ := norm_sub_le _ _
            _ ≤ 1 + 1 := add_le_add (hactual i) (htarget i)
            _ = _ := by norm_num
        have hSquare : ‖actual i - target i‖ ^ 2 ≤ (2 : ℝ) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htwo 2
        have hFour : ‖actual i - target i‖ ^ 2 ≤ 4 :=
          hSquare.trans_eq (by norm_num)
        exact mul_le_mul_of_nonneg_left hFour (hw i)
      _ = (∑ i ∈ Finset.univ \ good, w i) * 4 := by rw [Finset.sum_mul]
      _ ≤ delta * 4 := mul_le_mul_of_nonneg_right hbad (by norm_num)
      _ = _ := by ring
  change (∑ i, term i) ≤ _
  rw [← Finset.sum_sdiff (f := term) (Finset.subset_univ good)]
  exact (add_le_add hBadSum hGoodSum).trans_eq (add_comm _ _)

end QuantumAlgorithmResearch.NsdeWiener
