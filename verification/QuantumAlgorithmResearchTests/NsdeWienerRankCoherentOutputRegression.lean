module

public import QuantumAlgorithmResearch.NsdeWiener.RankCoherentOutput

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strict consumer for the three-direction terminal shell regime
-/

public section

namespace QuantumAlgorithmResearchTests.NsdeWienerRankCoherentOutputRegression

open QuantumAlgorithmResearch.NsdeWiener
open scoped BigOperators

/-- With cubic small-ball shell masses, dyadic shells give a bound on the
weighted squared error of the actual signed normalizations that is
uniform in the number of resolved shells. -/
theorem coherent_rank_three_normalized_error
    {I E : Type*} [Fintype I] [DecidableEq I]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (w : I → ℝ) (good : Finset I) (band : I → ℕ) (K : ℕ)
    (x y : I → E) (v nu delta : ℝ) (hv : 0 < v) (hnu : 0 ≤ nu)
    (hw : ∀ i, 0 ≤ w i) (hx : ∀ i, 0 < ‖x i‖) (hy : ∀ i, 0 < ‖y i‖)
    (hcover : ∀ i ∈ good, band i < K)
    (hrad : ∀ i ∈ good, v / (2 : ℝ) ^ (band i + 1) ≤ ‖x i‖)
    (hnoise : ∀ i ∈ good, ‖y i - x i‖ ≤ nu)
    (hmass : ∀ k < K, (∑ i ∈ good.filter (fun i => band i = k), w i) ≤ (1 / 8 : ℝ) ^ k)
    (hbad : (∑ i ∈ Finset.univ \ good, w i) ≤ delta) :
    (∑ i, w i * ‖‖y i‖⁻¹ • y i - ‖x i‖⁻¹ • x i‖ ^ 2) ≤
      (4 * nu / v) ^ 2 * 2 + 4 * delta := by
  let actual (i : I) : E := ‖y i‖⁻¹ • y i
  let target (i : I) : E := ‖x i‖⁻¹ • x i
  have hunit (e : E) (he : 0 < ‖e‖) : ‖‖e‖⁻¹ • e‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr he.le),
      inv_mul_cancel₀ he.ne']
  have hdir (i : I) (hi : i ∈ good) : ‖actual i - target i‖ ≤ (4 * nu / v) * (2 : ℝ) ^ band i := by
    have hscale : 0 < v / (2 : ℝ) ^ (band i + 1) := by positivity
    calc
      _ ≤ 2 * ‖y i - x i‖ / ‖x i‖ :=
        normalized_direction_error_le (x i) (y i) (hx i) (hy i)
      _ ≤ 2 * nu / ‖x i‖ :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hnoise i hi) (by norm_num)) (hx i).le
      _ ≤ 2 * nu / (v / (2 : ℝ) ^ (band i + 1)) :=
        div_le_div_of_nonneg_left (mul_nonneg (by norm_num) hnu) hscale (hrad i hi)
      _ = _ := by
        rw [div_div_eq_mul_div, pow_succ]
        ring
  have h := coherent_dyadic_shell_squared_error_le w good band K actual target
    (4 * nu / v) (1 / 8) delta hw (fun i => hunit (y i) (hy i)) (fun i => hunit (x i) (hx i))
    hcover hdir hmass hbad
  rw [show (4 : ℝ) * (1 / 8) = 1 / 2 by norm_num] at h
  have hsum : (∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ k) ≤ 2 := by
    have hgeom := geom_sum_mul_of_le_one (x := (1 / 2 : ℝ)) (by norm_num) K
    have hpow : 0 ≤ (1 / 2 : ℝ) ^ K := pow_nonneg (by norm_num) _
    linarith only [hgeom, hpow]
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_left hsum (sq_nonneg _)) le_rfl)

/-- A two-label inverse-amplitude input with probabilities nine and
sixteen over twenty-five retains a valid joint selected state under
a one-sixteenth solver error on the smaller physical amplitude. -/
theorem normalized_inverse_gain_two_label_error :
    let reference : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then (12 / 25 : ℝ) else 2 / 5)
    let actual : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then (12 / 25 : ℝ) else 1 / 2)
    0 < ‖actual‖ ∧
      ‖‖actual‖⁻¹ • actual - ‖reference‖⁻¹ • reference‖ ≤ 1 / 2 := by
  let reference : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then (12 / 25 : ℝ) else 2 / 5)
  let actual : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then (12 / 25 : ℝ) else 1 / 2)
  let weight (i : Fin 2) : ℝ := if i = 0 then (9 / 25) * (8 / 5) ^ 2 else (16 / 25) * 2 ^ 2
  let branchError (i : Fin 2) : ℝ := if i = 0 then 0 else 1 / 16
  have hw (i : Fin 2) : 0 ≤ weight i := by
    by_cases hi : i = 0 <;> norm_num [weight, hi]
  have hError (i : Fin 2) : ‖branchError i‖ ≤ 1 / 16 := by
    by_cases hi : i = 0 <;> norm_num [branchError, hi, Real.norm_eq_abs]
  have hMoment : (∑ i, weight i) ≤ 4 := by
    norm_num [weight, Fin.sum_univ_two]
  have hOrth : ‖actual - reference‖ ^ 2 = ∑ i, weight i * ‖branchError i‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    change (∑ i : Fin 2,
      ((if i = 0 then (12 / 25 : ℝ) else 1 / 2) -
        (if i = 0 then (12 / 25 : ℝ) else 2 / 5)) ^ 2) =
      ∑ i, weight i * ‖branchError i‖ ^ 2
    norm_num [weight, branchError, Fin.sum_univ_two, Real.norm_eq_abs]
  have hRefSq : (1 / 2 : ℝ) ^ 2 ≤ ‖reference‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    change (1 / 2 : ℝ) ^ 2 ≤ ∑ i : Fin 2, (if i = 0 then (12 / 25 : ℝ) else 2 / 5) ^ 2
    norm_num [Fin.sum_univ_two]
  have hRef : (1 / 2 : ℝ) ≤ ‖reference‖ :=
    (sq_le_sq₀ (by norm_num) (norm_nonneg _)).mp hRefSq
  have hRoot : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hClose : (1 / 16 : ℝ) * Real.sqrt 4 < 1 / 2 := by
    rw [hRoot]
    norm_num
  have h := normalized_joint_selected_error_le weight branchError reference actual
    (1 / 16) (1 / 2) 4 hw (by norm_num) hMoment (by norm_num) hError hOrth
    (by norm_num) hRef hClose
  rw [show (2 : ℝ) * (1 / 16) * Real.sqrt 4 / (1 / 2) = 1 / 2 by rw [hRoot]; norm_num] at h
  exact h

end QuantumAlgorithmResearchTests.NsdeWienerRankCoherentOutputRegression
