module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset Filter Polynomial
open scoped BigOperators Topology

namespace HamTExtension

@[expose] public noncomputable section

/-- Geometric scale for the Seeley reflection series. -/
def dyadic (k : ℕ) : ℝ := (1 / 2) ^ k

/-- The actual interpolation weight at node (-2^j), padded by zero. -/
def finiteReflection (R j : ℕ) : ℝ :=
  if j ≤ R then ∏ k ∈ (range (R+1)).erase j,
    (1 + (2 : ℝ)^k) / (2^k - 2^j) else 0

/-- Distinct dyadic nodes support exact interpolation of all monomials up to degree (R). -/
theorem finite_reflection_moment {R m : ℕ} (hm : m ≤ R) :
    ∑ j ∈ range (R+1), finiteReflection R j * (-(2 : ℝ)^j)^m = 1 := by
  let v : ℕ → ℝ := fun j => -(2 : ℝ)^j
  have hv : Set.InjOn v (range (R+1)) := by
    intro i _ j _ hij
    exact (pow_right_strictMono₀ (show 1 < (2 : ℝ) by norm_num)).injective (neg_inj.mp hij)
  have hd : (X^m : ℝ[X]).degree < #(range (R+1)) := by
    rw [degree_X_pow, card_range]
    exact_mod_cast (show m < R+1 by omega)
  have h := congrArg (Polynomial.eval (1 : ℝ)) (Lagrange.eq_interpolate hv hd)
  rw [Lagrange.interpolate_apply, eval_finsetSum] at h
  simp only [eval_pow, eval_X, one_pow, eval_mul, eval_C, Lagrange.basis, eval_prod,
    Lagrange.basisDivisor, eval_sub] at h
  rw [h]
  apply sum_congr rfl
  intro j hj
  have hjR : j ≤ R := by have := mem_range.mp hj; omega
  rw [finiteReflection, ite_eq_left hjR, mul_comm]
  congr 1
  apply prod_congr rfl
  intro k hk
  simp only [v]
  ring

/-- A dyadic scale is strictly positive. -/
private theorem dyadic_pos (k : ℕ) : 0 < dyadic k := by unfold dyadic; positivity

/-- A shifted dyadic scale is at most one half. -/
private theorem dyadic_succ_le (k : ℕ) : dyadic (k+1) ≤ 1/2 := by
  unfold dyadic
  simpa using pow_le_pow_of_le_one (by norm_num : 0 ≤ (1/2 : ℝ)) (by norm_num : (1/2 : ℝ) ≤ 1)
    (show 1 ≤ k+1 by omega)

/-- The geometric tail starting at (1/2) sums to one. -/
private theorem dyadic_succ_sum :
    HasSum (fun k : ℕ => dyadic (k+1)) 1 := by
  have h := (hasSum_geometric_of_lt_one (by norm_num : 0 ≤ (1/2 : ℝ))
    (by norm_num : (1/2 : ℝ) < 1)).mul_right (1/2)
  convert h using 1
  · funext k
    simp [dyadic, pow_succ]
  · norm_num

/-- The geometric series starting at one sums to two. -/
private theorem dyadic_sum : HasSum dyadic 2 := by
  unfold dyadic
  convert hasSum_geometric_of_lt_one (by norm_num : 0 ≤ (1/2 : ℝ))
    (by norm_num : (1/2 : ℝ) < 1) using 1
  norm_num

/-- The positive tail factor at node (k=j+r+1) after scaling out (2^k). -/
def tailFactor (j r : ℕ) : ℝ := (1 + dyadic (j+r+1)) / (1 - dyadic (r+1))

/-- The signed product from nodes strictly below the chosen node. -/
def leftFactor (j : ℕ) : ℝ :=
  ∏ k ∈ range j, (1 + (2 : ℝ)^k) / (2^k - 2^j)

/-- Splitting the interpolation product at its missing node isolates a convergent tail. -/
theorem finite_reflection_split {R j : ℕ} (hj : j ≤ R) :
    finiteReflection R j = leftFactor j * ∏ r ∈ range (R-j), tailFactor j r := by
  let f : ℕ → ℝ := fun k => if k = j then 1 else (1 + (2 : ℝ)^k) / (2^k - 2^j)
  have hs : finiteReflection R j = ∏ k ∈ range (R+1), f k := by
    rw [finiteReflection, ite_eq_left hj, ← prod_erase_mul _ f (show j ∈ range (R+1) by simp; omega)]
    simp only [f, ite_true, mul_one]
    apply prod_congr rfl
    intro k hk
    rw [ite_eq_right (mem_erase.mp hk).1]
  rw [hs, show R+1 = j+(R-j+1) by omega, prod_range_add, prod_range_succ']
  have hjf : f (j+0) = 1 := by simp [f]
  rw [hjf, mul_one]
  congr 1
  · apply prod_congr rfl
    intro k hk
    have hk' := mem_range.mp hk
    simp [f, show k ≠ j by omega]
  · apply prod_congr rfl
    intro r hr
    have hpow : (2 : ℝ) ^ (j+(r+1)) = 2^j * 2^(r+1) := pow_add ..
    have hpos : (2 : ℝ)^r ≠ 0 := by positivity
    simp only [f, ite_eq_right (show j+(r+1) ≠ j by omega), tailFactor, dyadic, one_div,
      inv_pow, show j+r+1 = j+(r+1) by omega, hpow]
    have h2j : (2 : ℝ)^j ≠ 0 := by positivity
    have h2r : (2 : ℝ)^(r+1) ≠ 1 := by
      exact ne_of_gt (one_lt_pow₀ (by norm_num) (by omega))
    field_simp
    ring

/-- (1/(1-u)le 1+2u) for (uin[0,1/2]). -/
private theorem inv_sub_le (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1/2) :
    (1-u)⁻¹ ≤ 1+2*u := by
  rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
  nlinarith [mul_nonneg hu (show 0 ≤ 1 - 2*u by linarith)]

/-- The upper factors converge as a product since their deviations from one are summable. -/
private theorem multipliable_tail (j : ℕ) : Multipliable (tailFactor j) := by
  have h : Summable (fun r : ℕ => tailFactor j r - 1) := by
    apply (dyadic_succ_sum.summable.mul_left (4 : ℝ)).of_norm_bounded
    intro r
    have hu := dyadic_pos (r+1)
    have hu' := dyadic_succ_le r
    have hv := dyadic_pos (j+r+1)
    have hv' : dyadic (j+r+1) ≤ dyadic (r+1) := by
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hd : 0 < 1-dyadic (r+1) := by linarith
    have he : tailFactor j r - 1 =
        (dyadic (j+r+1)+dyadic (r+1))/(1-dyadic (r+1)) := by
      unfold tailFactor
      field_simp
      ring
    rw [he, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_iff₀ hd]
    nlinarith [mul_nonneg hu.le (show 0 ≤ 1 - 2 * dyadic (r+1) by linarith)]
  simpa only [add_sub_cancel] using Real.multipliable_one_add_of_summable h

/-- The limiting interpolation weight defined by the positive tail product. -/
def reflectionWeight (j : ℕ) : ℝ := leftFactor j * ∏' r, tailFactor j r

/-- Each padded finite coefficient converges to its infinite coefficient. -/
theorem tendsto_finite_reflection (j : ℕ) :
    Tendsto (fun R => finiteReflection R j) atTop (𝓝 (reflectionWeight j)) := by
  have ht : Tendsto (fun R => R-j) atTop atTop := by
    apply tendsto_atTop.mpr
    intro k
    filter_upwards [eventually_ge_atTop (k+j)] with R hR
    omega
  have hp := (multipliable_tail j).hasProd.tendsto_prod_nat.comp ht
  apply (tendsto_const_nhds.mul hp).congr'
  filter_upwards [eventually_ge_atTop j] with R hR
  exact (finite_reflection_split hR).symm

/-- The triangular number in the Gaussian decay of the coefficients. -/
def triangular (j : ℕ) : ℕ := j * (j+1) / 2

/-- The sum of the positive differences from the (j)-th node to earlier nodes. -/
private theorem sum_node_gaps (j : ℕ) :
    ∑ k ∈ range j, (j-k) = triangular j := by
  have h : ∑ k ∈ range j, (j-k) = ∑ k ∈ range j, (k+1) := by
    rw [← sum_range_reflect (fun k => k+1)]
    apply sum_congr rfl
    intro k hk
    have := mem_range.mp hk
    omega
  rw [h, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_one]
  unfold triangular
  have hh : (∑ k ∈ range j, k) * 2 + j * 2 = j * (j+1) := by
    rw [sum_range_id_mul_two]
    cases j with
    | zero => simp
    | succ j => simp only [Nat.succ_sub_one]; ring
  change (∑ k ∈ range j, k) + j = j*(j+1)/2
  omega

/-- Normalize the absolute value of the lower factors by extracting their dyadic gain. -/
private theorem abs_leftFactor (j : ℕ) :
    |leftFactor j| = dyadic (triangular j) *
      (∏ k ∈ range j, (1 + dyadic k)) *
      (∏ r ∈ range j, (1 - dyadic (r+1))⁻¹) := by
  have hf (k : ℕ) (hk : k ∈ range j) :
      |(1 + (2 : ℝ)^k) / (2^k - 2^j)| =
        dyadic (j-k) * (1+dyadic k) * (1-dyadic (j-k))⁻¹ := by
    have hk' := mem_range.mp hk
    have hp : (2 : ℝ)^k < 2^j := pow_lt_pow_right₀ (by norm_num) hk'
    have hpow : (2 : ℝ)^j = 2^k * 2^(j-k) := by rw [← pow_add, Nat.add_sub_of_le hk'.le]
    rw [abs_of_neg (div_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hp))]
    have hz : (2 : ℝ)^(j-k) ≠ 1 := ne_of_gt (one_lt_pow₀ (by norm_num) (by omega))
    simp only [dyadic, one_div, inv_pow, hpow]
    field_simp
    ring
  unfold leftFactor
  rw [abs_prod]
  rw [prod_congr rfl hf, prod_mul_distrib, prod_mul_distrib]
  simp_rw [dyadic]
  rw [prod_pow_eq_pow_sum, sum_node_gaps]
  congr 1
  rw [← prod_range_reflect (fun r => (1 - (1/2 : ℝ) ^ (r+1))⁻¹)]
  apply prod_congr rfl
  intro k hk
  have he : j-k = j-1-k+1 := by have := mem_range.mp hk; omega
  rw [he]

/-- A finite product of reciprocal dyadic deficits is bounded by (e^2). -/
private theorem inv_prod_bound (R : ℕ) :
    (∏ r ∈ range R, (1-dyadic (r+1))⁻¹) ≤ Real.exp 2 := by
  have hs := dyadic_succ_sum.summable.sum_le_tsum (range R)
    (fun r _ => (dyadic_pos (r+1)).le)
  rw [dyadic_succ_sum.tsum_eq] at hs
  calc
    _ ≤ ∏ r ∈ range R, (1+2*dyadic (r+1)) := by
      apply prod_le_prod₀
      · intro r _
        exact inv_nonneg.mpr (by linarith [dyadic_succ_le r])
      · intro r _
        exact inv_sub_le _ (dyadic_pos (r+1)).le (dyadic_succ_le r)
    _ ≤ Real.exp (∑ r ∈ range R, 2 * dyadic (r+1)) :=
      Real.prod_one_add_le_exp_sum _ (fun r => by positivity [dyadic_pos (r+1)])
    _ ≤ _ := by rw [Real.exp_le_exp, ← mul_sum]; linarith

/-- The half-open truncation has a uniform Gaussian envelope, including padded zero coefficients. -/
theorem finite_reflection_decay (R j : ℕ) :
    |finiteReflection R j| ≤ 512 * dyadic (triangular j) := by
  by_cases hj : j ≤ R
  · rw [finite_reflection_split hj, abs_mul, abs_leftFactor]
    have hp : 0 ≤ ∏ r ∈ range (R-j), tailFactor j r := by
      apply prod_nonneg
      intro r _
      exact div_nonneg (by positivity [dyadic_pos (j+r+1)]) (by linarith [dyadic_succ_le r])
    rw [abs_of_nonneg hp]
    simp only [tailFactor, div_eq_mul_inv]
    rw [prod_mul_distrib]
    have hsplit :
        (∏ k ∈ range j, (1 + dyadic k)) * (∏ r ∈ range (R-j), (1+dyadic (j+r+1))) =
        ∏ k ∈ (range (R+1)).erase j, (1+dyadic k) := by
      let f : ℕ → ℝ := fun k => if k = j then 1 else 1 + dyadic k
      have hprod : (∏ k ∈ (range (R+1)).erase j, (1+dyadic k)) =
          ∏ k ∈ range (R+1), f k := by
        rw [← prod_erase_mul _ f (show j ∈ range (R+1) by simp; omega)]
        simp only [f, ite_true, mul_one]
        exact prod_congr rfl fun k hk => (ite_eq_right (mem_erase.mp hk).1).symm
      rw [hprod, show R+1 = j+(R-j+1) by omega, prod_range_add, prod_range_succ']
      have hjf : f (j+0) = 1 := by simp [f]
      rw [hjf, mul_one]
      congr 1
      · exact prod_congr rfl fun k hk => by
          have := mem_range.mp hk
          simp [f, show k ≠ j by omega]
      · exact prod_congr rfl fun r _ => by
          simp [f, Nat.add_assoc]
    have hnum : (∏ k ∈ (range (R+1)).erase j, (1+dyadic k)) ≤ Real.exp 2 := by
      apply (Real.prod_one_add_le_exp_sum _ (fun k => (dyadic_pos k).le)).trans
      rw [Real.exp_le_exp, ← dyadic_sum.tsum_eq]
      exact dyadic_sum.summable.sum_le_tsum _ (fun k _ => (dyadic_pos k).le)
    calc
      _ = dyadic (triangular j) * (∏ k ∈ (range (R+1)).erase j, (1+dyadic k)) *
            (∏ r ∈ range j, (1-dyadic (r+1))⁻¹) *
            (∏ r ∈ range (R-j), (1-dyadic (r+1))⁻¹) := by
        rw [← hsplit]
        ring
      _ ≤ dyadic (triangular j) * Real.exp 2 * Real.exp 2 * Real.exp 2 := by
        have hn (k : ℕ) : 0 ≤ ∏ r ∈ range k, (1-dyadic (r+1))⁻¹ :=
          prod_nonneg fun r _ => inv_nonneg.mpr (by linarith [dyadic_succ_le r])
        have hd := dyadic_pos (triangular j)
        have h₁ := mul_le_mul_of_nonneg_left hnum hd.le
        have h₂ := mul_le_mul h₁ (inv_prod_bound j) (hn j) (by positivity)
        exact mul_le_mul h₂ (inv_prod_bound (R-j)) (hn (R-j)) (by positivity)
      _ ≤ _ := by
        have he : Real.exp 2 ≤ (2.72 : ℝ)^2 := by
          rw [show (2 : ℝ) = (2 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
          gcongr
          linarith [Real.exp_one_lt_d9]
        have hbound : Real.exp 2 * Real.exp 2 * Real.exp 2 ≤ 512 := by
          calc
            _ ≤ (2.72 : ℝ)^2 * (2.72 : ℝ)^2 * (2.72 : ℝ)^2 := by gcongr
            _ ≤ 512 := by norm_num
        have h := mul_le_mul_of_nonneg_left hbound (dyadic_pos (triangular j)).le
        simpa only [mul_assoc, mul_comm (512 : ℝ)] using h
  · simp [finiteReflection, hj, (dyadic_pos (triangular j)).le]

/-- The Gaussian envelope persists for the limit coefficient. -/
theorem reflection_decay (j : ℕ) :
    |reflectionWeight j| ≤ 512 * dyadic (triangular j) :=
  le_of_tendsto (continuous_abs.continuousAt.tendsto.comp (tendsto_finite_reflection j))
    (Eventually.of_forall fun R => finite_reflection_decay R j)

/-- Every fixed-order derivative scale is summable against the Gaussian envelope. -/
theorem summable_reflection_envelope (m : ℕ) :
    Summable (fun j : ℕ => 512 * dyadic (triangular j) * ((2 : ℝ)^j)^m) := by
  apply (dyadic_sum.summable.mul_left (512 : ℝ)).of_norm_bounded_eventually
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop (2*(m+1))] with j hj
  have htri : j*m+j ≤ triangular j := by
    unfold triangular
    apply Nat.le_div_iff_mul_le (by omega) |>.mpr
    calc
      (j*m+j)*2 = j*(2*(m+1)) := by ring
      _ ≤ j*(j+1) := Nat.mul_le_mul_left _ (by omega)
  have hp : dyadic (triangular j) ≤ dyadic (j*m+j) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) htri
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity [dyadic_pos (triangular j)])]
  calc
    _ ≤ 512 * dyadic (j*m+j) * ((2 : ℝ)^j)^m := by gcongr
    _ = 512 * dyadic j := by
      simp only [dyadic, pow_add, pow_mul, one_div, inv_pow]
      field_simp

/-- All nonnegative integer moments of the infinite interpolation weights equal one. -/
theorem reflection_moment (m : ℕ) :
    HasSum (fun j : ℕ => reflectionWeight j * (-(2 : ℝ)^j)^m) 1 := by
  have hnorm (R j : ℕ) : ‖finiteReflection R j * (-(2 : ℝ)^j)^m‖ ≤
      512 * dyadic (triangular j) * ((2 : ℝ)^j)^m := by
    simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2^j)]
    exact mul_le_mul_of_nonneg_right (finite_reflection_decay R j) (by positivity)
  have hlim (j : ℕ) := (tendsto_finite_reflection j).mul_const ((-(2 : ℝ)^j)^m)
  have h := tendsto_tsum_of_dominated_convergence (summable_reflection_envelope m) hlim
    (Eventually.of_forall hnorm)
  have hfin : ∀ᶠ R in atTop, (∑' j, finiteReflection R j * (-(2 : ℝ)^j)^m) = 1 := by
    filter_upwards [eventually_ge_atTop m] with R hR
    rw [tsum_eq_sum (s := range (R+1))]
    · exact finite_reflection_moment hR
    · intro j hj
      simp [finiteReflection, show ¬ j ≤ R by simpa [mem_range, Nat.lt_succ_iff] using hj]
  have he := tendsto_nhds_unique h (tendsto_const_nhds.congr' (EventuallyEq.symm hfin))
  have hs : Summable (fun j : ℕ => reflectionWeight j * (-(2 : ℝ)^j)^m) := by
    apply (summable_reflection_envelope m).of_norm_bounded
    intro j
    simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2^j)]
    exact mul_le_mul_of_nonneg_right (reflection_decay j) (by positivity)
  rw [← he]
  exact hs.hasSum

end

end HamTExtension
