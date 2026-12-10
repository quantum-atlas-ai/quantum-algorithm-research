module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!

# Second-moment budgets for weak path readout

A coupled finite path law transfers the true second moment to the
clipped numerical payoff. The two signed families of high layers
then share one second-moment budget.
-/

namespace QuantumAlgorithmResearch.NsdeWiener

open scoped BigOperators

/-- Symmetric clipping of a numerical payoff at the specified magnitude. -/
public noncomputable def weakPayoffClip (cap x : ℝ) : ℝ :=
  max (-cap) (min cap x)

private theorem clip_abs_le (cap x : ℝ) (hc : 0 ≤ cap) : |weakPayoffClip cap x| ≤ cap := by
  unfold weakPayoffClip
  exact abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private theorem clip_distance_le (cap x y : ℝ) :
    |weakPayoffClip cap x - weakPayoffClip cap y| ≤ |x - y| := by
  have h : LipschitzWith 1 (weakPayoffClip cap) :=
    (LipschitzWith.id.const_min cap).const_max (-cap)
  simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using h.dist_le_mul x y

private theorem clip_tail_error (cap x : ℝ) (hc : 0 < cap) :
    |weakPayoffClip cap x - x| ≤ x ^ 2 / cap := by
  by_cases hu : cap ≤ x
  · rw [weakPayoffClip, min_eq_left hu, max_eq_right (by linarith : -cap ≤ cap),
      abs_of_nonpos (sub_nonpos.mpr hu)]
    apply (le_div_iff₀ hc).2
    have hm := mul_le_mul_of_nonneg_right hu (hc.le.trans hu)
    nlinarith only [hm, sq_nonneg cap]
  · have hx : x ≤ cap := (lt_of_not_ge hu).le
    by_cases hl : x ≤ -cap
    · rw [weakPayoffClip, min_eq_right hx, max_eq_left hl,
        abs_of_nonneg (sub_nonneg.mpr hl)]
      apply (le_div_iff₀ hc).2
      have hm := mul_le_mul_of_nonneg_right (by linarith : cap ≤ -x)
        (by linarith : 0 ≤ -x)
      nlinarith only [hm, sq_nonneg cap]
    · rw [weakPayoffClip, min_eq_right hx, max_eq_right (lt_of_not_ge hl).le, sub_self, abs_zero]
      exact div_nonneg (sq_nonneg _) hc.le

/-- Clipping transfers both a mean bias and a second-moment budget
from a coupled true payoff to a numerical payoff. The bad-path mass
is charged only once on this joint law. -/
public theorem clipped_weak_payoff_transfer
    {I : Type*} [Fintype I] [DecidableEq I]
    (p z y : I → ℝ) (good : Finset I) (cap eta delta moment : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hpMass : ∑ i, p i = 1) (hc : 0 < cap) (he : 0 ≤ eta)
    (hGood : ∀ i ∈ good, |y i - z i| ≤ eta)
    (hBad : (∑ i, if i ∈ good then 0 else p i) ≤ delta)
    (hMoment : (∑ i, p i * z i ^ 2) ≤ moment) :
    |(∑ i, p i * weakPayoffClip cap (y i)) - (∑ i, p i * z i)|
      ≤ moment / cap + eta + 2 * cap * delta ∧
    (∑ i, p i * weakPayoffClip cap (y i) ^ 2)
      ≤ 2 * moment + 2 * eta ^ 2 + cap ^ 2 * delta := by
  let w (i : I) : ℝ := if i ∈ good then 0 else p i
  have hw : ∑ i, w i ≤ delta := hBad
  have hMeanPoint (i : I) :
      p i * |weakPayoffClip cap (y i) - z i| ≤
        p i * z i ^ 2 / cap + p i * eta + 2 * cap * w i := by
    have hPair : |weakPayoffClip cap (y i) - weakPayoffClip cap (z i)| ≤
        eta + (if i ∈ good then 0 else 2 * cap) := by
      by_cases hi : i ∈ good
      · rw [ite_eq_left hi, add_zero]
        exact (clip_distance_le cap _ _).trans (hGood i hi)
      · rw [ite_eq_right hi]
        calc
          _ ≤ |weakPayoffClip cap (y i)| + |weakPayoffClip cap (z i)| := by
            simpa only [sub_zero, zero_sub, abs_neg] using
              abs_sub_le (weakPayoffClip cap (y i)) 0 (weakPayoffClip cap (z i))
          _ ≤ cap + cap := add_le_add (clip_abs_le cap _ hc.le) (clip_abs_le cap _ hc.le)
          _ ≤ _ := by linarith only [he]
    calc
      _ ≤ p i * (|weakPayoffClip cap (y i) - weakPayoffClip cap (z i)| +
          |weakPayoffClip cap (z i) - z i|) :=
        mul_le_mul_of_nonneg_left (abs_sub_le _ _ _) (hp i)
      _ ≤ p i * ((eta + (if i ∈ good then 0 else 2 * cap)) + z i ^ 2 / cap) :=
        mul_le_mul_of_nonneg_left (add_le_add hPair (clip_tail_error cap _ hc)) (hp i)
      _ = _ := by
        by_cases hi : i ∈ good
        · simp only [w, ite_eq_left hi]
          ring
        · simp only [w, ite_eq_right hi]
          ring
  have hMomentPoint (i : I) :
      p i * weakPayoffClip cap (y i) ^ 2 ≤
        2 * (p i * z i ^ 2) + p i * (2 * eta ^ 2) + cap ^ 2 * w i := by
    by_cases hi : i ∈ good
    · have hAbs : |weakPayoffClip cap (y i)| ≤ |z i| + eta := by
        have hZero : weakPayoffClip cap 0 = 0 := by
          simp [weakPayoffClip, min_eq_right hc.le, max_eq_right (neg_nonpos.mpr hc.le)]
        calc
          _ ≤ |y i| := by simpa only [hZero, sub_zero] using clip_distance_le cap (y i) 0
          _ ≤ |y i - z i| + |z i| := by simpa only [sub_zero] using abs_sub_le (y i) (z i) 0
          _ ≤ _ := by linarith [hGood i hi]
      have hSq := pow_le_pow_left₀ (abs_nonneg _) hAbs 2
      rw [sq_abs] at hSq
      have hUp : (|z i| + eta) ^ 2 ≤ 2 * z i ^ 2 + 2 * eta ^ 2 := by
        nlinarith only [sq_nonneg (|z i| - eta), sq_abs (z i)]
      calc
        _ ≤ p i * (2 * z i ^ 2 + 2 * eta ^ 2) :=
          mul_le_mul_of_nonneg_left (hSq.trans hUp) (hp i)
        _ = _ := by simp only [w, ite_eq_left hi]; ring
    · have hSq := pow_le_pow_left₀ (abs_nonneg _) (clip_abs_le cap (y i) hc.le) 2
      rw [sq_abs] at hSq
      calc
        _ ≤ p i * cap ^ 2 := mul_le_mul_of_nonneg_left hSq (hp i)
        _ = cap ^ 2 * w i := by simp [w, hi, mul_comm]
        _ ≤ _ := le_add_of_nonneg_left
          (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg (hp i) (sq_nonneg _)))
            (mul_nonneg (hp i) (mul_nonneg (by norm_num) (sq_nonneg _))))
  constructor
  · rw [← Finset.sum_sub_distrib]
    calc
      _ = |∑ i, p i * (weakPayoffClip cap (y i) - z i)| := by simp only [mul_sub]
      _ ≤ ∑ i, |p i * (weakPayoffClip cap (y i) - z i)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i, p i * |weakPayoffClip cap (y i) - z i| := by
        apply Finset.sum_congr rfl
        intro i _
        rw [abs_mul, abs_of_nonneg (hp i)]
      _ ≤ ∑ i, (p i * z i ^ 2 / cap + p i * eta + 2 * cap * w i) :=
        Finset.sum_le_sum (fun i _ => hMeanPoint i)
      _ = (∑ i, p i * z i ^ 2) / cap + eta + 2 * cap * (∑ i, w i) := by
        simp only [div_eq_mul_inv, Finset.sum_add_distrib, ← Finset.sum_mul, hpMass, one_mul,
          ← Finset.mul_sum]
      _ ≤ _ := by
        have hTail := div_le_div_of_nonneg_right hMoment hc.le
        have hBadBias := mul_le_mul_of_nonneg_left hw (mul_nonneg (by norm_num : 0 ≤ (2 : ℝ)) hc.le)
        linarith only [hTail, hBadBias]
  · calc
      _ ≤ ∑ i, (2 * (p i * z i ^ 2) + p i * (2 * eta ^ 2) + cap ^ 2 * w i) :=
        Finset.sum_le_sum (fun i _ => hMomentPoint i)
      _ = 2 * (∑ i, p i * z i ^ 2) + 2 * eta ^ 2 + cap ^ 2 * (∑ i, w i) := by
        simp only [Finset.sum_add_distrib, ← Finset.sum_mul, hpMass, one_mul, ← Finset.mul_sum]
      _ ≤ _ := by
        have hMain := mul_le_mul_of_nonneg_left hMoment (show 0 ≤ (2 : ℝ) by norm_num)
        have hBadMoment := mul_le_mul_of_nonneg_left hw (sq_nonneg cap)
        linarith only [hMain, hBadMoment]

/-- Disjoint high layers with a shared second-moment budget give a
square-root dependence on the number of layers in the leading
weighted amplitude-estimation error. -/
public theorem shared_layer_square_root_budget
    {I : Type*} [Fintype I] (scale prob energy : I → ℝ) (budget : ℝ)
    (hScale : ∀ i, 0 ≤ scale i) (hEnergy : ∀ i, 0 ≤ energy i)
    (hLayer : ∀ i, scale i ^ 2 * prob i ≤ 2 * energy i)
    (hBudget : (∑ i, energy i) ≤ budget) :
    (∑ i, scale i * Real.sqrt (prob i)) ≤
      Real.sqrt (Fintype.card I : ℝ) * Real.sqrt (2 * budget) := by
  have hCauchy := Real.sum_sqrt_mul_sqrt_le (Finset.univ : Finset I)
    (f := fun _ => (1 : ℝ)) (g := fun i => 2 * energy i)
    (fun _ => zero_le_one) (fun i => mul_nonneg (by norm_num) (hEnergy i))
  simp only [Real.sqrt_one, one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    ← Finset.mul_sum] at hCauchy
  calc
    _ ≤ ∑ i, Real.sqrt (2 * energy i) := by
      apply Finset.sum_le_sum
      intro i _
      rw [← Real.sqrt_sq (hScale i), ← Real.sqrt_mul (sq_nonneg (scale i))]
      exact Real.sqrt_le_sqrt (hLayer i)
    _ ≤ Real.sqrt (Fintype.card I : ℝ) * Real.sqrt (2 * ∑ i, energy i) := hCauchy
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hBudget (by norm_num))) (Real.sqrt_nonneg _)

/-- Conditional centering of the first terminal coordinate removes its
linear payoff error. The second coordinate contributes only its conditional
mean defect, and the remaining error is a weighted quadratic moment. -/
public theorem centered_terminal_weak_bias_le
    {I J : Type*} [Fintype I] [Fintype J]
    (p payoff dx dy : I → J → ℝ) (base gx gy defect : I → ℝ) (L : ℝ)
    (hp : ∀ i j, 0 ≤ p i j)
    (hx : ∀ i, ∑ j, p i j * dx i j = 0)
    (hy : ∀ i, ∑ j, p i j * dy i j = defect i)
    (hTaylor : ∀ i j,
      |payoff i j - base i - (gx i * dx i j + gy i * dy i j)| ≤
        L * (dx i j ^ 2 + dy i j ^ 2)) :
    |∑ i, ∑ j, p i j * (payoff i j - base i)| ≤
      (∑ i, |gy i * defect i|) + ∑ i, ∑ j, p i j * (L * (dx i j ^ 2 + dy i j ^ 2)) := by
  let remainder (i : I) (j : J) :=
    payoff i j - base i - (gx i * dx i j + gy i * dy i j)
  have hSplit (i : I) :
      (∑ j, p i j * (payoff i j - base i)) =
        gy i * defect i + ∑ j, p i j * remainder i j := by
    calc
      _ = ∑ j, (gx i * (p i j * dx i j) + gy i * (p i j * dy i j) +
          p i j * remainder i j) := by
        apply Finset.sum_congr rfl
        intro j _
        dsimp [remainder]
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hx i, hy i, mul_zero, zero_add]
  calc
    _ ≤ ∑ i, |∑ j, p i j * (payoff i j - base i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, (|gy i * defect i| + ∑ j, p i j * (L * (dx i j ^ 2 + dy i j ^ 2))) := by
      apply Finset.sum_le_sum
      intro i _
      rw [hSplit i]
      have hRemainder : |∑ j, p i j * remainder i j| ≤
          ∑ j, p i j * (L * (dx i j ^ 2 + dy i j ^ 2)) := by
        apply (Finset.abs_sum_le_sum_abs _ _).trans
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul, abs_of_nonneg (hp i j)]
        exact mul_le_mul_of_nonneg_left (hTaylor i j) (hp i j)
      exact (abs_add_le _ _).trans (add_le_add le_rfl hRemainder)
    _ = _ := Finset.sum_add_distrib

/-- The two Hadamard outcomes decode a raw signed payoff under the actual
path law. Failed guards contribute only their mass, and changing the path
law is charged by the absolute payoff bound times the sum of mass errors. -/
public theorem guarded_hadamard_weak_payoff_error_le
    {I : Type*} [Fintype I] [DecidableEq I]
    (p q target response : I → ℝ) (good : Finset I) (scale eta cap : ℝ)
    (hs : scale ≠ 0) (he : 0 ≤ eta) (hq : ∀ i, 0 ≤ q i) (hqMass : ∑ i, q i = 1)
    (hTarget : ∀ i, |target i| ≤ cap)
    (hResponse : ∀ i ∈ good, |response i - target i| ≤ eta) :
    |scale * ((∑ i, q i * ((1 + (if i ∈ good then response i / scale else 0)) / 2)) -
        (∑ i, q i * ((1 - (if i ∈ good then response i / scale else 0)) / 2))) -
      (∑ i, p i * target i)| ≤
      eta + cap * (∑ i, if i ∈ good then 0 else q i) + cap * (∑ i, |q i - p i|) := by
  let guarded (i : I) : ℝ := if i ∈ good then response i else 0
  let missed (i : I) : ℝ := if i ∈ good then 0 else q i
  have hRead :
      scale * ((∑ i, q i * ((1 + (if i ∈ good then response i / scale else 0)) / 2)) -
        (∑ i, q i * ((1 - (if i ∈ good then response i / scale else 0)) / 2))) =
      ∑ i, q i * guarded i := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ good
    · simp only [guarded, ite_eq_left hi]
      calc
        _ = q i * (scale * (response i / scale)) := by ring
        _ = _ := by rw [← mul_div_assoc, mul_div_cancel_left₀ _ hs]
    · simp only [guarded, ite_eq_right hi]
      ring
  have hPath : |(∑ i, q i * guarded i) - (∑ i, q i * target i)| ≤
      eta + cap * (∑ i, missed i) := by
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ i, |q i * guarded i - q i * target i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, (q i * eta + cap * missed i) := by
        apply Finset.sum_le_sum
        intro i _
        rw [← mul_sub, abs_mul, abs_of_nonneg (hq i)]
        by_cases hi : i ∈ good
        · simpa only [guarded, missed, ite_eq_left hi, mul_zero, add_zero] using
            mul_le_mul_of_nonneg_left (hResponse i hi) (hq i)
        · simp only [guarded, missed, ite_eq_right hi, zero_sub, abs_neg]
          have h := mul_le_mul_of_nonneg_left (hTarget i) (hq i)
          have hEta := mul_nonneg (hq i) he
          linarith only [h, hEta]
      _ = _ := by
        simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hqMass, one_mul]
  have hLaw : |(∑ i, q i * target i) - (∑ i, p i * target i)| ≤
      cap * (∑ i, |q i - p i|) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    apply Finset.sum_le_sum
    intro i _
    rw [← sub_mul, abs_mul, mul_comm cap]
    exact mul_le_mul_of_nonneg_left (hTarget i) (abs_nonneg _)
  rw [hRead]
  exact (abs_sub_le _ (∑ i, q i * target i) _).trans (add_le_add hPath hLaw)

end QuantumAlgorithmResearch.NsdeWiener
