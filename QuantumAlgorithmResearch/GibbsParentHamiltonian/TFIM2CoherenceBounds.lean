module

public import QuantumAlgorithmResearch.GibbsParentHamiltonian.TFIM2CoherenceScalar
public import QuantumAlgorithmResearch.GibbsParentHamiltonian.TFIM2CoherenceLinearAlgebra

@[expose] public section

/-! # Strict determinant bounds for all four coherence blocks

Equations (15)--(17) use the ordered physical half-gaps through the scalar
estimates proved in `TFIM2CoherenceScalar`. Equation (19) is an exact
determinant identity before applying the attenuation bound. All resulting
positive-definiteness statements are over complex coordinate spaces.
-/

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

open Matrix QuantumAlgorithm
open scoped BigOperators MatrixOrder ComplexOrder

/-- Equation (15), including positivity of the first diagonal. -/
theorem tfim2CohXYMinusPlus_bounds (x y t u : ℝ) (hy : 0 < y) (hxy : y < x)
    (ht : 0 < t) (ht1 : t < 1) (hu : u ^ 2 + t ^ 2 = 1) :
    let a0 := tfim2CohA x y + tfim2CohQb x y * Real.exp (-tfim2CohHalfB x y) -
      t * tfim2CohFa x y
    let d0 := tfim2CohQa x y * Real.exp (tfim2CohHalfA x y) + tfim2CohB x y +
      t * tfim2CohFb x y
    0 < a0 ∧ (1 - t) ^ 2 * tfim2CohQ x y ≤ a0 * d0 - (u * tfim2CohM x y) ^ 2 := by
  dsimp only
  have hA := tfim2CohA_pos x y
  have hB := tfim2CohB_pos x y
  have he := mul_pos (tfim2CohQa_pos x y) (Real.exp_pos (tfim2CohHalfA x y))
  have hl := mul_pos (tfim2CohQb_pos x y) (Real.exp_pos (-tfim2CohHalfB x y))
  have htF := mul_le_mul_of_nonneg_left (tfim2CohFa_le_A x y) ht.le
  have htG := mul_nonneg ht.le (tfim2CohFb_pos x y).le
  have hleft : (1 - t) * tfim2CohA x y ≤
      tfim2CohA x y + tfim2CohQb x y * Real.exp (-tfim2CohHalfB x y) -
        t * tfim2CohFa x y := by nlinarith only [htF, hl]
  have hlpos := mul_pos (sub_pos.mpr ht1) hA
  have hapos := lt_of_lt_of_le hlpos hleft
  have hright : tfim2CohQa x y * Real.exp (tfim2CohHalfA x y) + tfim2CohB x y ≤
      tfim2CohQa x y * Real.exp (tfim2CohHalfA x y) + tfim2CohB x y +
        t * tfim2CohFb x y := le_add_of_nonneg_right htG
  have hprod := mul_le_mul hleft hright (add_pos he hB).le hapos.le
  have hbase : 2 * tfim2CohQ x y ≤ tfim2CohA x y *
      (tfim2CohQa x y * Real.exp (tfim2CohHalfA x y) + tfim2CohB x y) := by
    nlinarith only [tfim2Coh_Q_le_A_qa_exp x y hy hxy, tfim2Coh_Q_le_AB x y]
  have hbase' := mul_le_mul_of_nonneg_left hbase (sub_pos.mpr ht1).le
  have hM := mul_le_mul_of_nonneg_left (tfim2CohM_sq_le_Q x y) (sq_nonneg u)
  have hUQ := congrArg (fun r : ℝ => r * tfim2CohQ x y) hu
  exact ⟨hapos, by nlinarith only [hprod, hbase', hM, hUQ]⟩

/-- Equation (16), with the strictly positive `t^2*Q` floor. -/
theorem tfim2CohXYMinusMinus_bounds (x y t u : ℝ) (hy : 0 < y) (hxy : y < x)
    (ht : 0 < t) (ht1 : t < 1) (hu : u ^ 2 + t ^ 2 = 1) :
    let a0 := tfim2CohA x y + tfim2CohQb x y * Real.exp (-tfim2CohHalfB x y) +
      t * tfim2CohFa x y
    let d0 := tfim2CohQa x y * Real.exp (tfim2CohHalfA x y) + tfim2CohB x y -
      t * tfim2CohFb x y
    0 < a0 ∧ t ^ 2 * tfim2CohQ x y ≤ a0 * d0 - (u * tfim2CohM x y) ^ 2 := by
  dsimp only
  have hA := tfim2CohA_pos x y
  have hB := tfim2CohB_pos x y
  have he := mul_pos (tfim2CohQa_pos x y) (Real.exp_pos (tfim2CohHalfA x y))
  have hl := mul_pos (tfim2CohQb_pos x y) (Real.exp_pos (-tfim2CohHalfB x y))
  have htF := mul_nonneg ht.le (tfim2CohFa_pos x y).le
  have htG := mul_le_mul_of_nonneg_left (tfim2CohFb_le_B x y) ht.le
  have htB := mul_nonneg (sub_pos.mpr ht1).le hB.le
  have hleft : tfim2CohA x y ≤
      tfim2CohA x y + tfim2CohQb x y * Real.exp (-tfim2CohHalfB x y) +
        t * tfim2CohFa x y := by nlinarith only [hl, htF]
  have hright : tfim2CohQa x y * Real.exp (tfim2CohHalfA x y) ≤
      tfim2CohQa x y * Real.exp (tfim2CohHalfA x y) + tfim2CohB x y -
        t * tfim2CohFb x y := by nlinarith only [htG, htB]
  have hapos := lt_of_lt_of_le hA hleft
  have hprod := mul_le_mul hleft hright he.le hapos.le
  have hbase := tfim2Coh_Q_le_A_qa_exp x y hy hxy
  have hM := mul_le_mul_of_nonneg_left (tfim2CohM_sq_le_Q x y) (sq_nonneg u)
  have hUQ := congrArg (fun r : ℝ => r * tfim2CohQ x y) hu
  exact ⟨hapos, by nlinarith only [hprod, hbase, hM, hUQ]⟩

/-- Equation (17), for either transpose sign. The right-hand scalar floor
is strictly positive by the third ordered-gap estimate. -/
theorem tfim2CohXYPlus_bounds (x y t u tau : ℝ) (hy : 0 < y)
    (ht : 0 < t) (ht1 : t < 1) (hu : u ^ 2 + t ^ 2 = 1)
    (hτ : tau = 1 ∨ tau = -1) :
    let a0 := tfim2CohQa x y * Real.exp (-tfim2CohHalfA x y) + tfim2CohB x y +
      tau * t * tfim2CohFb x y
    let d0 := tfim2CohA x y + tfim2CohQb x y * Real.exp (tfim2CohHalfB x y) -
      tau * t * tfim2CohFa x y
    let floor := (tfim2CohQa x y * Real.exp (-tfim2CohHalfA x y)) *
      (tfim2CohQb x y * Real.exp (tfim2CohHalfB x y)) - (1 - t ^ 2) * tfim2CohQ x y
    0 < a0 ∧ 0 < floor ∧ floor ≤ a0 * d0 - (u * tfim2CohM x y) ^ 2 := by
  dsimp only
  have hA := tfim2CohA_pos x y
  have hB := tfim2CohB_pos x y
  have he := mul_pos (tfim2CohQa_pos x y) (Real.exp_pos (-tfim2CohHalfA x y))
  have hl := mul_pos (tfim2CohQb_pos x y) (Real.exp_pos (tfim2CohHalfB x y))
  have htF0 := mul_nonneg ht.le (tfim2CohFa_pos x y).le
  have htG0 := mul_nonneg ht.le (tfim2CohFb_pos x y).le
  have htFA := mul_le_mul_of_nonneg_left (tfim2CohFa_le_A x y) ht.le
  have htGB := mul_le_mul_of_nonneg_left (tfim2CohFb_le_B x y) ht.le
  have htA := mul_nonneg (sub_pos.mpr ht1).le hA.le
  have htB := mul_nonneg (sub_pos.mpr ht1).le hB.le
  have hleft : tfim2CohQa x y * Real.exp (-tfim2CohHalfA x y) ≤
      tfim2CohQa x y * Real.exp (-tfim2CohHalfA x y) + tfim2CohB x y +
        tau * t * tfim2CohFb x y := by
    rcases hτ with rfl | rfl
    · nlinarith only [hB, htG0]
    · nlinarith only [htGB, htB]
  have hright : tfim2CohQb x y * Real.exp (tfim2CohHalfB x y) ≤
      tfim2CohA x y + tfim2CohQb x y * Real.exp (tfim2CohHalfB x y) -
        tau * t * tfim2CohFa x y := by
    rcases hτ with rfl | rfl
    · nlinarith only [htFA, htA]
    · nlinarith only [hA, htF0]
  have hapos := lt_of_lt_of_le he hleft
  have hprod := mul_le_mul hleft hright hl.le hapos.le
  have hM := mul_le_mul_of_nonneg_left (tfim2CohM_sq_le_Q x y) (sq_nonneg u)
  have hUQ := congrArg (fun r : ℝ => r * tfim2CohQ x y) hu
  have hfloor : 0 <
      (tfim2CohQa x y * Real.exp (-tfim2CohHalfA x y)) *
        (tfim2CohQb x y * Real.exp (tfim2CohHalfB x y)) -
          (1 - t ^ 2) * tfim2CohQ x y := by
    have hnonneg := mul_nonneg (sq_nonneg t) (tfim2CohQ_pos x y).le
    nlinarith only [tfim2Coh_Q_lt_edges x y hy, hnonneg]
  exact ⟨hapos, hfloor, by nlinarith only [hprod, hM, hUQ]⟩

/-- Both transpose signs of the physical-minus X/Y model are complex positive definite. -/
theorem tfim2CohXYMinus_posDef (x y t u tau : ℝ) (hy : 0 < y) (hxy : y < x)
    (ht : 0 < t) (ht1 : t < 1) (hu : u ^ 2 + t ^ 2 = 1)
    (hτ : tau = 1 ∨ tau = -1) : (tfim2CohXYMinus x y t u tau).PosDef := by
  rcases hτ with rfl | rfl
  · have hb := tfim2CohXYMinusPlus_bounds x y t u hy hxy ht ht1 hu
    dsimp only at hb
    have hp := mul_pos (pow_pos (sub_pos.mpr ht1) 2) (tfim2CohQ_pos x y)
    have hd := lt_of_lt_of_le hp hb.2
    have hpd := fullRealSymmTwo_posDef _ (-u * tfim2CohM x y) _ hb.1
      (by simpa only [neg_mul, neg_sq] using hd)
    simpa only [tfim2CohXYMinus, one_mul] using hpd
  · have hb := tfim2CohXYMinusMinus_bounds x y t u hy hxy ht ht1 hu
    dsimp only at hb
    have hp := mul_pos (pow_pos ht 2) (tfim2CohQ_pos x y)
    have hd := lt_of_lt_of_le hp hb.2
    have hpd := fullRealSymmTwo_posDef _ (-u * tfim2CohM x y) _ hb.1
      (by simpa only [neg_mul, neg_sq] using hd)
    simpa only [tfim2CohXYMinus, neg_mul, one_mul, neg_neg, sub_eq_add_neg] using hpd

/-- Both transpose signs of the physical-plus X/Y model are complex positive definite. -/
theorem tfim2CohXYPlus_posDef (x y t u tau : ℝ) (hy : 0 < y)
    (ht : 0 < t) (ht1 : t < 1) (hu : u ^ 2 + t ^ 2 = 1)
    (hτ : tau = 1 ∨ tau = -1) : (tfim2CohXYPlus x y t u tau).PosDef := by
  have hb := tfim2CohXYPlus_bounds x y t u tau hy ht ht1 hu hτ
  dsimp only at hb
  exact fullRealSymmTwo_posDef _ _ _ hb.1 (lt_of_lt_of_le hb.2.1 hb.2.2)

/-- Exact determinant identity (19), with the source attenuation and no estimate yet. -/
theorem tfim2CohZ_det_zero (x t u tau : ℝ) (hτ : tau = 1 ∨ tau = -1) :
    ((u ^ 2 + t ^ 2 * Real.exp (-(x ^ 2)) * Real.exp (-x)) / 2) *
        ((u ^ 2 + t ^ 2 * Real.exp (-(x ^ 2)) * Real.exp x) / 2) -
      (-tau * u * t * Real.exp (-(x ^ 2) / 2) * Real.sinh (x / 2) *
        tfim2OddEta (x / 2)) ^ 2 =
      (u ^ 2 + t ^ 2 * Real.exp (-(x ^ 2))) ^ 2 / 4 +
        u ^ 2 * (t ^ 2 * Real.exp (-(x ^ 2))) * Real.sinh (x / 2) ^ 2 *
          (1 - tfim2OddEta (x / 2) ^ 2) := by
  have hτsq : tau ^ 2 = 1 := by rcases hτ with rfl | rfl <;> norm_num
  have hehalf : Real.exp (-(x ^ 2) / 2) ^ 2 = Real.exp (-(x ^ 2)) :=
    tfim2Coh_exp_half_sq _
  have hepair : Real.exp (-x) * Real.exp x = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hesum := tfim2Coh_exp_pair_sinh x
  have hb : (-tau * u * t * Real.exp (-(x ^ 2) / 2) * Real.sinh (x / 2) *
      tfim2OddEta (x / 2)) ^ 2 =
      u ^ 2 * (t ^ 2 * Real.exp (-(x ^ 2))) * Real.sinh (x / 2) ^ 2 *
        tfim2OddEta (x / 2) ^ 2 := by
    simp only [mul_pow, neg_sq, hτsq, hehalf, one_mul]
    ring
  rw [hb]
  calc
    _ = (u ^ 4 + u ^ 2 * (t ^ 2 * Real.exp (-(x ^ 2))) *
          (Real.exp x + Real.exp (-x)) +
          (t ^ 2 * Real.exp (-(x ^ 2))) ^ 2 * (Real.exp (-x) * Real.exp x)) / 4 -
        u ^ 2 * (t ^ 2 * Real.exp (-(x ^ 2))) * Real.sinh (x / 2) ^ 2 *
          tfim2OddEta (x / 2) ^ 2 := by ring
    _ = _ := by rw [hepair, hesum]; ring

/-- The Z contribution is positive definite. A nonnegative extra scalar
diagonal preserves the strict determinant margin already present at `v=0`. -/
theorem tfim2CohZ_posDef (x t u tau v : ℝ) (ht : 0 < t)
    (hτ : tau = 1 ∨ tau = -1) (hv : 0 ≤ v) : (tfim2CohZ x t u tau v).PosDef := by
  have hV := mul_pos (pow_pos ht 2) (Real.exp_pos (-(x ^ 2)))
  have hsum : 0 < u ^ 2 + t ^ 2 * Real.exp (-(x ^ 2)) :=
    add_pos_of_nonneg_of_pos (sq_nonneg u) hV
  have ha : 0 < (u ^ 2 + t ^ 2 * Real.exp (-(x ^ 2)) * Real.exp (-x)) / 2 :=
    div_pos (add_pos_of_nonneg_of_pos (sq_nonneg u) (mul_pos hV (Real.exp_pos _))) (by norm_num)
  have hdet : 0 <
      ((u ^ 2 + t ^ 2 * Real.exp (-(x ^ 2)) * Real.exp (-x)) / 2) *
        ((u ^ 2 + t ^ 2 * Real.exp (-(x ^ 2)) * Real.exp x) / 2) -
      (-tau * u * t * Real.exp (-(x ^ 2) / 2) * Real.sinh (x / 2) *
        tfim2OddEta (x / 2)) ^ 2 := by
    rw [tfim2CohZ_det_zero x t u tau hτ]
    apply add_pos_of_pos_of_nonneg (div_pos (pow_pos hsum 2) (by norm_num))
    exact mul_nonneg
      (mul_nonneg (mul_nonneg (sq_nonneg u) hV.le) (sq_nonneg (Real.sinh (x / 2))))
      (sub_nonneg.mpr (tfim2Coh_eta_sq_le_one _))
  have hzero : (tfim2CohZ x t u tau 0).PosDef := by
    simpa only [tfim2CohZ, add_zero] using fullRealSymmTwo_posDef _ _ _ ha hdet
  have hdiag : (((v / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr (div_nonneg hv (by norm_num)))
  have hp := hzero.add_posSemidef hdiag
  convert hp using 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [tfim2CohZ, fullRealSymmTwo, Matrix.add_apply, Matrix.smul_apply] <;> ring

end QuantumAlgorithmResearch.GibbsParentHamiltonian
