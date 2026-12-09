module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import QuantumAlgorithmResearch.GibbsParentHamiltonian.TFIM2CoherenceModel

@[expose] public section

/-! # Ordered-gap scalar estimates for the four coherence blocks

The Gaussian hyperbolic bound is consumed from the pinned mathlib theorem.
The estimates retain the relation between the two physical half-gaps; no
independence or injectivity of transition frequencies is assumed.
-/

namespace QuantumAlgorithmResearch.GibbsParentHamiltonian

open Matrix QuantumAlgorithm
open scoped BigOperators MatrixOrder ComplexOrder

theorem tfim2CohQa_pos (x y : ℝ) : 0 < tfim2CohQa x y := Real.exp_pos _
theorem tfim2CohQb_pos (x y : ℝ) : 0 < tfim2CohQb x y := Real.exp_pos _

theorem tfim2CohA_pos (x y : ℝ) : 0 < tfim2CohA x y :=
  mul_pos (tfim2CohQa_pos x y) (Real.cosh_pos _)

theorem tfim2CohB_pos (x y : ℝ) : 0 < tfim2CohB x y :=
  mul_pos (tfim2CohQb_pos x y) (Real.cosh_pos _)

theorem tfim2CohFa_pos (x y : ℝ) : 0 < tfim2CohFa x y :=
  mul_pos (tfim2CohA_pos x y) (tfim2OddEta_pos _)

theorem tfim2CohFb_pos (x y : ℝ) : 0 < tfim2CohFb x y :=
  mul_pos (tfim2CohB_pos x y) (tfim2OddEta_pos _)

theorem tfim2CohFa_le_A (x y : ℝ) : tfim2CohFa x y ≤ tfim2CohA x y := by
  exact (mul_le_mul_of_nonneg_left (tfim2OddEta_le_one _) (tfim2CohA_pos x y).le).trans_eq
    (mul_one _)

theorem tfim2CohFb_le_B (x y : ℝ) : tfim2CohFb x y ≤ tfim2CohB x y := by
  exact (mul_le_mul_of_nonneg_left (tfim2OddEta_le_one _) (tfim2CohB_pos x y).le).trans_eq
    (mul_one _)

theorem tfim2CohQ_pos (x y : ℝ) : 0 < tfim2CohQ x y :=
  mul_pos (mul_pos (tfim2CohQa_pos x y) (tfim2CohQb_pos x y))
    (sq_pos_of_pos (Real.cosh_pos _))

theorem tfim2Coh_exp_half_sq (z : ℝ) : Real.exp (z / 2) ^ 2 = Real.exp z := by
  rw [pow_two, ← Real.exp_add]
  congr 1
  ring

theorem tfim2Coh_eta_sq_le_one (z : ℝ) : tfim2OddEta z ^ 2 ≤ 1 := by
  have hp := (tfim2OddEta_pos z).le
  have hl := tfim2OddEta_le_one z
  nlinarith [mul_nonneg hp (sub_nonneg.mpr hl)]

/-- The off-diagonal attenuation is bounded by the physical Gaussian product. -/
theorem tfim2CohM_sq_le_Q (x y : ℝ) : tfim2CohM x y ^ 2 ≤ tfim2CohQ x y := by
  have he : Real.exp (-((tfim2CohHalfA x y) ^ 2 + (tfim2CohHalfB x y) ^ 2) / 2) ^ 2 =
      tfim2CohQa x y * tfim2CohQb x y := by
    rw [tfim2Coh_exp_half_sq, tfim2CohQa, tfim2CohQb, ← Real.exp_add]
    congr 1
    ring
  have hm : tfim2CohM x y ^ 2 = tfim2CohQ x y * tfim2OddEta (y / 2) ^ 2 := by
    unfold tfim2CohM tfim2CohQ
    rw [mul_pow, mul_pow, he]
  rw [hm]
  exact (mul_le_mul_of_nonneg_left (tfim2Coh_eta_sq_le_one _) (tfim2CohQ_pos x y).le).trans_eq
    (mul_one _)

theorem tfim2Coh_cosh_half_sq (y : ℝ) :
    Real.cosh y = 2 * Real.cosh (y / 2) ^ 2 - 1 := by
  calc
    Real.cosh y = Real.cosh (2 * (y / 2)) := by congr 1; ring
    _ = _ := by rw [Real.cosh_two_mul, Real.sinh_sq]; ring

theorem tfim2Coh_exp_pair_sinh (x : ℝ) :
    Real.exp x + Real.exp (-x) = 2 + 4 * Real.sinh (x / 2) ^ 2 := by
  have hc := tfim2Coh_cosh_half_sq x
  have hs := Real.cosh_sq_sub_sinh_sq (x / 2)
  rw [Real.cosh_eq] at hc
  nlinarith

/-- The Gaussian ratio absorbs the hyperbolic midpoint factor for ordered positive gaps. -/
theorem tfim2Coh_Q_le_A_qa_exp (x y : ℝ) (hy : 0 < y) (hxy : y < x) :
    tfim2CohQ x y ≤ tfim2CohA x y *
      (tfim2CohQa x y * Real.exp (tfim2CohHalfA x y)) := by
  have hcosh : Real.cosh (y / 2) ^ 2 ≤ Real.exp (y ^ 2 / 4) := by
    have hc := Real.cosh_le_exp_half_sq (y / 2)
    calc
      Real.cosh (y / 2) ^ 2 = Real.cosh (y / 2) * Real.cosh (y / 2) := by ring
      _ ≤ Real.exp ((y / 2) ^ 2 / 2) * Real.exp ((y / 2) ^ 2 / 2) :=
        mul_le_mul hc hc (Real.cosh_pos _).le (Real.exp_nonneg _)
      _ = Real.exp (y ^ 2 / 4) := by rw [← Real.exp_add]; congr 1; ring
  have hexp : Real.exp (y ^ 2 / 4) ≤ Real.exp (x * y) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_pos hy (sub_pos.mpr hxy), sq_nonneg y]
  have hratio : tfim2CohQa x y = tfim2CohQb x y * Real.exp (x * y) := by
    unfold tfim2CohQa tfim2CohQb
    rw [← Real.exp_add]
    congr 1
    unfold tfim2CohHalfA tfim2CohHalfB
    ring
  have hqa : tfim2CohQb x y * Real.cosh (y / 2) ^ 2 ≤ tfim2CohQa x y := by
    rw [hratio]
    exact mul_le_mul_of_nonneg_left (hcosh.trans hexp) (tfim2CohQb_pos x y).le
  have hQ : tfim2CohQ x y ≤ tfim2CohQa x y ^ 2 := by
    calc
      tfim2CohQ x y = tfim2CohQa x y *
          (tfim2CohQb x y * Real.cosh (y / 2) ^ 2) := by unfold tfim2CohQ; ring
      _ ≤ tfim2CohQa x y * tfim2CohQa x y :=
        mul_le_mul_of_nonneg_left hqa (tfim2CohQa_pos x y).le
      _ = _ := by ring
  have ha : 0 ≤ tfim2CohHalfA x y := by unfold tfim2CohHalfA; linarith
  have he : 1 ≤ Real.exp (tfim2CohHalfA x y) := by
    simpa only [Real.exp_zero] using Real.exp_le_exp.mpr ha
  have hce : 1 ≤ Real.cosh (tfim2CohHalfA x y) * Real.exp (tfim2CohHalfA x y) := by
    simpa only [one_mul] using
      mul_le_mul (Real.one_le_cosh _) he zero_le_one (Real.cosh_pos _).le
  calc
    tfim2CohQ x y ≤ tfim2CohQa x y ^ 2 := hQ
    _ ≤ tfim2CohQa x y ^ 2 *
        (Real.cosh (tfim2CohHalfA x y) * Real.exp (tfim2CohHalfA x y)) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hce (sq_nonneg (tfim2CohQa x y))
    _ = _ := by unfold tfim2CohA; ring

/-- The second ordered-gap bound follows from the exact hyperbolic product identity. -/
theorem tfim2Coh_Q_le_AB (x y : ℝ) :
    tfim2CohQ x y ≤ tfim2CohA x y * tfim2CohB x y := by
  have hab : tfim2CohHalfA x y + tfim2CohHalfB x y = x := by
    unfold tfim2CohHalfA tfim2CohHalfB
    ring
  have hba : tfim2CohHalfB x y - tfim2CohHalfA x y = y := by
    unfold tfim2CohHalfA tfim2CohHalfB
    ring
  have hcadd := Real.cosh_add (tfim2CohHalfA x y) (tfim2CohHalfB x y)
  have hcsub := Real.cosh_sub (tfim2CohHalfB x y) (tfim2CohHalfA x y)
  rw [hab] at hcadd
  rw [hba] at hcsub
  have hc : Real.cosh (y / 2) ^ 2 ≤
      Real.cosh (tfim2CohHalfA x y) * Real.cosh (tfim2CohHalfB x y) := by
    nlinarith [tfim2Coh_cosh_half_sq y, Real.one_le_cosh x]
  calc
    tfim2CohQ x y ≤ tfim2CohQa x y * tfim2CohQb x y *
        (Real.cosh (tfim2CohHalfA x y) * Real.cosh (tfim2CohHalfB x y)) :=
      mul_le_mul_of_nonneg_left hc (mul_pos (tfim2CohQa_pos x y) (tfim2CohQb_pos x y)).le
    _ = tfim2CohA x y * tfim2CohB x y := by unfold tfim2CohA tfim2CohB; ring

/-- The third ordered-gap bound is strict because the physical separation `y` is positive. -/
theorem tfim2Coh_Q_lt_edges (x y : ℝ) (hy : 0 < y) :
    tfim2CohQ x y <
      (tfim2CohQa x y * Real.exp (-tfim2CohHalfA x y)) *
      (tfim2CohQb x y * Real.exp (tfim2CohHalfB x y)) := by
  have he : Real.exp (-(y / 2)) < Real.exp (y / 2) := by
    apply Real.exp_lt_exp.mpr
    linarith
  have hc : Real.cosh (y / 2) < Real.exp (y / 2) := by
    rw [Real.cosh_eq]
    linarith
  have hcsq : Real.cosh (y / 2) ^ 2 < Real.exp y := by
    have heq : Real.exp (y / 2) * Real.exp (y / 2) = Real.exp y := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [← heq]
    nlinarith [mul_pos (sub_pos.mpr hc) (add_pos (Real.exp_pos (y / 2))
      (Real.cosh_pos (y / 2)))]
  have hpair : Real.exp (-tfim2CohHalfA x y) * Real.exp (tfim2CohHalfB x y) =
      Real.exp y := by
    rw [← Real.exp_add]
    congr 1
    unfold tfim2CohHalfA tfim2CohHalfB
    ring
  calc
    tfim2CohQ x y < tfim2CohQa x y * tfim2CohQb x y * Real.exp y :=
      mul_lt_mul_of_pos_left hcsq (mul_pos (tfim2CohQa_pos x y) (tfim2CohQb_pos x y))
    _ = _ := by rw [← hpair]; ring

end QuantumAlgorithmResearch.GibbsParentHamiltonian
