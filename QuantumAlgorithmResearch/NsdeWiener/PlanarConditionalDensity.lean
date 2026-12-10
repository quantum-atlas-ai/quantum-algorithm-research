module

public import QuantumAlgorithmResearch.NsdeWiener.CovarianceDensityBias
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

# Signed second-order bias of the planar conditional mean

On a sector around the positive first axis, the diagonal entry of the
normalized outer product has strictly negative response to covariance
concentrated along the second axis.
-/

namespace QuantumAlgorithmResearch.NsdeWiener

open scoped BigOperators

/-- The quadratic term of the first diagonal entry of the normalized
outer product, using the linear and quadratic split of the cubic remainder. -/
@[expose] public noncomputable def planarDiagonalQuadratic (x y u v : ℝ) : ℝ :=
  let n := x ^ 2 + y ^ 2
  let p := x * x / n
  let k := x * u + y * v
  let linear := (x * u + u * x - 2 * k * p) / n
  (u * u - (u ^ 2 + v ^ 2) * p - 2 * k * linear) / n

/-- The coefficients of the physical first-diagonal response, with the
full coefficient of the mixed increment written explicitly. -/
public theorem planar_diagonal_quadratic_coefficients (x y u v : ℝ)
    (hn : x ^ 2 + y ^ 2 ≠ 0) :
    planarDiagonalQuadratic x y u v =
      (y ^ 2 * (y ^ 2 - 3 * x ^ 2) * u ^ 2 +
        4 * x * y * (x ^ 2 - y ^ 2) * (u * v) +
        x ^ 2 * (3 * y ^ 2 - x ^ 2) * v ^ 2) / (x ^ 2 + y ^ 2) ^ 3 := by
  unfold planarDiagonalQuadratic
  dsimp only
  field_simp [hn]; ring

/-- A planar covariance concentrated in the second coordinate forces a
signed negative diagonal bias in a cone around the positive first axis.
The mixed covariance is paired with the full mixed response coefficient. -/
public theorem planar_sector_covariance_response_le
    (x y cxx cxy cyy : ℝ) (hx : 0 < x) (hy : |y| ≤ x / 4)
    (hxx : 0 ≤ cxx) (hyy : 0 ≤ cyy) (hxy : |cxy| ≤ cyy / 8) :
    (y ^ 2 * (y ^ 2 - 3 * x ^ 2) * cxx + 4 * x * y * (x ^ 2 - y ^ 2) * cxy +
      x ^ 2 * (3 * y ^ 2 - x ^ 2) * cyy) / (x ^ 2 + y ^ 2) ^ 3 ≤
      -cyy / (4 * (x ^ 2 + y ^ 2)) := by
  let n := x ^ 2 + y ^ 2
  have hn : 0 < n := add_pos_of_pos_of_nonneg (sq_pos_of_pos hx) (sq_nonneg y)
  have hySq : y ^ 2 ≤ x ^ 2 / 16 := by
    have hSquare := pow_le_pow_left₀ (abs_nonneg y) hy 2
    rw [sq_abs] at hSquare
    nlinarith only [hSquare]
  have hFirst : (3 / 4) * n ≤ x ^ 2 := by
    dsimp only [n]
    nlinarith only [hySq, sq_nonneg x]
  have hSecond : (2 / 3) * n ≤ x ^ 2 - 3 * y ^ 2 := by
    dsimp only [n]
    nlinarith only [hySq, sq_nonneg x]
  have hCore : n ^ 2 / 2 ≤ x ^ 2 * (x ^ 2 - 3 * y ^ 2) := by
    calc
      _ = ((3 / 4) * n) * ((2 / 3) * n) := by ring
      _ ≤ _ := mul_le_mul hFirst hSecond (mul_nonneg (by norm_num) hn.le) (sq_nonneg x)
  have hXAxis : y ^ 2 * (y ^ 2 - 3 * x ^ 2) * cxx ≤ 0 := by
    have hLocal : y ^ 2 - 3 * x ^ 2 ≤ 0 := by nlinarith only [hySq, sq_nonneg x]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg y) hLocal) hxx
  have hYAxis :
      x ^ 2 * (3 * y ^ 2 - x ^ 2) * cyy ≤ -(n ^ 2 / 2) * cyy := by
    calc
      _ = -(x ^ 2 * (x ^ 2 - 3 * y ^ 2)) * cyy := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (neg_le_neg hCore) hyy
  have hProduct : 2 * |x * y| ≤ n := by
    have hSquare : 0 ≤ |x| ^ 2 - 2 * |x| * |y| + |y| ^ 2 := by
      nlinarith only [sq_nonneg (|x| - |y|)]
    simp only [sq_abs] at hSquare
    rw [abs_mul]
    dsimp only [n]
    nlinarith only [hSquare]
  have hDifference : |x ^ 2 - y ^ 2| ≤ n := by
    apply abs_le.mpr
    dsimp only [n]
    constructor <;> linarith only [sq_nonneg x, sq_nonneg y]
  have hCrossCoefficient : |4 * x * y * (x ^ 2 - y ^ 2)| ≤ 2 * n ^ 2 := by
    calc
      _ = 2 * ((2 * |x * y|) * |x ^ 2 - y ^ 2|) := by
        simp only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]; ring
      _ ≤ 2 * (n * n) := mul_le_mul_of_nonneg_left
        (mul_le_mul hProduct hDifference (abs_nonneg _) hn.le) (by norm_num)
      _ = _ := by ring
  have hCross :
      4 * x * y * (x ^ 2 - y ^ 2) * cxy ≤ (n ^ 2 / 4) * cyy := by
    calc
      _ ≤ |4 * x * y * (x ^ 2 - y ^ 2) * cxy| := le_abs_self _
      _ = |4 * x * y * (x ^ 2 - y ^ 2)| * |cxy| := abs_mul _ _
      _ ≤ (2 * n ^ 2) * (cyy / 8) :=
        mul_le_mul hCrossCoefficient hxy (abs_nonneg _) (mul_nonneg (by norm_num) (sq_nonneg _))
      _ = _ := by ring
  change _ / n ^ 3 ≤ -cyy / (4 * n)
  calc
    _ ≤ (-(n ^ 2 / 4) * cyy) / n ^ 3 := by
      apply div_le_div_of_nonneg_right _ (pow_nonneg hn.le _)
      nlinarith only [hXAxis, hYAxis, hCross]
    _ = _ := by field_simp [hn.ne']

/-- Quadratic mass scaling makes inverse-cubic weighted moments
summable on expanding dyadic shells, with a cost proportional to the
inverse inner radius and independent of the number of shells. -/
public theorem dyadic_inverse_cubic_moment_sum_le
    (moment : ℕ → ℝ) (levels : ℕ) (u scale : ℝ)
    (hu : 0 < u) (hScale : 0 ≤ scale)
    (hMoment : ∀ j < levels, moment j ≤ scale * (u * (2 : ℝ) ^ j) ^ 2) :
    (∑ j ∈ Finset.range levels, moment j / (u * (2 : ℝ) ^ j) ^ 3) ≤ 2 * scale / u := by
  have hTerm (j : ℕ) (hj : j ∈ Finset.range levels) :
      moment j / (u * (2 : ℝ) ^ j) ^ 3 ≤ (scale / u) * (1 / 2 : ℝ) ^ j := by
    have hp : 0 < (2 : ℝ) ^ j := pow_pos (by norm_num) _
    have hr := mul_pos hu hp
    calc
      _ ≤ scale * (u * (2 : ℝ) ^ j) ^ 2 / (u * (2 : ℝ) ^ j) ^ 3 :=
        div_le_div_of_nonneg_right (hMoment j (Finset.mem_range.mp hj)) (pow_nonneg hr.le _)
      _ = scale / (u * (2 : ℝ) ^ j) := by field_simp [hr.ne']
      _ = (scale / u) * (1 / (2 : ℝ) ^ j) := by
        simp only [div_eq_mul_inv, mul_inv_rev, one_mul]
        ring
      _ = _ := by rw [div_pow, one_pow]
  have hGeometric (k : ℕ) : (∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ j) =
      2 - 2 * (1 / 2 : ℝ) ^ k := by
    induction k with
    | zero => norm_num
    | succ k ih =>
        rw [Finset.sum_range_succ, ih, pow_succ]
        ring
  have hBound : (∑ j ∈ Finset.range levels, (1 / 2 : ℝ) ^ j) ≤ 2 := by
    rw [hGeometric]
    have hNonneg := pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) levels
    linarith only [hNonneg]
  calc
    _ ≤ ∑ j ∈ Finset.range levels, (scale / u) * (1 / 2 : ℝ) ^ j := Finset.sum_le_sum hTerm
    _ = (scale / u) * ∑ j ∈ Finset.range levels, (1 / 2 : ℝ) ^ j := by rw [Finset.mul_sum]
    _ ≤ (scale / u) * 2 := mul_le_mul_of_nonneg_left hBound (div_nonneg hScale hu.le)
    _ = _ := by ring

/-- Every selected covariance eigenvalue above the frequency threshold
contributes a factor at most one half to the fourth power of the
quadratic characteristic determinant. The unselected factors can only
decrease that product. -/
public theorem planar_quadratic_characteristic_det_fourth_le
    {I : Type*} [Fintype I]
    (eigenvalue : I → ℝ) (selected : Finset I) (frequency floor : ℝ)
    (hFloor : 0 ≤ floor) (hFreq : 1 ≤ 4 * frequency ^ 2 * floor ^ 2)
    (hSelected : ∀ i ∈ selected, floor ≤ eigenvalue i) :
    (∏ i, 1 / (1 + 4 * frequency ^ 2 * (eigenvalue i) ^ 2)) ≤
      (1 / 2 : ℝ) ^ selected.card := by
  let factor (i : I) : ℝ := 1 / (1 + 4 * frequency ^ 2 * (eigenvalue i) ^ 2)
  have hNonneg (i : I) : 0 ≤ factor i := by
    dsimp only [factor]
    positivity
  have hOne (i : I) : factor i ≤ 1 := by
    have hDen : (1 : ℝ) ≤ 1 + 4 * frequency ^ 2 * (eigenvalue i) ^ 2 := by
      linarith only [show 0 ≤ 4 * frequency ^ 2 * (eigenvalue i) ^ 2 by positivity]
    simpa only [factor, div_one] using one_div_le_one_div_of_le zero_lt_one hDen
  have hHalf (i : I) (hi : i ∈ selected) : factor i ≤ 1 / 2 := by
    have hSquare := pow_le_pow_left₀ hFloor (hSelected i hi) 2
    have hScaled :=
      mul_le_mul_of_nonneg_left hSquare (show 0 ≤ 4 * frequency ^ 2 by positivity)
    have hDen : (2 : ℝ) ≤ 1 + 4 * frequency ^ 2 * (eigenvalue i) ^ 2 := by
      linarith only [hScaled, hFreq]
    exact one_div_le_one_div_of_le (by norm_num) hDen
  change (∏ i, factor i) ≤ _
  calc
    _ ≤ ∏ i ∈ selected, factor i :=
      Finset.prod_le_prod_of_subset_of_le_one₀ (Finset.subset_univ selected)
        (fun i _ => hNonneg i) (fun i _ _ => hOne i)
    _ ≤ ∏ _i ∈ selected, (1 / 2 : ℝ) :=
      Finset.prod_le_prod₀ (fun i _ => hNonneg i) hHalf
    _ = _ := Finset.prod_const _

/-- A positive orthogonal residual of the terminal kernel gives a
coercive joint frequency energy, even when the terminal kernel overlaps
all the observed coordinates. -/
public theorem joint_terminal_record_frequency_coercivity
    {I : Type*} [Fintype I] (u residual : ℝ) (overlap frequency : I → ℝ)
    (hResidual : 0 ≤ residual) :
    residual * (u ^ 2 + ∑ i, (frequency i) ^ 2) ≤
      max (1 + 2 * (∑ i, (overlap i) ^ 2)) (2 * residual) *
        (residual * u ^ 2 + ∑ i, (frequency i + u * overlap i) ^ 2) := by
  let observed := ∑ i, (overlap i) ^ 2
  let energy := ∑ i, (frequency i + u * overlap i) ^ 2
  change residual * (u ^ 2 + ∑ i, (frequency i) ^ 2) ≤
    max (1 + 2 * observed) (2 * residual) * (residual * u ^ 2 + energy)
  have hSquare (i : I) :
      (frequency i) ^ 2 ≤ 2 * (frequency i + u * overlap i) ^ 2 +
        (2 * u ^ 2) * (overlap i) ^ 2 := by
    nlinarith only [sq_nonneg (frequency i + 2 * u * overlap i)]
  have hSum : (∑ i, (frequency i) ^ 2) ≤ 2 * energy + (2 * u ^ 2) * observed := by
    calc
      _ ≤ ∑ i, (2 * (frequency i + u * overlap i) ^ 2 +
          (2 * u ^ 2) * (overlap i) ^ 2) := Finset.sum_le_sum (fun i _ => hSquare i)
      _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum, energy, observed]
  have hEnergy : 0 ≤ energy := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  calc
    _ ≤ residual * (u ^ 2 + (2 * energy + (2 * u ^ 2) * observed)) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl hSum) hResidual
    _ = (1 + 2 * observed) * (residual * u ^ 2) + (2 * residual) * energy := by ring
    _ ≤ max (1 + 2 * observed) (2 * residual) * (residual * u ^ 2) +
        max (1 + 2 * observed) (2 * residual) * energy :=
      add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (mul_nonneg hResidual (sq_nonneg _)))
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hEnergy)
    _ = _ := (mul_add _ _ _).symm

end QuantumAlgorithmResearch.NsdeWiener
