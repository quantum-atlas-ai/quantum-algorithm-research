module

public import QuantumAlgorithmResearch.Concepts.TrotterCircuitAlgebra.WeightedFifthCoefficient
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Tactic

@[expose] public section
/-! A universal Lie identity for the same normalized fifth coefficient. -/
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
noncomputable section
namespace TrotterConnectedIsingResearch
variable {R : Type} [Ring R] [Algebra ℝ R]

def fifthLieCombination (A B : R) (c0 c1 c2 c3 c4 c5 : ℝ) : R :=
  c0 • ⁅A,⁅A,⁅A,⁅A,B⁆⁆⁆⁆ + c1 • ⁅A,⁅A,⁅⁅A,B⁆,B⁆⁆⁆ +
    c2 • ⁅⁅A,⁅A,B⁆⁆,⁅A,B⁆⁆ + c3 • ⁅A,⁅⁅⁅A,B⁆,B⁆,B⁆⁆ +
    c4 • ⁅⁅A,B⁆,⁅⁅A,B⁆,B⁆⁆ + c5 • ⁅⁅⁅⁅A,B⁆,B⁆,B⁆,B⁆

theorem strangDefectThree_lie (A B : R) :
    strangDefectThree A B = (-1/24 : ℝ) • ⁅A,⁅A,B⁆⁆ + (1/12 : ℝ) • ⁅⁅A,B⁆,B⁆ := by
  simp only [Ring.lie_def]
  norm_num [strangDefectThree, strangCoefficientSeries, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    coefficientExp_coeff, Nat.factorial]
  simp only [add_mul, mul_add, sub_eq_add_neg, pow_succ, pow_zero,
    one_mul, smul_add, smul_neg, smul_mul_assoc, mul_assoc, neg_mul, mul_neg]
  module

theorem strangDefectFive_lie (A B : R) :
    strangDefectFive A B =
      fifthLieCombination A B (7/5760) (-7/1440) (1/360) (1/180) (1/120) (-1/720) := by
  norm_num [strangDefectFive, strangDefectThree, strangCoefficientSeries,
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, coefficientExp_coeff, Nat.factorial]
  simp only [fifthLieCombination, Ring.lie_def, add_mul, mul_add, sub_eq_add_neg,
    pow_succ, pow_zero, one_mul, smul_add, smul_neg, smul_smul,
    smul_mul_assoc, mul_smul_comm, mul_assoc, neg_mul, mul_neg]
  module

theorem strang_transport_lie (A B : R) :
    (A+B)^2 * strangDefectThree A B -
      2 • ((A+B)*strangDefectThree A B*(A+B)) + strangDefectThree A B*(A+B)^2 =
      fifthLieCombination A B (-1/24) (1/6) (-1/24) (-5/24) (-1/8) (1/12) := by
  rw [strangDefectThree_lie]
  simp only [fifthLieCombination, Ring.lie_def, add_mul, mul_add, sub_eq_add_neg,
    pow_succ, pow_zero, one_mul, smul_add, smul_neg,
    smul_mul_assoc, mul_smul_comm, mul_assoc, neg_mul, mul_neg]
  module

def fourthFifthLie (A B : R) (a : ℝ) : R :=
  fifthLieCombination A B
    (1/24000 - (13/36000)*a - (127/144000)*a^2)
    (-1/6000 + (13/9000)*a + (127/36000)*a^2)
    (-1/12000 + (13/18000)*a - (31/9000)*a^2)
    (1/4000 - (13/6000)*a - (4/1125)*a^2)
    (-1/4000 + (13/6000)*a - (31/3000)*a^2)
    (-1/6000 + (13/9000)*a + (1/18000)*a^2)

theorem fourth_fifth_defect_lie (A B : R) (a : ℝ)
    (ha : 60*a^3 - 48*a^2 + 12*a - 1 = 0) :
    PowerSeries.coeff 5 (fourthCoefficientSeries A B a) - (1/120 : ℝ) • (A+B)^5 =
      fourthFifthLie A B a := by
  rw [fourth_fifth_defect A B a ha, strangDefectFive_lie, strang_transport_lie]
  try dsimp only [fourthFifthLie, fifthLieCombination, fifthLambda, fifthKappa]
  module

end TrotterConnectedIsingResearch
