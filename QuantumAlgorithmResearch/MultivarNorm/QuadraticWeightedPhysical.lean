module

public import QuantumAlgorithmResearch.MultivarNorm.QuadraticWeightedFamily
public import QuantumAlgorithmResearch.MultivarNorm.QuadraticMixedBound
public import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge

@[expose] public section

open Qatlib.Foundations.PureStateMath.BornBridge
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! # The source optimizer, including its zero and coefficient-boundary branches -/
namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix
open scoped Matrix.Norms.L2Operator

private theorem weighted_parameters (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    let L := Real.sqrt (4*a^2+3*b^2)
    let r := 2*a/L
    let s := Real.sqrt 3*b/L
    0 ≤ r ∧ 0 ≤ s ∧ r^2+s^2 ≤ 1 ∧
      a*r/2+b*Real.sqrt 3*s/4=L/4 := by
  dsimp
  refine ⟨by positivity, by positivity, ?_⟩
  set L := Real.sqrt (4*a^2+3*b^2)
  have hLsq : L^2=4*a^2+3*b^2 := Real.sq_sqrt (by positivity)
  by_cases hL : L=0
  · simp [hL]
  have hrow : (2*a/L)^2+(Real.sqrt 3*b/L)^2=1 := by
    calc
      _ = (4*a^2+(Real.sqrt 3)^2*b^2)/L^2 := by field_simp [hL] <;> ring
      _ = (4*a^2+3*b^2)/L^2 := by rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      _ = 1 := by rw [← hLsq]; exact div_self (pow_ne_zero 2 hL)
  refine ⟨hrow.le, ?_⟩
  calc
    _ = (4*a^2+(Real.sqrt 3)^2*b^2)/(4*L) := by field_simp [hL] <;> ring
    _ = (4*a^2+3*b^2)/(4*L) := by rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    _ = L/4 := by rw [← hLsq]; field_simp [hL] <;> ring

/-- All coefficients produce a contraction in the unchanged specified block. -/
theorem quadratic_weighted_contraction (lam mu : ℂ) :
    ‖packingJointBlock quadraticF (quadraticWeightedTuple lam mu)‖ ≤ 1 := by
  by_cases h : ‖mu‖ ≤ 2*‖lam‖
  · have hp := weighted_parameters ‖lam‖ ‖mu‖ (norm_nonneg _) (norm_nonneg _)
    simpa only [quadraticWeightedTuple, if_pos h] using
      quadratic_weighted_family_contraction _ _ lam mu hp.1 hp.2.1 hp.2.2.1
  · apply l2_opNorm_le_of_mulVec_le zero_le_one
    intro v
    simp only [one_mul]
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    have h02 : (0 : Fin 3) ≠ 2 := by decide
    have h12 : (1 : Fin 3) ≠ 2 := by decide
    have h21 : (2 : Fin 3) ≠ 1 := by decide
    norm_num [norm_toEuclidean_fromVec_sq, Matrix.mulVec, dotProduct,
      packingJointBlock, quadraticF, quadraticWeightedTuple, h, Fintype.sum_prod_type,
      Fintype.sum_sum_type, Fin.sum_univ_succ, Matrix.cons_val_two,
      norm_mul, norm_div, norm_star, quadratic_unit_phase_norm,
      Matrix.one_apply, h02, h12, h21]
    nlinarith only [sq_nonneg ‖v (Sum.inl 0,0)‖, sq_nonneg ‖v (Sum.inl 0,1)‖,
      sq_nonneg ‖v (Sum.inl 0,2)‖, sq_nonneg ‖v (Sum.inl 1,0)‖,
      sq_nonneg ‖v (Sum.inl 1,1)‖, sq_nonneg ‖v (Sum.inl 1,2)‖,
      sq_nonneg ‖v (Sum.inl 2,0)‖, sq_nonneg ‖v (Sum.inl 2,1)‖,
      sq_nonneg ‖v (Sum.inl 2,2)‖]

/-- The e0 eigenvalue is exactly the nonnegative sharp scale in both branches. -/
theorem quadratic_weighted_eigenvector (lam mu : ℂ) :
    (lam • (quadraticWeightedTuple lam mu false * quadraticWeightedTuple lam mu true) +
      mu • (quadraticWeightedTuple lam mu true * quadraticWeightedTuple lam mu false)) *ᵥ
      ![1,0,0] = ((quadraticMixedBound lam mu : ℝ) : ℂ) • ![1,0,0] := by
  by_cases h : ‖mu‖ ≤ 2*‖lam‖
  · have hp := weighted_parameters ‖lam‖ ‖mu‖ (norm_nonneg _) (norm_nonneg _)
    dsimp only at hp
    simp only [quadraticWeightedTuple, quadraticMixedBound, if_pos h]
    rw [quadratic_weighted_family_eigenvector, hp.2.2.2]
  · have hp := quadratic_weighted_phase_cancel mu
    ext i
    fin_cases i <;>
      norm_num [quadraticWeightedTuple, quadraticMixedBound, h, Matrix.mulVec,
        dotProduct, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.cons_val_two] at hp ⊢
    linear_combination hp / 2

end QuantumAlgorithmResearch.MultivarNorm
