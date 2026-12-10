module

public import QuantumAlgorithmResearch.MultivarNorm.QuadraticWeightedData
public import QuantumAlgorithmResearch.MultivarNorm.QuadraticBinomialNorm
public import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge

@[expose] public section

open Qatlib.Foundations.PureStateMath.BornBridge
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! # A physical family with independently aligned mixed coefficients -/
namespace QuantumAlgorithmResearch.MultivarNorm
open Matrix
open scoped Matrix.Norms.L2Operator

theorem quadratic_weighted_phase_cancel (z : ℂ) :
    z * star (quadraticUnitPhase z) = (‖z‖ : ℂ) := by
  calc
    _ = ((‖z‖ : ℂ) * quadraticUnitPhase z) * star (quadraticUnitPhase z) :=
      congrArg (fun w : ℂ => w * star (quadraticUnitPhase z))
        (quadratic_unit_phase_factor z).symm
    _ = _ := by rw [mul_assoc, quadratic_unit_phase_cancel, mul_one]

private theorem weighted_row (α β z w : ℂ) :
    ‖α*z+β*w‖^2 ≤ (‖α‖^2+‖β‖^2)*(‖z‖^2+‖w‖^2) := by
  have ht : ‖α*z+β*w‖ ≤ ‖α‖*‖z‖+‖β‖*‖w‖ := by
    simpa only [norm_mul] using norm_add_le (α*z) (β*w)
  have hs := mul_nonneg (sub_nonneg.mpr ht)
    (show 0 ≤ ‖α‖*‖z‖+‖β‖*‖w‖+‖α*z+β*w‖ by positivity)
  nlinarith only [hs, sq_nonneg (‖α‖*‖w‖-‖β‖*‖z‖)]

/-- The whole packing is contractive, including the zero normalized row. -/
theorem quadratic_weighted_family_contraction (r s : ℝ) (lam mu : ℂ)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hrs : r^2+s^2 ≤ 1) :
    ‖packingJointBlock quadraticF (quadraticWeightedFamily r s lam mu)‖ ≤ 1 := by
  apply l2_opNorm_le_of_mulVec_le zero_le_one
  intro v
  simp only [one_mul]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have hrow := weighted_row (s : ℂ) ((r : ℂ)*star (quadraticUnitPhase lam))
    (v (Sum.inl 1,2)) (v (Sum.inl 2,1))
  norm_num [norm_mul, norm_star, quadratic_unit_phase_norm, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hr, abs_of_nonneg hs] at hrow
  have hrow' : ‖(s : ℂ)*v (Sum.inl 1,2) +
      ((r : ℂ)*star (quadraticUnitPhase lam))*v (Sum.inl 2,1)‖^2 ≤
      ‖v (Sum.inl 1,2)‖^2+‖v (Sum.inl 2,1)‖^2 := by
    have hmul := mul_le_mul_of_nonneg_right hrs
      (show 0 ≤ ‖v (Sum.inl 1,2)‖^2+‖v (Sum.inl 2,1)‖^2 by positivity)
    calc
      _ ≤ (s^2+r^2)*(‖v (Sum.inl 1,2)‖^2+‖v (Sum.inl 2,1)‖^2) := hrow
      _ ≤ _ := by nlinarith only [hmul]
  have hr2 : r^2 ≤ 1 := by nlinarith only [hrs, sq_nonneg s]
  have hs2 : s^2 ≤ 1 := by nlinarith only [hrs, sq_nonneg r]
  have ha1 := mul_nonneg (sub_nonneg.mpr hr2) (sq_nonneg ‖v (Sum.inl 0,1)‖)
  have ha2 := mul_nonneg (show 0 ≤ 1-s^2/4 by linarith)
    (sq_nonneg ‖v (Sum.inl 0,2)‖)
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  have hfactor : (2 : ℂ) * ((s : ℂ)/2) = s := by ring
  norm_num [norm_toEuclidean_fromVec_sq, Matrix.mulVec, dotProduct,
    packingJointBlock, quadraticF, quadraticWeightedFamily, Fintype.sum_prod_type,
    Fintype.sum_sum_type, Fin.sum_univ_succ, Matrix.cons_val_two,
    norm_mul, norm_div, norm_star, quadratic_unit_phase_norm,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr, abs_of_nonneg hs,
    abs_of_nonneg (Real.sqrt_nonneg 3), mul_pow, div_pow, Real.sq_sqrt,
    Matrix.one_apply, h02, h12, h21, hfactor] at hrow' ⊢
  nlinarith only [hrow', ha1, ha2, sq_nonneg ‖v (Sum.inl 2,0)‖,
    sq_nonneg ‖v (Sum.inl 1,1)‖, sq_nonneg ‖v (Sum.inl 2,2)‖]

/-- The selected eigenvalue is aligned to the positive real axis. -/
theorem quadratic_weighted_family_eigenvector (r s : ℝ) (lam mu : ℂ) :
    (lam • (quadraticWeightedFamily r s lam mu false *
        quadraticWeightedFamily r s lam mu true) +
      mu • (quadraticWeightedFamily r s lam mu true *
        quadraticWeightedFamily r s lam mu false)) *ᵥ ![1,0,0] =
      ((‖lam‖*r/2 + ‖mu‖*Real.sqrt 3*s/4 : ℝ) : ℂ) • ![1,0,0] := by
  have hscalar :
      lam*((r : ℂ)*star (quadraticUnitPhase lam)/2) +
        mu*(((s : ℂ)/2)*((Real.sqrt 3 : ℂ)/2*star (quadraticUnitPhase mu))) =
      ((‖lam‖*r/2 + ‖mu‖*Real.sqrt 3*s/4 : ℝ) : ℂ) := by
    calc
      _ = ((r : ℂ)/2)*(lam*star (quadraticUnitPhase lam)) +
          ((Real.sqrt 3 : ℂ)*(s : ℂ)/4)*(mu*star (quadraticUnitPhase mu)) := by ring
      _ = _ := by
        rw [quadratic_weighted_phase_cancel, quadratic_weighted_phase_cancel]
        push_cast
        ring
  ext i
  fin_cases i <;>
    norm_num [quadraticWeightedFamily, Matrix.mulVec, dotProduct, Matrix.mul_apply,
      Fin.sum_univ_succ, Matrix.cons_val_two] at hscalar ⊢
  linear_combination hscalar

end QuantumAlgorithmResearch.MultivarNorm
