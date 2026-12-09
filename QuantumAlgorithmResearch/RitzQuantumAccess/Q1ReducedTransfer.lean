import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ReducedTransferData
import QuantumAlgorithmResearch.RitzQuantumAccess.Q1PeriodicStencil
import Qatlib.Concepts.ReferenceError.RefTraceError.TensorOperatorNorm
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
open Qatlib.Foundations.PureStateMath.BornBridge
set_option backward.isDefEq.respectTransparency false
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.CopyEvolution.Discriminate

/-!
# Reduced periodic Q1 transfer is a contraction and preserves the constant mode

The proof uses the assembled interpolator: even nodes copy, and odd nodes average
the two periodic neighbors. Neighbor terms remain separately counted when they
coincide on the smallest grids. No quantum implementation is asserted here.
-/

namespace QuantumAlgorithmResearch.RitzQuantumAccess

open Qatlib Matrix
open scoped Matrix.Norms.L2Operator Kronecker
set_option autoImplicit false

private def rtNodes (N : ℕ) : (Fin N × Fin 2) ≃ Fin (2 * N) where
  toFun p := ⟨2 * p.1.val + p.2.val, by have := p.1.isLt; have := p.2.isLt; omega⟩
  invFun i := (⟨i.val / 2, by have := i.isLt; omega⟩,
    ⟨i.val % 2, Nat.mod_lt _ (by omega)⟩)
  left_inv := by
    rintro ⟨i, e⟩
    apply Prod.ext <;> apply Fin.ext <;> dsimp
    · have := e.isLt; omega
    · have := e.isLt; omega
  right_inv := by intro i; apply Fin.ext; dsimp; omega

private theorem rt_next (N : ℕ) [NeZero N] (i : Fin N) : q1Next i = i + 1 := by
  apply Fin.ext
  simp [q1Next, Fin.add_def, Nat.add_mod_mod]

private theorem rt_apply (N : ℕ) [NeZero N] (v : Fin N → ℂ)
    (k : Fin N) (e : Fin 2) :
    (q1GridInterpolation N *ᵥ v) (rtNodes N (k, e)) =
      if e = 0 then v k else (v k + v (q1Next k)) / 2 := by
  have hf : q1CoarseFloor (rtNodes N (k, e)) = k := by
    apply Fin.ext
    change (2 * k.val + e.val) / 2 = k.val
    have := e.isLt
    omega
  have hp : (rtNodes N (k, e)).val % 2 = e.val := by
    change (2 * k.val + e.val) % 2 = e.val
    have := e.isLt
    omega
  rw [q1_grid_interpolation_apply, hf, hp]
  congr 1
  apply propext
  constructor
  · intro h; exact Fin.ext h
  · intro h; subst e; rfl

private theorem rt_average_sq (z w : ℂ) :
    ‖(z + w) / 2‖ ^ 2 ≤ (‖z‖ ^ 2 + ‖w‖ ^ 2) / 2 := by
  have ht := norm_add_le z w
  have hs : ‖z + w‖ ^ 2 ≤ 2 * (‖z‖ ^ 2 + ‖w‖ ^ 2) := by
    nlinarith [norm_nonneg (z + w), norm_nonneg z, norm_nonneg w,
      sq_nonneg (‖z‖ - ‖w‖)]
  rw [norm_div]
  norm_num
  nlinarith

private theorem rt_interpolation_sq (N : ℕ) [NeZero N] (v : Fin N → ℂ) :
    ‖toEuclidean_fromVec (q1GridInterpolation N *ᵥ v)‖ ^ 2 ≤
      2 * ‖toEuclidean_fromVec v‖ ^ 2 := by
  have hsum : ∑ k : Fin N, ‖v (q1Next k)‖ ^ 2 = ∑ k : Fin N, ‖v k‖ ^ 2 := by
    simpa only [rt_next, Equiv.coe_addRight] using
      Equiv.sum_comp (Equiv.addRight (1 : Fin N)) (fun k => ‖v k‖ ^ 2)
  calc
    ‖toEuclidean_fromVec (q1GridInterpolation N *ᵥ v)‖ ^ 2 =
        ∑ k : Fin N, (‖v k‖ ^ 2 + ‖(v k + v (q1Next k)) / 2‖ ^ 2) := by
      rw [norm_toEuclidean_fromVec_sq, ← Equiv.sum_comp (rtNodes N),
        Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro k _
      simp [Fin.sum_univ_two, rt_apply]
    _ ≤ ∑ k : Fin N, (‖v k‖ ^ 2 + (‖v k‖ ^ 2 + ‖v (q1Next k)‖ ^ 2) / 2) := by
      exact Finset.sum_le_sum fun k _ => add_le_add_right (rt_average_sq _ _) _
    _ = 2 * ‖toEuclidean_fromVec v‖ ^ 2 := by
      rw [norm_toEuclidean_fromVec_sq, Finset.sum_add_distrib, ← Finset.sum_div,
        Finset.sum_add_distrib, hsum]
      ring

private theorem rt_interpolation_norm (N : ℕ) [NeZero N] :
    ‖q1GridInterpolation N‖ ≤ Real.sqrt 2 := by
  apply l2_opNorm_le_of_mulVec_le (Real.sqrt_nonneg 2)
  intro v
  have hs := rt_interpolation_sq N v
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  exact hs

private theorem rt_row_sum (N : ℕ) [NeZero N] (i : Fin (2 * N)) :
    ∑ j : Fin N, q1GridInterpolation N i j = 1 := by
  have h := q1_grid_interpolation_apply (fun _ : Fin N => (1 : ℂ)) i
  simp only [Matrix.mulVec, dotProduct, mul_one] at h
  split_ifs at h <;> simpa using h

private theorem rt_entry_even (N : ℕ) [NeZero N] (k j : Fin N) :
    q1GridInterpolation N (rtNodes N (k, 0)) j = if k = j then 1 else 0 := by
  simpa [Matrix.mulVec, dotProduct, mul_ite] using
    rt_apply N (fun l => if l = j then (1 : ℂ) else 0) k 0

private theorem rt_entry_odd (N : ℕ) [NeZero N] (k j : Fin N) :
    q1GridInterpolation N (rtNodes N (k, 1)) j =
      ((if k = j then 1 else 0) + (if q1Next k = j then 1 else 0)) / 2 := by
  simpa [Matrix.mulVec, dotProduct, mul_ite] using
    rt_apply N (fun l => if l = j then (1 : ℂ) else 0) k 1

private theorem rt_column_sum (N : ℕ) [NeZero N] (j : Fin N) :
    ∑ i : Fin (2 * N), q1GridInterpolation N i j = 2 := by
  have hnext : ∑ k : Fin N, (if q1Next k = j then (1 : ℂ) else 0) = 1 := by
    calc
      _ = ∑ k : Fin N, (if k = j then (1 : ℂ) else 0) := by
        simpa only [rt_next, Equiv.coe_addRight] using Equiv.sum_comp (Equiv.addRight (1 : Fin N))
          (fun k => if k = j then (1 : ℂ) else 0)
      _ = 1 := by simp
  rw [← Equiv.sum_comp (rtNodes N), Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, rt_entry_even, rt_entry_odd]
  rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_add_distrib, hnext]
  norm_num

private theorem rt_tensor_row_sum (N : ℕ) [NeZero N]
    (i : Fin (2 * N) × Fin (2 * N)) :
    ∑ j : Fin N × Fin N, q1PeriodicInterpolation2D N i j = 1 := by
  rcases i with ⟨i₁, i₂⟩
  simp only [q1PeriodicInterpolation2D, Fintype.sum_prod_type, Matrix.kroneckerMap_apply]
  rw [← Finset.sum_mul_sum, rt_row_sum, rt_row_sum]
  norm_num

private theorem rt_tensor_column_sum (N : ℕ) [NeZero N] (j : Fin N × Fin N) :
    ∑ i : Fin (2 * N) × Fin (2 * N), q1PeriodicInterpolation2D N i j = 4 := by
  rcases j with ⟨j₁, j₂⟩
  simp only [q1PeriodicInterpolation2D, Fintype.sum_prod_type, Matrix.kroneckerMap_apply]
  rw [← Finset.sum_mul_sum, rt_column_sum, rt_column_sum]
  norm_num

/-- The actual reduced nodal interpolator and its adjoint are contractions. -/
theorem q1_periodic_reduced_transfer_2d_norm (N : ℕ) [NeZero N] :
    ‖q1PeriodicReducedTransfer2D N‖ ≤ 1 ∧
      ‖(q1PeriodicReducedTransfer2D N)ᴴ‖ ≤ 1 := by
  have hnorm : ‖q1PeriodicReducedTransfer2D N‖ ≤ 1 := by
    rw [q1PeriodicReducedTransfer2D, norm_smul, q1PeriodicInterpolation2D,
      l2_norm_kronecker]
    have h := rt_interpolation_norm N
    have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    norm_num
    nlinarith [norm_nonneg (q1GridInterpolation N), Real.sqrt_nonneg 2]
  exact ⟨hnorm, by simpa only [Matrix.l2_opNorm_conjTranspose] using hnorm⟩

/-- Both directions preserve the normalized constant zero mode on the same grids. -/
theorem q1_periodic_reduced_transfer_2d_constant (N : ℕ) [NeZero N] :
    q1PeriodicReducedTransfer2D N *ᵥ q1PeriodicReducedConstant2D N =
      q1PeriodicReducedConstant2D (2 * N) ∧
      (q1PeriodicReducedTransfer2D N)ᴴ *ᵥ q1PeriodicReducedConstant2D (2 * N) =
        q1PeriodicReducedConstant2D N := by
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne N)
  constructor
  · funext i
    change (∑ j, ((1 / 2 : ℂ) * q1PeriodicInterpolation2D N i j) * (1 / (N : ℂ))) =
      1 / ((2 * N : ℕ) : ℂ)
    rw [← Finset.sum_mul, ← Finset.mul_sum, rt_tensor_row_sum]
    push_cast
    field_simp
  · funext j
    change (∑ i, star ((1 / 2 : ℂ) * q1PeriodicInterpolation2D N i j) *
      (1 / ((2 * N : ℕ) : ℂ))) = 1 / (N : ℂ)
    have hstar (a : ℂ) : star ((1 / 2 : ℂ) * a) = (1 / 2 : ℂ) * star a := by
      rw [star_mul]
      norm_num
      ring
    simp_rw [hstar]
    rw [← Finset.sum_mul, ← Finset.mul_sum, ← star_sum, rt_tensor_column_sum]
    push_cast
    field_simp
    norm_num

end QuantumAlgorithmResearch.RitzQuantumAccess
