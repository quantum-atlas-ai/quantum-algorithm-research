import QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaDyadicKernel
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
set_option backward.isDefEq.respectTransparency false
/-!
Complete real operator/vector rounding residuals of the actual signed dyadic
kernel. The proof-side real decode reads the stored rational entries; it is
not another producer. Both residuals use the same OLD matrix and vector.

The real-matrix bound is derived through the actual L2 operator-norm definition
and real finite Cauchy-Schwarz, without borrowing a complex-only norm bridge.
The vector norm is the Euclidean WithLp norm, not a bare Pi supremum norm.
The actual Kernel entry bounds supply every local rounding premise. Zero
dimension, precision zero and arbitrary signed integer entries are included.
No ODE, initialization, bootstrap, CPU or bit-width theorem is asserted.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaDyadicRoundNorm

open Matrix
open BoundaryMajoranaDyadicKernel
open scoped Classical BigOperators Matrix.Norms.L2Operator

section RealNormBounds

/-- Complete real-matrix L2 operator bound from uniform entry bounds. -/
theorem matrix_norm_le_of_abs_entry {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (c : ℝ) (hc : 0 ≤ c) (hA : ∀ i j, |A i j| ≤ c) :
    ‖A‖ ≤ (d : ℝ)*c := by
  have hsquare : ∀ i j, (A i j)^2 ≤ c^2 := by
    intro i j
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (A i j)) (hA i j) 2
  have hrow : ∀ i, (∑ j : Fin d, (A i j)^2) ≤ (d : ℝ)*c^2 := by
    intro i
    calc
      _ ≤ ∑ _j : Fin d, c^2 := Finset.sum_le_sum (fun j _ => hsquare i j)
      _ = _ := by simp
  rw [Matrix.l2_opNorm_def (𝕜 := ℝ)]
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (Nat.cast_nonneg d) hc)
  intro x
  change ‖(WithLp.toLp 2 (A*ᵥWithLp.ofLp x) : EuclideanSpace ℝ (Fin d))‖ ≤
    (d : ℝ)*c*‖x‖
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  have hsq :
      ‖(WithLp.toLp 2 (A*ᵥWithLp.ofLp x) : EuclideanSpace ℝ (Fin d))‖^2 ≤
        ((d : ℝ)*c)^2*‖x‖^2 := by
    rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq]
    change (∑ i : Fin d, (∑ j : Fin d, A i j*x j)^2) ≤
      ((d : ℝ)*c)^2*(∑ j : Fin d, (x j)^2)
    have hxs : 0 ≤ ∑ j : Fin d, (x j)^2 :=
      Finset.sum_nonneg (fun j _ => sq_nonneg (x j))
    have hpoint : ∀ i : Fin d,
        (∑ j : Fin d, A i j*x j)^2 ≤
          ((d : ℝ)*c^2)*(∑ j : Fin d, (x j)^2) := by
      intro i
      exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (A i) (fun j => x j)).trans
        (mul_le_mul_of_nonneg_right (hrow i) hxs)
    calc
      _ ≤ ∑ _i : Fin d, ((d : ℝ)*c^2)*(∑ j : Fin d, (x j)^2) :=
        Finset.sum_le_sum (fun i _ => hpoint i)
      _ = _ := by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
        ring
  simpa only [mul_pow] using hsq

/-- A total safe Euclidean bound, including the zero-dimensional space. -/
theorem vector_norm_le_of_abs_coordinate {d : ℕ} (u : Fin d → ℝ)
    (c : ℝ) (hc : 0 ≤ c) (hu : ∀ i, |u i| ≤ c) :
    ‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin d))‖ ≤ ((d : ℝ)+1)*c := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [EuclideanSpace.real_norm_sq_eq]
  have hs : (∑ i : Fin d, (u i)^2) ≤ (d : ℝ)*c^2 := by
    calc
      _ ≤ ∑ _i : Fin d, c^2 := Finset.sum_le_sum (fun (i : Fin d) _ => by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (u i)) (hu i) 2)
      _ = _ := by simp
  have hd : (d : ℝ) ≤ ((d : ℝ)+1)^2 := by
    nlinarith [sq_nonneg (d : ℝ),(Nat.cast_nonneg d : (0 : ℝ) ≤ (d : ℝ))]
  have hb := mul_le_mul_of_nonneg_right hd (sq_nonneg c)
  simpa only [mul_pow] using hs.trans hb

end RealNormBounds

/-- Semantic real decode of the actual stored signed matrix numerators. -/
noncomputable def realMatrix {d : ℕ} (p : ℕ) (old : State d) : Matrix (Fin d) (Fin d) ℝ :=
  fun i j => (decodeMatrix p old i j : ℝ)

/-- Semantic real decode of the actual stored signed vector numerators. -/
noncomputable def realVector {d : ℕ} (p : ℕ) (old : State d) : Fin d → ℝ :=
  fun i => (decodeVector p old i : ℝ)

theorem realMatrix_square_entry {d : ℕ} (p : ℕ) (old : State d) (i j : Fin d) :
    ((decodeMatrix p old*decodeMatrix p old) i j : ℝ)=
      (realMatrix p old*realMatrix p old) i j := by
  simp only [Matrix.mul_apply,realMatrix,Rat.cast_sum,Rat.cast_mul]

theorem realVector_average_entry {d : ℕ} (p : ℕ) (old : State d) (i : Fin d) :
    (averageInput p old i : ℝ)=
      ((1/2 : ℝ) • (realVector p old+realMatrix p old*ᵥrealVector p old)) i := by
  simp only [averageInput,realVector,realMatrix,Matrix.mulVec,dotProduct,
    Rat.cast_add,Rat.cast_div,Rat.cast_ofNat,Rat.cast_sum,Rat.cast_mul,
    Pi.smul_apply,smul_eq_mul,Pi.add_apply]
  ring

/-- The complete stored new-matrix decode minus the true OLD real square. -/
noncomputable def matrixResidual {d : ℕ} (p : ℕ) (old : State d) : Matrix (Fin d) (Fin d) ℝ :=
  realMatrix p (double p old)-realMatrix p old*realMatrix p old

/-- The complete new-vector decode minus the OLD real averaged recurrence. -/
noncomputable def vectorResidual {d : ℕ} (p : ℕ) (old : State d) : Fin d → ℝ :=
  realVector p (double p old)-
    (1/2 : ℝ) • (realVector p old+realMatrix p old*ᵥrealVector p old)

theorem matrixResidual_entry {d : ℕ} (p : ℕ) (old : State d) (i j : Fin d) :
    |matrixResidual p old i j| ≤ 1/(2 : ℝ)^p := by
  change |(decodeMatrix p (double p old) i j : ℝ)-
    (realMatrix p old*realMatrix p old) i j| ≤ _
  rw [← realMatrix_square_entry p old i j]
  exact matrix_round_error_real p old i j

theorem vectorResidual_coordinate {d : ℕ} (p : ℕ) (old : State d) (i : Fin d) :
    |vectorResidual p old i| ≤ 1/(2 : ℝ)^p := by
  change |(decodeVector p (double p old) i : ℝ)-
    ((1/2 : ℝ) • (realVector p old+realMatrix p old*ᵥrealVector p old)) i| ≤ _
  rw [← realVector_average_entry p old i]
  exact vector_round_error_real p old i

/-- Actual signed-floor matrix-square rounding, in real L2 operator norm. -/
theorem matrix_round_norm {d : ℕ} (p : ℕ) (old : State d) :
    ‖realMatrix p (double p old)-realMatrix p old*realMatrix p old‖ ≤
      (d : ℝ)/(2 : ℝ)^p := by
  have hh := matrix_norm_le_of_abs_entry (matrixResidual p old) (1/(2 : ℝ)^p)
    (by positivity) (matrixResidual_entry p old)
  simpa only [matrixResidual,div_eq_mul_inv,one_mul] using hh

/-- Actual signed-floor vector-average rounding, in the full Euclidean norm. -/
theorem vector_round_norm {d : ℕ} (p : ℕ) (old : State d) :
    ‖(WithLp.toLp 2 (realVector p (double p old)-
      (1/2 : ℝ) • (realVector p old+realMatrix p old*ᵥrealVector p old)) :
        EuclideanSpace ℝ (Fin d))‖ ≤ ((d : ℝ)+1)/(2 : ℝ)^p := by
  have hh := vector_norm_le_of_abs_coordinate (vectorResidual p old) (1/(2 : ℝ)^p)
    (by positivity) (vectorResidual_coordinate p old)
  simpa only [vectorResidual,div_eq_mul_inv,one_mul] using hh

end QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaDyadicRoundNorm
