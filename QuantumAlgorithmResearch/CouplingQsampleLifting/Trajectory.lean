import QuantumAlgorithmResearch.CouplingQsampleLifting.Weights
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.AdaptiveCP.BranchTrace

/-! # A deterministic quantum countdown and a fixed trace-distance obstruction -/

namespace QuantumAlgorithmResearch.CouplingQsampleLifting

open scoped BigOperators

set_option maxHeartbeats 800000

theorem basisProjector_eq_outerProduct {n : ℕ} (k : State n) :
    basisProjector k = outerProduct (Qatlib.Foundations.PureStateMath.Ket k) := by
  ext i j
  by_cases hi : i = k <;> by_cases hj : j = k <;>
    simp [basisProjector, outerProduct_apply, Qatlib.Foundations.PureStateMath.Ket, hi, hj]

theorem basisProjector_density {n : ℕ} (k : State n) :
    IsDensityOperator (basisProjector k) := by
  rw [basisProjector_eq_outerProduct]
  exact isDensityOperator_outerProduct (normalized_ket k)

theorem conjugate_basisProjector {n : ℕ} (K : Operator (dimension n)) (k : State n) :
    K * basisProjector k * K.conjTranspose =
      fun i j => K i k * star (K j k) := by
  ext i j
  simp [Matrix.mul_apply, basisProjector, Matrix.conjTranspose_apply, ite_and]

theorem shift_column_nonzero (n : ℕ) (j : State n) (hj : 0 < j.val) (i : State n) :
    shiftKraus n i j = if i = lowerIndex n j then 1 else 0 := by
  have hj0 : j ≠ zeroIndex n := by
    intro he
    have hv := congrArg Fin.val he
    simp only [zeroIndex] at hv
    omega
  have he : i.val + 1 = j.val ↔ i = lowerIndex n j := by
    constructor
    · intro h
      apply Fin.ext
      dsimp [lowerIndex]
      omega
    · intro h
      have hv := congrArg Fin.val h
      dsimp [lowerIndex] at hv
      omega
  simp only [shiftKraus, ite_eq_right hj0, he]

theorem reset_column_nonzero (n : ℕ) (j : State n) (hj : 0 < j.val) (i : State n) :
    resetKraus n i j = 0 := by
  have hj0 : j ≠ zeroIndex n := by
    intro he
    have hv := congrArg Fin.val he
    simp only [zeroIndex] at hv
    omega
  simp [resetKraus, hj0]

theorem step_basisProjector (n : ℕ) (j : State n) (hj : 0 < j.val) :
    step n (basisProjector j) = basisProjector (lowerIndex n j) := by
  simp only [step, LinearMap.add_apply, conjBranch_apply, conjugate_basisProjector]
  ext i k
  change shiftKraus n i j * star (shiftKraus n k j) +
      resetKraus n i j * star (resetKraus n k j) = basisProjector (lowerIndex n j) i k
  simp only [shift_column_nonzero n j hj, reset_column_nonzero n j hj,
    basisProjector]
  by_cases hi : i = lowerIndex n j <;> by_cases hk : k = lowerIndex n j <;>
    simp [hi, hk]


theorem quantumIterate_countdown (n m : ℕ) (hm : m ≤ n + 2) :
    quantumIterate n m (basisProjector (lastIndex n)) =
      basisProjector (countdownIndex n m) := by
  revert hm
  induction m with
  | zero =>
      intro _
      simp [quantumIterate, countdownIndex, lastIndex]
  | succ m ih =>
      intro hm
      have hm' : m ≤ n + 2 := by omega
      have hpos : 0 < (countdownIndex n m).val := by
        dsimp [countdownIndex]
        omega
      have he : lowerIndex n (countdownIndex n m) = countdownIndex n (m + 1) := by
        apply Fin.ext
        dsimp [lowerIndex, countdownIndex]
        omega
      change (step n : Operator (dimension n) → Operator (dimension n))^[m + 1]
        (basisProjector (lastIndex n)) = _
      rw [Function.iterate_succ_apply']
      change step n (quantumIterate n m (basisProjector (lastIndex n))) = _
      rw [ih hm', step_basisProjector n _ hpos, he]

section TraceDistance

open scoped Matrix.Norms.L2Operator

theorem basisProjector_norm_le_one {n : ℕ} (k : State n) :
    ‖basisProjector k‖ ≤ 1 := by
  have he : basisProjector k =
      Matrix.diagonal (fun i : State n => if i = k then (1 : ℂ) else 0) := by
    ext i j
    by_cases hi : i = k <;> by_cases hj : j = k <;>
      simp_all [basisProjector, Matrix.diagonal_apply, eq_comm]
  rw [he, Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  split_ifs <;> simp

theorem trace_basisProjector_mul {n : ℕ} (A : Operator (dimension n)) (k : State n) :
    Matrix.trace (basisProjector k * A) = A k k := by
  simp [Matrix.trace, Matrix.mul_apply, basisProjector, ite_and, Finset.sum_ite_irrel]

theorem diagonal_re_abs_le_traceNorm {n : ℕ} (A : Operator (dimension n)) (k : State n) :
    |(A k k).re| ≤ Matrix.traceNorm A := by
  calc
    |(A k k).re| = |(Matrix.trace (basisProjector k * A)).re| := by
      rw [trace_basisProjector_mul]
    _ ≤ ‖Matrix.trace (basisProjector k * A)‖ := Complex.abs_re_le_norm _
    _ ≤ Matrix.traceNorm (basisProjector k * A) := Matrix.abs_trace_le_traceNorm _
    _ ≤ ‖basisProjector k‖ * Matrix.traceNorm A :=
      Matrix.traceNorm_mul_le_opNorm_traceNorm _ _
    _ ≤ 1 * Matrix.traceNorm A :=
      mul_le_mul_of_nonneg_right (basisProjector_norm_le_one k) (Matrix.traceNorm_nonneg _)
    _ = Matrix.traceNorm A := one_mul _

theorem basis_distance_lower (n : ℕ) (j : State n) (hj : 0 < j.val) :
    (3 / 8 : ℝ) ≤ halfTraceDistance n (basisProjector j) (target n) := by
  have hp := stationary_le_quarter n j hj
  have he : ((basisProjector j - target n) j j).re = 1 - stationary n j := by
    simp [basisProjector, target_diagonal]
  have hd := diagonal_re_abs_le_traceNorm (basisProjector j - target n) j
  rw [he, abs_of_nonneg (by linarith)] at hd
  unfold halfTraceDistance
  linarith

/-- At every time before reaching zero, the actual channel output stays a fixed
positive trace distance from the normalized qsample. -/
theorem quantum_distance_lower (n m : ℕ) (hm : m ≤ n + 1) :
    (3 / 8 : ℝ) ≤ halfTraceDistance n
      (quantumIterate n m (basisProjector (lastIndex n))) (target n) := by
  rw [quantumIterate_countdown n m (by omega)]
  apply basis_distance_lower
  dsimp [countdownIndex]
  omega

/-- No finite time works uniformly over this actual family at fixed error 1/4. -/
theorem no_uniform_fixed_error_time :
    ¬ ∃ m : ℕ, ∀ n : ℕ, ∀ ρ : Operator (dimension n),
      IsDensityOperator ρ →
      halfTraceDistance n (quantumIterate n m ρ) (target n) ≤ 1 / 4 := by
  rintro ⟨m, hm⟩
  have hu := hm m (basisProjector (lastIndex m)) (basisProjector_density _)
  have hl := quantum_distance_lower m m (by omega)
  linarith

end TraceDistance

end QuantumAlgorithmResearch.CouplingQsampleLifting
