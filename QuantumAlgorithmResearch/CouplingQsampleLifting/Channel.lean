import QuantumAlgorithmResearch.CouplingQsampleLifting.Weights
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.AdaptiveCP.BranchTrace.CompletelyPositive

/-!
# The physical reset/cyclic-shift qsample channel

The stationary-ratio source operators equal the explicit reset and backward
shift matrices. Their Gram matrices sum to the identity, yielding a completely
positive, trace-preserving channel whose normalized qsample is a fixed state.
-/

namespace QuantumAlgorithmResearch.CouplingQsampleLifting

open Matrix
open scoped BigOperators

private theorem index_pos_of_ne_zero (n : ℕ) (j : State n)
    (hj : j ≠ zeroIndex n) : 0 < j.val := by
  have hv : j.val ≠ 0 := by
    intro h
    apply hj
    apply Fin.ext
    simpa only [zeroIndex] using h
  omega

private theorem sqrt_partition_ne_zero (n : ℕ) :
    Real.sqrt (partition n) ≠ 0 :=
  ne_of_gt (Real.sqrt_pos.mpr (partition_pos n))

private theorem sqrt_stationary_ne_zero (n : ℕ) (j : State n) :
    (Real.sqrt (stationary n j) : ℂ) ≠ 0 := by
  exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr (stationary_pos n j))

private theorem sqrt_stationary_ratio (n : ℕ) (i j : State n) :
    Real.sqrt (stationary n i) / Real.sqrt (stationary n j) =
      (1 / 2 : ℝ) ^ i.val / (1 / 2 : ℝ) ^ j.val := by
  rw [sqrt_stationary, sqrt_stationary]
  have hj : (1 / 2 : ℝ) ^ j.val ≠ 0 :=
    pow_ne_zero _ (by norm_num)
  field_simp [sqrt_partition_ne_zero n, hj]

private theorem source_shift_support_zero (n : ℕ) (i : State n) :
    (zeroIndex n = cyclicSuccessor n i) ↔ i = lastIndex n := by
  by_cases hi : i.val + 1 < dimension n
  · simp only [cyclicSuccessor, dif_pos hi]
    constructor
    · intro h
      have hv := congrArg Fin.val h
      simp only [zeroIndex] at hv
      omega
    · intro h
      have hv := congrArg Fin.val h
      simp only [lastIndex] at hv
      dsimp [dimension] at hi
      omega
  · simp only [cyclicSuccessor, dif_neg hi]
    constructor
    · intro _
      apply Fin.ext
      change i.val = n + 2
      have hlt := i.isLt
      dsimp [dimension] at hi hlt
      omega
    · intro _
      trivial

private theorem source_shift_support_nonzero (n : ℕ) (i j : State n)
    (hj : j ≠ zeroIndex n) :
    (j = cyclicSuccessor n i) ↔ i.val + 1 = j.val := by
  by_cases hi : i.val + 1 < dimension n
  · simp [cyclicSuccessor, hi, Fin.ext_iff, eq_comm]
  · simp only [cyclicSuccessor, dif_neg hi]
    constructor
    · intro h
      exact (hj h).elim
    · intro h
      have hlt := j.isLt
      omega

theorem sourceResetKraus_eq (n : ℕ) :
    sourceResetKraus n = resetKraus n := by
  ext i j
  by_cases hj : j = zeroIndex n
  · subst j
    simp [sourceResetKraus, resetKraus, sqrt_stationary_ratio,
      zeroIndex, Complex.ofReal_pow]
  · simp [sourceResetKraus, resetKraus, hj]

theorem sourceShiftKraus_eq (n : ℕ) :
    sourceShiftKraus n = shiftKraus n := by
  ext i j
  by_cases hj : j = zeroIndex n
  · subst j
    simp only [sourceShiftKraus, shiftKraus, source_shift_support_zero]
    by_cases hi : i = lastIndex n
    · subst i
      simp only [sqrt_stationary_ratio,
        lastIndex, zeroIndex, pow_zero, div_one, Complex.ofReal_pow]
      norm_num
      rw [dimension, show n + 3 = (n + 2) + 1 by omega, pow_succ]
      ring
    · simp [hi]
  · simp only [sourceShiftKraus, shiftKraus, if_neg hj,
      source_shift_support_nonzero n i j hj]
    by_cases hij : i.val + 1 = j.val
    · simp only [if_pos hij]
      rw [sqrt_stationary_ratio]
      have hjv : j.val = i.val + 1 := hij.symm
      rw [hjv, pow_succ]
      have hp : (1 / 2 : ℝ) ^ i.val ≠ 0 :=
        pow_ne_zero _ (by norm_num)
      have hratio : (1 / 2 : ℝ) *
          ((1 / 2 : ℝ) ^ i.val / ((1 / 2 : ℝ) ^ i.val * (1 / 2 : ℝ))) = 1 := by
        field_simp [hp]
      have hc := congrArg Complex.ofReal hratio
      push_cast at hc ⊢
      norm_num at hc ⊢
      exact hc
    · simp only [if_neg hij]

private def previousIndex (n : ℕ) (j : State n) : State n :=
  if j = zeroIndex n then lastIndex n else lowerIndex n j

private noncomputable def columnWeight (n : ℕ) (j : State n) : ℂ :=
  if j = zeroIndex n then (1 / 2 : ℂ) ^ dimension n else 1

private theorem previousIndex_injective (n : ℕ) :
    Function.Injective (previousIndex n) := by
  intro i j h
  have hv := congrArg Fin.val h
  apply Fin.ext
  by_cases hi : i = zeroIndex n
  · by_cases hj : j = zeroIndex n
    · simp only [hi, hj]
    · have hjp := index_pos_of_ne_zero n j hj
      have hjlt := j.isLt
      simp only [previousIndex, if_pos hi, if_neg hj, lastIndex, lowerIndex] at hv
      dsimp [dimension] at hjlt
      have hiv : i.val = 0 := by simp [hi, zeroIndex]
      omega
  · by_cases hj : j = zeroIndex n
    · have hip := index_pos_of_ne_zero n i hi
      have hilt := i.isLt
      simp only [previousIndex, if_neg hi, if_pos hj, lastIndex, lowerIndex] at hv
      dsimp [dimension] at hilt
      have hjv : j.val = 0 := by simp [hj, zeroIndex]
      omega
    · have hip := index_pos_of_ne_zero n i hi
      have hjp := index_pos_of_ne_zero n j hj
      simp only [previousIndex, if_neg hi, if_neg hj, lowerIndex] at hv
      omega

private theorem shiftKraus_column (n : ℕ) (i j : State n) :
    shiftKraus n i j =
      if i = previousIndex n j then columnWeight n j else 0 := by
  by_cases hj : j = zeroIndex n
  · simp [shiftKraus, previousIndex, columnWeight, hj]
  · have hjp := index_pos_of_ne_zero n j hj
    have hiff : (i.val + 1 = j.val) ↔ i = lowerIndex n j := by
      rw [Fin.ext_iff]
      change (i.val + 1 = j.val) ↔ i.val = j.val - 1
      omega
    simp [shiftKraus, previousIndex, columnWeight, hj, hiff]

private theorem columnWeight_star_mul (n : ℕ) (j : State n) :
    star (columnWeight n j) * columnWeight n j =
      if j = zeroIndex n then (1 / 4 : ℂ) ^ dimension n else 1 := by
  by_cases hj : j = zeroIndex n
  · simp only [columnWeight, if_pos hj, star_pow]
    have hhalf : star (1 / 2 : ℂ) = 1 / 2 := by norm_num
    rw [hhalf, ← mul_pow]
    norm_num
  · simp [columnWeight, hj]

theorem shiftKraus_gram (n : ℕ) :
    (shiftKraus n).conjTranspose * shiftKraus n =
      Matrix.diagonal (fun j : State n =>
        if j = zeroIndex n then (1 / 4 : ℂ) ^ dimension n else 1) := by
  classical
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, shiftKraus_column]
  rw [Finset.sum_eq_single (previousIndex n i)]
  · by_cases hij : i = j
    · subst j
      simpa using columnWeight_star_mul n i
    · have hp : previousIndex n i ≠ previousIndex n j := by
        intro h
        exact hij (previousIndex_injective n h)
      simp [hp, hij]
  · intro k _ hk
    simp [hk]
  · intro h
    exact (h (Finset.mem_univ _)).elim

private theorem resetKraus_zero_column_star_mul (n : ℕ) (k : State n) :
    star (resetKraus n k (zeroIndex n)) *
      resetKraus n k (zeroIndex n) =
      (((3 / 4 : ℝ) * (1 / 4 : ℝ) ^ k.val) : ℂ) := by
  simp only [resetKraus, ite_true, star_mul, star_pow]
  have hs : star (Real.sqrt (3 / 4 : ℝ) : ℂ) =
      (Real.sqrt (3 / 4 : ℝ) : ℂ) := by simp
  have hh : star (1 / 2 : ℂ) = 1 / 2 := by norm_num
  rw [hs, hh]
  have hsquare : (Real.sqrt (3 / 4 : ℝ) : ℂ) ^ 2 = 3 / 4 := by
    have h := congrArg Complex.ofReal
      (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 4))
    simpa only [Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_ofNat] using h
  have hpower : (1 / 2 : ℂ) ^ k.val * (1 / 2 : ℂ) ^ k.val =
      (1 / 4 : ℂ) ^ k.val := by
    rw [← mul_pow]
    norm_num
  calc
    _ = (Real.sqrt (3 / 4 : ℝ) : ℂ) ^ 2 *
        ((1 / 2 : ℂ) ^ k.val * (1 / 2 : ℂ) ^ k.val) := by ring
    _ = (((3 / 4 : ℝ) * (1 / 4 : ℝ) ^ k.val) : ℂ) := by
      rw [hsquare, hpower]
      push_cast
      norm_num

theorem resetKraus_gram (n : ℕ) :
    (resetKraus n).conjTranspose * resetKraus n =
      Matrix.diagonal (fun j : State n =>
        if j = zeroIndex n then (((3 / 4 : ℝ) * partition n) : ℂ) else 0) := by
  classical
  ext i j
  by_cases hi : i = zeroIndex n
  · subst i
    by_cases hj : j = zeroIndex n
    · subst j
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply,
        resetKraus_zero_column_star_mul, Matrix.diagonal_apply_eq,
        ite_true]
      have h : (∑ k : State n, (3 / 4 : ℝ) * (1 / 4 : ℝ) ^ k.val) =
          (3 / 4 : ℝ) * partition n := by
        rw [← Finset.mul_sum]
        rfl
      simpa only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow] using
        congrArg Complex.ofReal h
    · simp [Matrix.mul_apply, Matrix.conjTranspose_apply, resetKraus,
        hj, eq_comm]
  · by_cases hj : j = zeroIndex n
    · subst j
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, resetKraus,
        hi]
    · simp [Matrix.mul_apply, Matrix.conjTranspose_apply, resetKraus,
        Matrix.diagonal_apply, hi, hj]

theorem kraus_complete (n : ℕ) :
    (shiftKraus n).conjTranspose * shiftKraus n +
      (resetKraus n).conjTranspose * resetKraus n = 1 := by
  rw [shiftKraus_gram, resetKraus_gram]
  ext i j
  by_cases hij : i = j
  · subst j
    by_cases hi : i = zeroIndex n
    · simp only [Matrix.add_apply, Matrix.diagonal_apply_eq,
        if_pos hi, Matrix.one_apply, ite_true]
      have h := congrArg Complex.ofReal (partition_complete n)
      push_cast at h
      norm_num at h
      simpa [add_comm] using h
    · simp [Matrix.add_apply, hi]
  · simp [Matrix.add_apply, hij]

theorem step_completelyPositive (n : ℕ) :
    CompletelyPositive (step n) := by
  unfold step
  exact (completelyPositive_conjBranch _).add
    (completelyPositive_conjBranch _)

theorem step_tracePreserving (n : ℕ) :
    TracePreserving (step n) := by
  intro A
  calc
    Matrix.trace (step n A) =
        Matrix.trace (shiftKraus n * A * (shiftKraus n).conjTranspose) +
        Matrix.trace (resetKraus n * A * (resetKraus n).conjTranspose) := by
          simp only [step, LinearMap.add_apply, conjBranch_apply, Matrix.trace_add]
    _ = Matrix.trace
        (((shiftKraus n).conjTranspose * shiftKraus n +
          (resetKraus n).conjTranspose * resetKraus n) * A) := by
          rw [Matrix.add_mul, Matrix.trace_add]
          congr 1
          · exact Matrix.trace_mul_cycle _ _ _
          · exact Matrix.trace_mul_cycle _ _ _
    _ = Matrix.trace A := by
          rw [kraus_complete, Matrix.one_mul]

noncomputable def channel (n : ℕ) :
    QuantumChannel (dimension n) (dimension n) where
  map := step n
  completelyPositive := step_completelyPositive n
  tracePreserving := step_tracePreserving n

theorem target_eq_outerProduct (n : ℕ) :
    target n = outerProduct (qsampleAmplitude n) := rfl


theorem target_density (n : ℕ) : IsDensityOperator (target n) := by
  rw [target_eq_outerProduct]
  apply isDensityOperator_outerProduct
  change ∑ j : State n, ‖qsampleAmplitude n j‖ ^ 2 = 1
  simpa only [qsampleAmplitude_norm_sq] using stationary_sum n

theorem shiftKraus_mulVec_qsample (n : ℕ) :
    shiftKraus n *ᵥ qsampleAmplitude n =
      (1 / 2 : ℂ) • qsampleAmplitude n := by
  funext i
  rw [← sourceShiftKraus_eq]
  simp only [Matrix.mulVec, dotProduct, sourceShiftKraus, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
  simp only [qsampleAmplitude_eq_sqrt, Pi.smul_apply, smul_eq_mul,
    Complex.ofReal_div]
  field_simp [sqrt_stationary_ne_zero n (cyclicSuccessor n i)]

theorem resetKraus_mulVec_qsample (n : ℕ) :
    resetKraus n *ᵥ qsampleAmplitude n =
      (Real.sqrt (3 / 4 : ℝ) : ℂ) • qsampleAmplitude n := by
  funext i
  rw [← sourceResetKraus_eq]
  simp only [Matrix.mulVec, dotProduct, sourceResetKraus, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
  simp only [qsampleAmplitude_eq_sqrt, Pi.smul_apply, smul_eq_mul,
    Complex.ofReal_div]
  field_simp [sqrt_stationary_ne_zero n (zeroIndex n)]

private theorem outerProduct_scalar {D : ℕ} (c : ℂ) (ψ : Qatlib.Foundations.PureStateMath.QState (Fin D)) :
    outerProduct (c • ψ) = (c * star c) • outerProduct ψ := by
  ext i j
  simp only [Matrix.smul_apply, outerProduct_apply, Pi.smul_apply,
    smul_eq_mul, map_mul]
  change c * ψ i * (star c * star (ψ j)) =
    c * star c * (ψ i * star (ψ j))
  ring

theorem step_target (n : ℕ) : step n (target n) = target n := by
  simp only [step, LinearMap.add_apply, target_eq_outerProduct,
    conjBranch_outerProduct, shiftKraus_mulVec_qsample,
    resetKraus_mulVec_qsample, outerProduct_scalar]
  have hs : (Real.sqrt (3 / 4 : ℝ) : ℂ) *
      star (Real.sqrt (3 / 4 : ℝ) : ℂ) = (3 / 4 : ℂ) := by
    have h := congrArg Complex.ofReal
      (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 4))
    simpa [pow_two] using h
  rw [hs]
  norm_num [← add_smul]

end QuantumAlgorithmResearch.CouplingQsampleLifting
