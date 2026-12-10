import Qatlib.Concepts.CopyEvolution.Discriminate.PartialSwapEvolution
import Mathlib.Data.List.OfFn
import Mathlib.Algebra.BigOperators.Fin
import Lean.Elab.Tactic.Omega
import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Foundations.PureStateMath.Tensor
import Qatlib.Foundations.InstrumentCore.Measurement.Basic
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.AdaptiveCP.BranchTrace.CompletelyPositive
open Qatlib.Concepts.CopyEvolution.Discriminate

/-! Repeated reset, preparation and observation on one fixed register.
Reset has an explicit complete Kraus family: computational-basis measurement
followed by an outcome-dependent permutation to a known basis label. Its
forgotten channel removes correlations with old records, retaining their
reference marginal. Preparation is a separate, charged invocation of B on
every trial. No independence or reset identity is supplied as a hypothesis.

The reset permutation and the instrument are macro operations here. Their
elementary implementations and bit costs are separate obligations. Every
executed map has the same `Operator D` carrier, independently of trial count;
the histories are classical labels, not additional quantum registers. -/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory

open scoped Classical Matrix ComplexOrder

variable {D R : ℕ} {O : Type*} [Fintype O] [DecidableEq O]

/-- Kraus operator for measuring i and replacing that basis state by zero. -/
def resetKraus (zero i : Fin D) : Operator D :=
  fun a b => if a = zero ∧ b = i then 1 else 0

/-- The reset branch really is a measurement followed by conditional feedback. -/
theorem reset_kraus_measure_feedback (zero i : Fin D) :
    resetKraus zero i =
      permMatrix (Equiv.swap zero i) * Projector ({i} : Finset (Fin D)) := by
  ext a b
  simp only [Projector, Finset.mem_singleton, Matrix.mul_diagonal]
  by_cases hb : b = i
  · subst b
    simp [resetKraus, permMatrix]
  · simp [resetKraus, permMatrix, hb]

/-- The feedback permutation in the physical reset branch is unitary. -/
theorem reset_feedback_unitary (zero i : Fin D) :
    permMatrix (Equiv.swap zero i) ∈ Matrix.unitaryGroup (Fin D) ℂ := by
  apply permMatrix_unitary
  intro a
  exact (Equiv.swap zero i).left_inv a

private theorem reset_kraus_column_product (zero i a b : Fin D) :
    ((resetKraus zero i)ᴴ * resetKraus zero i) a b =
      if a = i then if b = i then 1 else 0 else 0 := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  have hterm (j : Fin D) :
      star (resetKraus zero i j a) * resetKraus zero i j b =
        if j = zero then (if a = i then if b = i then 1 else 0 else 0) else 0 := by
    by_cases hj : j = zero <;> by_cases ha : a = i <;> by_cases hb : b = i <;>
      simp [resetKraus, hj, ha, hb]
  simp_rw [hterm]
  simp

/-- Completeness is proved for the actual measure/reset Kraus operators. -/
theorem reset_kraus_complete (zero : Fin D) :
    (∑ i : Fin D, (resetKraus zero i)ᴴ * resetKraus zero i) = 1 := by
  ext a b
  simp only [Matrix.sum_apply, reset_kraus_column_product, Matrix.one_apply]
  by_cases hab : a = b
  · subst b
    simp
  · rw [ite_eq_right hab]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hai : a = i
    · subst i
      simp [Ne.symm hab]
    · simp [hai]

noncomputable def basisReset (zero : Fin D) : Instrument (Fin D) D D :=
  Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.ofKraus (resetKraus zero) (reset_kraus_complete zero)

/-- Forget only the reset's auxiliary measurement result, retaining prior records. -/
noncomputable def resetMap (zero : Fin D) : Operator D →ₗ[ℂ] Operator D :=
  (basisReset zero).forget.map

private theorem reset_kraus_branch (zero i : Fin D) (A : Operator D) :
    resetKraus zero i * A * (resetKraus zero i)ᴴ =
      A i i • outerProduct (Qatlib.Foundations.PureStateMath.Ket zero) := by
  ext a b
  by_cases ha : a = zero <;> by_cases hb : b = zero
  · subst a
    subst b
    simp [resetKraus, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.smul_apply, outerProduct, Qatlib.Foundations.PureStateMath.Ket]
  · subst a
    simp [resetKraus, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.smul_apply, outerProduct, Qatlib.Foundations.PureStateMath.Ket, hb]
  · subst b
    simp [resetKraus, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.smul_apply, outerProduct, Qatlib.Foundations.PureStateMath.Ket, ha]
  · simp [resetKraus, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.smul_apply, outerProduct, Qatlib.Foundations.PureStateMath.Ket, ha, hb]

/-- The trace-times-known-state rule is derived, not assumed as a reset oracle. -/
theorem reset_map_eq (zero : Fin D) (A : Operator D) :
    resetMap zero A = Matrix.trace A • outerProduct (Qatlib.Foundations.PureStateMath.Ket zero) := by
  change (∑ i : Fin D, (basisReset zero).branch i) A = _
  rw [LinearMap.sum_apply]
  simp only [basisReset, Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.ofKraus_branch, reset_kraus_branch]
  rw [← Finset.sum_smul]
  rfl

private theorem reset_map_linear_eq (zero : Fin D) :
    resetMap zero = traceSmulLeft (outerProduct (Qatlib.Foundations.PureStateMath.Ket zero)) := by
  apply LinearMap.ext
  intro A
  exact reset_map_eq zero A

/-- Even an entangled old history is retained while the working register resets. -/
theorem reset_reference_eq (zero : Fin D)
    (σ : Matrix (Fin D × Fin R) (Fin D × Fin R) ℂ) :
    tensorLeft (resetMap zero) σ =
      TensorGate (outerProduct (Qatlib.Foundations.PureStateMath.Ket zero)) (Matrix.traceLeft σ) := by
  rw [reset_map_linear_eq]
  exact tensorLeft_traceSmulLeft _ _

inductive SequentialTrialInstruction where
  | reset
  | prepare
  | observe
  deriving DecidableEq

/-- The actual instruction stream invokes each of the three operations per trial. -/
def sequentialTrialProgram (N : ℕ) : List SequentialTrialInstruction :=
  (List.replicate N [.reset, .prepare, .observe]).flatten

/-- Execute the first instruction before the rest, consuming observations in
chronological order. Missing records describe an invalid history and give zero. -/
noncomputable def executeSequentialTrial (zero : Fin D) (B : Operator D)
    (I : Instrument O D D) :
    List SequentialTrialInstruction → List O → (Operator D →ₗ[ℂ] Operator D)
  | [], _ => LinearMap.id
  | .reset :: cs, records => (executeSequentialTrial zero B I cs records).comp (resetMap zero)
  | .prepare :: cs, records => (executeSequentialTrial zero B I cs records).comp (conjBranch B)
  | .observe :: _, [] => 0
  | .observe :: cs, o :: records =>
      (executeSequentialTrial zero B I cs records).comp (I.branch o)

noncomputable def sequentialTrialBranch (zero : Fin D) (B : Operator D)
    (I : Instrument O D D) (N : ℕ) (ω : Fin N → O) :
    Operator D →ₗ[ℂ] Operator D :=
  executeSequentialTrial zero B I (sequentialTrialProgram N) (List.ofFn ω)

noncomputable def preparedDensity (zero : Fin D) (B : Operator D) : Operator D :=
  conjBranch B (outerProduct (Qatlib.Foundations.PureStateMath.Ket zero))

theorem prepared_density_valid (zero : Fin D) (B : Operator D)
    (hB : B ∈ Matrix.unitaryGroup (Fin D) ℂ) :
    IsDensityOperator (preparedDensity zero B) := by
  unfold preparedDensity
  rw [conjBranch_outerProduct]
  exact isDensityOperator_outerProduct (normalized_applyGate hB (normalized_ket zero))

private theorem sequential_zero_cp :
    CompletelyPositive (0 : Operator D →ₗ[ℂ] Operator D) := by
  intro r A _
  have he : ChannelAmplification (0 : Operator D →ₗ[ℂ] Operator D) r A = 0 := by
    ext i j
    rfl
  rw [he]
  exact Matrix.PosSemidef.zero

omit [DecidableEq O] in
/-- Legality follows from the interpreted instructions, also for zero branches. -/
theorem execute_sequential_trial_cp (zero : Fin D) (B : Operator D)
    (I : Instrument O D D) (program : List SequentialTrialInstruction) (records : List O) :
    CompletelyPositive (executeSequentialTrial zero B I program records) := by
  induction program generalizing records with
  | nil => exact (Qatlib.Concepts.AdaptiveCP.BranchTrace.QuantumChannel.id D).completelyPositive
  | cons instruction program ih =>
    cases instruction with
    | reset => exact (ih records).comp (basisReset zero).forget.completelyPositive
    | prepare => exact (ih records).comp (completelyPositive_conjBranch B)
    | observe =>
      cases records with
      | nil => exact sequential_zero_cp
      | cons o records => exact (ih records).comp (I.cp o)

private theorem prepare_after_reset (zero : Fin D) (B : Operator D) (A : Operator D) :
    conjBranch B (resetMap zero A) = Matrix.trace A • preparedDensity zero B := by
  rw [reset_map_eq, map_smul]
  rfl

private theorem sequential_program_succ (N : ℕ) :
    sequentialTrialProgram (N + 1) =
      .reset :: .prepare :: .observe :: sequentialTrialProgram N := by
  simp [sequentialTrialProgram, List.replicate_succ]

omit [DecidableEq O] in
private theorem execute_sequential_succ (zero : Fin D) (B : Operator D)
    (I : Instrument O D D) (N : ℕ) (o : O) (records : List O) (A : Operator D) :
    executeSequentialTrial zero B I (sequentialTrialProgram (N + 1)) (o :: records) A =
      executeSequentialTrial zero B I (sequentialTrialProgram N) records
        (Matrix.trace A • I.branch o (preparedDensity zero B)) := by
  rw [sequential_program_succ]
  simp only [executeSequentialTrial, LinearMap.comp_apply, prepare_after_reset, map_smul]

/-- The entire unnormalized branch has the product trace; zero-mass outcomes
are retained and never divided by their mass. -/
theorem sequential_trial_trace_product (zero : Fin D) (B : Operator D)
    (hB : B ∈ Matrix.unitaryGroup (Fin D) ℂ) (I : Instrument O D D)
    (N : ℕ) (ω : Fin N → O) (A : Operator D) :
    Matrix.trace (sequentialTrialBranch zero B I N ω A) =
      Matrix.trace A * ∏ i, Matrix.trace (I.branch (ω i) (preparedDensity zero B)) := by
  induction N generalizing A with
  | zero => simp [sequentialTrialBranch, sequentialTrialProgram, executeSequentialTrial]
  | succ N ih =>
    unfold sequentialTrialBranch
    rw [List.ofFn_succ, execute_sequential_succ]
    change Matrix.trace (sequentialTrialBranch zero B I N (fun i => ω i.succ)
      (Matrix.trace A • I.branch (ω 0) (preparedDensity zero B))) = _
    rw [ih, Matrix.trace_smul, Fin.prod_univ_succ]
    simp only [smul_eq_mul, mul_assoc]

/-- The same physical branch masses are the independent-record product law. -/
theorem sequential_trial_probability_product (zero : Fin D) (B : Operator D)
    (hB : B ∈ Matrix.unitaryGroup (Fin D) ℂ) (I : Instrument O D D)
    (N : ℕ) (ω : Fin N → O) (A : Operator D) (hA : IsDensityOperator A) :
    (Matrix.trace (sequentialTrialBranch zero B I N ω A)).re =
      ∏ i, instrumentProb I (preparedDensity zero B) (ω i) := by
  rw [sequential_trial_trace_product zero B hB I, hA.2, one_mul]
  have hρ := prepared_density_valid zero B hB
  simp_rw [trace_branch_eq I hρ.1]
  rw [← Complex.ofReal_prod]
  rfl

/-- The per-history reference marginal is scaled by the same physical product.
This accounts for all old quantum or classical record correlations explicitly. -/
theorem sequential_trial_reference_product (zero : Fin D) (B : Operator D)
    (hB : B ∈ Matrix.unitaryGroup (Fin D) ℂ) (I : Instrument O D D)
    (N : ℕ) (ω : Fin N → O)
    (σ : Matrix (Fin D × Fin R) (Fin D × Fin R) ℂ) :
    Matrix.traceLeft (tensorLeft (sequentialTrialBranch zero B I N ω) σ) =
      (∏ i, Matrix.trace (I.branch (ω i) (preparedDensity zero B))) • Matrix.traceLeft σ := by
  ext r s
  change Matrix.trace (sequentialTrialBranch zero B I N ω
    (fun i j => σ (i, r) (j, s))) =
      (∏ i, Matrix.trace (I.branch (ω i) (preparedDensity zero B))) *
        Matrix.trace (fun i j => σ (i, r) (j, s))
  have h := sequential_trial_trace_product zero B hB I N ω
    (fun i j => σ (i, r) (j, s))
  simpa [mul_comm] using h

/-- Counts come from the actual source stream, not from a supplied cost claim. -/
theorem sequential_program_counts (N : ℕ) :
    (sequentialTrialProgram N).count .reset = N ∧
    (sequentialTrialProgram N).count .prepare = N ∧
    (sequentialTrialProgram N).count .observe = N ∧
    (sequentialTrialProgram N).length = 3 * N := by
  induction N with
  | zero => simp [sequentialTrialProgram]
  | succ N ih =>
    rw [sequential_program_succ]
    rcases ih with ⟨hr, hp, ho, hl⟩
    simp [hr, hp, ho, hl, Nat.mul_succ, Nat.add_comm]
    omega

end QuantumAlgorithmResearch.DenseHistory
