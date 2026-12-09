import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Concepts.InstrumentCore.PovmBridge.MeasurementNetwork
import Mathlib.Data.Fintype.Fin
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.InstrumentCore.PovmBridge

/-!
# Source-level comparator factory and its unnormalized success branch

The circuit is H on the label/reference, a literal threshold-XOR permutation,
and H on the reference. Success means reference zero and comparison flag true.
The label remains coherent. No normalized successful state is defined here,
so zero thresholds and zero-probability branches remain meaningful.

FactoryNativeComparator proves the clean native shared-prefix compiler and
its full complex action in the reversed source frame; the permutation below
is not charged as one elementary gate. FactoryNativeMCX/FactoryNativeMeasure
prove the good-bit subword, physical measurement and discard/reset.
FactoryNativeAttempt composes the actual H layers, comparison and measured
retry; total host and reset-resource obligations remain separate.
-/

namespace QuantumAlgorithmResearch.CouplingWarmStart

open Matrix
open scoped BigOperators Kronecker ComplexOrder
set_option autoImplicit false

abbrev FactoryBasis (h : ℕ) := (Bool × Reg h) × Bool

def factoryZero (h : ℕ) : FactoryBasis h := ((false, ZeroStr h), false)

/-- Flip only the comparison flag, using the actual unsigned threshold. -/
def factoryComparator (h : ℕ) (A : Bool → ℕ) (z : FactoryBasis h) : FactoryBasis h :=
  if (bitVecEquiv h z.1.2).val < A z.1.1 then (z.1, !z.2) else z

theorem factoryComparator_involutive (h : ℕ) (A : Bool → ℕ) :
    Function.Involutive (factoryComparator h A) := by
  rintro ⟨⟨b,x⟩,f⟩
  by_cases hx : (bitVecEquiv h x).val < A b <;>
    simp [factoryComparator, hx]

noncomputable def factoryPrepareGate (h : ℕ) :
    Matrix (FactoryBasis h) (FactoryBasis h) ℂ :=
  (Hadamard ⊗ₖ HadamardN h) ⊗ₖ (1 : Matrix Bool Bool ℂ)

noncomputable def factoryUnprepareGate (h : ℕ) :
    Matrix (FactoryBasis h) (FactoryBasis h) ℂ :=
  ((1 : Matrix Bool Bool ℂ) ⊗ₖ HadamardN h) ⊗ₖ (1 : Matrix Bool Bool ℂ)

/-- The actual source-level attempt, in head-first execution order. -/
noncomputable def factoryAttemptGate (h : ℕ) (A : Bool → ℕ) :
    Matrix (FactoryBasis h) (FactoryBasis h) ℂ :=
  factoryUnprepareGate h * permMatrix (factoryComparator h A) * factoryPrepareGate h

theorem factoryAttemptGate_unitary (h : ℕ) (A : Bool → ℕ) :
    factoryAttemptGate h A ∈ Matrix.unitaryGroup (FactoryBasis h) ℂ := by
  have h1 : (1 : Matrix Bool Bool ℂ) ∈ Matrix.unitaryGroup Bool ℂ := one_mem _
  have hp := Matrix.kronecker_mem_unitary
    (Matrix.kronecker_mem_unitary hadamard_unitary (hadamardN_unitary h)) h1
  have hu := Matrix.kronecker_mem_unitary
    (Matrix.kronecker_mem_unitary h1 (hadamardN_unitary h)) h1
  exact mul_mem (mul_mem hu (permMatrix_unitary (factoryComparator_involutive h A))) hp

noncomputable def factoryAttemptState (h : ℕ) (A : Bool → ℕ) : Qatlib.Foundations.PureStateMath.QState (FactoryBasis h) :=
  ApplyGate (factoryAttemptGate h A) (Qatlib.Foundations.PureStateMath.Ket (factoryZero h))

theorem factoryAttemptState_normalized (h : ℕ) (A : Bool → ℕ) :
    Qatlib.Foundations.PureStateMath.Normalized (factoryAttemptState h A) :=
  normalized_applyGate (factoryAttemptGate_unitary h A) (normalized_ket _)

/-- Keep the coherent label and select exactly reference zero, flag true. -/
def factorySuccessSelection (h : ℕ) : Matrix Bool (FactoryBasis h) ℂ :=
  fun b z => if z = ((b,ZeroStr h),true) then 1 else 0

noncomputable def factorySuccessVector (h : ℕ) (A : Bool → ℕ) : Qatlib.Foundations.PureStateMath.QState Bool :=
  (factorySuccessSelection h) *ᵥ factoryAttemptState h A

theorem factoryThreshold_count (h a : ℕ) (ha : a ≤ 2 ^ h) :
    (∑ x : Reg h, if (bitVecEquiv h x).val < a then (1 : ℂ) else 0) = (a : ℂ) := by
  calc
    _ = ∑ x : Fin (2 ^ h), if x.val < a then (1 : ℂ) else 0 :=
      (bitVecEquiv h).sum_comp _
    _ = (a : ℂ) := by
      rw [← Finset.sum_filter]
      simp [Fin.card_filter_val_lt, Nat.min_eq_right ha]

theorem factoryPrepareGate_column (h : ℕ) (z : FactoryBasis h) :
    (ApplyGate (factoryPrepareGate h) (Qatlib.Foundations.PureStateMath.Ket (factoryZero h))) z =
      if z.2 = false then ((Real.sqrt 2 : ℂ)⁻¹) ^ (h+1) else 0 := by
  simp only [ApplyGate, Matrix.mulVec, dotProduct, Qatlib.Foundations.PureStateMath.Ket, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [factoryPrepareGate, factoryZero, Matrix.kroneckerMap_apply,
    hadamard_apply_false, hadamardN_apply_zero_right, Matrix.one_apply]
  by_cases hz : z.2 = false <;> simp [hz, pow_succ, mul_comm]

noncomputable def factoryComparedState (h : ℕ) (A : Bool → ℕ) : Qatlib.Foundations.PureStateMath.QState (FactoryBasis h) :=
  ApplyGate (permMatrix (factoryComparator h A))
    (ApplyGate (factoryPrepareGate h) (Qatlib.Foundations.PureStateMath.Ket (factoryZero h)))

theorem factoryComparedState_apply (h : ℕ) (A : Bool → ℕ) (b : Bool) (x : Reg h)
    (f : Bool) :
    factoryComparedState h A ((b,x),f) =
      if f = decide ((bitVecEquiv h x).val < A b)
        then ((Real.sqrt 2 : ℂ)⁻¹) ^ (h+1) else 0 := by
  rw [factoryComparedState, applyGate_permMatrix (factoryComparator_involutive h A)]
  rw [factoryPrepareGate_column]
  cases f <;> by_cases hx : (bitVecEquiv h x).val < A b <;>
    simp [factoryComparator, hx]

theorem factoryAttemptState_as_unprepare (h : ℕ) (A : Bool → ℕ) :
    factoryAttemptState h A = ApplyGate (factoryUnprepareGate h) (factoryComparedState h A) := by
  simp only [factoryAttemptState, factoryAttemptGate, factoryComparedState, ApplyGate,
    Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- Unnormalized measured branch. In particular, zero mass is not postselected away. -/
noncomputable def factorySuccessDensity (h : ℕ) (A : Bool → ℕ) : Matrix Bool Bool ℂ :=
  factorySuccessSelection h * outerProduct (factoryAttemptState h A) *
    (factorySuccessSelection h)ᴴ

theorem factorySuccessSelection_apply (h : ℕ) (ψ : Qatlib.Foundations.PureStateMath.QState (FactoryBasis h)) (b : Bool) :
    ((factorySuccessSelection h) *ᵥ ψ) b = ψ ((b,ZeroStr h),true) := by
  simp [factorySuccessSelection, Matrix.mulVec, dotProduct]

theorem factoryAttemptState_success (h : ℕ) (A : Bool → ℕ) (b : Bool) :
    factoryAttemptState h A ((b,ZeroStr h),true) =
      ∑ x : Reg h, ((Real.sqrt 2 : ℂ)⁻¹) ^ h *
        (if (bitVecEquiv h x).val < A b
          then ((Real.sqrt 2 : ℂ)⁻¹) ^ (h+1) else 0) := by
  rw [factoryAttemptState_as_unprepare]
  simp [factoryUnprepareGate, ApplyGate, Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    factoryComparedState_apply, hadamardN_apply_zero_left]

/-- Exact coherent successful amplitude, including deterministic threshold endpoints. -/
theorem factorySuccessVector_formula (h : ℕ) (A : Bool → ℕ)
    (hA : ∀ b, A b ≤ 2 ^ h) (b : Bool) :
    factorySuccessVector h A b = (A b : ℂ) * ((Real.sqrt 2 : ℂ)⁻¹) ^ (2*h+1) := by
  rw [factorySuccessVector, factorySuccessSelection_apply, factoryAttemptState_success]
  calc
    _ = (∑ x : Reg h, if (bitVecEquiv h x).val < A b then (1 : ℂ) else 0) *
        ((Real.sqrt 2 : ℂ)⁻¹) ^ (2*h+1) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      split_ifs
      · simp only [one_mul]
        rw [← pow_add, show h+(h+1)=2*h+1 by omega]
      · simp
    _ = _ := by rw [factoryThreshold_count h (A b) (hA b)]

theorem factorySuccessDensity_eq_outer (h : ℕ) (A : Bool → ℕ) :
    factorySuccessDensity h A = outerProduct (factorySuccessVector h A) := by
  exact Qatlib.Concepts.InstrumentCore.PovmBridge.conjugate_outerProduct _ _

theorem factorySuccessDensity_pos (h : ℕ) (A : Bool → ℕ) :
    (factorySuccessDensity h A).PosSemidef := by
  rw [factorySuccessDensity_eq_outer]
  exact outerProduct_posSemidef _

/-- The success mass is a trace of the actual branch, not a supplied probability. -/
noncomputable def factorySuccessMass (h : ℕ) (A : Bool → ℕ) : ℝ :=
  (Matrix.trace (factorySuccessDensity h A)).re

theorem factorySuccessMass_eq_sum (h : ℕ) (A : Bool → ℕ) :
    factorySuccessMass h A =
      ∑ b : Bool, ‖factoryAttemptState h A ((b,ZeroStr h),true)‖ ^ 2 := by
  rw [factorySuccessMass, factorySuccessDensity_eq_outer, trace_outerProduct]
  simp only [Complex.ofReal_re, factorySuccessVector, factorySuccessSelection_apply]

theorem factorySuccessMass_nonneg (h : ℕ) (A : Bool → ℕ) :
    0 ≤ factorySuccessMass h A := by
  rw [factorySuccessMass_eq_sum]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Probability of the complementary measurement outcome, before resetting. -/
noncomputable def factoryFailureMass (h : ℕ) (A : Bool → ℕ) : ℝ :=
  ∑ z : FactoryBasis h,
    if z.1.2 = ZeroStr h ∧ z.2 = true then 0 else ‖factoryAttemptState h A z‖ ^ 2

theorem factoryFailureMass_nonneg (h : ℕ) (A : Bool → ℕ) :
    0 ≤ factoryFailureMass h A := by
  apply Finset.sum_nonneg
  intro z _
  split_ifs <;> positivity

/-- Unitarity and complementary outcomes determine the failed mass. -/
theorem factoryFailureMass_eq (h : ℕ) (A : Bool → ℕ) :
    factoryFailureMass h A = 1 - factorySuccessMass h A := by
  classical
  let ψ := factoryAttemptState h A
  have hgood : (∑ z : FactoryBasis h,
      if z.1.2 = ZeroStr h ∧ z.2 = true then ‖ψ z‖ ^ 2 else 0) =
      factorySuccessMass h A := by
    rw [factorySuccessMass_eq_sum]
    simp [Fintype.sum_prod_type, ψ]
  have hsplit : (∑ z : FactoryBasis h, ‖ψ z‖ ^ 2) =
      factorySuccessMass h A + factoryFailureMass h A := by
    rw [← hgood, factoryFailureMass, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro z _
    split_ifs <;> simp [ψ]
  have hnorm : (∑ z : FactoryBasis h, ‖ψ z‖ ^ 2) = 1 :=
    factoryAttemptState_normalized h A
  linarith

theorem factorySuccessMass_le_one (h : ℕ) (A : Bool → ℕ) :
    factorySuccessMass h A ≤ 1 := by
  have hn := factoryFailureMass_nonneg h A
  rw [factoryFailureMass_eq] at hn
  linarith

theorem factorySuccessDensity_trace (h : ℕ) (A : Bool → ℕ) :
    Matrix.trace (factorySuccessDensity h A) = (factorySuccessMass h A : ℂ) := by
  rw [factorySuccessDensity_eq_outer, trace_outerProduct]
  rw [factorySuccessMass_eq_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro b _
  rw [factorySuccessVector, factorySuccessSelection_apply]

/-- Retry starts at the ordinary zero fallback and retains every failed attempt.
FactoryInstrument proves the source-level fresh/reset execution bridge. -/
noncomputable def factoryRetryDensity (h : ℕ) (A : Bool → ℕ) : ℕ → Matrix Bool Bool ℂ
  | 0 => outerProduct (Qatlib.Foundations.PureStateMath.Ket false)
  | L+1 => factorySuccessDensity h A +
      (((1 - factorySuccessMass h A : ℝ) : ℂ) • factoryRetryDensity h A L)

theorem factoryRetryDensity_pos (h : ℕ) (A : Bool → ℕ) (L : ℕ) :
    (factoryRetryDensity h A L).PosSemidef := by
  induction L with
  | zero => exact outerProduct_posSemidef _
  | succ L ih =>
    exact (factorySuccessDensity_pos h A).add (ih.smul
      (RCLike.ofReal_nonneg.mpr (sub_nonneg.mpr (factorySuccessMass_le_one h A))))

theorem factoryRetryDensity_trace (h : ℕ) (A : Bool → ℕ) (L : ℕ) :
    Matrix.trace (factoryRetryDensity h A L) = 1 := by
  induction L with
  | zero =>
    exact (outerProduct_density (normalized_ket false)).2
  | succ L ih =>
    rw [factoryRetryDensity, Matrix.trace_add, Matrix.trace_smul, ih,
      factorySuccessDensity_trace]
    push_cast
    ring

/-- Finite geometric sum, defined without division by the successful mass. -/
theorem factoryRetryDensity_closed (h : ℕ) (A : Bool → ℕ) (L : ℕ) :
    factoryRetryDensity h A L =
      (∑ k ∈ Finset.range L, (((1 - factorySuccessMass h A : ℝ) : ℂ) ^ k)) •
        factorySuccessDensity h A +
      (((1 - factorySuccessMass h A : ℝ) : ℂ) ^ L) • outerProduct (Qatlib.Foundations.PureStateMath.Ket false) := by
  induction L with
  | zero => simp [factoryRetryDensity]
  | succ L ih =>
    rw [factoryRetryDensity, ih, Finset.sum_range_succ']
    simp only [pow_zero, pow_succ', ← Finset.mul_sum, smul_add, smul_smul,
      add_smul, one_smul]
    abel

end QuantumAlgorithmResearch.CouplingWarmStart
