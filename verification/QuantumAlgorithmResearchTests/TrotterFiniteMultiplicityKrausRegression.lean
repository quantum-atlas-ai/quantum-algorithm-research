import QuantumAlgorithmResearch.TrotterDissipation.FiniteMultiplicityKrausConsumers
import Mathlib.Tactic.FinCases
open Qatlib.Concepts.AdaptiveCP.BranchTrace

/-! Independent named consumers of the fixed post-elimination Kraus instrument.
All accepted Kraus labels belong to the same success event. Raw identities
quantify arbitrary complex matrices, including non-Hermitian ones with a
non-real trace. Nothing below normalizes a zero-mass success branch or
classifies arbitrary CP/TNI competitors. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators Matrix
namespace Qatlib.Tests.TrotterFiniteMultiplicityKrausRegression
open QuantumAlgorithmResearch.TrotterDissipation.FiniteMultiplicity

/-- Independent literal success family, with every computational jump label. -/
def literalK (l m : ℕ) (κ p C e c : ℝ) (s : Fin 2 ⊕ (Fin m × Fin l)) :
    Matrix (Fin l ⊕ Fin m) (Fin l ⊕ Fin m) ℂ :=
  match s with
  | .inl k => if k = 0 then
      Matrix.diagonal (Sum.elim
        (fun _ => ((Real.sqrt p * c / κ : ℝ) : ℂ))
        (fun _ => ((Real.sqrt p : ℝ) : ℂ)))
    else Matrix.diagonal (Sum.elim
      (fun _ => ((Real.sqrt (p * (C - (m : ℝ) * e - c ^ 2)) / κ : ℝ) : ℂ))
      (fun _ => 0))
  | .inr ji => Matrix.single (.inr ji.1) (.inl ji.2)
      ((Real.sqrt (p * e) / κ : ℝ) : ℂ)

def literalFailure (l m : ℕ) (κ p C : ℝ) :
    Matrix (Fin l ⊕ Fin m) (Fin l ⊕ Fin m) ℂ :=
  Matrix.diagonal (Sum.elim
    (fun _ => ((Real.sqrt (1 - p * C / κ ^ 2) : ℝ) : ℂ))
    (fun _ => ((Real.sqrt (1 - p) : ℝ) : ℂ)))

def literalAll (l m : ℕ) (κ p C e c : ℝ)
    (o : Option (Fin 2 ⊕ (Fin m × Fin l))) :
    Matrix (Fin l ⊕ Fin m) (Fin l ⊕ Fin m) ℂ :=
  match o with
  | none => literalFailure l m κ p C
  | some s => literalK l m κ p C e c s

def literalPack (l m : ℕ)
    (X : Matrix (Fin l ⊕ Fin m) (Fin l ⊕ Fin m) ℂ) :
    Matrix (Fin (l + m)) (Fin (l + m)) ℂ :=
  Matrix.reindex (finSumFinEquiv : Fin l ⊕ Fin m ≃ Fin (l + m))
    (finSumFinEquiv : Fin l ⊕ Fin m ≃ Fin (l + m)) X

/-- The expected four blocks retain the COMPLEX low trace. -/
def literalOutput (l m : ℕ) (κ p C e c : ℝ)
    (X : Matrix (Fin l ⊕ Fin m) (Fin l ⊕ Fin m) ℂ) :
    Matrix (Fin l ⊕ Fin m) (Fin l ⊕ Fin m) ℂ :=
  Matrix.fromBlocks
    (((p * (C - (m : ℝ) * e) / κ ^ 2 : ℝ) : ℂ) •
      ((fun i j => X (.inl i) (.inl j)) : Matrix (Fin l) (Fin l) ℂ))
    (((p * c / κ : ℝ) : ℂ) •
      ((fun i j => X (.inl i) (.inr j)) : Matrix (Fin l) (Fin m) ℂ))
    (((p * c / κ : ℝ) : ℂ) •
      ((fun i j => X (.inr i) (.inl j)) : Matrix (Fin m) (Fin l) ℂ))
    (fun i j => (p : ℂ) * X (.inr i) (.inr j) +
      ((p * e / κ ^ 2 : ℝ) : ℂ) *
        ((∑ k : Fin l, X (.inl k) (.inl k)) *
          (1 : Matrix (Fin m) (Fin m) ℂ) i j))

theorem raw_cp_unconditional (l m : ℕ) (κ p C e c : ℝ) :
    (MatrixMap.of_kraus (literalK l m κ p C e c)
      (literalK l m κ p C e c)).IsCompletelyPositive := by
  simpa only [liftSuccessMap, liftSuccessKraus, liftCoherenceKraus,
    liftRemainderKraus, liftJumpKraus, literalK] using! liftSuccessMap_cp l m κ p C e c

theorem success_effect_literal_type (l m : ℕ) (κ p C e c : ℝ)
    (hκ : 0 < κ) (hp : 0 ≤ p) (he : 0 ≤ e) (hc : c ^ 2 ≤ C - (m : ℝ) * e) :
    (∑ s, (literalK l m κ p C e c s)ᴴ * literalK l m κ p C e c s) =
      Matrix.diagonal (Sum.elim
        (fun _ : Fin l => ((p * C / κ ^ 2 : ℝ) : ℂ))
        (fun _ : Fin m => (p : ℂ))) := by
  simpa only [literalK, liftSuccessKraus, liftCoherenceKraus, liftRemainderKraus,
    liftJumpKraus, liftExpectedEffect] using! lift_success_effect l m κ p C e c hκ hp he hc

theorem raw_output_literal_type (l m : ℕ) (κ p C e c : ℝ)
    (hκ : 0 < κ) (hp : 0 ≤ p) (he : 0 ≤ e) (hc : c ^ 2 ≤ C - (m : ℝ) * e)
    (X : Matrix (Fin l ⊕ Fin m) (Fin l ⊕ Fin m) ℂ) :
    (∑ s, literalK l m κ p C e c s * X * (literalK l m κ p C e c s)ᴴ) =
      literalOutput l m κ p C e c X := by
  simpa only [liftSuccessMap, MatrixMap.of_kraus, LinearMap.coe_sum, Finset.sum_apply,
    LinearMap.coe_mk, AddHom.coe_mk, literalK, liftSuccessKraus, liftCoherenceKraus,
    liftRemainderKraus, liftJumpKraus, literalOutput, liftExpectedOutput,
    Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.toBlocks₂₁, Matrix.toBlocks₂₂,
    Matrix.trace] using! lift_success_output l m κ p C e c hκ hp he hc X

theorem complete_literal_type (l m : ℕ) (κ p C e c : ℝ)
    (hκ : 0 < κ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (he : 0 ≤ e)
    (hc : c ^ 2 ≤ C - (m : ℝ) * e) (htni : p * C ≤ κ ^ 2) :
    (∑ o, (literalAll l m κ p C e c o)ᴴ * literalAll l m κ p C e c o) = 1 := by
  simpa only [literalAll, literalK, literalFailure, liftAllKraus, liftSuccessKraus,
    liftCoherenceKraus, liftRemainderKraus, liftJumpKraus, liftFailureKraus] using!
    lift_all_complete l m κ p C e c hκ hp hp1 he hc htni

theorem packed_complete_literal_type (l m : ℕ) (κ p C e c : ℝ)
    (hκ : 0 < κ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (he : 0 ≤ e)
    (hc : c ^ 2 ≤ C - (m : ℝ) * e) (htni : p * C ≤ κ ^ 2) :
    (∑ o, (literalPack l m (literalAll l m κ p C e c o))ᴴ *
      literalPack l m (literalAll l m κ p C e c o)) = 1 := by
  simpa only [literalPack, literalAll, literalK, literalFailure, liftKrausFin,
    liftSplitToFin, liftAllKraus, liftSuccessKraus, liftCoherenceKraus,
    liftRemainderKraus, liftJumpKraus, liftFailureKraus] using!
    lift_packed_complete l m κ p C e c hκ hp hp1 he hc htni

theorem all_success_labels_share_one_flag (l m : ℕ) :
    (∀ s : Fin 2 ⊕ (Fin m × Fin l), liftSuccessFlag (some s) = true) ∧
      liftSuccessFlag (none : Option (Fin 2 ⊕ (Fin m × Fin l))) = false := by
  simp [liftSuccessFlag]

theorem true_flag_is_entire_success_sum (l m : ℕ) (κ p C e c : ℝ)
    (hκ : 0 < κ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (he : 0 ≤ e)
    (hc : c ^ 2 ≤ C - (m : ℝ) * e) (htni : p * C ≤ κ ^ 2)
    (X : Matrix (Fin l ⊕ Fin m) (Fin l ⊕ Fin m) ℂ) :
    (liftInstrument l m κ p C e c hκ hp hp1 he hc htni).branch true (literalPack l m X) =
      literalPack l m (∑ s, literalK l m κ p C e c s * X *
        (literalK l m κ p C e c s)ᴴ) := by
  simpa only [literalPack, liftSplitToFin, liftSuccessMap, MatrixMap.of_kraus,
    LinearMap.coe_sum, Finset.sum_apply, LinearMap.coe_mk, AddHom.coe_mk,
    literalK, liftSuccessKraus, liftCoherenceKraus, liftRemainderKraus, liftJumpKraus] using!
    liftInstrument_success l m κ p C e c hκ hp hp1 he hc htni X

theorem false_flag_literal_type (l m : ℕ) (κ p C e c : ℝ)
    (hκ : 0 < κ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (he : 0 ≤ e)
    (hc : c ^ 2 ≤ C - (m : ℝ) * e) (htni : p * C ≤ κ ^ 2)
    (X : Matrix (Fin l ⊕ Fin m) (Fin l ⊕ Fin m) ℂ) :
    (liftInstrument l m κ p C e c hκ hp hp1 he hc htni).branch false (literalPack l m X) =
      literalPack l m (literalFailure l m κ p C * X * (literalFailure l m κ p C)ᴴ) := by
  simpa only [literalPack, liftSplitToFin, literalFailure, liftFailureKraus] using!
    liftInstrument_failure l m κ p C e c hκ hp hp1 he hc htni X

theorem true_flag_closed_output (l m : ℕ) (κ p C e c : ℝ)
    (hκ : 0 < κ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (he : 0 ≤ e)
    (hc : c ^ 2 ≤ C - (m : ℝ) * e) (htni : p * C ≤ κ ^ 2)
    (X : Matrix (Fin l ⊕ Fin m) (Fin l ⊕ Fin m) ℂ) :
    (liftInstrument l m κ p C e c hκ hp hp1 he hc htni).branch true (literalPack l m X) =
      literalPack l m (literalOutput l m κ p C e c X) := by
  simpa only [literalPack, liftSplitToFin, literalOutput, liftExpectedOutput,
    Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.toBlocks₂₁, Matrix.toBlocks₂₂,
    Matrix.trace] using!
    liftInstrument_success_output l m κ p C e c hκ hp hp1 he hc htni X

theorem complex_trace_literal_type (l m : ℕ) (κ p C e c : ℝ)
    (hκ : 0 < κ) (hp : 0 ≤ p) (he : 0 ≤ e) (hc : c ^ 2 ≤ C - (m : ℝ) * e)
    (X : Matrix (Fin l ⊕ Fin m) (Fin l ⊕ Fin m) ℂ) :
    Matrix.trace (liftSuccessMap l m κ p C e c X) =
      ((p * C / κ ^ 2 : ℝ) : ℂ) * (∑ i : Fin l, X (.inl i) (.inl i)) +
        (p : ℂ) * (∑ j : Fin m, X (.inr j) (.inr j)) := by
  simpa only [Matrix.trace, Matrix.toBlocks₁₁, Matrix.toBlocks₂₂] using!
    lift_success_trace l m κ p C e c hκ hp he hc X

theorem pack_preserves_complex_trace (l m : ℕ)
    (X : Matrix (Fin l ⊕ Fin m) (Fin l ⊕ Fin m) ℂ) :
    Matrix.trace (literalPack l m X) = Matrix.trace X := by
  exact liftSplitToFin_trace l m X

theorem two_flags_physical_not_success_TP (l m : ℕ) (κ p C e c : ℝ)
    (hκ : 0 < κ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (he : 0 ≤ e)
    (hc : c ^ 2 ≤ C - (m : ℝ) * e) (htni : p * C ≤ κ ^ 2) :
    let I := liftInstrument l m κ p C e c hκ hp hp1 he hc htni
    Qatlib.Concepts.AdaptiveCP.BranchTrace.CompletelyPositive (I.branch true) ∧
      Qatlib.Concepts.AdaptiveCP.BranchTrace.TraceNonIncreasing (I.branch true) ∧
      Qatlib.Concepts.AdaptiveCP.BranchTrace.CompletelyPositive (I.branch false) ∧
      Qatlib.Concepts.AdaptiveCP.BranchTrace.TraceNonIncreasing (I.branch false) ∧
      ∀ X : Matrix (Fin (l + m)) (Fin (l + m)) ℂ,
        Matrix.trace (I.branch false X + I.branch true X) = Matrix.trace X :=
  lift_instrument_physical l m κ p C e c hκ hp hp1 he hc htni

theorem true_flag_complex_trace (l m : ℕ) (κ p C e c : ℝ)
    (hκ : 0 < κ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (he : 0 ≤ e)
    (hc : c ^ 2 ≤ C - (m : ℝ) * e) (htni : p * C ≤ κ ^ 2)
    (X : Matrix (Fin l ⊕ Fin m) (Fin l ⊕ Fin m) ℂ) :
    Matrix.trace ((liftInstrument l m κ p C e c hκ hp hp1 he hc htni).branch true
      (literalPack l m X)) =
      ((p * C / κ ^ 2 : ℝ) : ℂ) * (∑ i : Fin l, X (.inl i) (.inl i)) +
        (p : ℂ) * (∑ j : Fin m, X (.inr j) (.inr j)) := by
  simpa only [literalPack, liftSplitToFin, Matrix.trace, Matrix.toBlocks₁₁,
    Matrix.toBlocks₂₂] using!
    liftInstrument_success_trace l m κ p C e c hκ hp hp1 he hc htni X

/-- Deliberately non-Hermitian: no density-state assumptions may enter raw output. -/
def nonHermitianInput : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ :=
  Matrix.fromBlocks (fun _ _ => Complex.I) (fun _ _ => 1)
    (fun _ _ => 2 + Complex.I) 0

def nonHermitianExpected : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ :=
  Matrix.fromBlocks (fun _ _ => 7 * Complex.I / 16) (fun _ _ => -1 / 4)
    (fun _ _ => -1 / 2 - Complex.I / 4) (fun _ _ => Complex.I / 16)

theorem nonHermitian_exact_output :
    liftSuccessMap 1 1 2 1 2 (1/4) (-1/2) nonHermitianInput = nonHermitianExpected := by
  rw [lift_success_output 1 1 2 1 2 (1/4) (-1/2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  ext a b
  cases a <;> cases b
  all_goals
    rename_i i j
    fin_cases i
    fin_cases j
    norm_num [liftExpectedOutput, nonHermitianInput, nonHermitianExpected,
      Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.toBlocks₂₁, Matrix.toBlocks₂₂,
      Matrix.trace, Matrix.fromBlocks, Fin.sum_univ_one]
  all_goals ring

theorem nonHermitian_trace_is_imaginary :
    Matrix.trace (liftSuccessMap 1 1 2 1 2 (1/4) (-1/2) nonHermitianInput) =
      Complex.I / 2 := by
  rw [lift_success_trace 1 1 2 1 2 (1/4) (-1/2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num [nonHermitianInput, Matrix.toBlocks₁₁, Matrix.toBlocks₂₂,
    Matrix.trace, Matrix.fromBlocks, Fin.sum_univ_one]
  ring

def lowBasis (l m : ℕ) (i : Fin l) : Matrix (Fin l ⊕ Fin m) (Fin l ⊕ Fin m) ℂ :=
  Matrix.single (.inl i) (.inl i) 1

def highBasis (l m : ℕ) (j : Fin m) : Matrix (Fin l ⊕ Fin m) (Fin l ⊕ Fin m) ℂ :=
  Matrix.single (.inr j) (.inr j) 1

/-- The leakage sum has m high coordinates, not an extra factor of l. -/
theorem two_low_three_high_output :
    liftSuccessMap 2 3 2 1 2 (1/4) (1/2) (lowBasis 2 3 0) =
      Matrix.fromBlocks ((5/16 : ℂ) • (Matrix.single 0 0 1 : Matrix (Fin 2) (Fin 2) ℂ))
        0 0 ((1/16 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) := by
  rw [lift_success_output 2 3 2 1 2 (1/4) (1/2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  ext a b
  cases a <;> cases b <;>
    simp [liftExpectedOutput, lowBasis, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂,
      Matrix.toBlocks₂₁, Matrix.toBlocks₂₂, Matrix.single_apply, Matrix.trace,
      Matrix.one_apply]
  all_goals norm_num

theorem two_low_three_high_success_mass :
    Matrix.trace (liftSuccessMap 2 3 2 1 2 (1/4) (1/2) (lowBasis 2 3 0)) = (1/2 : ℂ) := by
  rw [lift_success_trace 2 3 2 1 2 (1/4) (1/2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num [lowBasis, Matrix.toBlocks₁₁, Matrix.toBlocks₂₂, Matrix.single_apply, Matrix.trace]

/-- Zero p leaves a zero raw success map, not a conditional state. -/
theorem zero_success_parameter (l m : ℕ) (κ C e c : ℝ) :
    liftSuccessMap l m κ 0 C e c = 0 := by
  ext X a b
  simp [liftSuccessMap, MatrixMap.of_kraus, liftSuccessKraus, liftCoherenceKraus,
    liftRemainderKraus, liftJumpKraus]

theorem zero_success_failure_identity (l m : ℕ) (κ C : ℝ) :
    liftFailureKraus l m κ 0 C = 1 := by
  ext a b
  cases a <;> cases b <;> simp [liftFailureKraus, Matrix.diagonal_apply, Matrix.one_apply]

theorem full_effect_failure_zero (l m : ℕ) :
    liftFailureKraus l m 2 1 4 = 0 := by
  ext a b
  cases a <;> cases b <;> norm_num [liftFailureKraus, Matrix.diagonal_apply]

/-- At p=1 the high failure block vanishes although the low effect is still strict. -/
theorem high_failure_block_zero (l m : ℕ) (j k : Fin m) :
    liftFailureKraus l m 2 1 2 (.inr j) (.inr k) = 0 := by
  simp [liftFailureKraus, Matrix.diagonal_apply]

/-- Saturating p*C=κ² kills only the low failure block when p<1. -/
theorem low_failure_block_zero (l m : ℕ) (i j : Fin l) :
    liftFailureKraus l m 2 (1/2) 8 (.inl i) (.inl j) = 0 := by
  norm_num [liftFailureKraus, Matrix.diagonal_apply]

theorem zero_leakage_saturated_remainder (l m : ℕ) :
    liftRemainderKraus l m 2 1 1 0 (-1) = 0 ∧
      ∀ (j : Fin m) (i : Fin l), liftJumpKraus l m 2 1 0 j i = 0 := by
  constructor
  · ext a b
    cases a <;> cases b <;> norm_num [liftRemainderKraus, Matrix.diagonal_apply]
  · intro j i
    simp [liftJumpKraus]

/-- p>0 does not ensure success on low inputs if C=0 is still allowed. -/
theorem zero_low_success_when_C_zero :
    liftSuccessMap 1 1 1 (1/2) 0 0 0 (lowBasis 1 1 0) = 0 := by
  rw [lift_success_output 1 1 1 (1/2) 0 0 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  ext a b
  cases a <;> cases b <;>
    norm_num [liftExpectedOutput, lowBasis, Matrix.toBlocks₂₂, Matrix.single_apply]

theorem positive_parameter_high_success_at_C_zero :
    Matrix.trace (liftSuccessMap 1 1 1 (1/2) 0 0 0 (highBasis 1 1 0)) = (1/2 : ℂ) := by
  rw [lift_success_trace 1 1 1 (1/2) 0 0 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num [highBasis, Matrix.toBlocks₁₁, Matrix.toBlocks₂₂, Matrix.single_apply,
    Matrix.trace, Fin.sum_univ_one]

theorem strict_success_not_trace_preserving :
    ¬ (liftSuccessMap 1 1 2 (1/2) 2 (1/4) (-1/2)).IsTracePreserving := by
  intro h
  have ht := h (highBasis 1 1 0)
  rw [lift_success_trace 1 1 2 (1/2) 2 (1/4) (-1/2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)] at ht
  norm_num [highBasis, Matrix.toBlocks₁₁, Matrix.toBlocks₂₂, Matrix.single_apply,
    Matrix.trace, Fin.sum_univ_one] at ht

/-- Empty raw dimensions do not acquire hidden Nonempty assumptions. -/
theorem empty_raw_dimensions :
    (liftSuccessMap 0 2 0 (-1) (-2) (-3) (-4)).IsCompletelyPositive ∧
      (liftSuccessMap 2 0 0 (-1) (-2) (-3) (-4)).IsCompletelyPositive := by
  exact ⟨liftSuccessMap_cp _ _ _ _ _ _ _, liftSuccessMap_cp _ _ _ _ _ _ _⟩

end Qatlib.Tests.TrotterFiniteMultiplicityKrausRegression
