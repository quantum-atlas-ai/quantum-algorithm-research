module

public import QuantumAlgorithmResearch.TrotterDissipation.FiniteMultiplicitySuccessModel
public import Mathlib.Tactic.Ring
public import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge

@[expose] public section

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.AdaptiveCP.BranchTrace

/-! Actual success probabilities and gated conditional states of the fixed
Kraus instrument. No directions, phase decomposition, or target-error statement
are supplied or asserted. Zero success remains legal in the raw probability
results; conditioning is constructed only after proving actual positive mass. -/
set_option autoImplicit false
noncomputable section
open Matrix
open scoped BigOperators
namespace QuantumAlgorithmResearch.TrotterDissipation.FiniteMultiplicity

theorem lift_packed_input_normalized (l m : ℕ) (ψ : Fin l ⊕ Fin m → ℂ)
    (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) :
    Qatlib.Foundations.PureStateMath.Normalized (liftPackedInputState l m ψ) :=
  Qatlib.Foundations.PureStateMath.BornBridge.normalized_relabelState
    (finSumFinEquiv : Fin l ⊕ Fin m ≃ Fin (l + m)) hψ

private lemma lift_pure_input_eq (l m : ℕ) (ψ : Fin l ⊕ Fin m → ℂ) :
    liftPureInput l m ψ = Qatlib.Foundations.PureStateMath.Reflection.outerProduct (liftPackedInputState l m ψ) := rfl

theorem lift_pure_input_density (l m : ℕ) (ψ : Fin l ⊕ Fin m → ℂ)
    (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) :
    Qatlib.Foundations.PureStateMath.IsDensityOperator (liftPureInput l m ψ) := by
  rw [lift_pure_input_eq]
  exact Qatlib.Foundations.PureStateMath.BornBridge.isDensityOperator_outerProduct (lift_packed_input_normalized l m ψ hψ)

private lemma lift_low_trace (l m : ℕ) (ψ : Fin l ⊕ Fin m → ℂ) :
    Matrix.trace (Matrix.toBlocks₁₁ (Qatlib.Foundations.PureStateMath.Reflection.outerProduct ψ)) =
      (liftLowMass l m ψ : ℂ) :=
  Qatlib.Foundations.PureStateMath.BornBridge.trace_outerProduct (fun i : Fin l => ψ (Sum.inl i))

private lemma lift_high_trace (l m : ℕ) (ψ : Fin l ⊕ Fin m → ℂ) :
    Matrix.trace (Matrix.toBlocks₂₂ (Qatlib.Foundations.PureStateMath.Reflection.outerProduct ψ)) =
      (liftHighMass l m ψ : ℂ) :=
  Qatlib.Foundations.PureStateMath.BornBridge.trace_outerProduct (fun j : Fin m => ψ (Sum.inr j))

theorem lift_pure_success_mass (l m : ℕ) (κ p C e c : ℝ)
    (hκ : 0 < κ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (he : 0 ≤ e)
    (hc : c ^ 2 ≤ C - (m : ℝ) * e) (htni : p * C ≤ κ ^ 2)
    (ψ : Fin l ⊕ Fin m → ℂ) :
    Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb (liftInstrument l m κ p C e c hκ hp hp1 he hc htni)
      (liftPureInput l m ψ) true = liftPureSuccessMass l m κ p C ψ := by
  unfold Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb liftPureInput
  rw [liftInstrument_success_trace l m κ p C e c hκ hp hp1 he hc htni,
    lift_low_trace, lift_high_trace]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero]
  unfold liftPureSuccessMass
  ring

private lemma lift_masses (l m : ℕ) (ψ : Fin l ⊕ Fin m → ℂ)
    (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) :
    0 ≤ liftLowMass l m ψ ∧ 0 ≤ liftHighMass l m ψ ∧
      liftLowMass l m ψ + liftHighMass l m ψ = 1 := by
  refine ⟨Finset.sum_nonneg (fun i _ => sq_nonneg _),
    Finset.sum_nonneg (fun j _ => sq_nonneg _), ?_⟩
  simpa only [Qatlib.Foundations.PureStateMath.Normalized, Fintype.sum_sum_type,
    liftLowMass, liftHighMass] using hψ

theorem lift_pure_success_bounds (l m : ℕ) (κ p C e c : ℝ)
    (hκ : 0 < κ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (he : 0 ≤ e)
    (hc : c ^ 2 ≤ C - (m : ℝ) * e) (htni : p * C ≤ κ ^ 2)
    (ψ : Fin l ⊕ Fin m → ℂ) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) :
    liftWorstSuccess κ p C ≤
        Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb (liftInstrument l m κ p C e c hκ hp hp1 he hc htni)
          (liftPureInput l m ψ) true ∧
      Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb (liftInstrument l m κ p C e c hκ hp hp1 he hc htni)
          (liftPureInput l m ψ) true ≤ 1 := by
  obtain ⟨hx, hy, hsum⟩ := lift_masses l m ψ hψ
  constructor
  · rw [lift_pure_success_mass l m κ p C e c hκ hp hp1 he hc htni]
    unfold liftWorstSuccess liftPureSuccessMass
    apply mul_le_mul_of_nonneg_left _ hp
    calc
      min (C / κ ^ 2) 1 = min (C / κ ^ 2) 1 * liftLowMass l m ψ +
          min (C / κ ^ 2) 1 * liftHighMass l m ψ := by
        rw [← mul_add, hsum, mul_one]
      _ ≤ (C / κ ^ 2) * liftLowMass l m ψ + 1 * liftHighMass l m ψ :=
        add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) hx)
          (mul_le_mul_of_nonneg_right (min_le_right _ _) hy)
      _ = _ := by ring
  · have hρ := lift_pure_input_density l m ψ hψ
    have h := (liftInstrument l m κ p C e c hκ hp hp1 he hc htni).tni true hρ.1
    simpa only [Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb, hρ.2, Complex.one_re] using h

theorem lift_worst_success_attained (l m : ℕ) (hl : 1 ≤ l) (hm : 1 ≤ m)
    (κ p C e c : ℝ) (hκ : 0 < κ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (he : 0 ≤ e)
    (hc : c ^ 2 ≤ C - (m : ℝ) * e) (htni : p * C ≤ κ ^ 2) :
    ∃ ψ : Fin l ⊕ Fin m → ℂ, Qatlib.Foundations.PureStateMath.Normalized ψ ∧
      Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb (liftInstrument l m κ p C e c hκ hp hp1 he hc htni)
        (liftPureInput l m ψ) true = liftWorstSuccess κ p C := by
  by_cases h : C / κ ^ 2 ≤ 1
  · let i : Fin l := ⟨0, lt_of_lt_of_le Nat.zero_lt_one hl⟩
    have hi : (∑ x : Fin l, ‖if x = i then (1 : ℂ) else 0‖ ^ 2) = 1 :=
      Qatlib.Foundations.PureStateMath.normalized_ket i
    refine ⟨Qatlib.Foundations.PureStateMath.Ket (Sum.inl i), Qatlib.Foundations.PureStateMath.normalized_ket _, ?_⟩
    rw [lift_pure_success_mass l m κ p C e c hκ hp hp1 he hc htni]
    simp [liftPureSuccessMass, liftWorstSuccess, liftLowMass, liftHighMass,
      Qatlib.Foundations.PureStateMath.Ket, min_eq_left h, hi]
  · let j : Fin m := ⟨0, lt_of_lt_of_le Nat.zero_lt_one hm⟩
    have hj : (∑ x : Fin m, ‖if x = j then (1 : ℂ) else 0‖ ^ 2) = 1 :=
      Qatlib.Foundations.PureStateMath.normalized_ket j
    refine ⟨Qatlib.Foundations.PureStateMath.Ket (Sum.inr j), Qatlib.Foundations.PureStateMath.normalized_ket _, ?_⟩
    rw [lift_pure_success_mass l m κ p C e c hκ hp hp1 he hc htni]
    simp [liftPureSuccessMass, liftWorstSuccess, liftLowMass, liftHighMass,
      Qatlib.Foundations.PureStateMath.Ket, min_eq_right (le_of_not_ge h), hj]

theorem lift_worst_success_pos (κ p C : ℝ) (hκ : 0 < κ) (hp : 0 < p) (hC : 0 < C) :
    0 < liftWorstSuccess κ p C := by
  unfold liftWorstSuccess
  exact mul_pos hp (lt_min (div_pos hC (sq_pos_of_pos hκ)) zero_lt_one)

theorem lift_pure_success_pos (l m : ℕ) (κ p C e c : ℝ)
    (hκ : 0 < κ) (hp : 0 < p) (hp1 : p ≤ 1) (he : 0 ≤ e)
    (hc : c ^ 2 ≤ C - (m : ℝ) * e) (htni : p * C ≤ κ ^ 2) (hC : 0 < C)
    (ψ : Fin l ⊕ Fin m → ℂ) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) :
    0 < Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb
      (liftInstrument l m κ p C e c hκ hp.le hp1 he hc htni) (liftPureInput l m ψ) true :=
  lt_of_lt_of_le (lift_worst_success_pos κ p C hκ hp hC)
    (lift_pure_success_bounds l m κ p C e c hκ hp.le hp1 he hc htni ψ hψ).1

noncomputable def liftConditionalState (l m : ℕ) (κ p C e c : ℝ)
    (hκ : 0 < κ) (hp : 0 < p) (hp1 : p ≤ 1) (he : 0 ≤ e)
    (hc : c ^ 2 ≤ C - (m : ℝ) * e) (htni : p * C ≤ κ ^ 2) (hC : 0 < C)
    (ψ : Fin l ⊕ Fin m → ℂ) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) :
    Qatlib.Foundations.PureStateMath.Operator (l + m) :=
  (liftInstrument l m κ p C e c hκ hp.le hp1 he hc htni).conditionalState
    (liftPureInput l m ψ) true (lift_pure_success_pos l m κ p C e c hκ hp hp1 he hc htni hC ψ hψ)

theorem liftConditionalState_isDensity (l m : ℕ) (κ p C e c : ℝ)
    (hκ : 0 < κ) (hp : 0 < p) (hp1 : p ≤ 1) (he : 0 ≤ e)
    (hc : c ^ 2 ≤ C - (m : ℝ) * e) (htni : p * C ≤ κ ^ 2) (hC : 0 < C)
    (ψ : Fin l ⊕ Fin m → ℂ) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) :
    Qatlib.Foundations.PureStateMath.IsDensityOperator (liftConditionalState l m κ p C e c hκ hp hp1 he hc htni hC ψ hψ) :=
  (liftInstrument l m κ p C e c hκ hp.le hp1 he hc htni).isDensityOperator_conditionalState
    (lift_pure_input_density l m ψ hψ) true
    (lift_pure_success_pos l m κ p C e c hκ hp hp1 he hc htni hC ψ hψ)

theorem liftConditionalState_formula (l m : ℕ) (κ p C e c : ℝ)
    (hκ : 0 < κ) (hp : 0 < p) (hp1 : p ≤ 1) (he : 0 ≤ e)
    (hc : c ^ 2 ≤ C - (m : ℝ) * e) (htni : p * C ≤ κ ^ 2) (hC : 0 < C)
    (ψ : Fin l ⊕ Fin m → ℂ) (hψ : Qatlib.Foundations.PureStateMath.Normalized ψ) :
    liftConditionalState l m κ p C e c hκ hp hp1 he hc htni hC ψ hψ =
      ((liftPureSuccessMass l m κ p C ψ : ℂ)⁻¹) •
        liftSplitToFin l m (liftExpectedOutput l m κ p C e c (Qatlib.Foundations.PureStateMath.Reflection.outerProduct ψ)) := by
  unfold liftConditionalState Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument.conditionalState
  rw [lift_pure_success_mass l m κ p C e c hκ hp.le hp1 he hc htni,
    liftPureInput, liftInstrument_success_output l m κ p C e c hκ hp.le hp1 he hc htni]

end QuantumAlgorithmResearch.TrotterDissipation.FiniteMultiplicity
