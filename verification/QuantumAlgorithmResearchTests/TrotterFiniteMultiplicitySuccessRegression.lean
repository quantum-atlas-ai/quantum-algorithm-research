import QuantumAlgorithmResearch.TrotterDissipation.FiniteMultiplicitySuccessConsumers
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Foundations.PureStateMath.Reflection.ReflectionLaws
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.AdaptiveCP.BranchTrace

/-! Independent pure-input, Born-mass and actual conditioning consumers.
Raw statements do not assume normalization. Bounds and density statements do.
Every conditional result concerns the SAME constructed instrument and its true
success flag, gated by positivity derived from scalar parameters and the input.
No supplied success-probability certificate or target-error statement is used.
-/
set_option autoImplicit false
noncomputable section
open scoped BigOperators Matrix
namespace Qatlib.Tests.TrotterFiniteMultiplicitySuccessRegression
open QuantumAlgorithmResearch.TrotterDissipation.FiniteMultiplicity

/-- Literal packed rank-one input, not an alias of liftPureInput. -/
def literalInput (l m : ℕ) (ψ : Fin l ⊕ Fin m → ℂ) :
    Matrix (Fin (l + m)) (Fin (l + m)) ℂ :=
  Matrix.reindex (finSumFinEquiv : Fin l ⊕ Fin m ≃ Fin (l + m))
    (finSumFinEquiv : Fin l ⊕ Fin m ≃ Fin (l + m))
    (fun i j => ψ i * star (ψ j))

def literalMass (l m : ℕ) (κ p C : ℝ) (ψ : Fin l ⊕ Fin m → ℂ) : ℝ :=
  p * (C / κ ^ 2 * (∑ i : Fin l, ‖ψ (.inl i)‖ ^ 2) +
    ∑ j : Fin m, ‖ψ (.inr j)‖ ^ 2)

def literalWorst (κ p C : ℝ) : ℝ := p * min (C / κ ^ 2) 1

/-- Independent raw pure-success output, retaining complex products before normalization. -/
def literalRawOutput (l m : ℕ) (κ p C e c : ℝ) (ψ : Fin l ⊕ Fin m → ℂ) :
    Matrix (Fin l ⊕ Fin m) (Fin l ⊕ Fin m) ℂ :=
  Matrix.fromBlocks
    (fun i j => ((p * (C - (m : ℝ) * e) / κ ^ 2 : ℝ) : ℂ) *
      (ψ (.inl i) * star (ψ (.inl j))))
    (fun i j => ((p * c / κ : ℝ) : ℂ) * (ψ (.inl i) * star (ψ (.inr j))))
    (fun i j => ((p * c / κ : ℝ) : ℂ) * (ψ (.inr i) * star (ψ (.inl j))))
    (fun i j => (p : ℂ) * (ψ (.inr i) * star (ψ (.inr j))) +
      ((p * e / κ ^ 2 : ℝ) : ℂ) *
        ((∑ k : Fin l, ψ (.inl k) * star (ψ (.inl k))) *
          (1 : Matrix (Fin m) (Fin m) ℂ) i j))

theorem packed_normalization_literal (l m : ℕ) (ψ : Fin l ⊕ Fin m → ℂ)
    (hψ : (∑ i, ‖ψ i‖ ^ 2) = 1) :
    (∑ i : Fin (l + m),
      ‖ψ ((finSumFinEquiv : Fin l ⊕ Fin m ≃ Fin (l + m)).symm i)‖ ^ 2) = 1 := by
  exact lift_packed_input_normalized l m ψ hψ

theorem literal_pure_input_density (l m : ℕ) (ψ : Fin l ⊕ Fin m → ℂ)
    (hψ : (∑ i, ‖ψ i‖ ^ 2) = 1) :
    Qatlib.Foundations.PureStateMath.IsDensityOperator (literalInput l m ψ) := by
  simpa only [literalInput, liftPureInput, liftSplitToFin, Qatlib.Foundations.PureStateMath.Reflection.outerProduct] using!
    lift_pure_input_density l m ψ hψ

/-- Born mass is raw: no normalization or density certificate is supplied for ψ. -/
theorem born_mass_literal (l m : ℕ) (κ p C e c : ℝ)
    (hκ : 0 < κ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (he : 0 ≤ e)
    (hc : c ^ 2 ≤ C - (m : ℝ) * e) (htni : p * C ≤ κ ^ 2)
    (ψ : Fin l ⊕ Fin m → ℂ) :
    Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb (liftInstrument l m κ p C e c hκ hp hp1 he hc htni)
      (literalInput l m ψ) true = literalMass l m κ p C ψ := by
  simpa only [literalInput, literalMass, liftPureInput, liftSplitToFin,
    Qatlib.Foundations.PureStateMath.Reflection.outerProduct, liftPureSuccessMass, liftLowMass, liftHighMass] using!
    lift_pure_success_mass l m κ p C e c hκ hp hp1 he hc htni ψ

theorem bounds_literal (l m : ℕ) (κ p C e c : ℝ)
    (hκ : 0 < κ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (he : 0 ≤ e)
    (hc : c ^ 2 ≤ C - (m : ℝ) * e) (htni : p * C ≤ κ ^ 2)
    (ψ : Fin l ⊕ Fin m → ℂ) (hψ : (∑ i, ‖ψ i‖ ^ 2) = 1) :
    literalWorst κ p C ≤ Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb
      (liftInstrument l m κ p C e c hκ hp hp1 he hc htni) (literalInput l m ψ) true ∧
    Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb (liftInstrument l m κ p C e c hκ hp hp1 he hc htni)
      (literalInput l m ψ) true ≤ 1 := by
  simpa only [literalWorst, liftWorstSuccess, literalInput, liftPureInput,
    liftSplitToFin, Qatlib.Foundations.PureStateMath.Reflection.outerProduct] using!
    lift_pure_success_bounds l m κ p C e c hκ hp hp1 he hc htni ψ hψ

/-- Only this endpoint requires both blocks nonempty. No witness is supplied by the caller. -/
theorem exact_minimum_literal (l m : ℕ) (hl : 1 ≤ l) (hm : 1 ≤ m)
    (κ p C e c : ℝ) (hκ : 0 < κ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (he : 0 ≤ e)
    (hc : c ^ 2 ≤ C - (m : ℝ) * e) (htni : p * C ≤ κ ^ 2) :
    ∃ ψ : Fin l ⊕ Fin m → ℂ, (∑ i, ‖ψ i‖ ^ 2) = 1 ∧
      Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb (liftInstrument l m κ p C e c hκ hp hp1 he hc htni)
        (literalInput l m ψ) true = literalWorst κ p C := by
  simpa only [Qatlib.Foundations.PureStateMath.Normalized, literalInput, liftPureInput, liftSplitToFin,
    Qatlib.Foundations.PureStateMath.Reflection.outerProduct, literalWorst, liftWorstSuccess] using!
    lift_worst_success_attained l m hl hm κ p C e c hκ hp hp1 he hc htni

theorem positive_worst_literal (κ p C : ℝ) (hκ : 0 < κ) (hp : 0 < p) (hC : 0 < C) :
    0 < p * min (C / κ ^ 2) 1 := lift_worst_success_pos κ p C hκ hp hC

/-- No actual-mass positivity certificate is accepted as an input. -/
theorem actual_positive_gate (l m : ℕ) (κ p C e c : ℝ)
    (hκ : 0 < κ) (hp : 0 < p) (hp1 : p ≤ 1) (he : 0 ≤ e)
    (hc : c ^ 2 ≤ C - (m : ℝ) * e) (htni : p * C ≤ κ ^ 2) (hC : 0 < C)
    (ψ : Fin l ⊕ Fin m → ℂ) (hψ : (∑ i, ‖ψ i‖ ^ 2) = 1) :
    0 < Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb
      (liftInstrument l m κ p C e c hκ hp.le hp1 he hc htni) (literalInput l m ψ) true := by
  simpa only [literalInput, liftPureInput, liftSplitToFin, Qatlib.Foundations.PureStateMath.Reflection.outerProduct] using!
    lift_pure_success_pos l m κ p C e c hκ hp hp1 he hc htni hC ψ hψ

/-- The actual conditionalState call is tested, on the same instrument and event.
Its positive gate is derived internally from the input and physical parameters. -/
theorem conditional_is_actual_event (l m : ℕ) (κ p C e c : ℝ)
    (hκ : 0 < κ) (hp : 0 < p) (hp1 : p ≤ 1) (he : 0 ≤ e)
    (hc : c ^ 2 ≤ C - (m : ℝ) * e) (htni : p * C ≤ κ ^ 2) (hC : 0 < C)
    (ψ : Fin l ⊕ Fin m → ℂ) (hψ : (∑ i, ‖ψ i‖ ^ 2) = 1) :
    liftConditionalState l m κ p C e c hκ hp hp1 he hc htni hC ψ hψ =
      (liftInstrument l m κ p C e c hκ hp.le hp1 he hc htni).conditionalState
        (literalInput l m ψ) true
        (actual_positive_gate l m κ p C e c hκ hp hp1 he hc htni hC ψ hψ) := by
  rfl

theorem actual_conditional_density (l m : ℕ) (κ p C e c : ℝ)
    (hκ : 0 < κ) (hp : 0 < p) (hp1 : p ≤ 1) (he : 0 ≤ e)
    (hc : c ^ 2 ≤ C - (m : ℝ) * e) (htni : p * C ≤ κ ^ 2) (hC : 0 < C)
    (ψ : Fin l ⊕ Fin m → ℂ) (hψ : (∑ i, ‖ψ i‖ ^ 2) = 1) :
    Qatlib.Foundations.PureStateMath.IsDensityOperator
      ((liftInstrument l m κ p C e c hκ hp.le hp1 he hc htni).conditionalState
        (literalInput l m ψ) true
        (actual_positive_gate l m κ p C e c hκ hp hp1 he hc htni hC ψ hψ)) := by
  rw [← conditional_is_actual_event l m κ p C e c hκ hp hp1 he hc htni hC ψ hψ]
  exact liftConditionalState_isDensity l m κ p C e c hκ hp hp1 he hc htni hC ψ hψ

/-- Complete normalized raw matrix formula with no externally given Born mass. -/
theorem conditional_literal_formula (l m : ℕ) (κ p C e c : ℝ)
    (hκ : 0 < κ) (hp : 0 < p) (hp1 : p ≤ 1) (he : 0 ≤ e)
    (hc : c ^ 2 ≤ C - (m : ℝ) * e) (htni : p * C ≤ κ ^ 2) (hC : 0 < C)
    (ψ : Fin l ⊕ Fin m → ℂ) (hψ : (∑ i, ‖ψ i‖ ^ 2) = 1) :
    liftConditionalState l m κ p C e c hκ hp hp1 he hc htni hC ψ hψ =
      ((literalMass l m κ p C ψ : ℂ)⁻¹) •
        Matrix.reindex (finSumFinEquiv : Fin l ⊕ Fin m ≃ Fin (l + m))
          (finSumFinEquiv : Fin l ⊕ Fin m ≃ Fin (l + m))
          (literalRawOutput l m κ p C e c ψ) := by
  simpa only [literalMass, literalRawOutput, liftPureSuccessMass, liftLowMass, liftHighMass,
    liftSplitToFin, liftExpectedOutput, Qatlib.Foundations.PureStateMath.Reflection.outerProduct, Matrix.of_apply,
    Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.toBlocks₂₁, Matrix.toBlocks₂₂,
    Matrix.trace] using!
    liftConditionalState_formula l m κ p C e c hκ hp hp1 he hc htni hC ψ hψ

theorem actual_conditional_trace_one (l m : ℕ) (κ p C e c : ℝ)
    (hκ : 0 < κ) (hp : 0 < p) (hp1 : p ≤ 1) (he : 0 ≤ e)
    (hc : c ^ 2 ≤ C - (m : ℝ) * e) (htni : p * C ≤ κ ^ 2) (hC : 0 < C)
    (ψ : Fin l ⊕ Fin m → ℂ) (hψ : (∑ i, ‖ψ i‖ ^ 2) = 1) :
    Matrix.trace (liftConditionalState l m κ p C e c hκ hp hp1 he hc htni hC ψ hψ) = 1 :=
  lift_conditional_trace_one l m κ p C e c hκ hp hp1 he hc htni hC ψ hψ

/-- The uniform contract refers to one fixed physical instrument throughout. -/
theorem uniform_conditioning_literal (l m : ℕ) (hl : 1 ≤ l) (hm : 1 ≤ m)
    (κ p C e c : ℝ) (hκ : 0 < κ) (hp : 0 < p) (hp1 : p ≤ 1) (he : 0 ≤ e)
    (hc : c ^ 2 ≤ C - (m : ℝ) * e) (htni : p * C ≤ κ ^ 2) (hC : 0 < C) :
    let I := liftInstrument l m κ p C e c hκ hp.le hp1 he hc htni
    0 < literalWorst κ p C ∧
      (∀ ψ : Fin l ⊕ Fin m → ℂ, (∑ i, ‖ψ i‖ ^ 2) = 1 →
        literalWorst κ p C ≤ Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb I (literalInput l m ψ) true ∧
          Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb I (literalInput l m ψ) true ≤ 1) ∧
      (∃ ψ : Fin l ⊕ Fin m → ℂ, (∑ i, ‖ψ i‖ ^ 2) = 1 ∧
        Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb I (literalInput l m ψ) true = literalWorst κ p C) ∧
      ∀ (ψ : Fin l ⊕ Fin m → ℂ) (hψ : (∑ i, ‖ψ i‖ ^ 2) = 1),
        Qatlib.Foundations.PureStateMath.IsDensityOperator
          (liftConditionalState l m κ p C e c hκ hp hp1 he hc htni hC ψ hψ) := by
  simpa only [literalWorst, liftWorstSuccess, literalInput, liftPureInput, liftSplitToFin,
    Qatlib.Foundations.PureStateMath.Reflection.outerProduct, Qatlib.Foundations.PureStateMath.Normalized] using!
    lift_uniform_conditioning l m hl hm κ p C e c hκ hp hp1 he hc htni hC

/-- A non-basis complex pure input: the correct norm is the sum of squared moduli. -/
def phaseInput : Fin 1 ⊕ Fin 1 → ℂ :=
  Sum.elim (fun _ => ((Real.sqrt 2 / 2 : ℝ) : ℂ))
    (fun _ => Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ))

theorem phaseInput_normalized : (∑ i, ‖phaseInput i‖ ^ 2) = 1 := by
  norm_num [phaseInput, Fintype.sum_sum_type, Fin.sum_univ_one, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

theorem phase_input_actual_mass :
    Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb
      (liftInstrument 1 1 2 1 2 (1/4) (-1/2) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (literalInput 1 1 phaseInput) true = (3/4 : ℝ) := by
  rw [born_mass_literal]
  norm_num [literalMass, phaseInput, Fin.sum_univ_one, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

theorem phase_input_worst_rate : literalWorst 2 1 2 = (1/2 : ℝ) := by
  norm_num [literalWorst]

theorem phase_input_conditional_trace :
    Matrix.trace (liftConditionalState 1 1 2 1 2 (1/4) (-1/2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) phaseInput phaseInput_normalized) = 1 :=
  actual_conditional_trace_one _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

/-- A convenient physical family for numeric min branches; no C≥1 is assumed. -/
def simpleInstrument (l m : ℕ) (κ p C : ℝ) (hκ : 0 < κ)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hC : 0 ≤ C) (htni : p * C ≤ κ ^ 2) :=
  liftInstrument l m κ p C 0 0 hκ hp hp1 (by norm_num) (by simpa using! hC) htni

theorem simple_raw_mass (l m : ℕ) (κ p C : ℝ) (hκ : 0 < κ)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hC : 0 ≤ C) (htni : p * C ≤ κ ^ 2)
    (ψ : Fin l ⊕ Fin m → ℂ) :
    Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb (simpleInstrument l m κ p C hκ hp hp1 hC htni)
      (literalInput l m ψ) true = literalMass l m κ p C ψ :=
  born_mass_literal l m κ p C 0 0 hκ hp hp1 (by norm_num) (by simpa using! hC) htni ψ

theorem low_min_branch_attained :
    ∃ ψ : Fin 1 ⊕ Fin 1 → ℂ, (∑ i, ‖ψ i‖ ^ 2) = 1 ∧
      Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb
        (simpleInstrument 1 1 2 1 2 (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)) (literalInput 1 1 ψ) true = (1/2 : ℝ) := by
  have h := exact_minimum_literal 1 1 (by norm_num) (by norm_num) 2 1 2 0 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num [simpleInstrument, literalWorst] at h ⊢
  exact h

theorem high_min_branch_attained :
    ∃ ψ : Fin 1 ⊕ Fin 1 → ℂ, (∑ i, ‖ψ i‖ ^ 2) = 1 ∧
      Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb
        (simpleInstrument 1 1 2 (1/4) 8 (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)) (literalInput 1 1 ψ) true = (1/4 : ℝ) := by
  have h := exact_minimum_literal 1 1 (by norm_num) (by norm_num) 2 (1/4) 8 0 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num [simpleInstrument, literalWorst] at h ⊢
  exact h

theorem tie_branch_all_inputs (ψ : Fin 1 ⊕ Fin 1 → ℂ) (hψ : (∑ i, ‖ψ i‖ ^ 2) = 1) :
    Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb
      (simpleInstrument 1 1 2 (1/2) 4 (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)) (literalInput 1 1 ψ) true = (1/2 : ℝ) := by
  rw [simple_raw_mass]
  have hmass : (∑ i : Fin 1, ‖ψ (.inl i)‖ ^ 2) +
      (∑ j : Fin 1, ‖ψ (.inr j)‖ ^ 2) = 1 := by
    simpa only [Fintype.sum_sum_type] using! hψ
  norm_num [Fin.sum_univ_one] at hmass
  norm_num [literalMass]
  linarith

theorem below_one_C_is_allowed :
    literalWorst 2 (1/2) (1/2) = (1/16 : ℝ) ∧
      0 < literalWorst 2 (1/2) (1/2) ∧
      ∃ ψ : Fin 1 ⊕ Fin 1 → ℂ, (∑ i, ‖ψ i‖ ^ 2) = 1 ∧
        Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb
          (simpleInstrument 1 1 2 (1/2) (1/2) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num)) (literalInput 1 1 ψ) true = (1/16 : ℝ) := by
  refine ⟨by norm_num [literalWorst], by norm_num [literalWorst], ?_⟩
  have h := exact_minimum_literal 1 1 (by norm_num) (by norm_num) 2 (1/2) (1/2) 0 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num [simpleInstrument, literalWorst] at h ⊢
  exact h

def lowKet : Fin 1 ⊕ Fin 1 → ℂ := Sum.elim (fun _ => 1) (fun _ => 0)
def highKet : Fin 1 ⊕ Fin 1 → ℂ := Sum.elim (fun _ => 0) (fun _ => 1)

theorem zero_parameter_mass (ψ : Fin 1 ⊕ Fin 1 → ℂ) :
    Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb
      (simpleInstrument 1 1 2 0 2 (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)) (literalInput 1 1 ψ) true = 0 := by
  rw [simple_raw_mass]
  simp [literalMass]

theorem zero_C_positive_parameter_zero_low_mass :
    Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb
      (simpleInstrument 1 1 1 (1/2) 0 (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)) (literalInput 1 1 lowKet) true = 0 ∧
    Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb
      (simpleInstrument 1 1 1 (1/2) 0 (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)) (literalInput 1 1 highKet) true = (1/2 : ℝ) := by
  constructor <;> rw [simple_raw_mass] <;> norm_num [literalMass, lowKet, highKet, Fin.sum_univ_one]

theorem empty_low_actual_mass (ψ : Fin 0 ⊕ Fin 1 → ℂ) (hψ : (∑ i, ‖ψ i‖ ^ 2) = 1) :
    Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb
      (simpleInstrument 0 1 2 (1/2) 1 (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)) (literalInput 0 1 ψ) true = (1/2 : ℝ) := by
  rw [simple_raw_mass]
  have hhigh : (∑ j : Fin 1, ‖ψ (.inr j)‖ ^ 2) = 1 := by
    simpa [Fintype.sum_sum_type] using! hψ
  have hlow : (∑ i : Fin 0, ‖ψ (.inl i)‖ ^ 2) = 0 := by simp
  unfold literalMass
  rw [hlow, hhigh]
  norm_num

theorem empty_low_worst_not_attained :
    ¬ ∃ ψ : Fin 0 ⊕ Fin 1 → ℂ, (∑ i, ‖ψ i‖ ^ 2) = 1 ∧
      Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb
        (simpleInstrument 0 1 2 (1/2) 1 (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)) (literalInput 0 1 ψ) true =
            literalWorst 2 (1/2) 1 := by
  rintro ⟨ψ, hψ, heq⟩
  rw [empty_low_actual_mass ψ hψ] at heq
  norm_num [literalWorst] at heq

/-- Without normalization, the same raw Born statistic is not bounded by one. -/
theorem unnormalized_mass_can_exceed_one :
    Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb
      (simpleInstrument 1 1 2 1 2 (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num))
      (literalInput 1 1 (fun i => (2 : ℂ) * lowKet i)) true = 2 := by
  rw [simple_raw_mass]
  norm_num [literalMass, lowKet, Fin.sum_univ_one]

/-- The same nonempty-block restriction is necessary on the high side as well. -/
theorem empty_high_actual_mass (ψ : Fin 1 ⊕ Fin 0 → ℂ) (hψ : (∑ i, ‖ψ i‖ ^ 2) = 1) :
    Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb
      (simpleInstrument 1 0 2 (1/4) 8 (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)) (literalInput 1 0 ψ) true = (1/2 : ℝ) := by
  rw [simple_raw_mass]
  have hlow : (∑ i : Fin 1, ‖ψ (.inl i)‖ ^ 2) = 1 := by
    simpa [Fintype.sum_sum_type] using! hψ
  have hhigh : (∑ j : Fin 0, ‖ψ (.inr j)‖ ^ 2) = 0 := by simp
  unfold literalMass
  rw [hlow, hhigh]
  norm_num

theorem empty_high_worst_not_attained :
    ¬ ∃ ψ : Fin 1 ⊕ Fin 0 → ℂ, (∑ i, ‖ψ i‖ ^ 2) = 1 ∧
      Qatlib.Concepts.AdaptiveCP.BranchTrace.instrumentProb
        (simpleInstrument 1 0 2 (1/4) 8 (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)) (literalInput 1 0 ψ) true =
            literalWorst 2 (1/4) 8 := by
  rintro ⟨ψ, hψ, heq⟩
  rw [empty_high_actual_mass ψ hψ] at heq
  norm_num [literalWorst] at heq

/-- Conditioning is genuinely allowed below C=1, not merely a positive formal rate. -/
theorem below_one_C_actual_conditioning :
    Qatlib.Foundations.PureStateMath.IsDensityOperator
      (liftConditionalState 1 1 2 (1/2) (1/2) 0 0
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) lowKet
        (by norm_num [Qatlib.Foundations.PureStateMath.Normalized, lowKet, Fintype.sum_sum_type,
          Fin.sum_univ_one])) := by
  exact liftConditionalState_isDensity _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

end Qatlib.Tests.TrotterFiniteMultiplicitySuccessRegression
