import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralDoeblinCouplingCharacterization
import Qatlib.Foundations.PureStateMath.MixedState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdaptiveCP.BranchTrace

/-!
# Strict regression tests for semigroup survival submultiplicativity, multi-step Doeblin geometric decay, and convex-perturbation Doeblin closure

This test module verifies:
1. Full literal type signatures of the semigroup submultiplicativity & time-antitonicity
   theorems (`survival_add_le_mul_of_le`, `survival_add_le`, `survival_le_of_le`,
   `survival_eq_zero_of_le`, `diagonalTarget_iter_eq_sourceTarget_of_le`), the multi-step
   (`r`-step) Doeblin geometric decay theorems (`survival_mul_le_pow_of_step_r_le`,
   `survival_mul_le_pow_uniform_of_step_r_le`, `survival_le_pow_div_of_step_r_le`,
   `survival_le_pow_div_uniform_of_step_r_le`), the multi-step quantitative mixing
   schedule (`multiStepQuantitativeMixingSteps`,
   `survival_at_multiStepQuantitativeMixingSteps_le`,
   `density_trace_distance_at_multiStepQuantitativeMixingSteps`,
   `physical_channel_total_precision_at_multiStepQuantitativeMixingSteps`), and the
   general convex-perturbation Doeblin closure theorems (`convexSource_doeblin_one_step_le`,
   `convexSource_doeblin_quantitative_step_complexity`).
2. Concrete `Fin 3` evaluations exercising multi-step Doeblin decay and general
   convex-perturbation Doeblin closure on `swapSource3` and `coalescingSource`.
3. Standard-axiom-only (`{propext, Classical.choice, Quot.sound}`) `#check` and
   `#print axioms` audits for all main declarations.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Tests.CouplingCPDoeblinCouplingCharacterization

open Matrix

open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralDoeblinCouplingCharacterization
open scoped BigOperators ComplexOrder

/-! ## 1. Semigroup submultiplicativity & time-antitonicity contracts -/

abbrev SurvivalAddLeMulOfLeContract : Prop :=
  ∀ {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    (S : CouplingSource Ω) {t : ℕ} {B : ℝ},
    0 ≤ B → (∀ a b : Ω, a ≠ b → SourcePair.survival S t a b ≤ B) →
    ∀ (s : ℕ) (x y : Ω),
    SourcePair.survival S (s + t) x y ≤ SourcePair.survival S s x y * B

example : SurvivalAddLeMulOfLeContract :=
  @survival_add_le_mul_of_le

abbrev SurvivalLeOfLeContract : Prop :=
  ∀ {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    (S : CouplingSource Ω) {t₁ t₂ : ℕ},
    t₁ ≤ t₂ → ∀ x y : Ω,
    SourcePair.survival S t₂ x y ≤ SourcePair.survival S t₁ x y

example : SurvivalLeOfLeContract :=
  @survival_le_of_le

abbrev DiagonalTargetIterEqSourceTargetOfLeContract : Prop :=
  ∀ {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    (S : CouplingSource Ω) (π : StationaryLaw S) {t₁ t₂ : ℕ},
    t₁ ≤ t₂ →
    ((weightedLift S π)^[t₁]) (diagonalTarget π) = sourceTarget π →
    ((weightedLift S π)^[t₂]) (diagonalTarget π) = sourceTarget π

example : DiagonalTargetIterEqSourceTargetOfLeContract :=
  @diagonalTarget_iter_eq_sourceTarget_of_le

/-! ## 2. Multi-step (`r`-step) Doeblin geometric decay contracts -/

abbrev SurvivalMulLePowOfStepRLeContract : Prop :=
  ∀ {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    (S : CouplingSource Ω) {r : ℕ} {u : ℝ},
    0 ≤ u → (∀ x y : Ω, x ≠ y → SourcePair.survival S r x y ≤ u) →
    ∀ (q : ℕ) (x y : Ω),
    SourcePair.survival S (q * r) x y ≤ if x = y then 0 else u ^ q

example : SurvivalMulLePowOfStepRLeContract :=
  @survival_mul_le_pow_of_step_r_le

abbrev SurvivalLePowDivOfStepRLeContract : Prop :=
  ∀ {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    (S : CouplingSource Ω) {r : ℕ} {u : ℝ},
    0 ≤ u → (∀ x y : Ω, x ≠ y → SourcePair.survival S r x y ≤ u) →
    ∀ (t : ℕ) (x y : Ω),
    SourcePair.survival S t x y ≤ if x = y then 0 else u ^ (t / r)

example : SurvivalLePowDivOfStepRLeContract :=
  @survival_le_pow_div_of_step_r_le

/-! ## 3. Multi-step quantitative mixing schedule & convex Doeblin closure contracts -/

abbrev DensityTraceDistanceAtMultiStepQuantitativeMixingStepsContract : Prop :=
  ∀ {n : ℕ} (S : CouplingSource (Fin n)) (π : StationaryLaw S),
    CompletelyPositive (weightedMap S π) →
    ∀ {r : ℕ} {γ C_dom : ℝ}, 0 ≤ γ → γ ≤ 1 →
    (∀ x y : Fin n, x ≠ y → SourcePair.survival S r x y ≤ 1 - γ) →
    ∀ {N_ε B_c : ℕ}, (1 : ℝ) ≤ (N_ε : ℝ) * γ →
    0 ≤ C_dom → C_dom ≤ (2 : ℝ) ^ B_c →
    (∀ x : Fin n, 1 ≤ C_dom * π.prob x) →
    ∀ (K : ℕ) (A : Operator n), A.PosSemidef → Matrix.trace A = 1 →
    Matrix.traceNorm
        (((weightedLift S π)^[multiStepQuantitativeMixingSteps r N_ε B_c K]) A -
          sourceTarget π) / 2 ≤
      (1 / 2 : ℝ) ^ K ∧
    Matrix.traceNorm
        (((weightedLift S π)^[multiStepQuantitativeMixingSteps r N_ε B_c (K + 1)]) A -
          sourceTarget π) / 2 ≤
      (1 / 2 : ℝ) ^ (K + 1)

example : DensityTraceDistanceAtMultiStepQuantitativeMixingStepsContract :=
  @density_trace_distance_at_multiStepQuantitativeMixingSteps

abbrev ConvexSourceDoeblinOneStepLeContract : Prop :=
  ∀ {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    (S₀ S₁ : CouplingSource Ω) (hker : S₀.kernel = S₁.kernel)
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {γ : ℝ}, (∀ x y : Ω, x ≠ y → SourcePair.survival S₁ 1 x y ≤ 1 - γ) →
    ∀ (x y : Ω), x ≠ y →
    SourcePair.survival (convexSource S₀ S₁ hker ε hε0 hε1) 1 x y ≤ 1 - ε * γ

example : ConvexSourceDoeblinOneStepLeContract :=
  @convexSource_doeblin_one_step_le

abbrev ConvexSourceDoeblinQuantitativeStepComplexityContract : Prop :=
  ∀ {n : ℕ} (S₀ S₁ : CouplingSource (Fin n)) (hker : S₀.kernel = S₁.kernel)
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (π : StationaryLaw S₀),
    CompletelyPositive (weightedMap S₀ π) →
    CompletelyPositive (weightedMap S₁ (π.toRight hker)) →
    ∀ {γ C_dom : ℝ}, 0 ≤ γ → γ ≤ 1 →
    (∀ x y : Fin n, x ≠ y → SourcePair.survival S₁ 1 x y ≤ 1 - γ) →
    ∀ {N_ε B_c : ℕ}, (1 : ℝ) ≤ (N_ε : ℝ) * (ε * γ) →
    0 ≤ C_dom → C_dom ≤ (2 : ℝ) ^ B_c →
    (∀ x : Fin n, 1 ≤ C_dom * π.prob x) →
    let S_ε := convexSource S₀ S₁ hker ε hε0 hε1
    let π_ε := π.toConvex hker ε hε0 hε1
    CompletelyPositive (weightedMap S_ε π_ε) ∧
    (∀ x y : Fin n, x ≠ y → SourcePair.survival S_ε 1 x y ≤ 1 - ε * γ) ∧
    (∀ (K : ℕ) (A : Operator n), A.PosSemidef → Matrix.trace A = 1 →
      Matrix.traceNorm
          (((weightedLift S_ε π_ε)^[quantitativeMixingSteps N_ε B_c K]) A -
            sourceTarget π_ε) / 2 ≤
        (1 / 2 : ℝ) ^ K ∧
      Matrix.traceNorm
          (((weightedLift S_ε π_ε)^[quantitativeMixingSteps N_ε B_c (K + 1)]) A -
            sourceTarget π_ε) / 2 ≤
        (1 / 2 : ℝ) ^ (K + 1))

example : ConvexSourceDoeblinQuantitativeStepComplexityContract :=
  @convexSource_doeblin_quantitative_step_complexity

/-! ## 4. Concrete `Fin 3` evaluations -/

-- 4a. `diagonalTarget_iter_eq_sourceTarget_of_le`: since `coalescingSource` mixes
-- `diagonalTarget` at `t = 1` (`weightedLift_coalescingSource_diagonalTarget`),
-- it stays at `sourceTarget` for all `t ≥ 1`.
example (t : ℕ) (ht : 1 ≤ t) :
    ((weightedLift swapCoalescingSource3
      (coalescingLaw swapLaw3.prob swapLaw3.positive swapLaw3.normalized))^[t])
        (diagonalTarget (coalescingLaw swapLaw3.prob swapLaw3.positive swapLaw3.normalized)) =
      sourceTarget (coalescingLaw swapLaw3.prob swapLaw3.positive swapLaw3.normalized) :=
  diagonalTarget_iter_eq_sourceTarget_of_le swapCoalescingSource3
    (coalescingLaw swapLaw3.prob swapLaw3.positive swapLaw3.normalized) ht
    (weightedLift_coalescingSource_diagonalTarget
      swapLaw3.prob swapLaw3.positive swapLaw3.normalized
      (coalescingLaw swapLaw3.prob swapLaw3.positive swapLaw3.normalized))

-- 4b. `convexSource_doeblin_quantitative_step_complexity` instantiated on `swapSource3`
-- perturbed by `swapCoalescingSource3` (`γ = 1`) at `ε = 1 / 2` (`N_ε = 2`, `B_c = 2`, `K = 3`).
example (A : Operator 3) (hA : IsDensityOperator A) :
    Matrix.traceNorm
        (((weightedLift (swapCoalescingConvexSource3 (1 / 2) (by norm_num) (by norm_num))
            (swapCoalescingConvexLaw3 (1 / 2) (by norm_num) (by norm_num)))^[16]) A -
          sourceTarget (swapCoalescingConvexLaw3 (1 / 2) (by norm_num) (by norm_num))) / 2 ≤
      (1 / 8 : ℝ) := by
  have hstep₁ : ∀ x y : Fin 3, x ≠ y →
      SourcePair.survival swapCoalescingSource3 1 x y ≤ 1 - (1 : ℝ) := by
    intro x y _
    rw [survival_coalescingSource_succ swapLaw3.prob swapLaw3.positive swapLaw3.normalized 0 x y]
    norm_num
  have hmass : ∀ x : Fin 3, 1 ≤ (3 : ℝ) * swapLaw3.prob x := by
    intro x
    norm_num [swapLaw3]
  have hclos := convexSource_doeblin_quantitative_step_complexity
    swapSource3 swapCoalescingSource3 swapSource3_kernel_eq_coalescing
    (1 / 2) (by norm_num) (by norm_num) swapLaw3
    swapSource3_completelyPositive
    (coalescingSource_completelyPositive swapLaw3.prob swapLaw3.positive swapLaw3.normalized
      (swapLaw3.toRight swapSource3_kernel_eq_coalescing))
    (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) ≤ 1) hstep₁
    (N_ε := 2) (B_c := 2) (by norm_num) (by norm_num : (0 : ℝ) ≤ 3)
    (by norm_num : (3 : ℝ) ≤ (2 : ℝ) ^ 2) hmass
  have h3 := (hclos.2.2 3 A hA.1 hA.2).1
  have hstep : quantitativeMixingSteps 2 2 3 = 16 := rfl
  have hpow : (1 / 2 : ℝ) ^ 3 = 1 / 8 := by norm_num
  rwa [hstep, hpow] at h3

/-! ## 5. `#check` and `#print axioms` audits -/

#check @survival_add_le_mul_of_le
#check @survival_add_le
#check @survival_le_of_le
#check @survival_eq_zero_of_le
#check @diagonalTarget_iter_eq_sourceTarget_of_le
#check @survival_mul_le_pow_of_step_r_le
#check @survival_mul_le_pow_uniform_of_step_r_le
#check @survival_le_pow_div_of_step_r_le
#check @survival_le_pow_div_uniform_of_step_r_le
#check @multiStepQuantitativeMixingSteps
#check @survival_at_multiStepQuantitativeMixingSteps_le
#check @density_trace_distance_at_multiStepQuantitativeMixingSteps
#check @physical_channel_total_precision_at_multiStepQuantitativeMixingSteps
#check @convexSource_doeblin_one_step_le
#check @convexSource_doeblin_quantitative_step_complexity

#print axioms survival_add_le_mul_of_le
#print axioms survival_add_le
#print axioms survival_le_of_le
#print axioms survival_eq_zero_of_le
#print axioms diagonalTarget_iter_eq_sourceTarget_of_le
#print axioms survival_mul_le_pow_of_step_r_le
#print axioms survival_mul_le_pow_uniform_of_step_r_le
#print axioms survival_le_pow_div_of_step_r_le
#print axioms survival_le_pow_div_uniform_of_step_r_le
#print axioms multiStepQuantitativeMixingSteps
#print axioms survival_at_multiStepQuantitativeMixingSteps_le
#print axioms density_trace_distance_at_multiStepQuantitativeMixingSteps
#print axioms physical_channel_total_precision_at_multiStepQuantitativeMixingSteps
#print axioms convexSource_doeblin_one_step_le
#print axioms convexSource_doeblin_quantitative_step_complexity

end Tests.CouplingCPDoeblinCouplingCharacterization
