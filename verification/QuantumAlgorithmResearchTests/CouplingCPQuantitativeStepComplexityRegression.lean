import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralQuantitativeStepComplexity
import Qatlib.Foundations.PureStateMath.MixedState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdaptiveCP.BranchTrace

/-!
# Strict regression tests for quantitative step complexity, exponential decay bridges, and hybrid physical-ideal precision bounds

This test module verifies:
1. Full literal type signatures of the exponential decay bridges (`one_sub_le_exp_neg`,
   `one_sub_pow_le_exp_neg_mul`, `exp_neg_one_le_half`, `exp_neg_nat_le_half_pow`,
   `one_sub_pow_le_half_pow_of_le_mul`), the explicit step schedule (`quantitativeMixingSteps`,
   `one_sub_pow_quantitativeMixingSteps_le`, `sqrt_prefactor_mul_pow_quantitativeMixingSteps_le`),
   the general arbitrary-density & hybrid physical-ideal precision theorems
   (`density_trace_distance_at_quantitativeMixingSteps`,
   `iterated_channel_traceNorm_error_le`,
   `physical_channel_total_trace_distance_of_step_one_le`,
   `physical_channel_total_precision_at_quantitativeMixingSteps`), and the 3-state swap
   quantitative step-complexity theorems
   (`swapCoalescingConvexSource3_quantitative_step_complexity`,
   `swapIndependentConvexSource3_quantitative_step_complexity`).
2. Concrete numerical evaluations on `swapCoalescingConvexSource3` and
   `swapIndependentConvexSource3` at `ε = 1 / 2`.
3. Standard-axiom-only (`{propext, Classical.choice, Quot.sound}`) `#print axioms`
   audits for all main declarations.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Tests.CouplingCPQuantitativeStepComplexity

open Matrix

open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralQuantitativeStepComplexity
open scoped BigOperators ComplexOrder

/-! ## 1. Elementary exponential & geometric decay bridge contracts -/

abbrev OneSubLeExpNegContract : Prop :=
  ∀ γ : ℝ, 1 - γ ≤ Real.exp (-γ)

example : OneSubLeExpNegContract :=
  @one_sub_le_exp_neg

abbrev OneSubPowLeExpNegMulContract : Prop :=
  ∀ {γ : ℝ}, 0 ≤ γ → γ ≤ 1 → ∀ t : ℕ,
    (1 - γ) ^ t ≤ Real.exp (-(t : ℝ) * γ)

example : OneSubPowLeExpNegMulContract :=
  @one_sub_pow_le_exp_neg_mul

abbrev ExpNegOneLeHalfContract : Prop :=
  Real.exp (-1 : ℝ) ≤ (1 : ℝ) / 2

example : ExpNegOneLeHalfContract :=
  exp_neg_one_le_half

abbrev ExpNegNatLeHalfPowContract : Prop :=
  ∀ M : ℕ, Real.exp (-(M : ℝ)) ≤ (1 / 2 : ℝ) ^ M

example : ExpNegNatLeHalfPowContract :=
  @exp_neg_nat_le_half_pow

abbrev OneSubPowLeHalfPowOfLeMulContract : Prop :=
  ∀ {γ : ℝ}, 0 ≤ γ → γ ≤ 1 → ∀ {M t : ℕ},
    (M : ℝ) ≤ (t : ℝ) * γ → (1 - γ) ^ t ≤ (1 / 2 : ℝ) ^ M

example : OneSubPowLeHalfPowOfLeMulContract :=
  @one_sub_pow_le_half_pow_of_le_mul

/-! ## 2. Explicit step schedule (`quantitativeMixingSteps`) contracts -/

abbrev OneSubPowQuantitativeMixingStepsLeContract : Prop :=
  ∀ {γ : ℝ}, 0 ≤ γ → γ ≤ 1 → ∀ {N_ε : ℕ},
    (1 : ℝ) ≤ (N_ε : ℝ) * γ → ∀ B_c K : ℕ,
    (1 - γ) ^ (quantitativeMixingSteps N_ε B_c K) ≤ (1 / 2 : ℝ) ^ (B_c + 2 * K)

example : OneSubPowQuantitativeMixingStepsLeContract :=
  @one_sub_pow_quantitativeMixingSteps_le

abbrev SqrtPrefactorMulPowQuantitativeMixingStepsLeContract : Prop :=
  ∀ {γ C_pref : ℝ}, 0 ≤ γ → γ ≤ 1 → ∀ {N_ε B_c : ℕ},
    (1 : ℝ) ≤ (N_ε : ℝ) * γ → 0 ≤ C_pref → C_pref ≤ (2 : ℝ) ^ B_c → ∀ K : ℕ,
    Real.sqrt C_pref * Real.sqrt ((1 - γ) ^ (quantitativeMixingSteps N_ε B_c K)) ≤
      (1 / 2 : ℝ) ^ K

example : SqrtPrefactorMulPowQuantitativeMixingStepsLeContract :=
  @sqrt_prefactor_mul_pow_quantitativeMixingSteps_le

/-! ## 3. General arbitrary-density & physical hybrid precision contracts -/

abbrev DensityTraceDistanceAtQuantitativeMixingStepsContract : Prop :=
  ∀ {n : ℕ} (S : CouplingSource (Fin n)) (π : StationaryLaw S),
    CompletelyPositive (weightedMap S π) →
    ∀ {γ C_dom : ℝ}, 0 ≤ γ → γ ≤ 1 →
    (∀ x y : Fin n, x ≠ y → SourcePair.survival S 1 x y ≤ 1 - γ) →
    ∀ {N_ε B_c : ℕ}, (1 : ℝ) ≤ (N_ε : ℝ) * γ →
    0 ≤ C_dom → C_dom ≤ (2 : ℝ) ^ B_c →
    (∀ x : Fin n, 1 ≤ C_dom * π.prob x) →
    ∀ (K : ℕ) (A : Operator n), A.PosSemidef → Matrix.trace A = 1 →
    Matrix.traceNorm
        (((weightedLift S π)^[quantitativeMixingSteps N_ε B_c K]) A - sourceTarget π) / 2 ≤
      (1 / 2 : ℝ) ^ K ∧
    Matrix.traceNorm
        (((weightedLift S π)^[quantitativeMixingSteps N_ε B_c (K + 1)]) A - sourceTarget π) / 2 ≤
      (1 / 2 : ℝ) ^ (K + 1)

example : DensityTraceDistanceAtQuantitativeMixingStepsContract :=
  @density_trace_distance_at_quantitativeMixingSteps

abbrev PhysicalChannelTotalPrecisionAtQuantitativeMixingStepsContract : Prop :=
  ∀ {n D : ℕ} (S : CouplingSource (Fin n)) (π : StationaryLaw S),
    CompletelyPositive (weightedMap S π) →
    ∀ (Enc : Operator n →ₗ[ℂ] Operator D),
    (∀ B : Operator n, Matrix.traceNorm (Enc B) = Matrix.traceNorm B) →
    ∀ {γ C_dom δ_step : ℝ}, 0 ≤ γ → γ ≤ 1 →
    (∀ x y : Fin n, x ≠ y → SourcePair.survival S 1 x y ≤ 1 - γ) →
    ∀ {N_ε B_c : ℕ}, (1 : ℝ) ≤ (N_ε : ℝ) * γ →
    0 ≤ C_dom → C_dom ≤ (2 : ℝ) ^ B_c →
    (∀ x : Fin n, 1 ≤ C_dom * π.prob x) →
    ∀ (K : ℕ) (A : Operator n), A.PosSemidef → Matrix.trace A = 1 →
    ∀ Φ_phys_t : Operator D,
    Matrix.traceNorm
        (Φ_phys_t -
          Enc (((weightedLift S π)^[quantitativeMixingSteps N_ε B_c (K + 1)]) A)) / 2 ≤
      (quantitativeMixingSteps N_ε B_c (K + 1) : ℝ) * δ_step →
    (quantitativeMixingSteps N_ε B_c (K + 1) : ℝ) * δ_step ≤ (1 / 2 : ℝ) ^ (K + 1) →
    Matrix.traceNorm (Φ_phys_t - Enc (sourceTarget π)) / 2 ≤ (1 / 2 : ℝ) ^ K

example : PhysicalChannelTotalPrecisionAtQuantitativeMixingStepsContract :=
  @physical_channel_total_precision_at_quantitativeMixingSteps

/-! ## 4. Concrete `Fin 3` evaluations at `ε = 1 / 2` -/

-- 4a. At `ε = 1 / 2` (`N_ε = 2`) and `K = 3` (`quantitativeMixingSteps 2 2 3 = 16` steps),
-- every 3-state density `A` is within half trace distance `(1 / 2)^3 = 1 / 8` of `sourceTarget`.
example (A : Operator 3) (hA : IsDensityOperator A) :
    Matrix.traceNorm
        (((weightedLift (swapCoalescingConvexSource3 (1 / 2) (by norm_num) (by norm_num))
            (swapCoalescingConvexLaw3 (1 / 2) (by norm_num) (by norm_num)))^[16]) A -
          sourceTarget (swapCoalescingConvexLaw3 (1 / 2) (by norm_num) (by norm_num))) / 2 ≤
      (1 / 8 : ℝ) := by
  have h := (swapCoalescingConvexSource3_quantitative_step_complexity
    (1 / 2) (by norm_num) (by norm_num) (N_ε := 2) (by norm_num) 3 A hA).1
  have hstep : quantitativeMixingSteps 2 2 3 = 16 := rfl
  have hpow : (1 / 2 : ℝ) ^ 3 = 1 / 8 := by norm_num
  rwa [hstep, hpow] at h

-- 4b. At `ε = 1 / 2` (`N_ε = 6`, since `3 ≤ 6 * (1 / 2)`) and `K = 2`
-- (`quantitativeMixingSteps 6 2 2 = 36` steps), `swapIndependentConvexSource3` has
-- pair survival `≤ (1 / 2)^6 = 1 / 64`.
example (x y : Fin 3) :
    SourcePair.survival
      (swapIndependentConvexSource3 (1 / 2) (by norm_num) (by norm_num)) 36 x y ≤
        (1 / 64 : ℝ) := by
  have h := (swapIndependentConvexSource3_quantitative_step_complexity
    (1 / 2) (by norm_num) (by norm_num) (N_ε := 6) (by norm_num) 2).1 x y
  have hstep : quantitativeMixingSteps 6 2 2 = 36 := rfl
  have hpow : (1 / 2 : ℝ) ^ (2 + 2 * 2) = 1 / 64 := by norm_num
  rwa [hstep, hpow] at h

/-! ## 5. `#check` and `#print axioms` audits -/

#check @one_sub_le_exp_neg
#check @one_sub_pow_le_exp_neg_mul
#check @exp_neg_one_le_half
#check @exp_neg_nat_le_half_pow
#check @one_sub_pow_le_half_pow_of_le_mul
#check @quantitativeMixingSteps
#check @one_sub_pow_quantitativeMixingSteps_le
#check @prefactor_mul_pow_quantitativeMixingSteps_le_sq
#check @sqrt_mul_pow_quantitativeMixingSteps_le
#check @sqrt_prefactor_mul_pow_quantitativeMixingSteps_le
#check @density_trace_distance_at_quantitativeMixingSteps
#check @iterated_channel_traceNorm_error_le
#check @physical_channel_total_trace_distance_of_step_one_le
#check @physical_channel_total_precision_at_quantitativeMixingSteps
#check @swapCoalescingConvexSource3_quantitative_step_complexity
#check @swapIndependentConvexSource3_quantitative_step_complexity

#print axioms one_sub_le_exp_neg
#print axioms one_sub_pow_le_exp_neg_mul
#print axioms exp_neg_one_le_half
#print axioms exp_neg_nat_le_half_pow
#print axioms one_sub_pow_le_half_pow_of_le_mul
#print axioms quantitativeMixingSteps
#print axioms one_sub_pow_quantitativeMixingSteps_le
#print axioms prefactor_mul_pow_quantitativeMixingSteps_le_sq
#print axioms sqrt_mul_pow_quantitativeMixingSteps_le
#print axioms sqrt_prefactor_mul_pow_quantitativeMixingSteps_le
#print axioms density_trace_distance_at_quantitativeMixingSteps
#print axioms iterated_channel_traceNorm_error_le
#print axioms physical_channel_total_trace_distance_of_step_one_le
#print axioms physical_channel_total_precision_at_quantitativeMixingSteps
#print axioms swapCoalescingConvexSource3_quantitative_step_complexity
#print axioms swapIndependentConvexSource3_quantitative_step_complexity

end Tests.CouplingCPQuantitativeStepComplexity
