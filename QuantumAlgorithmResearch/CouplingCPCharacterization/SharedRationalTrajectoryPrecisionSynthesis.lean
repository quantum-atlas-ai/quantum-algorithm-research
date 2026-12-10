import QuantumAlgorithmResearch.CouplingCPCharacterization.SharedRationalMultiStepTrajectoryBridge
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.AdaptiveCP.BranchTrace

/-! # Logarithmic trajectory precision schedule and end-to-end synthesis for the shared rational bank

This module closes the multi-step trajectory error budget for the shared rational bank
(`SharedRationalMultiStepTrajectoryBridge`) by defining an explicit logarithmic compilation
precision schedule `trajectoryCompilationPrecision` and `multiStepTrajectoryCompilationPrecision`:

1. `trajectoryCompilationPrecision`, `multiStepTrajectoryCompilationPrecision`,
   `nat_cast_le_two_pow_size`, `trajectoryCompilationPrecision_step_error_budget`,
   `trajectoryCompilationPrecision_zero_step_error_budget`, and `two_part_precision_budget_le`:
   Explicit precision schedule `k ≥ Nat.size t + B_M + K` guaranteeing that a per-step compilation
   error of `(2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2))` accumulated over `t` steps is bounded by
   `(1 / 2 : ℝ) ^ (K + 1)`, so that combining it with the `(1 / 2 : ℝ) ^ (K + 1)` ideal mixing
   error yields total half trace-norm error `≤ (1 / 2 : ℝ) ^ K`.
2. `sharedRationalMultiStepTrajectoryPrecision_synthesis` and
   `sharedRationalTrajectoryPrecision_synthesis`:
   End-to-end multi-step and 1-step Doeblin trajectory synthesis theorems that automatically
   discharge the `t`-step compilation error budget from `multiStepTrajectoryCompilationPrecision` /
   `trajectoryCompilationPrecision`, bounding the `t`-step cumulative sector-block error, the
   `t`-step cumulative effective coupling error, the `t`-step hybrid trajectory error, the ideal
   mixing error, and the total physical-to-stationary half trace distance `≤ (1 / 2 : ℝ) ^ K`.
-/

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern

set_option autoImplicit false
set_option maxHeartbeats 3000000


open QuantumAlgorithmResearch.CouplingCPCharacterization
open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
open QuantumAlgorithmResearch.CouplingCPCharacterization.RationalLDL
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator Kronecker ComplexOrder

/-! ## Part 1: Logarithmic Trajectory Compilation Precision Schedule -/

/-- Logarithmic compilation precision schedule `Nat.size t + B_M + K` for a `t`-step trajectory
with per-step amplification factor `2 ^ B_M` and target total precision `2 ^ (-K)`. -/
def trajectoryCompilationPrecision (t B_M K : ℕ) : ℕ :=
  Nat.size t + B_M + K

/-- Logarithmic compilation precision schedule for the `r_step`-step quantitative Doeblin mixing
horizon `multiStepQuantitativeMixingSteps r_step N_ε B_c (K + 1)`. -/
def multiStepTrajectoryCompilationPrecision (r_step N_ε B_c B_M K : ℕ) : ℕ :=
  trajectoryCompilationPrecision (multiStepQuantitativeMixingSteps r_step N_ε B_c (K + 1)) B_M K

/-- Any natural number `t` is bounded above by `(2 : ℝ) ^ Nat.size t`. -/
theorem nat_cast_le_two_pow_size (t : ℕ) :
    (t : ℝ) ≤ (2 : ℝ) ^ Nat.size t := by
  exact_mod_cast (Nat.lt_size_self t).le

/-- When `trajectoryCompilationPrecision t B_M K ≤ k`, accumulating a per-step error of
`(2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2))` over `t` steps stays within `(1 / 2 : ℝ) ^ (K + 1)`. -/
theorem trajectoryCompilationPrecision_step_error_budget (t B_M K k : ℕ)
    (hk : trajectoryCompilationPrecision t B_M K ≤ k) :
    (t : ℝ) * ((2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2))) ≤ (1 / 2 : ℝ) ^ (K + 1) := by
  have ht : (t : ℝ) ≤ (2 : ℝ) ^ Nat.size t := nat_cast_le_two_pow_size t
  have hBM_nonneg : (0 : ℝ) ≤ (2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2)) := by positivity
  have hmul_t :
      (t : ℝ) * ((2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2))) ≤
        (2 : ℝ) ^ Nat.size t * ((2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2))) :=
    mul_le_mul_of_nonneg_right ht hBM_nonneg
  have hexp : Nat.size t + B_M + (K + 1) ≤ k + 2 := by
    unfold trajectoryCompilationPrecision at hk
    omega
  have hpow_le : (2 : ℝ) ^ (Nat.size t + B_M + (K + 1)) ≤ (2 : ℝ) ^ (k + 2) :=
    pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hexp
  have hpos_k : (0 : ℝ) < (2 : ℝ) ^ (k + 2) := by positivity
  have hpos_K : (0 : ℝ) < (2 : ℝ) ^ (K + 1) := by positivity
  have hdiv :
      ((2 : ℝ) ^ Nat.size t * (2 : ℝ) ^ B_M) / (2 : ℝ) ^ (k + 2) ≤
        1 / (2 : ℝ) ^ (K + 1) := by
    rw [div_le_div_iff₀ hpos_k hpos_K]
    calc ((2 : ℝ) ^ Nat.size t * (2 : ℝ) ^ B_M) * (2 : ℝ) ^ (K + 1)
        = (2 : ℝ) ^ (Nat.size t + B_M + (K + 1)) := by
          rw [← pow_add, ← pow_add]
      _ ≤ 1 * (2 : ℝ) ^ (k + 2) := by linarith
  calc (t : ℝ) * ((2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2)))
      ≤ (2 : ℝ) ^ Nat.size t * ((2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2))) := hmul_t
    _ = ((2 : ℝ) ^ Nat.size t * (2 : ℝ) ^ B_M) / (2 : ℝ) ^ (k + 2) := by ring
    _ ≤ 1 / (2 : ℝ) ^ (K + 1) := hdiv
    _ = (1 / 2 : ℝ) ^ (K + 1) := by rw [_root_.one_div_pow]

/-- Unamplified (`B_M = 0`) specialization of `trajectoryCompilationPrecision_step_error_budget`. -/
theorem trajectoryCompilationPrecision_zero_step_error_budget (t K k : ℕ)
    (hk : trajectoryCompilationPrecision t 0 K ≤ k) :
    (t : ℝ) * (1 / (2 : ℝ) ^ (k + 2)) ≤ (1 / 2 : ℝ) ^ (K + 1) := by
  simpa using trajectoryCompilationPrecision_step_error_budget t 0 K k hk

/-- Combining an ideal mixing error `≤ (1 / 2 : ℝ) ^ (K + 1)` and a cumulative compilation error
`≤ (1 / 2 : ℝ) ^ (K + 1)` yields total error `≤ (1 / 2 : ℝ) ^ K`. -/
theorem two_part_precision_budget_le {d_ideal d_comp : ℝ} (K : ℕ)
    (hideal : d_ideal ≤ (1 / 2 : ℝ) ^ (K + 1))
    (hcomp : d_comp ≤ (1 / 2 : ℝ) ^ (K + 1)) :
    d_ideal + d_comp ≤ (1 / 2 : ℝ) ^ K := by
  have hpow : (1 / 2 : ℝ) ^ (K + 1) + (1 / 2 : ℝ) ^ (K + 1) = (1 / 2 : ℝ) ^ K := by
    rw [pow_succ]
    ring
  linarith

/-! ## Part 2: End-to-End Multi-Step Trajectory Precision Synthesis -/

/-- End-to-end `r_step`-step Doeblin trajectory precision synthesis for the shared rational bank:
at `t := multiStepQuantitativeMixingSteps r_step N_ε B_c (K + 1)` and any compilation precision `k`
with `multiStepTrajectoryCompilationPrecision r_step N_ε B_c B_M K ≤ k`, the `t`-step compilation
budget `hδ` is discharged automatically from `δ_step ≤ (2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2))`,
bounding the `t`-step cumulative sector-block error, the `t`-step cumulative effective coupling
error, the `t`-step hybrid trajectory error, the ideal mixing error, their two-part sum, and the
total physical-to-stationary half trace distance `≤ (1 / 2 : ℝ) ^ K`. -/
theorem sharedRationalMultiStepTrajectoryPrecision_synthesis
    {R : Type*} [Fintype R] [DecidableEq R]
    {n D : ℕ} (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (hCP : CompletelyPositive (weightedMap S π))
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ)
    (hC : ∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y)
    (hP : ∀ a x, (P a x : ℝ) = S.kernel a x)
    {r_step N_ε B_c B_M K k : ℕ}
    (hk : multiStepTrajectoryCompilationPrecision r_step N_ε B_c B_M K ≤ k)
    (T : RoundedTargets n) (hT : compileTargets n C P k = some T)
    (s q : ℕ) (hq : sharedFullBankSelectorBits n T.registerBits k ≤ q)
    (hs : s - 1 ≤ sharedReflectWorkCount T.registerBits q)
    (hn_s : n ≤ 2 ^ s)
    (checked : Fin n → CheckedCompletion (2 ^ T.registerBits))
    (hchk : ∀ x : Fin n, compileCheckedBlock T k x = some (checked x))
    {γ C_dom : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hstep_r : ∀ x y : Fin n, x ≠ y → SourcePair.survival S r_step x y ≤ 1 - γ)
    (hN : (1 : ℝ) ≤ (N_ε : ℝ) * γ)
    (hC0 : 0 ≤ C_dom) (hCB : C_dom ≤ (2 : ℝ) ^ B_c)
    (hmass : ∀ x : Fin n, 1 ≤ C_dom * π.prob x)
    (A : Operator n) (hA : A.PosSemidef) (htr : Matrix.trace A = 1)
    (Enc : Operator n →ₗ[ℂ] Operator D)
    (hEnc : ∀ B : Operator n, Matrix.traceNorm (Enc B) = Matrix.traceNorm B)
    (Φ_step : Operator D →ₗ[ℂ] Operator D)
    (hcontract : ∀ X : Operator D, Matrix.traceNorm (Φ_step X) ≤ Matrix.traceNorm X)
    (δ_step : ℝ)
    (hlocal : ∀ m : ℕ,
      Matrix.traceNorm
          (Φ_step (Enc (((weightedLift S π)^[m]) A)) -
            Enc (((weightedLift S π)^[m + 1]) A)) / 2 ≤
        δ_step)
    (hδ_step : δ_step ≤ (2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2))) :
    let r := T.registerBits
    let hn_r : n ≤ 2 ^ r := (compileTargets_endpoint n C P k T hT).2.2.2.2.1
    let w := allStatesBankWord s r q checked
    let U := allStatesBankIdealMatrix s r q checked
    let t := multiStepQuantitativeMixingSteps r_step N_ε B_c (K + 1)
    finiteWordLegal (sharedWidth s r q) w = true ∧
    finiteCodeWordMatrix (sharedWidth s r q) w ∈
      Matrix.unitaryGroup (Reg (sharedWidth s r q)) ℂ ∧
    U ∈ Matrix.unitaryGroup (Reg (sharedWidth s r q)) ℂ ∧
    QueryCount (finiteCodeCircuit (sharedWidth s r q) w) = 0 ∧
    GateCount (finiteCodeCircuit (sharedWidth s r q) w) ≤
      n * (2 * (32 * s + 1) + 2 * n * sharedOuterReflectionMaxBill r q) ∧
    (∀ o' o : Fin (2 ^ s),
      (t : ℝ) *
        ((2 : ℝ) ^ B_M *
          ‖(sharedSectorBlock s r q o'.val o.val (finiteCodeWordMatrix (sharedWidth s r q) w) -
              sharedSectorBlock s r q o'.val o.val U) ⊗ₖ (1 : Matrix R R ℂ)‖) ≤
        (1 / 2 : ℝ) ^ (K + 1)) ∧
    (∀ a b x y : Fin n,
      (t : ℝ) *
        ((2 : ℝ) ^ B_M *
          |compiledStepCoupling S hn_r checked a b x y - S.coupling a b x y|) ≤
        (1 / 2 : ℝ) ^ (K + 1)) ∧
    (t : ℝ) * δ_step ≤ (1 / 2 : ℝ) ^ (K + 1) ∧
    Matrix.traceNorm (((weightedLift S π)^[t]) A - sourceTarget π) / 2 ≤
      (1 / 2 : ℝ) ^ (K + 1) ∧
    Matrix.traceNorm (((weightedLift S π)^[t]) A - sourceTarget π) / 2 +
        (t : ℝ) * δ_step ≤
      (1 / 2 : ℝ) ^ K ∧
    Matrix.traceNorm ((Φ_step^[t]) (Enc A) - Enc (sourceTarget π)) / 2 ≤
      (1 / 2 : ℝ) ^ K := by
  dsimp only
  let t := multiStepQuantitativeMixingSteps r_step N_ε B_c (K + 1)
  have hbudget :
      (t : ℝ) * ((2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2))) ≤ (1 / 2 : ℝ) ^ (K + 1) :=
    trajectoryCompilationPrecision_step_error_budget t B_M K k hk
  have ht_nonneg : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
  have hBM_nonneg : (0 : ℝ) ≤ (2 : ℝ) ^ B_M := by positivity
  have hδ : (t : ℝ) * δ_step ≤ (1 / 2 : ℝ) ^ (K + 1) :=
    (mul_le_mul_of_nonneg_left hδ_step ht_nonneg).trans hbudget
  have hend := sharedRationalMultiStepDoeblinTrajectory_endpoint (R := R) S π hCP C P hC hP k T hT
    s q hq hs hn_s checked hchk hγ0 hγ1 hstep_r hN hC0 hCB hmass K A hA htr Enc hEnc Φ_step
    hcontract δ_step hlocal hδ
  dsimp only at hend
  rcases hend with
    ⟨hleg, hunitW, hunitU, hqueries, hgate, _, herr_blk, _, _, hcoupl, _, hideal, htot⟩
  refine ⟨hleg, hunitW, hunitU, hqueries, hgate, ?_, ?_, hδ, hideal,
    two_part_precision_budget_le K hideal hδ, htot⟩
  · intro o' o
    have h1 := mul_le_mul_of_nonneg_left (herr_blk o' o) hBM_nonneg
    exact (mul_le_mul_of_nonneg_left h1 ht_nonneg).trans hbudget
  · intro a b x y
    have h1 := mul_le_mul_of_nonneg_left (hcoupl a b x y) hBM_nonneg
    exact (mul_le_mul_of_nonneg_left h1 ht_nonneg).trans hbudget

/-- 1-step Doeblin (`r_step = 1`) specialization of
`sharedRationalMultiStepTrajectoryPrecision_synthesis` at
`t := quantitativeMixingSteps N_ε B_c (K + 1)` and
`trajectoryCompilationPrecision (quantitativeMixingSteps N_ε B_c (K + 1)) B_M K ≤ k`. -/
theorem sharedRationalTrajectoryPrecision_synthesis
    {R : Type*} [Fintype R] [DecidableEq R]
    {n D : ℕ} (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (hCP : CompletelyPositive (weightedMap S π))
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ)
    (hC : ∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y)
    (hP : ∀ a x, (P a x : ℝ) = S.kernel a x)
    {N_ε B_c B_M K k : ℕ}
    (hk : trajectoryCompilationPrecision (quantitativeMixingSteps N_ε B_c (K + 1)) B_M K ≤ k)
    (T : RoundedTargets n) (hT : compileTargets n C P k = some T)
    (s q : ℕ) (hq : sharedFullBankSelectorBits n T.registerBits k ≤ q)
    (hs : s - 1 ≤ sharedReflectWorkCount T.registerBits q)
    (hn_s : n ≤ 2 ^ s)
    (checked : Fin n → CheckedCompletion (2 ^ T.registerBits))
    (hchk : ∀ x : Fin n, compileCheckedBlock T k x = some (checked x))
    {γ C_dom : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hstep1 : ∀ x y : Fin n, x ≠ y → SourcePair.survival S 1 x y ≤ 1 - γ)
    (hN : (1 : ℝ) ≤ (N_ε : ℝ) * γ)
    (hC0 : 0 ≤ C_dom) (hCB : C_dom ≤ (2 : ℝ) ^ B_c)
    (hmass : ∀ x : Fin n, 1 ≤ C_dom * π.prob x)
    (A : Operator n) (hA : A.PosSemidef) (htr : Matrix.trace A = 1)
    (Enc : Operator n →ₗ[ℂ] Operator D)
    (hEnc : ∀ B : Operator n, Matrix.traceNorm (Enc B) = Matrix.traceNorm B)
    (Φ_step : Operator D →ₗ[ℂ] Operator D)
    (hcontract : ∀ X : Operator D, Matrix.traceNorm (Φ_step X) ≤ Matrix.traceNorm X)
    (δ_step : ℝ)
    (hlocal : ∀ m : ℕ,
      Matrix.traceNorm
          (Φ_step (Enc (((weightedLift S π)^[m]) A)) -
            Enc (((weightedLift S π)^[m + 1]) A)) / 2 ≤
        δ_step)
    (hδ_step : δ_step ≤ (2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2))) :
    let r := T.registerBits
    let hn_r : n ≤ 2 ^ r := (compileTargets_endpoint n C P k T hT).2.2.2.2.1
    let w := allStatesBankWord s r q checked
    let U := allStatesBankIdealMatrix s r q checked
    let t := quantitativeMixingSteps N_ε B_c (K + 1)
    finiteWordLegal (sharedWidth s r q) w = true ∧
    finiteCodeWordMatrix (sharedWidth s r q) w ∈
      Matrix.unitaryGroup (Reg (sharedWidth s r q)) ℂ ∧
    U ∈ Matrix.unitaryGroup (Reg (sharedWidth s r q)) ℂ ∧
    QueryCount (finiteCodeCircuit (sharedWidth s r q) w) = 0 ∧
    GateCount (finiteCodeCircuit (sharedWidth s r q) w) ≤
      n * (2 * (32 * s + 1) + 2 * n * sharedOuterReflectionMaxBill r q) ∧
    (∀ o' o : Fin (2 ^ s),
      (t : ℝ) *
        ((2 : ℝ) ^ B_M *
          ‖(sharedSectorBlock s r q o'.val o.val (finiteCodeWordMatrix (sharedWidth s r q) w) -
              sharedSectorBlock s r q o'.val o.val U) ⊗ₖ (1 : Matrix R R ℂ)‖) ≤
        (1 / 2 : ℝ) ^ (K + 1)) ∧
    (∀ a b x y : Fin n,
      (t : ℝ) *
        ((2 : ℝ) ^ B_M *
          |compiledStepCoupling S hn_r checked a b x y - S.coupling a b x y|) ≤
        (1 / 2 : ℝ) ^ (K + 1)) ∧
    (t : ℝ) * δ_step ≤ (1 / 2 : ℝ) ^ (K + 1) ∧
    Matrix.traceNorm (((weightedLift S π)^[t]) A - sourceTarget π) / 2 ≤
      (1 / 2 : ℝ) ^ (K + 1) ∧
    Matrix.traceNorm (((weightedLift S π)^[t]) A - sourceTarget π) / 2 +
        (t : ℝ) * δ_step ≤
      (1 / 2 : ℝ) ^ K ∧
    Matrix.traceNorm ((Φ_step^[t]) (Enc A) - Enc (sourceTarget π)) / 2 ≤
      (1 / 2 : ℝ) ^ K := by
  dsimp only
  let t := quantitativeMixingSteps N_ε B_c (K + 1)
  have hbudget :
      (t : ℝ) * ((2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2))) ≤ (1 / 2 : ℝ) ^ (K + 1) :=
    trajectoryCompilationPrecision_step_error_budget t B_M K k hk
  have ht_nonneg : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
  have hBM_nonneg : (0 : ℝ) ≤ (2 : ℝ) ^ B_M := by positivity
  have hδ : (t : ℝ) * δ_step ≤ (1 / 2 : ℝ) ^ (K + 1) :=
    (mul_le_mul_of_nonneg_left hδ_step ht_nonneg).trans hbudget
  have hend := sharedRationalMultiStepTrajectory_endpoint (R := R) S π hCP C P hC hP k T hT
    s q hq hs hn_s checked hchk hγ0 hγ1 hstep1 hN hC0 hCB hmass K A hA htr Enc hEnc Φ_step
    hcontract δ_step hlocal hδ
  dsimp only at hend
  rcases hend with
    ⟨hleg, hunitW, hunitU, hqueries, hgate, _, herr_blk, _, _, hcoupl, _, hideal, htot⟩
  refine ⟨hleg, hunitW, hunitU, hqueries, hgate, ?_, ?_, hδ, hideal,
    two_part_precision_budget_le K hideal hδ, htot⟩
  · intro o' o
    have h1 := mul_le_mul_of_nonneg_left (herr_blk o' o) hBM_nonneg
    exact (mul_le_mul_of_nonneg_left h1 ht_nonneg).trans hbudget
  · intro a b x y
    have h1 := mul_le_mul_of_nonneg_left (hcoupl a b x y) hBM_nonneg
    exact (mul_le_mul_of_nonneg_left h1 ht_nonneg).trans hbudget

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General

export DyadicPattern
  (trajectoryCompilationPrecision multiStepTrajectoryCompilationPrecision
   nat_cast_le_two_pow_size trajectoryCompilationPrecision_step_error_budget
   trajectoryCompilationPrecision_zero_step_error_budget two_part_precision_budget_le
   sharedRationalMultiStepTrajectoryPrecision_synthesis
   sharedRationalTrajectoryPrecision_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization.General

namespace QuantumAlgorithmResearch.CouplingCPCharacterization

export QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern
  (trajectoryCompilationPrecision multiStepTrajectoryCompilationPrecision
   nat_cast_le_two_pow_size trajectoryCompilationPrecision_step_error_budget
   trajectoryCompilationPrecision_zero_step_error_budget two_part_precision_budget_le
   sharedRationalMultiStepTrajectoryPrecision_synthesis
   sharedRationalTrajectoryPrecision_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.RationalLDL

export QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern
  (trajectoryCompilationPrecision multiStepTrajectoryCompilationPrecision
   nat_cast_le_two_pow_size trajectoryCompilationPrecision_step_error_budget
   trajectoryCompilationPrecision_zero_step_error_budget two_part_precision_budget_le
   sharedRationalMultiStepTrajectoryPrecision_synthesis
   sharedRationalTrajectoryPrecision_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization.RationalLDL
