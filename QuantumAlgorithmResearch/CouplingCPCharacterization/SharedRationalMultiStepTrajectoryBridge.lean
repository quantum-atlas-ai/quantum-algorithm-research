import QuantumAlgorithmResearch.CouplingCPCharacterization.SharedRationalStepChannelBridge
import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralDoeblinCouplingCharacterization
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.AdaptiveCP.BranchTrace

/-! # Multi-step trajectory bridge from the shared rational bank to quantitative Doeblin mixing

This module connects the 1-step Kraus and sector-block bridge on the shared physical register
(`SharedRationalStepChannelBridge`) to multi-step iterated trajectories and the quantitative
1-step and `r_step`-step Doeblin mixing schedules (`GeneralDoeblinCouplingCharacterization`):

1. `compiledStepCoupling`, `compiledStepCoupling_approx_coupling`,
   `stepKrausChannel_compiledStepKraus_apply`,
   `stepKrausChannel_compiledStepKraus_sub_weightedLift_apply`, and
   `stepKrausChannel_compiledStepKraus_sub_weightedLift_entry_norm_le`:
   Explicit effective coupling `compiledStepCoupling` induced by `compiledStepKraus`, proving
   that `stepKrausChannel (compiledStepKraus ...)` has the exact stationary-ratio form of
   `weightedLift` with `compiledStepCoupling` in place of `S.coupling`, and bounding the
   1-step entrywise channel perturbation by `1 / (2 : ℝ) ^ (k + 2)` times the weighted entry sum.
2. `stepKrausChannel_idealStepKraus_eq_weightedLift_fun`,
   `stepKrausChannel_idealStepKraus_iterate_eq_weightedLift_iterate`,
   `stepKrausChannel_sharedBankStepKraus_allStatesBankIdealMatrix_eq`, and
   `stepKrausChannel_sharedBankStepKraus_allStatesBankIdealMatrix_iterate_eq`:
   Exact `t`-step trajectory identities for the ideal step Kraus channel (`= (weightedLift S π)^[t]`)
   and the full-bank ideal sector Kraus channel (`= (stepKrausChannel (compiledStepKraus ...))^[t]`).
3. `trajectory_hybrid_traceNorm_le_of_step_recurrence` and `iterated_map_hybrid_traceNorm_le`:
   Inductive `t`-step hybrid trajectory telescoping in half trace distance `(t : ℝ) * δ_step`
   for any trace-norm non-expanding physical step map `Φ_step` with 1-step local error `≤ δ_step`
   along the ideal trajectory.
4. `sharedRationalMultiStepTrajectory_endpoint` and
   `sharedRationalMultiStepDoeblinTrajectory_endpoint`:
   End-to-end synthesis of the compiled full-space shared-register gate word `w`, its sector-block
   and fresh-column L2 operator-norm error bounds `≤ 1 / (2 : ℝ) ^ (k + 2)`, its exact `t`-step
   Kraus trajectory identities, and total half trace-norm convergence `≤ (1 / 2 : ℝ) ^ K` to
   `Enc (sourceTarget π)` at `quantitativeMixingSteps N_ε B_c (K + 1)` (under 1-step Doeblin)
   and `multiStepQuantitativeMixingSteps r_step N_ε B_c (K + 1)` (under `r_step`-step Doeblin).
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

/-! ## Part 1: Effective Compiled Coupling & 1-Step Entrywise Channel Perturbation -/

/-- Effective transition coupling induced by the rational Householder products `emittedProduct`
of a family `dirsOf : Fin n → CheckedCompletion (2 ^ r)` scaled by `√(S.kernel a x) √(S.kernel b y)`. -/
noncomputable def compiledStepCoupling {n r : ℕ}
    (S : CouplingSource (Fin n)) (hn_r : n ≤ 2 ^ r)
    (dirsOf : Fin n → CheckedCompletion (2 ^ r))
    (a b x y : Fin n) : ℝ :=
  ∑ j : Fin (2 ^ r),
    (Real.sqrt (S.kernel a x) *
      emittedProduct (dirsOf x).block.directions
        (1 : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℝ) j
        ⟨a.val, a.isLt.trans_le hn_r⟩) *
    (Real.sqrt (S.kernel b y) *
      emittedProduct (dirsOf y).block.directions
        (1 : Matrix (Fin (2 ^ r)) (Fin (2 ^ r)) ℝ) j
        ⟨b.val, b.isLt.trans_le hn_r⟩)

/-- Unconditional uniform approximation `|compiledStepCoupling - S.coupling| ≤ 1 / 2 ^ (k + 2)`
across all `a, b, x, y : Fin n` (including zero-probability transitions). -/
theorem compiledStepCoupling_approx_coupling {n : ℕ}
    (S : CouplingSource (Fin n))
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ)
    (hC : ∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y)
    (hP : ∀ a x, (P a x : ℝ) = S.kernel a x)
    (k : ℕ) (T : RoundedTargets n) (hT : compileTargets n C P k = some T)
    (hn_r : n ≤ 2 ^ T.registerBits)
    (checked : Fin n → CheckedCompletion (2 ^ T.registerBits))
    (hchk : ∀ x : Fin n, compileCheckedBlock T k x = some (checked x))
    (a b x y : Fin n) :
    |compiledStepCoupling S hn_r checked a b x y - S.coupling a b x y| ≤
      1 / (2 : ℝ) ^ (k + 2) :=
  compileCheckedBlock_scaled_cross_gram_approx S C P hC hP k T hT hn_r checked hchk a b x y

/-- Exact `(x, y)` entry of `stepKrausChannel (compiledStepKraus S π hn_r dirsOf) A`:
has the exact stationary-ratio structure of `weightedLift S π A` with `compiledStepCoupling`
in place of `S.coupling`. -/
theorem stepKrausChannel_compiledStepKraus_apply {n r : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (hn_r : n ≤ 2 ^ r) (dirsOf : Fin n → CheckedCompletion (2 ^ r))
    (A : Matrix (Fin n) (Fin n) ℂ) (x y : Fin n) :
    stepKrausChannel (compiledStepKraus S π hn_r dirsOf) A x y =
      ∑ a : Fin n, ∑ b : Fin n,
        ((sourceAmplitude π x * sourceAmplitude π y) /
          (sourceAmplitude π a * sourceAmplitude π b)) *
        (compiledStepCoupling S hn_r dirsOf a b x y : ℂ) * A a b := by
  simp only [stepKrausChannel, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  have hswap :
      (∑ j : Fin (2 ^ r),
        ∑ b : Fin n, (∑ a : Fin n, compiledStepKraus S π hn_r dirsOf j x a * A a b) *
          star (compiledStepKraus S π hn_r dirsOf j y b)) =
      ∑ a : Fin n, ∑ b : Fin n,
        (∑ j : Fin (2 ^ r),
          compiledStepKraus S π hn_r dirsOf j x a *
            star (compiledStepKraus S π hn_r dirsOf j y b)) * A a b := by
    calc (∑ j : Fin (2 ^ r),
            ∑ b : Fin n, (∑ a : Fin n, compiledStepKraus S π hn_r dirsOf j x a * A a b) *
              star (compiledStepKraus S π hn_r dirsOf j y b))
        = ∑ j : Fin (2 ^ r), ∑ a : Fin n, ∑ b : Fin n,
            (compiledStepKraus S π hn_r dirsOf j x a *
              star (compiledStepKraus S π hn_r dirsOf j y b)) * A a b := by
          apply Finset.sum_congr rfl
          intro j _
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro a _
          apply Finset.sum_congr rfl
          intro b _
          ring
      _ = ∑ a : Fin n, ∑ j : Fin (2 ^ r), ∑ b : Fin n,
            (compiledStepKraus S π hn_r dirsOf j x a *
              star (compiledStepKraus S π hn_r dirsOf j y b)) * A a b :=
          Finset.sum_comm
      _ = ∑ a : Fin n, ∑ b : Fin n,
            (∑ j : Fin (2 ^ r),
              compiledStepKraus S π hn_r dirsOf j x a *
                star (compiledStepKraus S π hn_r dirsOf j y b)) * A a b := by
          apply Finset.sum_congr rfl
          intro a _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro b _
          rw [Finset.sum_mul]
  rw [hswap]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  have hsum_j :
      (∑ j : Fin (2 ^ r),
        compiledStepKraus S π hn_r dirsOf j x a *
          star (compiledStepKraus S π hn_r dirsOf j y b)) =
      ((sourceAmplitude π x * sourceAmplitude π y) /
        (sourceAmplitude π a * sourceAmplitude π b)) *
        (compiledStepCoupling S hn_r dirsOf a b x y : ℂ) := by
    unfold compiledStepCoupling
    rw [Complex.ofReal_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [compiledStepKraus, star_mul', star_div₀, sourceAmplitude_star,
      RCLike.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
    ring
  rw [hsum_j]

/-- Exact `(x, y)` entry of the 1-step channel difference
`stepKrausChannel (compiledStepKraus S π hn_r dirsOf) A - weightedLift S π A`. -/
theorem stepKrausChannel_compiledStepKraus_sub_weightedLift_apply {n r : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (hn_r : n ≤ 2 ^ r) (dirsOf : Fin n → CheckedCompletion (2 ^ r))
    (A : Matrix (Fin n) (Fin n) ℂ) (x y : Fin n) :
    (stepKrausChannel (compiledStepKraus S π hn_r dirsOf) A -
        weightedLift S π A) x y =
      ∑ a : Fin n, ∑ b : Fin n,
        ((sourceAmplitude π x * sourceAmplitude π y) /
          (sourceAmplitude π a * sourceAmplitude π b)) *
        ((compiledStepCoupling S hn_r dirsOf a b x y - S.coupling a b x y : ℝ) : ℂ) *
          A a b := by
  rw [Matrix.sub_apply, stepKrausChannel_compiledStepKraus_apply, weightedLift,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro b _
  push_cast
  ring

/-- Entrywise norm bound on the 1-step channel deviation between
`stepKrausChannel (compiledStepKraus S π hn_r checked)` and `weightedLift S π`. -/
theorem stepKrausChannel_compiledStepKraus_sub_weightedLift_entry_norm_le {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ)
    (hC : ∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y)
    (hP : ∀ a x, (P a x : ℝ) = S.kernel a x)
    (k : ℕ) (T : RoundedTargets n) (hT : compileTargets n C P k = some T)
    (hn_r : n ≤ 2 ^ T.registerBits)
    (checked : Fin n → CheckedCompletion (2 ^ T.registerBits))
    (hchk : ∀ x : Fin n, compileCheckedBlock T k x = some (checked x))
    (A : Matrix (Fin n) (Fin n) ℂ) (x y : Fin n) :
    ‖(stepKrausChannel (compiledStepKraus S π hn_r checked) A -
        weightedLift S π A) x y‖ ≤
      (1 / (2 : ℝ) ^ (k + 2)) *
        ∑ a : Fin n, ∑ b : Fin n,
          ‖(sourceAmplitude π x * sourceAmplitude π y) /
            (sourceAmplitude π a * sourceAmplitude π b)‖ * ‖A a b‖ := by
  rw [stepKrausChannel_compiledStepKraus_sub_weightedLift_apply, Finset.mul_sum]
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro a _
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro b _
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hcoupl := compiledStepCoupling_approx_coupling S C P hC hP k T hT hn_r checked hchk a b x y
  have h1 :
      ‖(sourceAmplitude π x * sourceAmplitude π y) /
          (sourceAmplitude π a * sourceAmplitude π b)‖ *
        |compiledStepCoupling S hn_r checked a b x y - S.coupling a b x y| ≤
      ‖(sourceAmplitude π x * sourceAmplitude π y) /
          (sourceAmplitude π a * sourceAmplitude π b)‖ * (1 / (2 : ℝ) ^ (k + 2)) :=
    mul_le_mul_of_nonneg_left hcoupl (norm_nonneg _)
  have h2 := mul_le_mul_of_nonneg_right h1 (norm_nonneg (A a b))
  linarith

/-! ## Part 2: Exact $t$-Step Trajectory Identities for Step Kraus Channels -/

/-- Functional equality `stepKrausChannel (idealStepKraus S π P T) = weightedLift S π`. -/
theorem stepKrausChannel_idealStepKraus_eq_weightedLift_fun {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ)
    (hC : ∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y)
    (hP : ∀ a x, (P a x : ℝ) = S.kernel a x)
    (k : ℕ) (T : RoundedTargets n) (hT : compileTargets n C P k = some T) :
    stepKrausChannel (idealStepKraus S π P T) = weightedLift S π := by
  funext A
  exact stepKrausChannel_idealStepKraus_eq_weightedLift S π C P hC hP k T hT A

/-- Exact `t`-step trajectory identity: iterating `stepKrausChannel (idealStepKraus S π P T)`
`t` times on any matrix `A` equals `((weightedLift S π)^[t]) A`. -/
theorem stepKrausChannel_idealStepKraus_iterate_eq_weightedLift_iterate {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ)
    (hC : ∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y)
    (hP : ∀ a x, (P a x : ℝ) = S.kernel a x)
    (k : ℕ) (T : RoundedTargets n) (hT : compileTargets n C P k = some T)
    (t : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    ((stepKrausChannel (idealStepKraus S π P T))^[t]) A =
      ((weightedLift S π)^[t]) A := by
  rw [stepKrausChannel_idealStepKraus_eq_weightedLift_fun S π C P hC hP k T hT]

/-- Functional equality between `stepKrausChannel` of `sharedBankStepKraus` on
`allStatesBankIdealMatrix s r q dirsOf` and `stepKrausChannel (compiledStepKraus S π hn_r dirsOf)`. -/
theorem stepKrausChannel_sharedBankStepKraus_allStatesBankIdealMatrix_eq {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    {s r q : ℕ} (hs : s - 1 ≤ sharedReflectWorkCount r q)
    (hn_s : n ≤ 2 ^ s) (hn_r : n ≤ 2 ^ r)
    (dirsOf : Fin n → CheckedCompletion (2 ^ r))
    (hdirs : ∀ x : Fin n, ∀ d ∈ (dirsOf x).block.directions,
      (1 / 2 : ℚ) ≤ ∑ j : Fin (2 ^ r), (d.get j) ^ 2) :
    stepKrausChannel
      (sharedBankStepKraus S π s r q hn_r (allStatesBankIdealMatrix s r q dirsOf)) =
      stepKrausChannel (compiledStepKraus S π hn_r dirsOf) := by
  congr 1
  funext j
  exact sharedBankStepKraus_allStatesBankIdealMatrix_eq S π hs hn_s hn_r dirsOf hdirs j

/-- Exact `t`-step trajectory identity between `sharedBankStepKraus` on
`allStatesBankIdealMatrix s r q dirsOf` and `compiledStepKraus S π hn_r dirsOf`. -/
theorem stepKrausChannel_sharedBankStepKraus_allStatesBankIdealMatrix_iterate_eq {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    {s r q : ℕ} (hs : s - 1 ≤ sharedReflectWorkCount r q)
    (hn_s : n ≤ 2 ^ s) (hn_r : n ≤ 2 ^ r)
    (dirsOf : Fin n → CheckedCompletion (2 ^ r))
    (hdirs : ∀ x : Fin n, ∀ d ∈ (dirsOf x).block.directions,
      (1 / 2 : ℚ) ≤ ∑ j : Fin (2 ^ r), (d.get j) ^ 2)
    (t : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    ((stepKrausChannel
      (sharedBankStepKraus S π s r q hn_r (allStatesBankIdealMatrix s r q dirsOf)))^[t]) A =
      ((stepKrausChannel (compiledStepKraus S π hn_r dirsOf))^[t]) A := by
  rw [stepKrausChannel_sharedBankStepKraus_allStatesBankIdealMatrix_eq S π hs hn_s hn_r
    dirsOf hdirs]

/-! ## Part 3: Multi-Step Hybrid Trajectory Telescoping in Trace Norm -/

/-- Inductive `t`-step trace-distance bound for a physical trajectory `ρ_phys : ℕ → Operator D`
satisfying `ρ_phys 0 = Enc A` and a 1-step additive error recurrence with step budget `δ_step`. -/
theorem trajectory_hybrid_traceNorm_le_of_step_recurrence {n D : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (Enc : Operator n →ₗ[ℂ] Operator D)
    (A : Operator n) (ρ_phys : ℕ → Operator D) (δ_step : ℝ)
    (h0 : ρ_phys 0 = Enc A)
    (hstep : ∀ m : ℕ,
      Matrix.traceNorm (ρ_phys (m + 1) - Enc (((weightedLift S π)^[m + 1]) A)) / 2 ≤
        Matrix.traceNorm (ρ_phys m - Enc (((weightedLift S π)^[m]) A)) / 2 + δ_step)
    (t : ℕ) :
    Matrix.traceNorm (ρ_phys t - Enc (((weightedLift S π)^[t]) A)) / 2 ≤
      (t : ℝ) * δ_step := by
  induction t with
  | zero =>
    simp [h0]
  | succ m ih =>
    have hm := hstep m
    push_cast
    linarith

/-- Hybrid `t`-step trace-distance telescoping for an iterated linear map
`Φ_step : Operator D →ₗ[ℂ] Operator D` that is non-expanding in `Matrix.traceNorm` and
has 1-step local error at most `δ_step` along the ideal trajectory `((weightedLift S π)^[m]) A`. -/
theorem iterated_map_hybrid_traceNorm_le {n D : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (Enc : Operator n →ₗ[ℂ] Operator D)
    (Φ_step : Operator D →ₗ[ℂ] Operator D)
    (hcontract : ∀ X : Operator D, Matrix.traceNorm (Φ_step X) ≤ Matrix.traceNorm X)
    (A : Operator n) (δ_step : ℝ)
    (hlocal : ∀ m : ℕ,
      Matrix.traceNorm
          (Φ_step (Enc (((weightedLift S π)^[m]) A)) -
            Enc (((weightedLift S π)^[m + 1]) A)) / 2 ≤
        δ_step)
    (t : ℕ) :
    Matrix.traceNorm ((Φ_step^[t]) (Enc A) - Enc (((weightedLift S π)^[t]) A)) / 2 ≤
      (t : ℝ) * δ_step := by
  apply trajectory_hybrid_traceNorm_le_of_step_recurrence S π Enc A
    (fun m => (Φ_step^[m]) (Enc A)) δ_step rfl
  intro m
  rw [Function.iterate_succ_apply']
  have hsplit :
      Φ_step ((Φ_step^[m]) (Enc A)) - Enc (((weightedLift S π)^[m + 1]) A) =
        Φ_step ((Φ_step^[m]) (Enc A) - Enc (((weightedLift S π)^[m]) A)) +
          (Φ_step (Enc (((weightedLift S π)^[m]) A)) -
            Enc (((weightedLift S π)^[m + 1]) A)) := by
    rw [map_sub]
    abel
  rw [hsplit]
  have htri := Matrix.traceNorm_add_le
    (Φ_step ((Φ_step^[m]) (Enc A) - Enc (((weightedLift S π)^[m]) A)))
    (Φ_step (Enc (((weightedLift S π)^[m]) A)) - Enc (((weightedLift S π)^[m + 1]) A))
  have hcon := hcontract ((Φ_step^[m]) (Enc A) - Enc (((weightedLift S π)^[m]) A))
  have hloc := hlocal m
  linarith

/-! ## Part 4: End-to-End Multi-Step Shared-Bank Trajectory Synthesis -/

/-- Complete multi-step shared-bank trajectory endpoint under a 1-step Doeblin survival bound
`SourcePair.survival S 1 x y ≤ 1 - γ`:
combines the compiled full-space shared-bank circuit `w := allStatesBankWord s r q checked`,
its global fresh-column and sector-block L2 operator-norm error bounds `≤ 1 / 2 ^ (k + 2)`,
its exact `t`-step ideal and compiled Kraus trajectory identities, and total half trace-distance
convergence `≤ (1 / 2 : ℝ) ^ K` to `Enc (sourceTarget π)` at
`t := quantitativeMixingSteps N_ε B_c (K + 1)`. -/
theorem sharedRationalMultiStepTrajectory_endpoint
    {R : Type*} [Fintype R] [DecidableEq R]
    {n D : ℕ} (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (hCP : CompletelyPositive (weightedMap S π))
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ)
    (hC : ∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y)
    (hP : ∀ a x, (P a x : ℝ) = S.kernel a x)
    (k : ℕ) (T : RoundedTargets n) (hT : compileTargets n C P k = some T)
    (s q : ℕ) (hq : sharedFullBankSelectorBits n T.registerBits k ≤ q)
    (hs : s - 1 ≤ sharedReflectWorkCount T.registerBits q)
    (hn_s : n ≤ 2 ^ s)
    (checked : Fin n → CheckedCompletion (2 ^ T.registerBits))
    (hchk : ∀ x : Fin n, compileCheckedBlock T k x = some (checked x))
    {γ C_dom : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hstep1 : ∀ x y : Fin n, x ≠ y → SourcePair.survival S 1 x y ≤ 1 - γ)
    {N_ε B_c : ℕ} (hN : (1 : ℝ) ≤ (N_ε : ℝ) * γ)
    (hC0 : 0 ≤ C_dom) (hCB : C_dom ≤ (2 : ℝ) ^ B_c)
    (hmass : ∀ x : Fin n, 1 ≤ C_dom * π.prob x)
    (K : ℕ) (A : Operator n) (hA : A.PosSemidef) (htr : Matrix.trace A = 1)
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
    (hδ :
      (quantitativeMixingSteps N_ε B_c (K + 1) : ℝ) * δ_step ≤
        (1 / 2 : ℝ) ^ (K + 1)) :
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
    ‖((finiteCodeWordMatrix (sharedWidth s r q) w - U) * sharedFreshColumns s r q) ⊗ₖ
        (1 : Matrix R R ℂ)‖ ≤ 1 / (2 : ℝ) ^ (k + 2) ∧
    (∀ o' o : Fin (2 ^ s),
      ‖(sharedSectorBlock s r q o'.val o.val (finiteCodeWordMatrix (sharedWidth s r q) w) -
          sharedSectorBlock s r q o'.val o.val U) ⊗ₖ (1 : Matrix R R ℂ)‖ ≤
        1 / (2 : ℝ) ^ (k + 2)) ∧
    (∀ (m : ℕ) (B : Matrix (Fin n) (Fin n) ℂ),
      ((stepKrausChannel (idealStepKraus S π P T))^[m]) B = ((weightedLift S π)^[m]) B) ∧
    (∀ (m : ℕ) (B : Matrix (Fin n) (Fin n) ℂ),
      ((stepKrausChannel (sharedBankStepKraus S π s r q hn_r U))^[m]) B =
        ((stepKrausChannel (compiledStepKraus S π hn_r checked))^[m]) B) ∧
    (∀ a b x y : Fin n,
      |compiledStepCoupling S hn_r checked a b x y - S.coupling a b x y| ≤
        1 / (2 : ℝ) ^ (k + 2)) ∧
    Matrix.traceNorm ((Φ_step^[t]) (Enc A) - Enc (((weightedLift S π)^[t]) A)) / 2 ≤
      (t : ℝ) * δ_step ∧
    Matrix.traceNorm (((weightedLift S π)^[t]) A - sourceTarget π) / 2 ≤
      (1 / 2 : ℝ) ^ (K + 1) ∧
    Matrix.traceNorm ((Φ_step^[t]) (Enc A) - Enc (sourceTarget π)) / 2 ≤
      (1 / 2 : ℝ) ^ K := by
  dsimp only
  have hn_r : n ≤ 2 ^ T.registerBits := (compileTargets_endpoint n C P k T hT).2.2.2.2.1
  have hdirs (x : Fin n) :
      ∀ d ∈ (checked x).block.directions,
        (1 / 2 : ℚ) ≤ ∑ j : Fin (2 ^ T.registerBits), (d.get j) ^ 2 := by
    obtain ⟨cx, hcx, _, _, _, _, _, _, hsafe, _, _⟩ :=
      compileCheckedBlock_endpoint S C P hC hP k T hT x
    have heq : checked x = cx := Option.some.inj ((hchk x).symm.trans hcx)
    subst heq
    exact hsafe
  have hfull := allStatesCompiledBank_endpoint (R := R) S C P hC hP k T hT s q hq hs hn_s
    checked hchk
  dsimp only at hfull
  rcases hfull with ⟨hleg, hunitW, hunitU, hqueries, hgate, herr_fresh, _, _, _⟩
  have hstep_chan := sharedRationalStepChannel_endpoint (R := R) S π C P hC hP k T hT s q hq hs
    hn_s checked hchk
  dsimp only at hstep_chan
  rcases hstep_chan with ⟨_, _, herr_blk, hcoupl⟩
  have htraj := iterated_map_hybrid_traceNorm_le S π Enc Φ_step hcontract A δ_step hlocal
    (quantitativeMixingSteps N_ε B_c (K + 1))
  have hideal := (density_trace_distance_at_quantitativeMixingSteps S π hCP hγ0 hγ1 hstep1
    hN hC0 hCB hmass K A hA htr).2
  have htot := physical_channel_total_precision_at_quantitativeMixingSteps S π hCP Enc hEnc
    hγ0 hγ1 hstep1 hN hC0 hCB hmass K A hA htr
    ((Φ_step^[quantitativeMixingSteps N_ε B_c (K + 1)]) (Enc A)) htraj hδ
  refine ⟨hleg, hunitW, hunitU, hqueries, hgate, herr_fresh, herr_blk,
    fun m B => stepKrausChannel_idealStepKraus_iterate_eq_weightedLift_iterate S π C P hC hP k T hT m B,
    fun m B => stepKrausChannel_sharedBankStepKraus_allStatesBankIdealMatrix_iterate_eq S π hs
      hn_s hn_r checked hdirs m B,
    hcoupl, htraj, hideal, htot⟩

/-- Complete multi-step shared-bank trajectory endpoint under an `r_step`-step Doeblin survival
bound `SourcePair.survival S r_step x y ≤ 1 - γ`:
at `t := multiStepQuantitativeMixingSteps r_step N_ε B_c (K + 1)`, the iterated physical
trajectory `(Φ_step^[t]) (Enc A)` converges within half trace distance `(1 / 2 : ℝ) ^ K` of
`Enc (sourceTarget π)`. -/
theorem sharedRationalMultiStepDoeblinTrajectory_endpoint
    {R : Type*} [Fintype R] [DecidableEq R]
    {n D : ℕ} (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (hCP : CompletelyPositive (weightedMap S π))
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ)
    (hC : ∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y)
    (hP : ∀ a x, (P a x : ℝ) = S.kernel a x)
    (k : ℕ) (T : RoundedTargets n) (hT : compileTargets n C P k = some T)
    (s q : ℕ) (hq : sharedFullBankSelectorBits n T.registerBits k ≤ q)
    (hs : s - 1 ≤ sharedReflectWorkCount T.registerBits q)
    (hn_s : n ≤ 2 ^ s)
    (checked : Fin n → CheckedCompletion (2 ^ T.registerBits))
    (hchk : ∀ x : Fin n, compileCheckedBlock T k x = some (checked x))
    {r_step : ℕ} {γ C_dom : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hstep_r : ∀ x y : Fin n, x ≠ y → SourcePair.survival S r_step x y ≤ 1 - γ)
    {N_ε B_c : ℕ} (hN : (1 : ℝ) ≤ (N_ε : ℝ) * γ)
    (hC0 : 0 ≤ C_dom) (hCB : C_dom ≤ (2 : ℝ) ^ B_c)
    (hmass : ∀ x : Fin n, 1 ≤ C_dom * π.prob x)
    (K : ℕ) (A : Operator n) (hA : A.PosSemidef) (htr : Matrix.trace A = 1)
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
    (hδ :
      (multiStepQuantitativeMixingSteps r_step N_ε B_c (K + 1) : ℝ) * δ_step ≤
        (1 / 2 : ℝ) ^ (K + 1)) :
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
    ‖((finiteCodeWordMatrix (sharedWidth s r q) w - U) * sharedFreshColumns s r q) ⊗ₖ
        (1 : Matrix R R ℂ)‖ ≤ 1 / (2 : ℝ) ^ (k + 2) ∧
    (∀ o' o : Fin (2 ^ s),
      ‖(sharedSectorBlock s r q o'.val o.val (finiteCodeWordMatrix (sharedWidth s r q) w) -
          sharedSectorBlock s r q o'.val o.val U) ⊗ₖ (1 : Matrix R R ℂ)‖ ≤
        1 / (2 : ℝ) ^ (k + 2)) ∧
    (∀ (m : ℕ) (B : Matrix (Fin n) (Fin n) ℂ),
      ((stepKrausChannel (idealStepKraus S π P T))^[m]) B = ((weightedLift S π)^[m]) B) ∧
    (∀ (m : ℕ) (B : Matrix (Fin n) (Fin n) ℂ),
      ((stepKrausChannel (sharedBankStepKraus S π s r q hn_r U))^[m]) B =
        ((stepKrausChannel (compiledStepKraus S π hn_r checked))^[m]) B) ∧
    (∀ a b x y : Fin n,
      |compiledStepCoupling S hn_r checked a b x y - S.coupling a b x y| ≤
        1 / (2 : ℝ) ^ (k + 2)) ∧
    Matrix.traceNorm ((Φ_step^[t]) (Enc A) - Enc (((weightedLift S π)^[t]) A)) / 2 ≤
      (t : ℝ) * δ_step ∧
    Matrix.traceNorm (((weightedLift S π)^[t]) A - sourceTarget π) / 2 ≤
      (1 / 2 : ℝ) ^ (K + 1) ∧
    Matrix.traceNorm ((Φ_step^[t]) (Enc A) - Enc (sourceTarget π)) / 2 ≤
      (1 / 2 : ℝ) ^ K := by
  dsimp only
  have hn_r : n ≤ 2 ^ T.registerBits := (compileTargets_endpoint n C P k T hT).2.2.2.2.1
  have hdirs (x : Fin n) :
      ∀ d ∈ (checked x).block.directions,
        (1 / 2 : ℚ) ≤ ∑ j : Fin (2 ^ T.registerBits), (d.get j) ^ 2 := by
    obtain ⟨cx, hcx, _, _, _, _, _, _, hsafe, _, _⟩ :=
      compileCheckedBlock_endpoint S C P hC hP k T hT x
    have heq : checked x = cx := Option.some.inj ((hchk x).symm.trans hcx)
    subst heq
    exact hsafe
  have hfull := allStatesCompiledBank_endpoint (R := R) S C P hC hP k T hT s q hq hs hn_s
    checked hchk
  dsimp only at hfull
  rcases hfull with ⟨hleg, hunitW, hunitU, hqueries, hgate, herr_fresh, _, _, _⟩
  have hstep_chan := sharedRationalStepChannel_endpoint (R := R) S π C P hC hP k T hT s q hq hs
    hn_s checked hchk
  dsimp only at hstep_chan
  rcases hstep_chan with ⟨_, _, herr_blk, hcoupl⟩
  have htraj := iterated_map_hybrid_traceNorm_le S π Enc Φ_step hcontract A δ_step hlocal
    (multiStepQuantitativeMixingSteps r_step N_ε B_c (K + 1))
  have hideal := (density_trace_distance_at_multiStepQuantitativeMixingSteps S π hCP hγ0 hγ1
    hstep_r hN hC0 hCB hmass K A hA htr).2
  have htot := physical_channel_total_precision_at_multiStepQuantitativeMixingSteps S π hCP
    Enc hEnc hγ0 hγ1 hstep_r hN hC0 hCB hmass K A hA htr
    ((Φ_step^[multiStepQuantitativeMixingSteps r_step N_ε B_c (K + 1)]) (Enc A)) htraj hδ
  refine ⟨hleg, hunitW, hunitU, hqueries, hgate, herr_fresh, herr_blk,
    fun m B => stepKrausChannel_idealStepKraus_iterate_eq_weightedLift_iterate S π C P hC hP k T hT m B,
    fun m B => stepKrausChannel_sharedBankStepKraus_allStatesBankIdealMatrix_iterate_eq S π hs
      hn_s hn_r checked hdirs m B,
    hcoupl, htraj, hideal, htot⟩

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General

export QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern (
  compiledStepCoupling
  compiledStepCoupling_approx_coupling
  stepKrausChannel_compiledStepKraus_apply
  stepKrausChannel_compiledStepKraus_sub_weightedLift_apply
  stepKrausChannel_compiledStepKraus_sub_weightedLift_entry_norm_le
  stepKrausChannel_idealStepKraus_eq_weightedLift_fun
  stepKrausChannel_idealStepKraus_iterate_eq_weightedLift_iterate
  stepKrausChannel_sharedBankStepKraus_allStatesBankIdealMatrix_eq
  stepKrausChannel_sharedBankStepKraus_allStatesBankIdealMatrix_iterate_eq
  trajectory_hybrid_traceNorm_le_of_step_recurrence
  iterated_map_hybrid_traceNorm_le
  sharedRationalMultiStepTrajectory_endpoint
  sharedRationalMultiStepDoeblinTrajectory_endpoint
)

end QuantumAlgorithmResearch.CouplingCPCharacterization.General

namespace QuantumAlgorithmResearch.CouplingCPCharacterization

export QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern (
  compiledStepCoupling
  compiledStepCoupling_approx_coupling
  stepKrausChannel_compiledStepKraus_apply
  stepKrausChannel_compiledStepKraus_sub_weightedLift_apply
  stepKrausChannel_compiledStepKraus_sub_weightedLift_entry_norm_le
  stepKrausChannel_idealStepKraus_eq_weightedLift_fun
  stepKrausChannel_idealStepKraus_iterate_eq_weightedLift_iterate
  stepKrausChannel_sharedBankStepKraus_allStatesBankIdealMatrix_eq
  stepKrausChannel_sharedBankStepKraus_allStatesBankIdealMatrix_iterate_eq
  trajectory_hybrid_traceNorm_le_of_step_recurrence
  iterated_map_hybrid_traceNorm_le
  sharedRationalMultiStepTrajectory_endpoint
  sharedRationalMultiStepDoeblinTrajectory_endpoint
)

end QuantumAlgorithmResearch.CouplingCPCharacterization

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.RationalLDL

export QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern (
  compiledStepCoupling
  compiledStepCoupling_approx_coupling
  stepKrausChannel_compiledStepKraus_apply
  stepKrausChannel_compiledStepKraus_sub_weightedLift_apply
  stepKrausChannel_compiledStepKraus_sub_weightedLift_entry_norm_le
  stepKrausChannel_idealStepKraus_eq_weightedLift_fun
  stepKrausChannel_idealStepKraus_iterate_eq_weightedLift_iterate
  stepKrausChannel_sharedBankStepKraus_allStatesBankIdealMatrix_eq
  stepKrausChannel_sharedBankStepKraus_allStatesBankIdealMatrix_iterate_eq
  trajectory_hybrid_traceNorm_le_of_step_recurrence
  iterated_map_hybrid_traceNorm_le
  sharedRationalMultiStepTrajectory_endpoint
  sharedRationalMultiStepDoeblinTrajectory_endpoint
)

end QuantumAlgorithmResearch.CouplingCPCharacterization.RationalLDL
