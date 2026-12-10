import QuantumAlgorithmResearch.CouplingCPCharacterization.SharedRationalPoincareAndErgodicBridge
import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralCesaroMixingAndProjectorSynthesis
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.AdaptiveCP.BranchTrace

/-! # Shared-register compiled Cesàro channels, von Neumann ergodic telescoping, and stationary-projector synthesis

This module connects the stationary projection superoperator `stationaryProjector`, the
$t$-step Cesàro time-averaged quantum channel `cesaroLift`, and the von Neumann ergodic
telescoping identity (`GeneralCesaroMixingAndProjectorSynthesis`) with the shared-register
rational LDL compilation pipeline, step Kraus channels, and multi-step Poincaré/KMS bridges
(`SharedRationalPoincareAndErgodicBridge`):

1. **Compiled Cesàro Channels (`cesaroChannelMap`, `compiledCesaroChannel`) & Algebraic Identities**:
   - Defines `cesaroChannelMap Φ t A = ((t + 1 : ℝ)⁻¹ : ℂ) • ∑ s ∈ Finset.range (t + 1), Φ s A`
     for an arbitrary trajectory family `Φ : ℕ → Operator n → Operator n`, and
     `compiledCesaroChannel K t A = ((t + 1 : ℝ)⁻¹ : ℂ) • ∑ s ∈ Finset.range (t + 1), ((stepKrausChannel K)^[s]) A`
     for any $2^r$-indexed Kraus family `K`.
   - Proves base evaluations (`cesaroChannelMap_zero`, `compiledCesaroChannel_zero`), exact
     ideal identification `compiledCesaroChannel_idealStepKraus_eq_cesaroLift`, full-bank sector
     identification `compiledCesaroChannel_sharedBankStepKraus_allStatesBankIdealMatrix_eq`,
     conjugate-transpose equivariance (`compiledCesaroChannel_conjTranspose`), Hermiticity
     preservation (`compiledCesaroChannel_isHermitian`), transpose equivariance on
     `compiledStepKraus` (`compiledCesaroChannel_transpose`), and the exact von Neumann ergodic
     telescoping identity `compiledCesaroChannel_sub_stepKrausChannel_compiledCesaroChannel`.
2. **Entrywise, Trace, and Diagonal KMS Approximation Bounds for Cesàro Channel Maps**:
   - Proves exact diagonal KMS symmetry `cesaroLift_diagonal_kms_symmetry_mul` for `cesaroLift`
     under `DetailedBalanced`.
   - Proves `cesaroChannelMap_entry_approx`, `cesaroChannelMap_trace_approx`,
     `cesaroChannelMap_diagonal_kms_approx`, and `cesaroChannelMap_precision_budget`:
     if each step $s \le t$ approximates `(weightedLift S π)^[s]` within `δ_t`, then the
     $(t + 1)$-point Cesàro average `cesaroChannelMap Ψ t` approximates `cesaroLift S π t`
     within the same `δ_t` (with zero additional time-averaging amplification).
3. **Rational Coalescing Stationary-Projector Bridge & Master Synthesis**:
   - Proves `stationaryProjector_of_coalescingRationalCast` and
     `cesaroLift_of_coalescingRationalCast` for `coalescingRationalCoupling`.
   - Packages the complete shared-register Cesàro, stationary-projector, Poincaré, and KMS
     theory into `sharedRationalCesaroAndProjector_master_synthesis` and its concrete `Fin 3`
     instantiation `sharedRationalRefreshSwap3_cesaro_and_projector_synthesis`.
-/

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern

set_option autoImplicit false
set_option maxHeartbeats 3000000


open QuantumAlgorithmResearch.CouplingCPCharacterization
open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.SharedRationalChannel
open QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralSpectralContractionAndVarianceBridge
open QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralCesaroMixingAndProjectorSynthesis
open QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
open QuantumAlgorithmResearch.CouplingCPCharacterization.RationalLDL
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator Kronecker ComplexOrder

/-! ## Part 1: Compiled Cesàro Channels & Exact von Neumann Ergodic Telescoping -/

/-- The $t$-step ($(t + 1)$-point) Cesàro time average of an arbitrary sequence of maps
`Φ : ℕ → Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ`. -/
noncomputable def cesaroChannelMap {n : ℕ}
    (Φ : ℕ → Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ)
    (t : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (((t + 1 : ℝ)⁻¹ : ℝ) : ℂ) • ∑ s ∈ Finset.range (t + 1), Φ s A

/-- The $t$-step ($(t + 1)$-point) Cesàro time average of the iterated step Kraus channel
`((stepKrausChannel K)^[s])` induced by a Kraus family `K : Fin (2 ^ r) → Matrix (Fin n) (Fin n) ℂ`. -/
noncomputable def compiledCesaroChannel {n r : ℕ}
    (K : Fin (2 ^ r) → Matrix (Fin n) (Fin n) ℂ)
    (t : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (((t + 1 : ℝ)⁻¹ : ℝ) : ℂ) • ∑ s ∈ Finset.range (t + 1), ((stepKrausChannel K)^[s]) A

/-- `compiledCesaroChannel K t A` is the specialization of `cesaroChannelMap` to the iterates
`fun s => (stepKrausChannel K)^[s]`. -/
theorem compiledCesaroChannel_eq_cesaroChannelMap {n r : ℕ}
    (K : Fin (2 ^ r) → Matrix (Fin n) (Fin n) ℂ)
    (t : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    compiledCesaroChannel K t A =
      cesaroChannelMap (fun s => (stepKrausChannel K)^[s]) t A :=
  rfl

/-- At $t = 0$, `cesaroChannelMap Φ 0 A` equals `Φ 0 A`. -/
@[simp] theorem cesaroChannelMap_zero {n : ℕ}
    (Φ : ℕ → Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    cesaroChannelMap Φ 0 A = Φ 0 A := by
  simp [cesaroChannelMap]

/-- `cesaroChannelMap` of the ideal iterates `fun s => (weightedLift S π)^[s]` equals
`cesaroLift S π t A`. -/
theorem cesaroChannelMap_weightedLift_eq_cesaroLift {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (t : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    cesaroChannelMap (fun s => (weightedLift S π)^[s]) t A = cesaroLift S π t A :=
  rfl

/-- At $t = 0$, `compiledCesaroChannel K 0 A` equals `A`. -/
@[simp] theorem compiledCesaroChannel_zero {n r : ℕ}
    (K : Fin (2 ^ r) → Matrix (Fin n) (Fin n) ℂ)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    compiledCesaroChannel K 0 A = A := by
  simp [compiledCesaroChannel]

/-- For the ideal step Kraus family `idealStepKraus S π P T` of a compiled target table `T`,
`compiledCesaroChannel` equals `cesaroLift S π t A` identically. -/
theorem compiledCesaroChannel_idealStepKraus_eq_cesaroLift {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ)
    (hC : ∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y)
    (hP : ∀ a x, (P a x : ℝ) = S.kernel a x)
    (k : ℕ) (T : RoundedTargets n) (hT : compileTargets n C P k = some T)
    (t : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    compiledCesaroChannel (idealStepKraus S π P T) t A = cesaroLift S π t A := by
  unfold compiledCesaroChannel cesaroLift
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  exact stepKrausChannel_idealStepKraus_iterate_eq_weightedLift_iterate S π C P hC hP k T hT s A

/-- Evaluating `compiledCesaroChannel` on the full-bank ideal sector Kraus family
`sharedBankStepKraus S π s r q hn_r (allStatesBankIdealMatrix s r q dirsOf)` yields
`compiledCesaroChannel (compiledStepKraus S π hn_r dirsOf) t A` identically. -/
theorem compiledCesaroChannel_sharedBankStepKraus_allStatesBankIdealMatrix_eq {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    {s r q : ℕ} (hs : s - 1 ≤ sharedReflectWorkCount r q)
    (hn_s : n ≤ 2 ^ s) (hn_r : n ≤ 2 ^ r)
    (dirsOf : Fin n → CheckedCompletion (2 ^ r))
    (hdirs : ∀ x : Fin n, ∀ d ∈ (dirsOf x).block.directions,
      (1 / 2 : ℚ) ≤ ∑ j : Fin (2 ^ r), (d.get j) ^ 2)
    (t : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    compiledCesaroChannel
        (sharedBankStepKraus S π s r q hn_r (allStatesBankIdealMatrix s r q dirsOf)) t A =
      compiledCesaroChannel (compiledStepKraus S π hn_r dirsOf) t A := by
  unfold compiledCesaroChannel
  congr 1
  apply Finset.sum_congr rfl
  intro m _
  exact stepKrausChannel_sharedBankStepKraus_allStatesBankIdealMatrix_iterate_eq
    S π hs hn_s hn_r dirsOf hdirs m A

/-- `compiledCesaroChannel K t` commutes with conjugate transpose (`†`). -/
theorem compiledCesaroChannel_conjTranspose {n r : ℕ}
    (K : Fin (2 ^ r) → Matrix (Fin n) (Fin n) ℂ)
    (t : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    (compiledCesaroChannel K t A).conjTranspose =
      compiledCesaroChannel K t A.conjTranspose := by
  unfold compiledCesaroChannel
  rw [Matrix.conjTranspose_smul]
  have hstar : star (((t + 1 : ℝ)⁻¹ : ℝ) : ℂ) = (((t + 1 : ℝ)⁻¹ : ℝ) : ℂ) := by simp
  rw [hstar]
  congr 1
  ext x y
  simp only [Matrix.conjTranspose_apply, Matrix.sum_apply, star_sum]
  apply Finset.sum_congr rfl
  intro s _
  have h := congr_fun (congr_fun (stepKrausChannel_iterate_conjTranspose K s A) x) y
  simpa only [Matrix.conjTranspose_apply] using h

/-- `compiledCesaroChannel K t` preserves Hermitian matrices for every $t \in \mathbb{N}$. -/
theorem compiledCesaroChannel_isHermitian {n r : ℕ}
    (K : Fin (2 ^ r) → Matrix (Fin n) (Fin n) ℂ)
    (t : ℕ) {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) :
    (compiledCesaroChannel K t A).IsHermitian := by
  rw [Matrix.IsHermitian, compiledCesaroChannel_conjTranspose, hA.eq]

/-- `compiledCesaroChannel (compiledStepKraus S π hn_r dirsOf) t` commutes with matrix transpose. -/
theorem compiledCesaroChannel_transpose {n r : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (hn_r : n ≤ 2 ^ r) (dirsOf : Fin n → CheckedCompletion (2 ^ r))
    (t : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    (compiledCesaroChannel (compiledStepKraus S π hn_r dirsOf) t A).transpose =
      compiledCesaroChannel (compiledStepKraus S π hn_r dirsOf) t A.transpose := by
  unfold compiledCesaroChannel
  rw [Matrix.transpose_smul]
  congr 1
  ext x y
  simp only [Matrix.transpose_apply, Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro s _
  have h := congr_fun (congr_fun
    (stepKrausChannel_compiledStepKraus_iterate_transpose S π hn_r dirsOf s A) x) y
  simpa only [Matrix.transpose_apply] using h

/-- `stepKrausChannel K` preserves matrix addition. -/
theorem stepKrausChannel_add {n r : ℕ}
    (K : Fin (2 ^ r) → Matrix (Fin n) (Fin n) ℂ)
    (A B : Matrix (Fin n) (Fin n) ℂ) :
    stepKrausChannel K (A + B) = stepKrausChannel K A + stepKrausChannel K B := by
  unfold stepKrausChannel
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.mul_add, Matrix.add_mul]

/-- `stepKrausChannel K` preserves complex scalar multiplication. -/
theorem stepKrausChannel_smul {n r : ℕ}
    (K : Fin (2 ^ r) → Matrix (Fin n) (Fin n) ℂ)
    (c : ℂ) (A : Matrix (Fin n) (Fin n) ℂ) :
    stepKrausChannel K (c • A) = c • stepKrausChannel K A := by
  unfold stepKrausChannel
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.mul_smul, Matrix.smul_mul]

/-- Action of `stepKrausChannel K` on the unnormalized Cesàro sum shifts indices by `1`. -/
theorem stepKrausChannel_sum_range_iterate {n r : ℕ}
    (K : Fin (2 ^ r) → Matrix (Fin n) (Fin n) ℂ)
    (t : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    stepKrausChannel K (∑ s ∈ Finset.range (t + 1), ((stepKrausChannel K)^[s]) A) =
      ∑ s ∈ Finset.range (t + 1), ((stepKrausChannel K)^[s + 1]) A := by
  induction t with
  | zero =>
    simp
  | succ t ih =>
    rw [Finset.sum_range_succ (fun s => ((stepKrausChannel K)^[s]) A) (t + 1),
      Finset.sum_range_succ (fun s => ((stepKrausChannel K)^[s + 1]) A) (t + 1),
      stepKrausChannel_add, ih,
      ← Function.iterate_succ_apply' (stepKrausChannel K) (t + 1) A]

/-- Exact telescoping identity for the unnormalized Kraus sum:
`(∑_{s=0}^t K^s(A)) - K(∑_{s=0}^t K^s(A)) = A - K^{t+1}(A)`. -/
theorem sum_range_iterate_sub_stepKrausChannel_sum {n r : ℕ}
    (K : Fin (2 ^ r) → Matrix (Fin n) (Fin n) ℂ)
    (t : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    (∑ s ∈ Finset.range (t + 1), ((stepKrausChannel K)^[s]) A) -
        stepKrausChannel K (∑ s ∈ Finset.range (t + 1), ((stepKrausChannel K)^[s]) A) =
      A - ((stepKrausChannel K)^[t + 1]) A := by
  induction t with
  | zero =>
    rw [stepKrausChannel_sum_range_iterate]
    simp
  | succ t ih =>
    rw [stepKrausChannel_sum_range_iterate] at ih ⊢
    rw [Finset.sum_range_succ (fun s => ((stepKrausChannel K)^[s]) A) (t + 1),
      Finset.sum_range_succ (fun s => ((stepKrausChannel K)^[s + 1]) A) (t + 1)]
    calc
      (∑ s ∈ Finset.range (t + 1), ((stepKrausChannel K)^[s]) A + ((stepKrausChannel K)^[t + 1]) A) -
          (∑ s ∈ Finset.range (t + 1), ((stepKrausChannel K)^[s + 1]) A + ((stepKrausChannel K)^[t + 1 + 1]) A) =
        ((∑ s ∈ Finset.range (t + 1), ((stepKrausChannel K)^[s]) A) -
          (∑ s ∈ Finset.range (t + 1), ((stepKrausChannel K)^[s + 1]) A)) +
        (((stepKrausChannel K)^[t + 1]) A - ((stepKrausChannel K)^[t + 1 + 1]) A) := by abel
      _ = (A - ((stepKrausChannel K)^[t + 1]) A) +
          (((stepKrausChannel K)^[t + 1]) A - ((stepKrausChannel K)^[t + 1 + 1]) A) := by rw [ih]
      _ = A - ((stepKrausChannel K)^[t + 1 + 1]) A := by abel

/-- Exact von Neumann ergodic telescoping identity for `compiledCesaroChannel K t A`:
`compiledCesaroChannel K t A - stepKrausChannel K (compiledCesaroChannel K t A) = (t + 1)⁻¹ • (A - (stepKrausChannel K)^[t + 1] A)`. -/
theorem compiledCesaroChannel_sub_stepKrausChannel_compiledCesaroChannel {n r : ℕ}
    (K : Fin (2 ^ r) → Matrix (Fin n) (Fin n) ℂ)
    (t : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    compiledCesaroChannel K t A -
        stepKrausChannel K (compiledCesaroChannel K t A) =
      (((t + 1 : ℝ)⁻¹ : ℝ) : ℂ) • (A - ((stepKrausChannel K)^[t + 1]) A) := by
  unfold compiledCesaroChannel
  rw [stepKrausChannel_smul, ← smul_sub, sum_range_iterate_sub_stepKrausChannel_sum]

/-! ## Part 2: Entrywise, Trace, and Diagonal KMS Approximation Bounds for Cesàro Channel Maps -/

/-- Exact diagonal KMS symmetry of the $t$-step Cesàro channel `cesaroLift S π t`
under `S.DetailedBalanced π.prob`. -/
theorem cesaroLift_diagonal_kms_symmetry_mul {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (hDB : S.DetailedBalanced π.prob) (t : ℕ) (a x : Fin n) :
    (π.prob x : ℂ) * cesaroLift S π t (Matrix.single x x (1 : ℂ)) a a =
      (π.prob a : ℂ) * cesaroLift S π t (Matrix.single a a (1 : ℂ)) x x := by
  unfold cesaroLift
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  have hsum :
      (π.prob x : ℂ) * ∑ s ∈ Finset.range (t + 1),
          ((weightedLift S π)^[s]) (Matrix.single x x (1 : ℂ)) a a =
        (π.prob a : ℂ) * ∑ s ∈ Finset.range (t + 1),
          ((weightedLift S π)^[s]) (Matrix.single a a (1 : ℂ)) x x := by
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    exact weightedLift_iter_diagonal_kms_symmetry_mul S π hDB s a x
  linear_combination (((t + 1 : ℝ)⁻¹ : ℝ) : ℂ) * hsum

/-- Exact `(x, y)` entry of `cesaroChannelMap Ψ t A - cesaroLift S π t A`. -/
theorem cesaroChannelMap_sub_cesaroLift_apply {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (Ψ : ℕ → Operator n → Operator n) (t : ℕ)
    (A : Operator n) (x y : Fin n) :
    (cesaroChannelMap Ψ t A - cesaroLift S π t A) x y =
      (((t + 1 : ℝ)⁻¹ : ℝ) : ℂ) *
        ∑ s ∈ Finset.range (t + 1), (Ψ s A - ((weightedLift S π)^[s]) A) x y := by
  simp only [cesaroChannelMap, cesaroLift, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.sum_apply, smul_eq_mul, ← mul_sub, ← Finset.sum_sub_distrib]

/-- Entrywise Cesàro approximation bound: if each step $s \in \{0, \dots, t\}$ satisfies
`‖(Ψ s A - ((weightedLift S π)^[s]) A) x y‖ ≤ δ_t`, then the $(t + 1)$-point Cesàro average
`cesaroChannelMap Ψ t A` approximates `cesaroLift S π t A` at entry `(x, y)` within the same
bound `δ_t` (with zero additional time-averaging amplification). -/
theorem cesaroChannelMap_entry_approx {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (Ψ : ℕ → Operator n → Operator n) (t : ℕ) (δ_t : ℝ)
    (A : Operator n) (x y : Fin n)
    (hstep : ∀ s ∈ Finset.range (t + 1),
      ‖(Ψ s A - ((weightedLift S π)^[s]) A) x y‖ ≤ δ_t) :
    ‖(cesaroChannelMap Ψ t A - cesaroLift S π t A) x y‖ ≤ δ_t := by
  rw [cesaroChannelMap_sub_cesaroLift_apply, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (t + 1 : ℝ)⁻¹)]
  have hsum :
      ‖∑ s ∈ Finset.range (t + 1), (Ψ s A - ((weightedLift S π)^[s]) A) x y‖ ≤
        ((t : ℝ) + 1) * δ_t := by
    calc
      ‖∑ s ∈ Finset.range (t + 1), (Ψ s A - ((weightedLift S π)^[s]) A) x y‖ ≤
          ∑ s ∈ Finset.range (t + 1), ‖(Ψ s A - ((weightedLift S π)^[s]) A) x y‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _s ∈ Finset.range (t + 1), δ_t := Finset.sum_le_sum hstep
      _ = ((t : ℝ) + 1) * δ_t := by
        simp [Finset.sum_const, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ (t + 1 : ℝ)⁻¹)
  have hne : (t : ℝ) + 1 ≠ 0 := by positivity
  rwa [← mul_assoc, inv_mul_cancel₀ hne, one_mul] at hmul

/-- Trace-preservation stability bound for `cesaroChannelMap Ψ t A`:
if every diagonal entry `(x, x)` at every step $s \in \{0, \dots, t\}$ has error at most `δ_t`,
then `‖Matrix.trace (cesaroChannelMap Ψ t A) - Matrix.trace A‖ ≤ (n : ℝ) * δ_t`. -/
theorem cesaroChannelMap_trace_approx {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (Ψ : ℕ → Operator n → Operator n) (t : ℕ) (δ_t : ℝ)
    (A : Operator n)
    (hdiag : ∀ (x : Fin n), ∀ s ∈ Finset.range (t + 1),
      ‖(Ψ s A - ((weightedLift S π)^[s]) A) x x‖ ≤ δ_t) :
    ‖Matrix.trace (cesaroChannelMap Ψ t A) - Matrix.trace A‖ ≤ (n : ℝ) * δ_t := by
  have htr :
      Matrix.trace (cesaroChannelMap Ψ t A) - Matrix.trace A =
        Matrix.trace (cesaroChannelMap Ψ t A - cesaroLift S π t A) := by
    rw [Matrix.trace_sub, cesaroLift_trace S π t A]
  rw [htr]
  unfold Matrix.trace
  calc
    ‖∑ x : Fin n, Matrix.diag (cesaroChannelMap Ψ t A - cesaroLift S π t A) x‖ ≤
        ∑ x : Fin n, ‖(cesaroChannelMap Ψ t A - cesaroLift S π t A) x x‖ :=
      norm_sum_le Finset.univ _
    _ ≤ ∑ _x : Fin n, δ_t :=
      Finset.sum_le_sum (fun x _ => cesaroChannelMap_entry_approx S π Ψ t δ_t A x x (hdiag x))
    _ = (n : ℝ) * δ_t := by
      simp [Finset.sum_const, nsmul_eq_mul]

/-- Approximate diagonal KMS symmetry for the Cesàro average `cesaroChannelMap Ψ t` under
`S.DetailedBalanced π.prob`:
if each step $s \in \{0, \dots, t\}$ approximates `(weightedLift S π)^[s]` on diagonal basis units
within `δ_t`, then the Cesàro diagonal KMS defect is at most
`(‖(π.prob x : ℂ)‖ + ‖(π.prob a : ℂ)‖) * δ_t`. -/
theorem cesaroChannelMap_diagonal_kms_approx {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (hDB : S.DetailedBalanced π.prob)
    (Ψ : ℕ → Operator n → Operator n) (t : ℕ) (δ_t : ℝ)
    (a x : Fin n)
    (hx : ∀ s ∈ Finset.range (t + 1),
      ‖(Ψ s (Matrix.single x x (1 : ℂ)) -
        ((weightedLift S π)^[s]) (Matrix.single x x (1 : ℂ))) a a‖ ≤ δ_t)
    (ha : ∀ s ∈ Finset.range (t + 1),
      ‖(Ψ s (Matrix.single a a (1 : ℂ)) -
        ((weightedLift S π)^[s]) (Matrix.single a a (1 : ℂ))) x x‖ ≤ δ_t) :
    ‖(π.prob x : ℂ) * cesaroChannelMap Ψ t (Matrix.single x x (1 : ℂ)) a a -
      (π.prob a : ℂ) * cesaroChannelMap Ψ t (Matrix.single a a (1 : ℂ)) x x‖ ≤
      (‖(π.prob x : ℂ)‖ + ‖(π.prob a : ℂ)‖) * δ_t := by
  have hkms := cesaroLift_diagonal_kms_symmetry_mul S π hDB t a x
  have hcx := cesaroChannelMap_entry_approx S π Ψ t δ_t (Matrix.single x x (1 : ℂ)) a a hx
  have hca := cesaroChannelMap_entry_approx S π Ψ t δ_t (Matrix.single a a (1 : ℂ)) x x ha
  have hsplit :
      (π.prob x : ℂ) * cesaroChannelMap Ψ t (Matrix.single x x (1 : ℂ)) a a -
        (π.prob a : ℂ) * cesaroChannelMap Ψ t (Matrix.single a a (1 : ℂ)) x x =
      (π.prob x : ℂ) *
          ((cesaroChannelMap Ψ t (Matrix.single x x (1 : ℂ)) -
            cesaroLift S π t (Matrix.single x x (1 : ℂ))) a a) -
        (π.prob a : ℂ) *
          ((cesaroChannelMap Ψ t (Matrix.single a a (1 : ℂ)) -
            cesaroLift S π t (Matrix.single a a (1 : ℂ))) x x) := by
    simp only [Matrix.sub_apply]
    linear_combination hkms
  rw [hsplit]
  have htri := norm_sub_le
    ((π.prob x : ℂ) *
      ((cesaroChannelMap Ψ t (Matrix.single x x (1 : ℂ)) -
        cesaroLift S π t (Matrix.single x x (1 : ℂ))) a a))
    ((π.prob a : ℂ) *
      ((cesaroChannelMap Ψ t (Matrix.single a a (1 : ℂ)) -
        cesaroLift S π t (Matrix.single a a (1 : ℂ))) x x))
  rw [norm_mul, norm_mul] at htri
  have h1 := mul_le_mul_of_nonneg_left hcx (norm_nonneg (π.prob x : ℂ))
  have h2 := mul_le_mul_of_nonneg_left hca (norm_nonneg (π.prob a : ℂ))
  linarith

/-- Logarithmic precision-schedule specialization (`trajectoryCompilationPrecision t B_M K ≤ k`)
for `cesaroChannelMap Ψ t`, bounding entrywise Cesàro error by `(1 / 2 : ℝ) ^ (K + 1)`,
trace error by `(n : ℝ) * (1 / 2 : ℝ) ^ (K + 1)` and `(n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ (K + 1)`,
and diagonal KMS defect by `(‖(π.prob x : ℂ)‖ + ‖(π.prob a : ℂ)‖) * (1 / 2 : ℝ) ^ (K + 1)`. -/
theorem cesaroChannelMap_precision_budget {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    {t B_M K k : ℕ}
    (hk : trajectoryCompilationPrecision t B_M K ≤ k)
    (Ψ : ℕ → Operator n → Operator n) (δ_t : ℝ)
    (hδ_t : δ_t ≤ (t : ℝ) * ((2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2)))) :
    (∀ (A : Operator n) (x y : Fin n),
      (∀ s ∈ Finset.range (t + 1),
        ‖(Ψ s A - ((weightedLift S π)^[s]) A) x y‖ ≤ δ_t) →
      ‖(cesaroChannelMap Ψ t A - cesaroLift S π t A) x y‖ ≤ (1 / 2 : ℝ) ^ (K + 1)) ∧
    (∀ (A : Operator n),
      (∀ (x : Fin n), ∀ s ∈ Finset.range (t + 1),
        ‖(Ψ s A - ((weightedLift S π)^[s]) A) x x‖ ≤ δ_t) →
      ‖Matrix.trace (cesaroChannelMap Ψ t A) - Matrix.trace A‖ ≤
        (n : ℝ) * (1 / 2 : ℝ) ^ (K + 1) ∧
      ‖Matrix.trace (cesaroChannelMap Ψ t A) - Matrix.trace A‖ ≤
        (n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ (K + 1)) ∧
    (S.DetailedBalanced π.prob →
      ∀ a x : Fin n,
        (∀ s ∈ Finset.range (t + 1),
          ‖(Ψ s (Matrix.single x x (1 : ℂ)) -
            ((weightedLift S π)^[s]) (Matrix.single x x (1 : ℂ))) a a‖ ≤ δ_t) →
        (∀ s ∈ Finset.range (t + 1),
          ‖(Ψ s (Matrix.single a a (1 : ℂ)) -
            ((weightedLift S π)^[s]) (Matrix.single a a (1 : ℂ))) x x‖ ≤ δ_t) →
        ‖(π.prob x : ℂ) * cesaroChannelMap Ψ t (Matrix.single x x (1 : ℂ)) a a -
          (π.prob a : ℂ) * cesaroChannelMap Ψ t (Matrix.single a a (1 : ℂ)) x x‖ ≤
          (‖(π.prob x : ℂ)‖ + ‖(π.prob a : ℂ)‖) * (1 / 2 : ℝ) ^ (K + 1)) := by
  have hbud : δ_t ≤ (1 / 2 : ℝ) ^ (K + 1) :=
    hδ_t.trans (trajectoryCompilationPrecision_step_error_budget t B_M K k hk)
  refine ⟨fun A x y hstep => (cesaroChannelMap_entry_approx S π Ψ t δ_t A x y hstep).trans hbud,
    fun A hdiag => ?_,
    fun hDB a x hx ha => ?_⟩
  · have htr1 :
        ‖Matrix.trace (cesaroChannelMap Ψ t A) - Matrix.trace A‖ ≤
          (n : ℝ) * (1 / 2 : ℝ) ^ (K + 1) :=
      (cesaroChannelMap_trace_approx S π Ψ t δ_t A hdiag).trans
        (mul_le_mul_of_nonneg_left hbud (Nat.cast_nonneg n))
    have hn_sq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      rw [sq]
      exact_mod_cast Nat.le_mul_self n
    have hpow : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (K + 1) := by positivity
    exact ⟨htr1, htr1.trans (mul_le_mul_of_nonneg_right hn_sq hpow)⟩
  · have hkms := cesaroChannelMap_diagonal_kms_approx S π hDB Ψ t δ_t a x hx ha
    have hnonneg : 0 ≤ ‖(π.prob x : ℂ)‖ + ‖(π.prob a : ℂ)‖ :=
      add_nonneg (norm_nonneg _) (norm_nonneg _)
    exact hkms.trans (mul_le_mul_of_nonneg_left hbud hnonneg)

/-! ## Part 3: Rational Coalescing Stationary-Projector Bridge & Master Synthesis -/

/-- Exact stationary-projector bridge for `coalescingRationalCoupling`:
if `S_coal.coupling` casts `coalescingRationalCoupling π_q` and `π_q` casts `π_coal.prob`,
then `weightedLift S_coal π_coal A` equals `stationaryProjector π_coal A`. -/
theorem stationaryProjector_of_coalescingRationalCast {n : ℕ}
    (S_coal : CouplingSource (Fin n)) (π_coal : StationaryLaw S_coal)
    (π_q : Fin n → ℚ)
    (hπ : ∀ x : Fin n, (π_q x : ℝ) = π_coal.prob x)
    (hC_coal : ∀ a b x y : Fin n,
      (coalescingRationalCoupling π_q a b x y : ℝ) = S_coal.coupling a b x y)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    weightedLift S_coal π_coal A = stationaryProjector π_coal A := by
  have hcoupl :
      S_coal.coupling =
        (coalescingSource π_coal.prob π_coal.positive π_coal.normalized).coupling := by
    ext a b x y
    rw [← hC_coal a b x y,
      coalescingRationalCoupling_cast π_coal.prob π_coal.positive π_coal.normalized π_q hπ a b x y]
  have hwl :
      weightedLift S_coal π_coal A =
        weightedLift (coalescingSource π_coal.prob π_coal.positive π_coal.normalized)
          (coalescingLaw π_coal.prob π_coal.positive π_coal.normalized) A := by
    ext x y
    simp only [weightedLift, sourceAmplitude, coalescingLaw, hcoupl]
  rw [hwl,
    weightedLift_coalescingSource_eq_stationaryProjector
      π_coal.prob π_coal.positive π_coal.normalized A]
  rfl

/-- Exact Cesàro evaluation for any coupling `S_coal` whose coupling casts
`coalescingRationalCoupling π_q`:
`cesaroLift S_coal π_coal t A = (t + 1)⁻¹ • (A + t • stationaryProjector π_coal A)`. -/
theorem cesaroLift_of_coalescingRationalCast {n : ℕ}
    (S_coal : CouplingSource (Fin n)) (π_coal : StationaryLaw S_coal)
    (π_q : Fin n → ℚ)
    (hπ : ∀ x : Fin n, (π_q x : ℝ) = π_coal.prob x)
    (hC_coal : ∀ a b x y : Fin n,
      (coalescingRationalCoupling π_q a b x y : ℝ) = S_coal.coupling a b x y)
    (t : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    cesaroLift S_coal π_coal t A =
      (((t + 1 : ℝ)⁻¹ : ℝ) : ℂ) • (A + (t : ℂ) • stationaryProjector π_coal A) := by
  have hwl :
      weightedLift S_coal π_coal =
        weightedLift (coalescingSource π_coal.prob π_coal.positive π_coal.normalized)
          (coalescingLaw π_coal.prob π_coal.positive π_coal.normalized) := by
    funext B
    rw [stationaryProjector_of_coalescingRationalCast S_coal π_coal π_q hπ hC_coal B,
      weightedLift_coalescingSource_eq_stationaryProjector
        π_coal.prob π_coal.positive π_coal.normalized B]
    rfl
  have hces :
      cesaroLift S_coal π_coal t A =
        cesaroLift (coalescingSource π_coal.prob π_coal.positive π_coal.normalized)
          (coalescingLaw π_coal.prob π_coal.positive π_coal.normalized) t A := by
    simp only [cesaroLift, hwl]
  rw [hces, cesaroLift_coalescingSource π_coal.prob π_coal.positive π_coal.normalized t A]
  rfl

/-- Flagship Wave 15A master synthesis for `refreshSource S π (α_q : ℝ) hα0 hα1` on the shared
physical register:
at `t := quantitativeMixingSteps N_ε B_c (K + 1)` under
`trajectoryCompilationPrecision t B_M K ≤ k`, unifies:
1. Rational and real detailed balance + complete positivity,
2. Zero quantum queries, legality, unitarity, and explicit gate bill for `allStatesCompiledBank`,
3. Cumulative sector-block and effective-coupling precision `≤ (1 / 2) ^ (K + 1)` + ideal and
   physical trajectory half-trace convergence `≤ (1 / 2) ^ (K + 1)` and `≤ (1 / 2) ^ K`,
4. Exact ideal Cesàro identification `compiledCesaroChannel K_ideal t A = cesaroLift S_ref π_ref t A`,
   conjugate-transpose and transpose equivariance of `compiledCesaroChannel K_comp t`, and exact
   von Neumann ergodic telescoping for `compiledCesaroChannel K_comp t`,
5. Superoperator decomposition `weightedLift S_ref π_ref = (1 - α_q) • weightedLift S π + α_q • stationaryProjector π`,
   idempotent stationary projection absorption, trace preservation, and von Neumann ergodic
   telescoping for `cesaroLift S_ref π_ref t`,
6. Precision-budgeted entrywise (`≤ (1 / 2) ^ (K + 1)`), trace (`≤ n ^ 2 * (1 / 2) ^ (K + 1)`),
   and diagonal KMS (`≤ (‖π_x‖ + ‖π_a‖) * (1 / 2) ^ (K + 1)`) approximations for `cesaroChannelMap Ψ t`,
7. Rational Poincaré inequality, `(1 - α_q) ^ (2 * t)` classical variance contraction, and exact
   geometric Cesàro contraction on `S`-fixed pure phase deviations. -/
theorem sharedRationalCesaroAndProjector_master_synthesis
    {R : Type*} [Fintype R] [DecidableEq R]
    {n D : ℕ} (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (hCP : CompletelyPositive (weightedMap S π))
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ)
    (π_q : Fin n → ℚ)
    (hC : ∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y)
    (hP : ∀ a x, (P a x : ℝ) = S.kernel a x)
    (hπ : ∀ x, (π_q x : ℝ) = π.prob x)
    (hDB_q : IsRationalDetailedBalanced P π_q)
    (α_q : ℚ) (hα0 : 0 ≤ (α_q : ℝ)) (hα1 : (α_q : ℝ) ≤ 1)
    {N_ε B_c B_M K k : ℕ}
    (hk : trajectoryCompilationPrecision (quantitativeMixingSteps N_ε B_c (K + 1)) B_M K ≤ k)
    (T : RoundedTargets n)
    (hT : compileTargets n (refreshRationalCoupling C π_q α_q)
      (refreshRationalKernel P π_q α_q) k = some T)
    (s q : ℕ) (hq : sharedFullBankSelectorBits n T.registerBits k ≤ q)
    (hs : s - 1 ≤ sharedReflectWorkCount T.registerBits q)
    (hn_s : n ≤ 2 ^ s)
    (checked : Fin n → CheckedCompletion (2 ^ T.registerBits))
    (hchk : ∀ x : Fin n, compileCheckedBlock T k x = some (checked x))
    (hN : (1 : ℝ) ≤ (N_ε : ℝ) * (α_q : ℝ))
    {C_dom : ℝ} (hC0 : 0 ≤ C_dom) (hCB : C_dom ≤ (2 : ℝ) ^ B_c)
    (hmass : ∀ x : Fin n, 1 ≤ C_dom * π.prob x)
    (A : Operator n) (hA : A.PosSemidef) (htr : Matrix.trace A = 1)
    (Enc : Operator n →ₗ[ℂ] Operator D)
    (hEnc : ∀ B : Operator n, Matrix.traceNorm (Enc B) = Matrix.traceNorm B)
    (Φ_step : Operator D →ₗ[ℂ] Operator D)
    (hcontract : ∀ X : Operator D, Matrix.traceNorm (Φ_step X) ≤ Matrix.traceNorm X)
    (δ_step : ℝ)
    (hlocal : ∀ m : ℕ,
      Matrix.traceNorm
          (Φ_step
              (Enc (((weightedLift (refreshSource S π (α_q : ℝ) hα0 hα1)
                (refreshLaw S π (α_q : ℝ) hα0 hα1))^[m]) A)) -
            Enc (((weightedLift (refreshSource S π (α_q : ℝ) hα0 hα1)
              (refreshLaw S π (α_q : ℝ) hα0 hα1))^[m + 1]) A)) / 2 ≤
        δ_step)
    (hδ_step : δ_step ≤ (2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2))) :
    let S_ref := refreshSource S π (α_q : ℝ) hα0 hα1
    let π_ref := refreshLaw S π (α_q : ℝ) hα0 hα1
    let r := T.registerBits
    let hn_r : n ≤ 2 ^ r :=
      (compileTargets_endpoint n (refreshRationalCoupling C π_q α_q)
        (refreshRationalKernel P π_q α_q) k T hT).2.2.2.2.1
    let w := allStatesBankWord s r q checked
    let U := allStatesBankIdealMatrix s r q checked
    let t := quantitativeMixingSteps N_ε B_c (K + 1)
    let K_comp := compiledStepKraus S_ref π_ref hn_r checked
    let K_ideal := idealStepKraus S_ref π_ref (refreshRationalKernel P π_q α_q) T
    (IsRationalDetailedBalanced (refreshRationalKernel P π_q α_q) π_q ∧
      S_ref.DetailedBalanced π.prob ∧
      CompletelyPositive (weightedMap S_ref π_ref)) ∧
    (finiteWordLegal (sharedWidth s r q) w = true ∧
      finiteCodeWordMatrix (sharedWidth s r q) w ∈
        Matrix.unitaryGroup (Reg (sharedWidth s r q)) ℂ ∧
      U ∈ Matrix.unitaryGroup (Reg (sharedWidth s r q)) ℂ ∧
      QueryCount (finiteCodeCircuit (sharedWidth s r q) w) = 0 ∧
      GateCount (finiteCodeCircuit (sharedWidth s r q) w) ≤
        n * (2 * (32 * s + 1) + 2 * n * sharedOuterReflectionMaxBill r q)) ∧
    ((∀ o' o : Fin (2 ^ s),
        (t : ℝ) *
          ((2 : ℝ) ^ B_M *
            ‖(sharedSectorBlock s r q o'.val o.val (finiteCodeWordMatrix (sharedWidth s r q) w) -
                sharedSectorBlock s r q o'.val o.val U) ⊗ₖ (1 : Matrix R R ℂ)‖) ≤
          (1 / 2 : ℝ) ^ (K + 1)) ∧
      (∀ a b x y : Fin n,
        (t : ℝ) *
          ((2 : ℝ) ^ B_M *
            |compiledStepCoupling S_ref hn_r checked a b x y - S_ref.coupling a b x y|) ≤
          (1 / 2 : ℝ) ^ (K + 1)) ∧
      (t : ℝ) * δ_step ≤ (1 / 2 : ℝ) ^ (K + 1) ∧
      Matrix.traceNorm (((weightedLift S_ref π_ref)^[t]) A - sourceTarget π) / 2 ≤
        (1 / 2 : ℝ) ^ (K + 1) ∧
      Matrix.traceNorm ((Φ_step^[t]) (Enc A) - Enc (sourceTarget π)) / 2 ≤
        (1 / 2 : ℝ) ^ K) ∧
    (compiledCesaroChannel K_ideal t A = cesaroLift S_ref π_ref t A ∧
      (∀ B : Operator n,
        (compiledCesaroChannel K_comp t B).conjTranspose =
          compiledCesaroChannel K_comp t B.conjTranspose ∧
        (compiledCesaroChannel K_comp t B).transpose =
          compiledCesaroChannel K_comp t B.transpose ∧
        compiledCesaroChannel K_comp t B -
            stepKrausChannel K_comp (compiledCesaroChannel K_comp t B) =
          (((t + 1 : ℝ)⁻¹ : ℝ) : ℂ) • (B - ((stepKrausChannel K_comp)^[t + 1]) B))) ∧
    (∀ B : Operator n,
      weightedLift S_ref π_ref B =
        ((1 - (α_q : ℝ) : ℝ) : ℂ) • weightedLift S π B +
          (α_q : ℂ) • stationaryProjector π B ∧
      stationaryProjector π_ref (cesaroLift S_ref π_ref t B) = stationaryProjector π_ref B ∧
      Matrix.trace (cesaroLift S_ref π_ref t B) = Matrix.trace B ∧
      cesaroLift S_ref π_ref t B - weightedLift S_ref π_ref (cesaroLift S_ref π_ref t B) =
        (((t + 1 : ℝ)⁻¹ : ℝ) : ℂ) • (B - ((weightedLift S_ref π_ref)^[t + 1]) B)) ∧
    (∀ (Ψ : ℕ → Operator n → Operator n) (δ_t : ℝ),
      δ_t ≤ (t : ℝ) * ((2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2))) →
      (∀ (B : Operator n) (x y : Fin n),
        (∀ m ∈ Finset.range (t + 1),
          ‖(Ψ m B - ((weightedLift S_ref π_ref)^[m]) B) x y‖ ≤ δ_t) →
        ‖(cesaroChannelMap Ψ t B - cesaroLift S_ref π_ref t B) x y‖ ≤
          (1 / 2 : ℝ) ^ (K + 1)) ∧
      (∀ B : Operator n,
        (∀ (x : Fin n), ∀ m ∈ Finset.range (t + 1),
          ‖(Ψ m B - ((weightedLift S_ref π_ref)^[m]) B) x x‖ ≤ δ_t) →
        ‖Matrix.trace (cesaroChannelMap Ψ t B) - Matrix.trace B‖ ≤
          (n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ (K + 1)) ∧
      (∀ a x : Fin n,
        (∀ m ∈ Finset.range (t + 1),
          ‖(Ψ m (Matrix.single x x (1 : ℂ)) -
            ((weightedLift S_ref π_ref)^[m]) (Matrix.single x x (1 : ℂ))) a a‖ ≤ δ_t) →
        (∀ m ∈ Finset.range (t + 1),
          ‖(Ψ m (Matrix.single a a (1 : ℂ)) -
            ((weightedLift S_ref π_ref)^[m]) (Matrix.single a a (1 : ℂ))) x x‖ ≤ δ_t) →
        ‖(π.prob x : ℂ) * cesaroChannelMap Ψ t (Matrix.single x x (1 : ℂ)) a a -
          (π.prob a : ℂ) * cesaroChannelMap Ψ t (Matrix.single a a (1 : ℂ)) x x‖ ≤
          (‖(π.prob x : ℂ)‖ + ‖(π.prob a : ℂ)‖) * (1 / 2 : ℝ) ^ (K + 1))) ∧
    ((∀ f : Fin n → ℝ,
        (α_q : ℝ) * stationaryVariance π.prob f ≤ dirichletForm S_ref π.prob f ∧
        stationaryVariance π.prob (iterKernelAct S_ref t f) ≤
          (1 - (α_q : ℝ)) ^ (2 * t) * stationaryVariance π.prob f) ∧
      (∀ z : Fin n → ℂ, UnitPhases z →
        weightedLift S π (phaseProjector π z) = phaseProjector π z →
        cesaroLift S_ref π_ref t (phaseProjector π z - sourceTarget π) =
          ((((t + 1 : ℝ)⁻¹ *
            ∑ m ∈ Finset.range (t + 1), (1 - (α_q : ℝ)) ^ m : ℝ)) : ℂ) •
            (phaseProjector π z - sourceTarget π))) := by
  dsimp only
  have h14 := sharedRationalRefreshPoincareAndKMS_master_synthesis (R := R)
    S π hCP C P π_q hC hP hπ hDB_q α_q hα0 hα1 hk T hT s q hq hs hn_s checked hchk
    hN hC0 hCB hmass A hA htr Enc hEnc Φ_step hcontract δ_step hlocal hδ_step
  dsimp only at h14
  rcases h14 with ⟨hDB_part, hcirc_part, ⟨herr_blk, hcoupl⟩,
    ⟨hstep_err, hideal_mix, hphys_mix⟩, _, hpoinc_part, _⟩
  refine ⟨hDB_part, hcirc_part,
    ⟨herr_blk, hcoupl, hstep_err, hideal_mix, hphys_mix⟩,
    ⟨compiledCesaroChannel_idealStepKraus_eq_cesaroLift
      (refreshSource S π (α_q : ℝ) hα0 hα1) (refreshLaw S π (α_q : ℝ) hα0 hα1)
      (refreshRationalCoupling C π_q α_q) (refreshRationalKernel P π_q α_q)
      (refreshRationalCoupling_cast S π C hC π_q hπ α_q hα0 hα1)
      (refreshRationalKernel_cast S π P hP π_q hπ α_q hα0 hα1)
      k T hT (quantitativeMixingSteps N_ε B_c (K + 1)) A,
     fun B =>
       ⟨compiledCesaroChannel_conjTranspose _ _ B,
        compiledCesaroChannel_transpose _ _ _ _ _ B,
        compiledCesaroChannel_sub_stepKrausChannel_compiledCesaroChannel _ _ B⟩⟩,
    fun B =>
      ⟨weightedLift_refreshSource_eq_stationaryProjector S π (α_q : ℝ) hα0 hα1 B,
       stationaryProjector_cesaroLift _ _ _ B,
       cesaroLift_trace _ _ _ B,
       cesaroLift_sub_weightedLift_cesaroLift _ _ _ B⟩,
    fun Ψ δ_t hδ_t =>
      let hbud := cesaroChannelMap_precision_budget
        (refreshSource S π (α_q : ℝ) hα0 hα1) (refreshLaw S π (α_q : ℝ) hα0 hα1)
        hk Ψ δ_t hδ_t
      ⟨hbud.1,
       fun B hdiag => (hbud.2.1 B hdiag).2,
       hbud.2.2 hDB_part.2.1⟩,
    ⟨fun f => ⟨(hpoinc_part f).2.1, (hpoinc_part f).2.2.1⟩,
     fun z hz hphase =>
       cesaroLift_refreshSource_phaseDeviation S π (α_q : ℝ) hα0 hα1 hz hphase
         (quantitativeMixingSteps N_ε B_c (K + 1))⟩⟩

/-- Concrete `Fin 3` instantiation of `sharedRationalCesaroAndProjector_master_synthesis`
for `refreshSwapRationalCoupling3 α_q` (`swapSource3`, `swapLaw3`, `B_c = 2`, `C_dom = 3 ≤ 2 ^ 2`):
combines exact $m$-step pair survival `if x = y then 0 else (1 - α_q) ^ m` with all 7 master
conclusions of `sharedRationalCesaroAndProjector_master_synthesis` at
`t := quantitativeMixingSteps N_ε 2 (K + 1)`. -/
theorem sharedRationalRefreshSwap3_cesaro_and_projector_synthesis
    {R : Type*} [Fintype R] [DecidableEq R]
    {D : ℕ} (α_q : ℚ) (hα0 : 0 ≤ (α_q : ℝ)) (hα1 : (α_q : ℝ) ≤ 1)
    {N_ε B_M K k : ℕ}
    (hk : trajectoryCompilationPrecision (quantitativeMixingSteps N_ε 2 (K + 1)) B_M K ≤ k)
    (T : RoundedTargets 3)
    (hT : compileTargets 3 (refreshSwapRationalCoupling3 α_q)
      (refreshSwapRationalKernel3 α_q) k = some T)
    (s q : ℕ) (hq : sharedFullBankSelectorBits 3 T.registerBits k ≤ q)
    (hs : s - 1 ≤ sharedReflectWorkCount T.registerBits q)
    (hn_s : 3 ≤ 2 ^ s)
    (checked : Fin 3 → CheckedCompletion (2 ^ T.registerBits))
    (hchk : ∀ x : Fin 3, compileCheckedBlock T k x = some (checked x))
    (hN : (1 : ℝ) ≤ (N_ε : ℝ) * (α_q : ℝ))
    (A : Operator 3) (hA : A.PosSemidef) (htr : Matrix.trace A = 1)
    (Enc : Operator 3 →ₗ[ℂ] Operator D)
    (hEnc : ∀ B : Operator 3, Matrix.traceNorm (Enc B) = Matrix.traceNorm B)
    (Φ_step : Operator D →ₗ[ℂ] Operator D)
    (hcontract : ∀ X : Operator D, Matrix.traceNorm (Φ_step X) ≤ Matrix.traceNorm X)
    (δ_step : ℝ)
    (hlocal : ∀ m : ℕ,
      Matrix.traceNorm
          (Φ_step
              (Enc (((weightedLift (refreshSource swapSource3 swapLaw3 (α_q : ℝ) hα0 hα1)
                (refreshLaw swapSource3 swapLaw3 (α_q : ℝ) hα0 hα1))^[m]) A)) -
            Enc (((weightedLift (refreshSource swapSource3 swapLaw3 (α_q : ℝ) hα0 hα1)
              (refreshLaw swapSource3 swapLaw3 (α_q : ℝ) hα0 hα1))^[m + 1]) A)) / 2 ≤
        δ_step)
    (hδ_step : δ_step ≤ (2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2))) :
    let S_ref := refreshSource swapSource3 swapLaw3 (α_q : ℝ) hα0 hα1
    let π_ref := refreshLaw swapSource3 swapLaw3 (α_q : ℝ) hα0 hα1
    let r := T.registerBits
    let hn_r : 3 ≤ 2 ^ r :=
      (compileTargets_endpoint 3 (refreshSwapRationalCoupling3 α_q)
        (refreshSwapRationalKernel3 α_q) k T hT).2.2.2.2.1
    let w := allStatesBankWord s r q checked
    let U := allStatesBankIdealMatrix s r q checked
    let t := quantitativeMixingSteps N_ε 2 (K + 1)
    let K_comp := compiledStepKraus S_ref π_ref hn_r checked
    let K_ideal := idealStepKraus S_ref π_ref (refreshSwapRationalKernel3 α_q) T
    (∀ (m : ℕ) (x y : Fin 3),
      SourcePair.survival S_ref m x y = if x = y then 0 else (1 - (α_q : ℝ)) ^ m) ∧
    (IsRationalDetailedBalanced (refreshSwapRationalKernel3 α_q) uniformRationalProb3 ∧
      S_ref.DetailedBalanced swapLaw3.prob ∧
      CompletelyPositive (weightedMap S_ref π_ref)) ∧
    (finiteWordLegal (sharedWidth s r q) w = true ∧
      finiteCodeWordMatrix (sharedWidth s r q) w ∈
        Matrix.unitaryGroup (Reg (sharedWidth s r q)) ℂ ∧
      U ∈ Matrix.unitaryGroup (Reg (sharedWidth s r q)) ℂ ∧
      QueryCount (finiteCodeCircuit (sharedWidth s r q) w) = 0 ∧
      GateCount (finiteCodeCircuit (sharedWidth s r q) w) ≤
        3 * (2 * (32 * s + 1) + 2 * 3 * sharedOuterReflectionMaxBill r q)) ∧
    ((∀ o' o : Fin (2 ^ s),
        (t : ℝ) *
          ((2 : ℝ) ^ B_M *
            ‖(sharedSectorBlock s r q o'.val o.val (finiteCodeWordMatrix (sharedWidth s r q) w) -
                sharedSectorBlock s r q o'.val o.val U) ⊗ₖ (1 : Matrix R R ℂ)‖) ≤
          (1 / 2 : ℝ) ^ (K + 1)) ∧
      (∀ a b x y : Fin 3,
        (t : ℝ) *
          ((2 : ℝ) ^ B_M *
            |compiledStepCoupling S_ref hn_r checked a b x y - S_ref.coupling a b x y|) ≤
          (1 / 2 : ℝ) ^ (K + 1)) ∧
      (t : ℝ) * δ_step ≤ (1 / 2 : ℝ) ^ (K + 1) ∧
      Matrix.traceNorm (((weightedLift S_ref π_ref)^[t]) A - sourceTarget swapLaw3) / 2 ≤
        (1 / 2 : ℝ) ^ (K + 1) ∧
      Matrix.traceNorm ((Φ_step^[t]) (Enc A) - Enc (sourceTarget swapLaw3)) / 2 ≤
        (1 / 2 : ℝ) ^ K) ∧
    (compiledCesaroChannel K_ideal t A = cesaroLift S_ref π_ref t A ∧
      (∀ B : Operator 3,
        (compiledCesaroChannel K_comp t B).conjTranspose =
          compiledCesaroChannel K_comp t B.conjTranspose ∧
        (compiledCesaroChannel K_comp t B).transpose =
          compiledCesaroChannel K_comp t B.transpose ∧
        compiledCesaroChannel K_comp t B -
            stepKrausChannel K_comp (compiledCesaroChannel K_comp t B) =
          (((t + 1 : ℝ)⁻¹ : ℝ) : ℂ) • (B - ((stepKrausChannel K_comp)^[t + 1]) B))) ∧
    (∀ B : Operator 3,
      weightedLift S_ref π_ref B =
        ((1 - (α_q : ℝ) : ℝ) : ℂ) • weightedLift swapSource3 swapLaw3 B +
          (α_q : ℂ) • stationaryProjector swapLaw3 B ∧
      stationaryProjector π_ref (cesaroLift S_ref π_ref t B) = stationaryProjector π_ref B ∧
      Matrix.trace (cesaroLift S_ref π_ref t B) = Matrix.trace B ∧
      cesaroLift S_ref π_ref t B - weightedLift S_ref π_ref (cesaroLift S_ref π_ref t B) =
        (((t + 1 : ℝ)⁻¹ : ℝ) : ℂ) • (B - ((weightedLift S_ref π_ref)^[t + 1]) B)) ∧
    (∀ (Ψ : ℕ → Operator 3 → Operator 3) (δ_t : ℝ),
      δ_t ≤ (t : ℝ) * ((2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2))) →
      (∀ (B : Operator 3) (x y : Fin 3),
        (∀ m ∈ Finset.range (t + 1),
          ‖(Ψ m B - ((weightedLift S_ref π_ref)^[m]) B) x y‖ ≤ δ_t) →
        ‖(cesaroChannelMap Ψ t B - cesaroLift S_ref π_ref t B) x y‖ ≤
          (1 / 2 : ℝ) ^ (K + 1)) ∧
      (∀ B : Operator 3,
        (∀ (x : Fin 3), ∀ m ∈ Finset.range (t + 1),
          ‖(Ψ m B - ((weightedLift S_ref π_ref)^[m]) B) x x‖ ≤ δ_t) →
        ‖Matrix.trace (cesaroChannelMap Ψ t B) - Matrix.trace B‖ ≤
          (3 : ℝ) ^ 2 * (1 / 2 : ℝ) ^ (K + 1)) ∧
      (∀ a x : Fin 3,
        (∀ m ∈ Finset.range (t + 1),
          ‖(Ψ m (Matrix.single x x (1 : ℂ)) -
            ((weightedLift S_ref π_ref)^[m]) (Matrix.single x x (1 : ℂ))) a a‖ ≤ δ_t) →
        (∀ m ∈ Finset.range (t + 1),
          ‖(Ψ m (Matrix.single a a (1 : ℂ)) -
            ((weightedLift S_ref π_ref)^[m]) (Matrix.single a a (1 : ℂ))) x x‖ ≤ δ_t) →
        ‖(swapLaw3.prob x : ℂ) * cesaroChannelMap Ψ t (Matrix.single x x (1 : ℂ)) a a -
          (swapLaw3.prob a : ℂ) * cesaroChannelMap Ψ t (Matrix.single a a (1 : ℂ)) x x‖ ≤
          (‖(swapLaw3.prob x : ℂ)‖ + ‖(swapLaw3.prob a : ℂ)‖) * (1 / 2 : ℝ) ^ (K + 1))) ∧
    ((∀ f : Fin 3 → ℝ,
        (α_q : ℝ) * stationaryVariance swapLaw3.prob f ≤ dirichletForm S_ref swapLaw3.prob f ∧
        stationaryVariance swapLaw3.prob (iterKernelAct S_ref t f) ≤
          (1 - (α_q : ℝ)) ^ (2 * t) * stationaryVariance swapLaw3.prob f) ∧
      (∀ z : Fin 3 → ℂ, UnitPhases z →
        weightedLift swapSource3 swapLaw3 (phaseProjector swapLaw3 z) = phaseProjector swapLaw3 z →
        cesaroLift S_ref π_ref t (phaseProjector swapLaw3 z - sourceTarget swapLaw3) =
          ((((t + 1 : ℝ)⁻¹ *
            ∑ m ∈ Finset.range (t + 1), (1 - (α_q : ℝ)) ^ m : ℝ)) : ℂ) •
            (phaseProjector swapLaw3 z - sourceTarget swapLaw3))) := by
  dsimp only
  have hmass : ∀ x : Fin 3, 1 ≤ (3 : ℝ) * swapLaw3.prob x := by
    intro x
    norm_num [swapLaw3]
  have hsyn := sharedRationalCesaroAndProjector_master_synthesis (R := R)
    swapSource3 swapLaw3 swapSource3_completelyPositive
    swapRationalCoupling3 swapRationalKernel3 uniformRationalProb3
    swapRationalCoupling3_cast swapRationalKernel3_cast uniformRationalProb3_cast
    isRationalDetailedBalanced_swapRationalKernel3
    α_q hα0 hα1 hk T hT s q hq hs hn_s checked hchk hN
    (C_dom := 3) (by norm_num) (by norm_num) hmass
    A hA htr Enc hEnc Φ_step hcontract δ_step hlocal hδ_step
  exact ⟨survival_refreshSource_eq_pow_of_no_coalescence
      swapSource3 swapLaw3 (α_q : ℝ) hα0 hα1 swapSource3_no_coalescence,
    hsyn⟩

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.SharedRationalChannel

export QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern
  (cesaroChannelMap
   compiledCesaroChannel
   compiledCesaroChannel_eq_cesaroChannelMap
   cesaroChannelMap_zero
   cesaroChannelMap_weightedLift_eq_cesaroLift
   compiledCesaroChannel_zero
   compiledCesaroChannel_idealStepKraus_eq_cesaroLift
   compiledCesaroChannel_sharedBankStepKraus_allStatesBankIdealMatrix_eq
   compiledCesaroChannel_conjTranspose
   compiledCesaroChannel_isHermitian
   compiledCesaroChannel_transpose
   stepKrausChannel_add
   stepKrausChannel_smul
   stepKrausChannel_sum_range_iterate
   sum_range_iterate_sub_stepKrausChannel_sum
   compiledCesaroChannel_sub_stepKrausChannel_compiledCesaroChannel
   cesaroLift_diagonal_kms_symmetry_mul
   cesaroChannelMap_sub_cesaroLift_apply
   cesaroChannelMap_entry_approx
   cesaroChannelMap_trace_approx
   cesaroChannelMap_diagonal_kms_approx
   cesaroChannelMap_precision_budget
   stationaryProjector_of_coalescingRationalCast
   cesaroLift_of_coalescingRationalCast
   sharedRationalCesaroAndProjector_master_synthesis
   sharedRationalRefreshSwap3_cesaro_and_projector_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.SharedRationalChannel

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General

export DyadicPattern
  (cesaroChannelMap
   compiledCesaroChannel
   compiledCesaroChannel_eq_cesaroChannelMap
   cesaroChannelMap_zero
   cesaroChannelMap_weightedLift_eq_cesaroLift
   compiledCesaroChannel_zero
   compiledCesaroChannel_idealStepKraus_eq_cesaroLift
   compiledCesaroChannel_sharedBankStepKraus_allStatesBankIdealMatrix_eq
   compiledCesaroChannel_conjTranspose
   compiledCesaroChannel_isHermitian
   compiledCesaroChannel_transpose
   stepKrausChannel_add
   stepKrausChannel_smul
   stepKrausChannel_sum_range_iterate
   sum_range_iterate_sub_stepKrausChannel_sum
   compiledCesaroChannel_sub_stepKrausChannel_compiledCesaroChannel
   cesaroLift_diagonal_kms_symmetry_mul
   cesaroChannelMap_sub_cesaroLift_apply
   cesaroChannelMap_entry_approx
   cesaroChannelMap_trace_approx
   cesaroChannelMap_diagonal_kms_approx
   cesaroChannelMap_precision_budget
   stationaryProjector_of_coalescingRationalCast
   cesaroLift_of_coalescingRationalCast
   sharedRationalCesaroAndProjector_master_synthesis
   sharedRationalRefreshSwap3_cesaro_and_projector_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization.General

namespace QuantumAlgorithmResearch.CouplingCPCharacterization

export QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern
  (cesaroChannelMap
   compiledCesaroChannel
   compiledCesaroChannel_eq_cesaroChannelMap
   cesaroChannelMap_zero
   cesaroChannelMap_weightedLift_eq_cesaroLift
   compiledCesaroChannel_zero
   compiledCesaroChannel_idealStepKraus_eq_cesaroLift
   compiledCesaroChannel_sharedBankStepKraus_allStatesBankIdealMatrix_eq
   compiledCesaroChannel_conjTranspose
   compiledCesaroChannel_isHermitian
   compiledCesaroChannel_transpose
   stepKrausChannel_add
   stepKrausChannel_smul
   stepKrausChannel_sum_range_iterate
   sum_range_iterate_sub_stepKrausChannel_sum
   compiledCesaroChannel_sub_stepKrausChannel_compiledCesaroChannel
   cesaroLift_diagonal_kms_symmetry_mul
   cesaroChannelMap_sub_cesaroLift_apply
   cesaroChannelMap_entry_approx
   cesaroChannelMap_trace_approx
   cesaroChannelMap_diagonal_kms_approx
   cesaroChannelMap_precision_budget
   stationaryProjector_of_coalescingRationalCast
   cesaroLift_of_coalescingRationalCast
   sharedRationalCesaroAndProjector_master_synthesis
   sharedRationalRefreshSwap3_cesaro_and_projector_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.RationalLDL

export QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern
  (cesaroChannelMap
   compiledCesaroChannel
   compiledCesaroChannel_eq_cesaroChannelMap
   cesaroChannelMap_zero
   cesaroChannelMap_weightedLift_eq_cesaroLift
   compiledCesaroChannel_zero
   compiledCesaroChannel_idealStepKraus_eq_cesaroLift
   compiledCesaroChannel_sharedBankStepKraus_allStatesBankIdealMatrix_eq
   compiledCesaroChannel_conjTranspose
   compiledCesaroChannel_isHermitian
   compiledCesaroChannel_transpose
   stepKrausChannel_add
   stepKrausChannel_smul
   stepKrausChannel_sum_range_iterate
   sum_range_iterate_sub_stepKrausChannel_sum
   compiledCesaroChannel_sub_stepKrausChannel_compiledCesaroChannel
   cesaroLift_diagonal_kms_symmetry_mul
   cesaroChannelMap_sub_cesaroLift_apply
   cesaroChannelMap_entry_approx
   cesaroChannelMap_trace_approx
   cesaroChannelMap_diagonal_kms_approx
   cesaroChannelMap_precision_budget
   stationaryProjector_of_coalescingRationalCast
   cesaroLift_of_coalescingRationalCast
   sharedRationalCesaroAndProjector_master_synthesis
   sharedRationalRefreshSwap3_cesaro_and_projector_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization.RationalLDL
