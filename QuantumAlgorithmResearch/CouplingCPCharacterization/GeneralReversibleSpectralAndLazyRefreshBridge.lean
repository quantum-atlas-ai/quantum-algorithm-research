import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralCesaroMixingAndProjectorSynthesis
import Qatlib.Foundations.PureStateMath.MixedState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdaptiveCP.BranchTrace

/-!
# Two-parameter lazy-refresh couplings, simultaneous aperiodicity and Doeblin minorization, sharpened Poincaré inequalities, and Cesàro phase contraction

This module introduces and analyzes the two-parameter **lazy-refresh coupling**
`lazyRefreshSource S π α_lazy α_ref hl0 hl1 hr0 hr1`, which combines a lazy holding
probability `α_lazy ∈ [0, 1]` on `identitySource Ω` with a Doeblin reset probability
`α_ref ∈ [0, 1]` on `coalescingSource`:
1. **Two-parameter lazy-refresh coupling (`lazyRefreshSource` & `lazyRefreshLaw`)**:
   - Defines `lazyRefreshSource` and `lazyRefreshLaw` preserving the stationary distribution
     `π.prob`, `sourceTarget π`, `diagonalTarget π`, and `stationaryProjector π`.
   - Establishes the exact one-copy transition kernel `lazyRefreshSource_kernel` and the
     simultaneous aperiodicity + uniform Doeblin diagonal lower bound
     `lazyRefreshSource_diag_ge : (1 - α_ref) * α_lazy + α_ref * π.prob x ≤ kernel x x`.
   - Proves complete positivity (`completelyPositive_lazyRefreshSource`), preservation of
     classical detailed balance (`detailedBalanced_lazyRefreshSource`), and the three-term
     superoperator decomposition `weightedLift_lazyRefreshSource`.
2. **Dirichlet-variance decomposition, sharpened Poincaré inequalities, and $L^2(\pi)$ contraction**:
   - Proves `dirichletForm_lazyRefreshSource : dirichletForm (lazyRefreshSource ...) π.prob f = (1 - α_ref) * (1 - α_lazy) * dirichletForm S π.prob f + α_ref * stationaryVariance π.prob f`.
   - Deduces both the unconditional Poincaré inequality `poincare_inequality_lazyRefreshSource`
     (with spectral gap `≥ α_ref`) and the sharpened Poincaré inequality
     `poincare_inequality_lazyRefreshSource_sharpened` (with spectral gap
     `≥ (1 - α_ref) * (1 - α_lazy) * γ + α_ref`), together with geometric $t$-step
     $L^2(\pi)$ variance contraction `stationaryVariance_iterKernelAct_lazyRefreshSource_le`.
3. **Survival decay, quantitative `(1 / 2)^K` step complexity, pure-phase Frobenius decay, and Cesàro contraction**:
   - Proves `survival_one_lazyRefreshSource_le` (`≤ 1 - α_ref`), `lazyRefreshSource_quantitative_step_complexity`,
     exact pure-phase trajectory scaling `iterated_weightedLift_lazyRefreshSource_phaseDeviation`,
     squared Frobenius decay `lazyRefreshSource_phase_iterate_frobenius_sq_re_of_sum_zero`,
     Cesàro phase contraction `cesaroLift_lazyRefreshSource_phaseDeviation`, and the master
     synthesis theorem `general_reversible_lazyRefresh_master_synthesis`.
-/

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General

set_option autoImplicit false

open Matrix
open scoped BigOperators ComplexOrder


variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-! ## 1. Two-parameter lazy-refresh coupling (`lazyRefreshSource` & `lazyRefreshLaw`) -/

/-- Two-parameter lazy-refresh coupling combining lazy holding weight `α_lazy ∈ [0, 1]`
and Doeblin coalescing reset weight `α_ref ∈ [0, 1]`. -/
noncomputable def lazyRefreshSource (S : RandomMappingSource Ω) (π : StationaryLaw S)
    (α_lazy α_ref : ℝ) (hl0 : 0 ≤ α_lazy) (hl1 : α_lazy ≤ 1)
    (hr0 : 0 ≤ α_ref) (hr1 : α_ref ≤ 1) : RandomMappingSource Ω :=
  refreshSource
    (lazySource S (1 - α_lazy) (sub_nonneg.mpr hl1) (sub_le_self 1 hl0))
    (lazyLaw S (1 - α_lazy) (sub_nonneg.mpr hl1) (sub_le_self 1 hl0) π)
    α_ref hr0 hr1

/-- Stationary law of `lazyRefreshSource S π α_lazy α_ref hl0 hl1 hr0 hr1` induced by `π`. -/
noncomputable def lazyRefreshLaw (S : RandomMappingSource Ω) (π : StationaryLaw S)
    (α_lazy α_ref : ℝ) (hl0 : 0 ≤ α_lazy) (hl1 : α_lazy ≤ 1)
    (hr0 : 0 ≤ α_ref) (hr1 : α_ref ≤ 1) :
    StationaryLaw (lazyRefreshSource S π α_lazy α_ref hl0 hl1 hr0 hr1) :=
  refreshLaw
    (lazySource S (1 - α_lazy) (sub_nonneg.mpr hl1) (sub_le_self 1 hl0))
    (lazyLaw S (1 - α_lazy) (sub_nonneg.mpr hl1) (sub_le_self 1 hl0) π)
    α_ref hr0 hr1

/-- `lazyRefreshLaw` preserves the stationary probability distribution `π.prob`. -/
@[simp] theorem lazyRefreshLaw_prob (S : CouplingSource Ω) (π : StationaryLaw S)
    (α_lazy α_ref : ℝ) (hl0 : 0 ≤ α_lazy) (hl1 : α_lazy ≤ 1)
    (hr0 : 0 ≤ α_ref) (hr1 : α_ref ≤ 1) :
    (lazyRefreshLaw S π α_lazy α_ref hl0 hl1 hr0 hr1).prob = π.prob := rfl

/-- `lazyRefreshLaw` preserves `sourceTarget π`. -/
@[simp] theorem lazyRefreshLaw_sourceTarget (S : CouplingSource Ω) (π : StationaryLaw S)
    (α_lazy α_ref : ℝ) (hl0 : 0 ≤ α_lazy) (hl1 : α_lazy ≤ 1)
    (hr0 : 0 ≤ α_ref) (hr1 : α_ref ≤ 1) :
    sourceTarget (lazyRefreshLaw S π α_lazy α_ref hl0 hl1 hr0 hr1) = sourceTarget π := rfl

/-- `lazyRefreshLaw` preserves `diagonalTarget π`. -/
@[simp] theorem lazyRefreshLaw_diagonalTarget (S : CouplingSource Ω) (π : StationaryLaw S)
    (α_lazy α_ref : ℝ) (hl0 : 0 ≤ α_lazy) (hl1 : α_lazy ≤ 1)
    (hr0 : 0 ≤ α_ref) (hr1 : α_ref ≤ 1) :
    diagonalTarget (lazyRefreshLaw S π α_lazy α_ref hl0 hl1 hr0 hr1) = diagonalTarget π := rfl

/-- `lazyRefreshLaw` preserves `stationaryProjector π`. -/
@[simp] theorem lazyRefreshLaw_stationaryProjector (S : CouplingSource Ω) (π : StationaryLaw S)
    (α_lazy α_ref : ℝ) (hl0 : 0 ≤ α_lazy) (hl1 : α_lazy ≤ 1)
    (hr0 : 0 ≤ α_ref) (hr1 : α_ref ≤ 1) (A : Matrix Ω Ω ℂ) :
    stationaryProjector (lazyRefreshLaw S π α_lazy α_ref hl0 hl1 hr0 hr1) A =
      stationaryProjector π A := rfl

/-- Exact one-copy transition kernel of `lazyRefreshSource`. -/
theorem lazyRefreshSource_kernel (S : CouplingSource Ω) (π : StationaryLaw S)
    (α_lazy α_ref : ℝ) (hl0 : 0 ≤ α_lazy) (hl1 : α_lazy ≤ 1)
    (hr0 : 0 ≤ α_ref) (hr1 : α_ref ≤ 1) (a x : Ω) :
    (lazyRefreshSource S π α_lazy α_ref hl0 hl1 hr0 hr1).kernel a x =
      (1 - α_ref) * (α_lazy * (if a = x then 1 else 0) + (1 - α_lazy) * S.kernel a x) +
        α_ref * π.prob a := by
  dsimp [lazyRefreshSource, refreshSource, lazySource, twoWaySource,
    identitySource, coalescingSource, lazyLaw, twoWayLaw, identityLaw]
  ring

/-- Simultaneous aperiodicity (holding probability) and Doeblin minorization lower bound
on the diagonal transition probabilities of `lazyRefreshSource`. -/
theorem lazyRefreshSource_diag_ge (S : CouplingSource Ω) (π : StationaryLaw S)
    (α_lazy α_ref : ℝ) (hl0 : 0 ≤ α_lazy) (hl1 : α_lazy ≤ 1)
    (hr0 : 0 ≤ α_ref) (hr1 : α_ref ≤ 1) (x : Ω) :
    (1 - α_ref) * α_lazy + α_ref * π.prob x ≤
      (lazyRefreshSource S π α_lazy α_ref hl0 hl1 hr0 hr1).kernel x x := by
  rw [lazyRefreshSource_kernel, if_pos rfl, mul_one]
  have hnonneg : 0 ≤ (1 - α_ref) * ((1 - α_lazy) * S.kernel x x) :=
    mul_nonneg (sub_nonneg.mpr hr1)
      (mul_nonneg (sub_nonneg.mpr hl1) (kernel_nonneg S x x))
  linarith

/-- Complete positivity of `weightedMap` is preserved under `lazyRefreshSource`. -/
theorem completelyPositive_lazyRefreshSource {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (α_lazy α_ref : ℝ) (hl0 : 0 ≤ α_lazy) (hl1 : α_lazy ≤ 1)
    (hr0 : 0 ≤ α_ref) (hr1 : α_ref ≤ 1)
    (hCP : CompletelyPositive (weightedMap S π)) :
    CompletelyPositive
      (weightedMap (lazyRefreshSource S π α_lazy α_ref hl0 hl1 hr0 hr1)
        (lazyRefreshLaw S π α_lazy α_ref hl0 hl1 hr0 hr1)) :=
  completelyPositive_refreshSource
    (lazySource S (1 - α_lazy) (sub_nonneg.mpr hl1) (sub_le_self 1 hl0))
    (lazyLaw S (1 - α_lazy) (sub_nonneg.mpr hl1) (sub_le_self 1 hl0) π)
    α_ref hr0 hr1
    (completelyPositive_lazySource S (1 - α_lazy) (sub_nonneg.mpr hl1) (sub_le_self 1 hl0) π hCP)

/-- Classical detailed balance `S.DetailedBalanced π.prob` is preserved under `lazyRefreshSource`. -/
theorem detailedBalanced_lazyRefreshSource (S : CouplingSource Ω) (π : StationaryLaw S)
    (α_lazy α_ref : ℝ) (hl0 : 0 ≤ α_lazy) (hl1 : α_lazy ≤ 1)
    (hr0 : 0 ≤ α_ref) (hr1 : α_ref ≤ 1)
    (hDB : S.DetailedBalanced π.prob) :
    (lazyRefreshSource S π α_lazy α_ref hl0 hl1 hr0 hr1).DetailedBalanced π.prob :=
  detailedBalanced_refreshSource
    (lazySource S (1 - α_lazy) (sub_nonneg.mpr hl1) (sub_le_self 1 hl0))
    (lazyLaw S (1 - α_lazy) (sub_nonneg.mpr hl1) (sub_le_self 1 hl0) π)
    α_ref hr0 hr1
    (detailedBalanced_lazySource (1 - α_lazy) (sub_nonneg.mpr hl1) (sub_le_self 1 hl0) hDB)

/-- Exact three-term superoperator decomposition of `weightedLift` for `lazyRefreshSource`. -/
theorem weightedLift_lazyRefreshSource (S : CouplingSource Ω) (π : StationaryLaw S)
    (α_lazy α_ref : ℝ) (hl0 : 0 ≤ α_lazy) (hl1 : α_lazy ≤ 1)
    (hr0 : 0 ≤ α_ref) (hr1 : α_ref ≤ 1) (A : Matrix Ω Ω ℂ) :
    weightedLift (lazyRefreshSource S π α_lazy α_ref hl0 hl1 hr0 hr1)
        (lazyRefreshLaw S π α_lazy α_ref hl0 hl1 hr0 hr1) A =
      ((1 - α_ref : ℝ) : ℂ) • ((α_lazy : ℂ) • A) +
        ((1 - α_ref : ℝ) : ℂ) • (((1 - α_lazy : ℝ) : ℂ) • weightedLift S π A) +
        (α_ref : ℂ) • stationaryProjector π A := by
  dsimp only [lazyRefreshSource, lazyRefreshLaw]
  rw [weightedLift_refreshSource_eq_stationaryProjector, weightedLift_lazySource]
  have h1 : ((1 - (1 - α_lazy) : ℝ) : ℂ) = (α_lazy : ℂ) := by
    congr 1
    ring
  rw [h1, smul_add]
  rfl

/-! ## 2. Dirichlet-variance decomposition, sharpened Poincaré inequalities, and $L^2(\pi)$ contraction -/

/-- Exact Dirichlet-variance decomposition for `lazyRefreshSource`:
`dirichletForm (lazyRefreshSource ...) π.prob f = (1 - α_ref) * (1 - α_lazy) * dirichletForm S π.prob f + α_ref * stationaryVariance π.prob f`. -/
theorem dirichletForm_lazyRefreshSource (S : CouplingSource Ω) (π : StationaryLaw S)
    (α_lazy α_ref : ℝ) (hl0 : 0 ≤ α_lazy) (hl1 : α_lazy ≤ 1)
    (hr0 : 0 ≤ α_ref) (hr1 : α_ref ≤ 1) (f : Ω → ℝ) :
    dirichletForm (lazyRefreshSource S π α_lazy α_ref hl0 hl1 hr0 hr1) π.prob f =
      (1 - α_ref) * (1 - α_lazy) * dirichletForm S π.prob f +
        α_ref * stationaryVariance π.prob f := by
  dsimp only [lazyRefreshSource]
  change dirichletForm
      (refreshSource
        (lazySource S (1 - α_lazy) (sub_nonneg.mpr hl1) (sub_le_self 1 hl0))
        (lazyLaw S (1 - α_lazy) (sub_nonneg.mpr hl1) (sub_le_self 1 hl0) π)
        α_ref hr0 hr1)
      (lazyLaw S (1 - α_lazy) (sub_nonneg.mpr hl1) (sub_le_self 1 hl0) π).prob f = _
  rw [dirichletForm_refreshSource]
  change (1 - α_ref) *
      dirichletForm (lazySource S (1 - α_lazy) (sub_nonneg.mpr hl1) (sub_le_self 1 hl0)) π.prob f +
    α_ref * stationaryVariance π.prob f = _
  rw [dirichletForm_lazySource]
  ring

/-- Unconditional Poincaré inequality for `lazyRefreshSource`:
`α_ref * stationaryVariance π.prob f ≤ dirichletForm (lazyRefreshSource ...) π.prob f`. -/
theorem poincare_inequality_lazyRefreshSource (S : CouplingSource Ω) (π : StationaryLaw S)
    (α_lazy α_ref : ℝ) (hl0 : 0 ≤ α_lazy) (hl1 : α_lazy ≤ 1)
    (hr0 : 0 ≤ α_ref) (hr1 : α_ref ≤ 1) (f : Ω → ℝ) :
    α_ref * stationaryVariance π.prob f ≤
      dirichletForm (lazyRefreshSource S π α_lazy α_ref hl0 hl1 hr0 hr1) π.prob f := by
  rw [dirichletForm_lazyRefreshSource]
  have hnonneg :
      0 ≤ (1 - α_ref) * (1 - α_lazy) * dirichletForm S π.prob f :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hr1) (sub_nonneg.mpr hl1))
      (dirichletForm_nonneg S (fun x => le_of_lt (π.positive x)) f)
  linarith

/-- Sharpened Poincaré inequality for `lazyRefreshSource`: if `S` satisfies a Poincaré
inequality with constant `γ`, then `lazyRefreshSource` satisfies a Poincaré inequality
with boosted constant `(1 - α_ref) * (1 - α_lazy) * γ + α_ref`. -/
theorem poincare_inequality_lazyRefreshSource_sharpened
    (S : CouplingSource Ω) (π : StationaryLaw S)
    (α_lazy α_ref : ℝ) (hl0 : 0 ≤ α_lazy) (hl1 : α_lazy ≤ 1)
    (hr0 : 0 ≤ α_ref) (hr1 : α_ref ≤ 1)
    {γ : ℝ} (hpoinc : ∀ g : Ω → ℝ, γ * stationaryVariance π.prob g ≤ dirichletForm S π.prob g)
    (f : Ω → ℝ) :
    ((1 - α_ref) * (1 - α_lazy) * γ + α_ref) * stationaryVariance π.prob f ≤
      dirichletForm (lazyRefreshSource S π α_lazy α_ref hl0 hl1 hr0 hr1) π.prob f := by
  rw [dirichletForm_lazyRefreshSource]
  have hcoeff : 0 ≤ (1 - α_ref) * (1 - α_lazy) :=
    mul_nonneg (sub_nonneg.mpr hr1) (sub_nonneg.mpr hl1)
  have hmul :
      ((1 - α_ref) * (1 - α_lazy)) * (γ * stationaryVariance π.prob f) ≤
        ((1 - α_ref) * (1 - α_lazy)) * dirichletForm S π.prob f :=
    mul_le_mul_of_nonneg_left (hpoinc f) hcoeff
  linarith

/-- Unconditional $t$-step geometric $L^2(\pi)$ variance contraction for `lazyRefreshSource`:
`stationaryVariance π.prob (iterKernelAct (lazyRefreshSource ...) t f) ≤ (1 - α_ref) ^ (2 * t) * stationaryVariance π.prob f`. -/
theorem stationaryVariance_iterKernelAct_lazyRefreshSource_le
    (S : CouplingSource Ω) (π : StationaryLaw S)
    (α_lazy α_ref : ℝ) (hl0 : 0 ≤ α_lazy) (hl1 : α_lazy ≤ 1)
    (hr0 : 0 ≤ α_ref) (hr1 : α_ref ≤ 1) (t : ℕ) (f : Ω → ℝ) :
    stationaryVariance π.prob
        (iterKernelAct (lazyRefreshSource S π α_lazy α_ref hl0 hl1 hr0 hr1) t f) ≤
      (1 - α_ref) ^ (2 * t) * stationaryVariance π.prob f :=
  stationaryVariance_iterKernelAct_refreshSource_le
    (lazySource S (1 - α_lazy) (sub_nonneg.mpr hl1) (sub_le_self 1 hl0))
    (lazyLaw S (1 - α_lazy) (sub_nonneg.mpr hl1) (sub_le_self 1 hl0) π)
    α_ref hr0 hr1 t f

/-! ## 3. Survival decay, quantitative step complexity, pure-phase Frobenius decay, and Cesàro contraction -/

/-- Unconditional 1-step Doeblin survival bound `≤ 1 - α_ref` for `lazyRefreshSource`. -/
theorem survival_one_lazyRefreshSource_le (S : CouplingSource Ω) (π : StationaryLaw S)
    (α_lazy α_ref : ℝ) (hl0 : 0 ≤ α_lazy) (hl1 : α_lazy ≤ 1)
    (hr0 : 0 ≤ α_ref) (hr1 : α_ref ≤ 1) (x y : Ω) :
    SourcePair.survival (lazyRefreshSource S π α_lazy α_ref hl0 hl1 hr0 hr1) 1 x y ≤
      1 - α_ref :=
  survival_one_refreshSource_le
    (lazySource S (1 - α_lazy) (sub_nonneg.mpr hl1) (sub_le_self 1 hl0))
    (lazyLaw S (1 - α_lazy) (sub_nonneg.mpr hl1) (sub_le_self 1 hl0) π)
    α_ref hr0 hr1 x y

/-- Unconditional $t$-step exponential survival bound `(1 - α_ref) ^ t` for `lazyRefreshSource`. -/
theorem survival_lazyRefreshSource_le_pow (S : CouplingSource Ω) (π : StationaryLaw S)
    (α_lazy α_ref : ℝ) (hl0 : 0 ≤ α_lazy) (hl1 : α_lazy ≤ 1)
    (hr0 : 0 ≤ α_ref) (hr1 : α_ref ≤ 1) (t : ℕ) (x y : Ω) :
    SourcePair.survival (lazyRefreshSource S π α_lazy α_ref hl0 hl1 hr0 hr1) t x y ≤
      if x = y then 0 else (1 - α_ref) ^ t :=
  survival_refreshSource_le_pow
    (lazySource S (1 - α_lazy) (sub_nonneg.mpr hl1) (sub_le_self 1 hl0))
    (lazyLaw S (1 - α_lazy) (sub_nonneg.mpr hl1) (sub_le_self 1 hl0) π)
    α_ref hr0 hr1 t x y

/-- Quantitative step complexity for `lazyRefreshSource`:
drives every initial density `A` within half trace distance `(1 / 2) ^ K` of `sourceTarget π`
in `quantitativeMixingSteps N_ε B_c K` steps whenever `1 ≤ N_ε * α_ref`. -/
theorem lazyRefreshSource_quantitative_step_complexity {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (hCP : CompletelyPositive (weightedMap S π))
    (α_lazy α_ref : ℝ) (hl0 : 0 ≤ α_lazy) (hl1 : α_lazy ≤ 1)
    (hr0 : 0 ≤ α_ref) (hr1 : α_ref ≤ 1)
    {C_dom : ℝ} {N_ε B_c : ℕ}
    (hN : (1 : ℝ) ≤ (N_ε : ℝ) * α_ref)
    (hC0 : 0 ≤ C_dom) (hCB : C_dom ≤ (2 : ℝ) ^ B_c)
    (hmass : ∀ x : Fin n, 1 ≤ C_dom * π.prob x) :
    let S_lr := lazyRefreshSource S π α_lazy α_ref hl0 hl1 hr0 hr1
    let π_lr := lazyRefreshLaw S π α_lazy α_ref hl0 hl1 hr0 hr1
    CompletelyPositive (weightedMap S_lr π_lr) ∧
    (∀ x y : Fin n, x ≠ y → SourcePair.survival S_lr 1 x y ≤ 1 - α_ref) ∧
    (∀ (K : ℕ) (A : Operator n), A.PosSemidef → Matrix.trace A = 1 →
      Matrix.traceNorm
          (((weightedLift S_lr π_lr)^[quantitativeMixingSteps N_ε B_c K]) A -
            sourceTarget π) / 2 ≤
        (1 / 2 : ℝ) ^ K ∧
      Matrix.traceNorm
          (((weightedLift S_lr π_lr)^[quantitativeMixingSteps N_ε B_c (K + 1)]) A -
            sourceTarget π) / 2 ≤
        (1 / 2 : ℝ) ^ (K + 1)) :=
  refreshSource_quantitative_step_complexity
    (lazySource S (1 - α_lazy) (sub_nonneg.mpr hl1) (sub_le_self 1 hl0))
    (lazyLaw S (1 - α_lazy) (sub_nonneg.mpr hl1) (sub_le_self 1 hl0) π)
    (completelyPositive_lazySource S (1 - α_lazy) (sub_nonneg.mpr hl1) (sub_le_self 1 hl0) π hCP)
    α_ref hr0 hr1 hN hC0 hCB hmass

/-- Any `S`-fixed operator `M` is also fixed by `lazySource S α hα0 hα1`. -/
theorem weightedLift_lazySource_of_fixed (S : CouplingSource Ω) (π : StationaryLaw S)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {M : Matrix Ω Ω ℂ} (hM : weightedLift S π M = M) :
    weightedLift (lazySource S α hα0 hα1) (lazyLaw S α hα0 hα1 π) M = M := by
  rw [weightedLift_lazySource, hM, ← add_smul]
  have h1 : ((1 - α : ℝ) : ℂ) + (α : ℂ) = 1 := by
    push_cast
    ring
  rw [h1, one_smul]

/-- One-step eigenrelation for any `S`-fixed `phaseProjector π z` under `lazyRefreshSource`:
scales `phaseProjector π z - sourceTarget π` by `(1 - α_ref)`. -/
theorem weightedLift_lazyRefreshSource_phaseDeviation
    (S : CouplingSource Ω) (π : StationaryLaw S)
    (α_lazy α_ref : ℝ) (hl0 : 0 ≤ α_lazy) (hl1 : α_lazy ≤ 1)
    (hr0 : 0 ≤ α_ref) (hr1 : α_ref ≤ 1)
    {z : Ω → ℂ} (hz : UnitPhases z)
    (hphase : weightedLift S π (phaseProjector π z) = phaseProjector π z) :
    weightedLift (lazyRefreshSource S π α_lazy α_ref hl0 hl1 hr0 hr1)
        (lazyRefreshLaw S π α_lazy α_ref hl0 hl1 hr0 hr1)
        (phaseProjector π z - sourceTarget π) =
      ((1 - α_ref : ℝ) : ℂ) • (phaseProjector π z - sourceTarget π) :=
  weightedLift_refreshSource_phaseDeviation
    (lazySource S (1 - α_lazy) (sub_nonneg.mpr hl1) (sub_le_self 1 hl0))
    (lazyLaw S (1 - α_lazy) (sub_nonneg.mpr hl1) (sub_le_self 1 hl0) π)
    α_ref hr0 hr1 hz
    (weightedLift_lazySource_of_fixed S π (1 - α_lazy)
      (sub_nonneg.mpr hl1) (sub_le_self 1 hl0) hphase)

/-- Exact `m`-step pure-phase deviation trajectory under `lazyRefreshSource`. -/
theorem iterated_weightedLift_lazyRefreshSource_phaseDeviation
    (S : CouplingSource Ω) (π : StationaryLaw S)
    (α_lazy α_ref : ℝ) (hl0 : 0 ≤ α_lazy) (hl1 : α_lazy ≤ 1)
    (hr0 : 0 ≤ α_ref) (hr1 : α_ref ≤ 1)
    {z : Ω → ℂ} (hz : UnitPhases z)
    (hphase : weightedLift S π (phaseProjector π z) = phaseProjector π z)
    (m : ℕ) :
    ((weightedLift (lazyRefreshSource S π α_lazy α_ref hl0 hl1 hr0 hr1)
        (lazyRefreshLaw S π α_lazy α_ref hl0 hl1 hr0 hr1))^[m])
        (phaseProjector π z) - sourceTarget π =
      (((1 - α_ref) ^ m : ℝ) : ℂ) • (phaseProjector π z - sourceTarget π) :=
  iterated_weightedLift_refreshSource_phaseDeviation
    (lazySource S (1 - α_lazy) (sub_nonneg.mpr hl1) (sub_le_self 1 hl0))
    (lazyLaw S (1 - α_lazy) (sub_nonneg.mpr hl1) (sub_le_self 1 hl0) π)
    α_ref hr0 hr1 hz
    (weightedLift_lazySource_of_fixed S π (1 - α_lazy)
      (sub_nonneg.mpr hl1) (sub_le_self 1 hl0) hphase) m

/-- Exact `m`-step squared Frobenius distance of an `S`-fixed `phaseProjector π z`
under `lazyRefreshSource`:
equals `2 * (1 - Complex.normSq (∑ x : Ω, (π.prob x : ℂ) * z x)) * (1 - α_ref) ^ (2 * m)`. -/
theorem lazyRefreshSource_phase_iterate_frobenius_sq_re
    (S : CouplingSource Ω) (π : StationaryLaw S)
    (α_lazy α_ref : ℝ) (hl0 : 0 ≤ α_lazy) (hl1 : α_lazy ≤ 1)
    (hr0 : 0 ≤ α_ref) (hr1 : α_ref ≤ 1)
    {z : Ω → ℂ} (hz : UnitPhases z)
    (hphase : weightedLift S π (phaseProjector π z) = phaseProjector π z)
    (m : ℕ) :
    let S_lr := lazyRefreshSource S π α_lazy α_ref hl0 hl1 hr0 hr1
    let π_lr := lazyRefreshLaw S π α_lazy α_ref hl0 hl1 hr0 hr1
    (Matrix.trace
      ((((weightedLift S_lr π_lr)^[m]) (phaseProjector π z) - sourceTarget π_lr).conjTranspose *
        (((weightedLift S_lr π_lr)^[m]) (phaseProjector π z) - sourceTarget π_lr))).re =
      2 * (1 - Complex.normSq (∑ x : Ω, (π.prob x : ℂ) * z x)) * (1 - α_ref) ^ (2 * m) :=
  refreshSource_phase_iterate_frobenius_sq_re
    (lazySource S (1 - α_lazy) (sub_nonneg.mpr hl1) (sub_le_self 1 hl0))
    (lazyLaw S (1 - α_lazy) (sub_nonneg.mpr hl1) (sub_le_self 1 hl0) π)
    α_ref hr0 hr1 hz
    (weightedLift_lazySource_of_fixed S π (1 - α_lazy)
      (sub_nonneg.mpr hl1) (sub_le_self 1 hl0) hphase) m

/-- Zero-mean specialization of `lazyRefreshSource_phase_iterate_frobenius_sq_re`:
equals `2 * (1 - α_ref) ^ (2 * m)`. -/
theorem lazyRefreshSource_phase_iterate_frobenius_sq_re_of_sum_zero
    (S : CouplingSource Ω) (π : StationaryLaw S)
    (α_lazy α_ref : ℝ) (hl0 : 0 ≤ α_lazy) (hl1 : α_lazy ≤ 1)
    (hr0 : 0 ≤ α_ref) (hr1 : α_ref ≤ 1)
    {z : Ω → ℂ} (hz : UnitPhases z)
    (hmean : ∑ x : Ω, (π.prob x : ℂ) * z x = 0)
    (hphase : weightedLift S π (phaseProjector π z) = phaseProjector π z)
    (m : ℕ) :
    let S_lr := lazyRefreshSource S π α_lazy α_ref hl0 hl1 hr0 hr1
    let π_lr := lazyRefreshLaw S π α_lazy α_ref hl0 hl1 hr0 hr1
    (Matrix.trace
      ((((weightedLift S_lr π_lr)^[m]) (phaseProjector π z) - sourceTarget π_lr).conjTranspose *
        (((weightedLift S_lr π_lr)^[m]) (phaseProjector π z) - sourceTarget π_lr))).re =
      2 * (1 - α_ref) ^ (2 * m) :=
  refreshSource_phase_iterate_frobenius_sq_re_of_sum_zero
    (lazySource S (1 - α_lazy) (sub_nonneg.mpr hl1) (sub_le_self 1 hl0))
    (lazyLaw S (1 - α_lazy) (sub_nonneg.mpr hl1) (sub_le_self 1 hl0) π)
    α_ref hr0 hr1 hz hmean
    (weightedLift_lazySource_of_fixed S π (1 - α_lazy)
      (sub_nonneg.mpr hl1) (sub_le_self 1 hl0) hphase) m

/-- Exact geometric-sum evaluation of `cesaroLift` on an `S`-fixed pure phase deviation
`phaseProjector π z - sourceTarget π` under `lazyRefreshSource`:
equals `((t + 1)⁻¹ * ∑_{s=0}^t (1 - α_ref)^s) • (phaseProjector π z - sourceTarget π)`. -/
theorem cesaroLift_lazyRefreshSource_phaseDeviation
    (S : CouplingSource Ω) (π : StationaryLaw S)
    (α_lazy α_ref : ℝ) (hl0 : 0 ≤ α_lazy) (hl1 : α_lazy ≤ 1)
    (hr0 : 0 ≤ α_ref) (hr1 : α_ref ≤ 1)
    {z : Ω → ℂ} (hz : UnitPhases z)
    (hphase : weightedLift S π (phaseProjector π z) = phaseProjector π z)
    (t : ℕ) :
    cesaroLift (lazyRefreshSource S π α_lazy α_ref hl0 hl1 hr0 hr1)
        (lazyRefreshLaw S π α_lazy α_ref hl0 hl1 hr0 hr1) t
        (phaseProjector π z - sourceTarget π) =
      ((((t + 1 : ℝ)⁻¹ * ∑ s ∈ Finset.range (t + 1), (1 - α_ref) ^ s : ℝ)) : ℂ) •
        (phaseProjector π z - sourceTarget π) :=
  cesaroLift_refreshSource_phaseDeviation
    (lazySource S (1 - α_lazy) (sub_nonneg.mpr hl1) (sub_le_self 1 hl0))
    (lazyLaw S (1 - α_lazy) (sub_nonneg.mpr hl1) (sub_le_self 1 hl0) π)
    α_ref hr0 hr1 hz
    (weightedLift_lazySource_of_fixed S π (1 - α_lazy)
      (sub_nonneg.mpr hl1) (sub_le_self 1 hl0) hphase) t

/-- Master synthesis theorem for `lazyRefreshSource`:
unifies simultaneous aperiodicity + Doeblin diagonal lower bounds, detailed-balance
preservation, three-term superoperator decomposition, Dirichlet-variance decomposition,
unconditional and sharpened Poincaré inequalities, $t$-step $L^2(\pi)$ variance contraction,
pure-phase Frobenius and Cesàro contraction, and quantitative `(1 / 2) ^ K` trace-distance
mixing on `Fin n`. -/
theorem general_reversible_lazyRefresh_master_synthesis {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (α_lazy α_ref : ℝ) (hl0 : 0 ≤ α_lazy) (hl1 : α_lazy ≤ 1)
    (hr0 : 0 ≤ α_ref) (hr1 : α_ref ≤ 1) :
    let S_lr := lazyRefreshSource S π α_lazy α_ref hl0 hl1 hr0 hr1
    let π_lr := lazyRefreshLaw S π α_lazy α_ref hl0 hl1 hr0 hr1
    (π_lr.prob = π.prob ∧
     ∀ x : Fin n, (1 - α_ref) * α_lazy + α_ref * π.prob x ≤ S_lr.kernel x x) ∧
    (S.DetailedBalanced π.prob → S_lr.DetailedBalanced π.prob) ∧
    (∀ A : Matrix (Fin n) (Fin n) ℂ,
      weightedLift S_lr π_lr A =
        ((1 - α_ref : ℝ) : ℂ) • ((α_lazy : ℂ) • A) +
          ((1 - α_ref : ℝ) : ℂ) • (((1 - α_lazy : ℝ) : ℂ) • weightedLift S π A) +
          (α_ref : ℂ) • stationaryProjector π A) ∧
    (∀ f : Fin n → ℝ,
      dirichletForm S_lr π.prob f =
        (1 - α_ref) * (1 - α_lazy) * dirichletForm S π.prob f +
          α_ref * stationaryVariance π.prob f ∧
      α_ref * stationaryVariance π.prob f ≤ dirichletForm S_lr π.prob f) ∧
    (∀ {γ : ℝ},
      (∀ g : Fin n → ℝ, γ * stationaryVariance π.prob g ≤ dirichletForm S π.prob g) →
      ∀ f : Fin n → ℝ,
        ((1 - α_ref) * (1 - α_lazy) * γ + α_ref) * stationaryVariance π.prob f ≤
          dirichletForm S_lr π.prob f) ∧
    (∀ (t : ℕ) (f : Fin n → ℝ),
      stationaryVariance π.prob (iterKernelAct S_lr t f) ≤
        (1 - α_ref) ^ (2 * t) * stationaryVariance π.prob f) ∧
    (∀ (z : Fin n → ℂ), UnitPhases z →
      weightedLift S π (phaseProjector π z) = phaseProjector π z →
      ∀ t : ℕ,
        cesaroLift S_lr π_lr t (phaseProjector π z - sourceTarget π) =
          ((((t + 1 : ℝ)⁻¹ * ∑ s ∈ Finset.range (t + 1), (1 - α_ref) ^ s : ℝ)) : ℂ) •
            (phaseProjector π z - sourceTarget π)) ∧
    (∀ (_hCP : CompletelyPositive (weightedMap S π))
       {C_dom : ℝ} {N_ε B_c : ℕ}
       (_hN : (1 : ℝ) ≤ (N_ε : ℝ) * α_ref)
       (_hC0 : 0 ≤ C_dom) (_hCB : C_dom ≤ (2 : ℝ) ^ B_c)
       (_hmass : ∀ x : Fin n, 1 ≤ C_dom * π.prob x) (K : ℕ),
       CompletelyPositive (weightedMap S_lr π_lr) ∧
       ∀ A : Operator n, A.PosSemidef → Matrix.trace A = 1 →
         Matrix.traceNorm
             (((weightedLift S_lr π_lr)^[quantitativeMixingSteps N_ε B_c K]) A -
               sourceTarget π) / 2 ≤
           (1 / 2 : ℝ) ^ K) := by
  dsimp only
  refine ⟨⟨rfl, fun x => lazyRefreshSource_diag_ge S π α_lazy α_ref hl0 hl1 hr0 hr1 x⟩,
    fun hDB => detailedBalanced_lazyRefreshSource S π α_lazy α_ref hl0 hl1 hr0 hr1 hDB,
    fun A => weightedLift_lazyRefreshSource S π α_lazy α_ref hl0 hl1 hr0 hr1 A,
    fun f => ⟨dirichletForm_lazyRefreshSource S π α_lazy α_ref hl0 hl1 hr0 hr1 f,
      poincare_inequality_lazyRefreshSource S π α_lazy α_ref hl0 hl1 hr0 hr1 f⟩,
    fun hpoinc f =>
      poincare_inequality_lazyRefreshSource_sharpened S π α_lazy α_ref hl0 hl1 hr0 hr1 hpoinc f,
    fun t f =>
      stationaryVariance_iterKernelAct_lazyRefreshSource_le S π α_lazy α_ref hl0 hl1 hr0 hr1 t f,
    fun _ hz hphase t =>
      cesaroLift_lazyRefreshSource_phaseDeviation S π α_lazy α_ref hl0 hl1 hr0 hr1 hz hphase t,
    fun hCP _ _ _ hN hC0 hCB hmass K => ?_⟩
  have hquant := lazyRefreshSource_quantitative_step_complexity
    S π hCP α_lazy α_ref hl0 hl1 hr0 hr1 hN hC0 hCB hmass
  exact ⟨hquant.1, fun A hA htr => (hquant.2.2 K A hA htr).1⟩

end QuantumAlgorithmResearch.CouplingCPCharacterization.General

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralReversibleSpectralAndLazyRefreshBridge

set_option autoImplicit false

export QuantumAlgorithmResearch.CouplingCPCharacterization.General
  (lazyRefreshSource
   lazyRefreshLaw
   lazyRefreshLaw_prob
   lazyRefreshLaw_sourceTarget
   lazyRefreshLaw_diagonalTarget
   lazyRefreshLaw_stationaryProjector
   lazyRefreshSource_kernel
   lazyRefreshSource_diag_ge
   completelyPositive_lazyRefreshSource
   detailedBalanced_lazyRefreshSource
   weightedLift_lazyRefreshSource
   dirichletForm_lazyRefreshSource
   poincare_inequality_lazyRefreshSource
   poincare_inequality_lazyRefreshSource_sharpened
   stationaryVariance_iterKernelAct_lazyRefreshSource_le
   survival_one_lazyRefreshSource_le
   survival_lazyRefreshSource_le_pow
   lazyRefreshSource_quantitative_step_complexity
   weightedLift_lazySource_of_fixed
   weightedLift_lazyRefreshSource_phaseDeviation
   iterated_weightedLift_lazyRefreshSource_phaseDeviation
   lazyRefreshSource_phase_iterate_frobenius_sq_re
   lazyRefreshSource_phase_iterate_frobenius_sq_re_of_sum_zero
   cesaroLift_lazyRefreshSource_phaseDeviation
   general_reversible_lazyRefresh_master_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralReversibleSpectralAndLazyRefreshBridge

namespace QuantumAlgorithmResearch.CouplingCPCharacterization

set_option autoImplicit false

export QuantumAlgorithmResearch.CouplingCPCharacterization.General
  (lazyRefreshSource
   lazyRefreshLaw
   lazyRefreshLaw_prob
   lazyRefreshLaw_sourceTarget
   lazyRefreshLaw_diagonalTarget
   lazyRefreshLaw_stationaryProjector
   lazyRefreshSource_kernel
   lazyRefreshSource_diag_ge
   completelyPositive_lazyRefreshSource
   detailedBalanced_lazyRefreshSource
   weightedLift_lazyRefreshSource
   dirichletForm_lazyRefreshSource
   poincare_inequality_lazyRefreshSource
   poincare_inequality_lazyRefreshSource_sharpened
   stationaryVariance_iterKernelAct_lazyRefreshSource_le
   survival_one_lazyRefreshSource_le
   survival_lazyRefreshSource_le_pow
   lazyRefreshSource_quantitative_step_complexity
   weightedLift_lazySource_of_fixed
   weightedLift_lazyRefreshSource_phaseDeviation
   iterated_weightedLift_lazyRefreshSource_phaseDeviation
   lazyRefreshSource_phase_iterate_frobenius_sq_re
   lazyRefreshSource_phase_iterate_frobenius_sq_re_of_sum_zero
   cesaroLift_lazyRefreshSource_phaseDeviation
   general_reversible_lazyRefresh_master_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization
