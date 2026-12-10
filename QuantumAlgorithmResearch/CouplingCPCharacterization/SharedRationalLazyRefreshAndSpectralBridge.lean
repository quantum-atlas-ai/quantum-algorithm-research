import QuantumAlgorithmResearch.CouplingCPCharacterization.SharedRationalCesaroAndProjectorSynthesis
import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralReversibleSpectralAndLazyRefreshBridge
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.AdaptiveCP.BranchTrace

/-! # Shared-register rational lazy-refresh couplings, sharpened Poincaré spectral gap, and compiled Cesàro synthesis

This module connects the two-parameter lazy-refresh coupling `lazyRefreshSource`, simultaneous
aperiodicity and Doeblin minorization, sharpened Poincaré inequalities, and Cesàro phase
contraction (`GeneralReversibleSpectralAndLazyRefreshBridge`) with the shared-register rational
LDL compilation pipeline and compiled Cesàro channels (`SharedRationalCesaroAndProjectorSynthesis`):

1. **Rational Two-Parameter Lazy-Refresh Coupling & Kernel Combinators**:
   - Defines `lazyRefreshRationalCoupling C π_q α_lazy α_ref` and
     `lazyRefreshRationalKernel P π_q α_lazy α_ref` on `Fin n`, together with their canonical
     3-state instantiations `lazyRefreshSwapRationalCoupling3` and `lazyRefreshSwapRationalKernel3`.
   - Proves the exact real-cast bridges (`lazyRefreshRationalCoupling_cast`,
     `lazyRefreshRationalKernel_cast`, `lazyRefreshSwapRationalCoupling3_cast`,
     `lazyRefreshSwapRationalKernel3_cast`) to `lazyRefreshSource`, and proves preservation of
     rational detailed balance (`isRationalDetailedBalanced_lazyRefreshRationalKernel`,
     `isRationalDetailedBalanced_lazyRefreshSwapRationalKernel3`).
2. **Spectral Gap, Variance Contraction, Phase Frobenius Decay & Cesàro Scaling of Rational Lazy-Refresh Sources**:
   - Proves `dirichletForm_of_lazyRefreshRationalCast`,
     `poincare_inequality_of_lazyRefreshRationalCast` (unconditional gap `α_ref_q`),
     `poincare_inequality_of_lazyRefreshRationalCast_sharpened` (boosted gap
     `α_ref_q + (1 - α_ref_q) * (1 - α_lazy_q) * γ`), and
     `stationaryVariance_iterKernelAct_of_lazyRefreshRationalCast`.
   - Proves `lazyRefreshRationalCast_phase_iterate_frobenius_sq_re_of_sum_zero` and
     `cesaroLift_lazyRefreshRationalCast_phaseDeviation`.
3. **Master Shared-Register Lazy-Refresh Trajectory, Poincaré & Cesàro Synthesis & Canonical `Fin 3` Specialization**:
   - Proves `sharedRationalLazyRefresh_master_synthesis` and its concrete `Fin 3` instantiation
     `sharedRationalLazyRefreshSwap3_master_synthesis`.
-/

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern

set_option autoImplicit false
set_option maxHeartbeats 3000000


open QuantumAlgorithmResearch.CouplingCPCharacterization
open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.SharedRationalChannel
open QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralSpectralContractionAndVarianceBridge
open QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralCesaroMixingAndProjectorSynthesis
open QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralReversibleSpectralAndLazyRefreshBridge
open QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
open QuantumAlgorithmResearch.CouplingCPCharacterization.RationalLDL
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator Kronecker ComplexOrder

/-! ## Part 1: Rational Two-Parameter Lazy-Refresh Coupling & Kernel Combinators -/

/-- Rational two-parameter lazy-refresh coupling table on `Fin n` with lazy holding weight
`α_lazy : ℚ` and Doeblin coalescing reset weight `α_ref : ℚ`. -/
def lazyRefreshRationalCoupling {n : ℕ}
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (π_q : Fin n → ℚ)
    (α_lazy α_ref : ℚ) : Fin n → Fin n → Fin n → Fin n → ℚ :=
  refreshRationalCoupling (lazyRationalCoupling C (1 - α_lazy)) π_q α_ref

/-- Rational two-parameter lazy-refresh one-copy kernel table on `Fin n` with lazy holding weight
`α_lazy : ℚ` and Doeblin coalescing reset weight `α_ref : ℚ`. -/
def lazyRefreshRationalKernel {n : ℕ}
    (P : Fin n → Fin n → ℚ) (π_q : Fin n → ℚ)
    (α_lazy α_ref : ℚ) : Fin n → Fin n → ℚ :=
  refreshRationalKernel (lazyRationalKernel P (1 - α_lazy)) π_q α_ref

/-- Real-cast bridge from `lazyRefreshRationalCoupling` to `lazyRefreshSource`. -/
@[simp] theorem lazyRefreshRationalCoupling_cast {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (C : Fin n → Fin n → Fin n → Fin n → ℚ)
    (hC : ∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y)
    (π_q : Fin n → ℚ) (hπ : ∀ x, (π_q x : ℝ) = π.prob x)
    (α_lazy_q α_ref_q : ℚ)
    (hl0 : 0 ≤ (α_lazy_q : ℝ)) (hl1 : (α_lazy_q : ℝ) ≤ 1)
    (hr0 : 0 ≤ (α_ref_q : ℝ)) (hr1 : (α_ref_q : ℝ) ≤ 1)
    (a b x y : Fin n) :
    (lazyRefreshRationalCoupling C π_q α_lazy_q α_ref_q a b x y : ℝ) =
      (lazyRefreshSource S π (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1).coupling a b x y := by
  dsimp [lazyRefreshRationalCoupling, refreshRationalCoupling, lazyRationalCoupling,
    twoWayRationalCoupling, identityRationalCoupling, coalescingRationalCoupling,
    lazyRefreshSource, refreshSource, lazySource, twoWaySource, identitySource,
    coalescingSource, lazyLaw, twoWayLaw, identityLaw]
  split_ifs <;> push_cast <;> simp only [hC, hπ, sub_sub_cancel]

/-- Real-cast bridge from `lazyRefreshRationalKernel` to `lazyRefreshSource`. -/
@[simp] theorem lazyRefreshRationalKernel_cast {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (P : Fin n → Fin n → ℚ)
    (hP : ∀ a x, (P a x : ℝ) = S.kernel a x)
    (π_q : Fin n → ℚ) (hπ : ∀ x, (π_q x : ℝ) = π.prob x)
    (α_lazy_q α_ref_q : ℚ)
    (hl0 : 0 ≤ (α_lazy_q : ℝ)) (hl1 : (α_lazy_q : ℝ) ≤ 1)
    (hr0 : 0 ≤ (α_ref_q : ℝ)) (hr1 : (α_ref_q : ℝ) ≤ 1)
    (a x : Fin n) :
    (lazyRefreshRationalKernel P π_q α_lazy_q α_ref_q a x : ℝ) =
      (lazyRefreshSource S π (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1).kernel a x := by
  by_cases hax : a = x <;>
    simp [lazyRefreshRationalKernel, refreshRationalKernel, lazyRationalKernel,
      twoWayRationalKernel, identityRationalKernel, coalescingRationalKernel,
      lazyRefreshSource_kernel, hax, hP, hπ]

/-- `lazyRefreshRationalKernel` preserves `IsRationalDetailedBalanced`. -/
theorem isRationalDetailedBalanced_lazyRefreshRationalKernel {n : ℕ}
    {P : Fin n → Fin n → ℚ} {π_q : Fin n → ℚ}
    (α_lazy_q α_ref_q : ℚ)
    (hDB : IsRationalDetailedBalanced P π_q) :
    IsRationalDetailedBalanced (lazyRefreshRationalKernel P π_q α_lazy_q α_ref_q) π_q :=
  isRationalDetailedBalanced_refreshRationalKernel α_ref_q
    (isRationalDetailedBalanced_lazyRationalKernel (1 - α_lazy_q) hDB)

/-- Canonical `Fin 3` rational coupling table for `lazyRefreshSource swapSource3 swapLaw3`. -/
def lazyRefreshSwapRationalCoupling3 (α_lazy α_ref : ℚ) :
    Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℚ :=
  lazyRefreshRationalCoupling swapRationalCoupling3 uniformRationalProb3 α_lazy α_ref

/-- Canonical `Fin 3` rational kernel table for `lazyRefreshSource swapSource3 swapLaw3`. -/
def lazyRefreshSwapRationalKernel3 (α_lazy α_ref : ℚ) :
    Fin 3 → Fin 3 → ℚ :=
  lazyRefreshRationalKernel swapRationalKernel3 uniformRationalProb3 α_lazy α_ref

/-- Real-cast bridge from `lazyRefreshSwapRationalCoupling3` to `lazyRefreshSource swapSource3 swapLaw3`. -/
@[simp] theorem lazyRefreshSwapRationalCoupling3_cast
    (α_lazy_q α_ref_q : ℚ)
    (hl0 : 0 ≤ (α_lazy_q : ℝ)) (hl1 : (α_lazy_q : ℝ) ≤ 1)
    (hr0 : 0 ≤ (α_ref_q : ℝ)) (hr1 : (α_ref_q : ℝ) ≤ 1)
    (a b x y : Fin 3) :
    (lazyRefreshSwapRationalCoupling3 α_lazy_q α_ref_q a b x y : ℝ) =
      (lazyRefreshSource swapSource3 swapLaw3 (α_lazy_q : ℝ) (α_ref_q : ℝ)
        hl0 hl1 hr0 hr1).coupling a b x y :=
  lazyRefreshRationalCoupling_cast swapSource3 swapLaw3
    swapRationalCoupling3 swapRationalCoupling3_cast
    uniformRationalProb3 uniformRationalProb3_cast
    α_lazy_q α_ref_q hl0 hl1 hr0 hr1 a b x y

/-- Real-cast bridge from `lazyRefreshSwapRationalKernel3` to `lazyRefreshSource swapSource3 swapLaw3`. -/
@[simp] theorem lazyRefreshSwapRationalKernel3_cast
    (α_lazy_q α_ref_q : ℚ)
    (hl0 : 0 ≤ (α_lazy_q : ℝ)) (hl1 : (α_lazy_q : ℝ) ≤ 1)
    (hr0 : 0 ≤ (α_ref_q : ℝ)) (hr1 : (α_ref_q : ℝ) ≤ 1)
    (a x : Fin 3) :
    (lazyRefreshSwapRationalKernel3 α_lazy_q α_ref_q a x : ℝ) =
      (lazyRefreshSource swapSource3 swapLaw3 (α_lazy_q : ℝ) (α_ref_q : ℝ)
        hl0 hl1 hr0 hr1).kernel a x :=
  lazyRefreshRationalKernel_cast swapSource3 swapLaw3
    swapRationalKernel3 swapRationalKernel3_cast
    uniformRationalProb3 uniformRationalProb3_cast
    α_lazy_q α_ref_q hl0 hl1 hr0 hr1 a x

/-- `lazyRefreshSwapRationalKernel3 α_lazy_q α_ref_q` satisfies `IsRationalDetailedBalanced`
with respect to `uniformRationalProb3`. -/
theorem isRationalDetailedBalanced_lazyRefreshSwapRationalKernel3
    (α_lazy_q α_ref_q : ℚ) :
    IsRationalDetailedBalanced
      (lazyRefreshSwapRationalKernel3 α_lazy_q α_ref_q) uniformRationalProb3 :=
  isRationalDetailedBalanced_lazyRefreshRationalKernel α_lazy_q α_ref_q
    isRationalDetailedBalanced_swapRationalKernel3

/-! ## Part 2: Spectral Gap, Variance Contraction, Phase Frobenius Decay & Cesàro Scaling -/

/-- Exact Dirichlet-form decomposition for any coupling `S_lr` whose one-copy kernel casts
`lazyRefreshRationalKernel P π_q α_lazy_q α_ref_q`. -/
theorem dirichletForm_of_lazyRefreshRationalCast {n : ℕ}
    (S S_lr : CouplingSource (Fin n)) (π : StationaryLaw S)
    (P : Fin n → Fin n → ℚ) (π_q : Fin n → ℚ)
    (hP : ∀ a x : Fin n, (P a x : ℝ) = S.kernel a x)
    (hπ : ∀ x : Fin n, (π_q x : ℝ) = π.prob x)
    (α_lazy_q α_ref_q : ℚ)
    (hl0 : 0 ≤ (α_lazy_q : ℝ)) (hl1 : (α_lazy_q : ℝ) ≤ 1)
    (hr0 : 0 ≤ (α_ref_q : ℝ)) (hr1 : (α_ref_q : ℝ) ≤ 1)
    (hP_lr : ∀ a x : Fin n,
      (lazyRefreshRationalKernel P π_q α_lazy_q α_ref_q a x : ℝ) = S_lr.kernel a x)
    (f : Fin n → ℝ) :
    dirichletForm S_lr π.prob f =
      (1 - (α_ref_q : ℝ)) * (1 - (α_lazy_q : ℝ)) * dirichletForm S π.prob f +
        (α_ref_q : ℝ) * stationaryVariance π.prob f := by
  have hker :
      S_lr.kernel =
        (lazyRefreshSource S π (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1).kernel := by
    ext a x
    rw [← hP_lr a x,
      lazyRefreshRationalKernel_cast S π P hP π_q hπ α_lazy_q α_ref_q hl0 hl1 hr0 hr1 a x]
  have hdir :
      dirichletForm S_lr π.prob f =
        dirichletForm
          (lazyRefreshSource S π (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1) π.prob f := by
    simp only [dirichletForm, hker]
  rw [hdir]
  exact dirichletForm_lazyRefreshSource S π (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1 f

/-- Unconditional Poincaré inequality with gap `(α_ref_q : ℝ)` for any coupling `S_lr` whose
one-copy kernel casts `lazyRefreshRationalKernel P π_q α_lazy_q α_ref_q`. -/
theorem poincare_inequality_of_lazyRefreshRationalCast {n : ℕ}
    (S S_lr : CouplingSource (Fin n)) (π : StationaryLaw S)
    (P : Fin n → Fin n → ℚ) (π_q : Fin n → ℚ)
    (hP : ∀ a x : Fin n, (P a x : ℝ) = S.kernel a x)
    (hπ : ∀ x : Fin n, (π_q x : ℝ) = π.prob x)
    (α_lazy_q α_ref_q : ℚ)
    (hl0 : 0 ≤ (α_lazy_q : ℝ)) (hl1 : (α_lazy_q : ℝ) ≤ 1)
    (hr0 : 0 ≤ (α_ref_q : ℝ)) (hr1 : (α_ref_q : ℝ) ≤ 1)
    (hP_lr : ∀ a x : Fin n,
      (lazyRefreshRationalKernel P π_q α_lazy_q α_ref_q a x : ℝ) = S_lr.kernel a x)
    (f : Fin n → ℝ) :
    (α_ref_q : ℝ) * stationaryVariance π.prob f ≤ dirichletForm S_lr π.prob f := by
  rw [dirichletForm_of_lazyRefreshRationalCast
    S S_lr π P π_q hP hπ α_lazy_q α_ref_q hl0 hl1 hr0 hr1 hP_lr f]
  have hnonneg :
      0 ≤ (1 - (α_ref_q : ℝ)) * (1 - (α_lazy_q : ℝ)) * dirichletForm S π.prob f :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hr1) (sub_nonneg.mpr hl1))
      (dirichletForm_nonneg S (fun x => le_of_lt (π.positive x)) f)
  linarith

/-- Sharpened Poincaré inequality for any coupling `S_lr` whose one-copy kernel casts
`lazyRefreshRationalKernel P π_q α_lazy_q α_ref_q`: if `S` has Poincaré constant `γ`, then
`S_lr` has Poincaré constant `(α_ref_q : ℝ) + (1 - (α_ref_q : ℝ)) * (1 - (α_lazy_q : ℝ)) * γ`. -/
theorem poincare_inequality_of_lazyRefreshRationalCast_sharpened {n : ℕ}
    (S S_lr : CouplingSource (Fin n)) (π : StationaryLaw S)
    (P : Fin n → Fin n → ℚ) (π_q : Fin n → ℚ)
    (hP : ∀ a x : Fin n, (P a x : ℝ) = S.kernel a x)
    (hπ : ∀ x : Fin n, (π_q x : ℝ) = π.prob x)
    (α_lazy_q α_ref_q : ℚ)
    (hl0 : 0 ≤ (α_lazy_q : ℝ)) (hl1 : (α_lazy_q : ℝ) ≤ 1)
    (hr0 : 0 ≤ (α_ref_q : ℝ)) (hr1 : (α_ref_q : ℝ) ≤ 1)
    (hP_lr : ∀ a x : Fin n,
      (lazyRefreshRationalKernel P π_q α_lazy_q α_ref_q a x : ℝ) = S_lr.kernel a x)
    {γ : ℝ}
    (hpoinc : ∀ g : Fin n → ℝ, γ * stationaryVariance π.prob g ≤ dirichletForm S π.prob g)
    (f : Fin n → ℝ) :
    ((α_ref_q : ℝ) + (1 - (α_ref_q : ℝ)) * (1 - (α_lazy_q : ℝ)) * γ) *
        stationaryVariance π.prob f ≤
      dirichletForm S_lr π.prob f := by
  rw [dirichletForm_of_lazyRefreshRationalCast
    S S_lr π P π_q hP hπ α_lazy_q α_ref_q hl0 hl1 hr0 hr1 hP_lr f]
  have hcoeff : 0 ≤ (1 - (α_ref_q : ℝ)) * (1 - (α_lazy_q : ℝ)) :=
    mul_nonneg (sub_nonneg.mpr hr1) (sub_nonneg.mpr hl1)
  have hmul :
      ((1 - (α_ref_q : ℝ)) * (1 - (α_lazy_q : ℝ))) * (γ * stationaryVariance π.prob f) ≤
        ((1 - (α_ref_q : ℝ)) * (1 - (α_lazy_q : ℝ))) * dirichletForm S π.prob f :=
    mul_le_mul_of_nonneg_left (hpoinc f) hcoeff
  linarith

/-- Direct $t$-step $L^2(\pi)$ variance contraction for any coupling `S_lr` whose one-copy kernel
casts `lazyRefreshRationalKernel P π_q α_lazy_q α_ref_q`:
`stationaryVariance π.prob (iterKernelAct S_lr t f) ≤ (1 - (α_ref_q : ℝ)) ^ (2 * t) * stationaryVariance π.prob f`. -/
theorem stationaryVariance_iterKernelAct_of_lazyRefreshRationalCast {n : ℕ}
    (S S_lr : CouplingSource (Fin n)) (π : StationaryLaw S)
    (P : Fin n → Fin n → ℚ) (π_q : Fin n → ℚ)
    (hP : ∀ a x : Fin n, (P a x : ℝ) = S.kernel a x)
    (hπ : ∀ x : Fin n, (π_q x : ℝ) = π.prob x)
    (α_lazy_q α_ref_q : ℚ)
    (hl0 : 0 ≤ (α_lazy_q : ℝ)) (hl1 : (α_lazy_q : ℝ) ≤ 1)
    (hr0 : 0 ≤ (α_ref_q : ℝ)) (hr1 : (α_ref_q : ℝ) ≤ 1)
    (hP_lr : ∀ a x : Fin n,
      (lazyRefreshRationalKernel P π_q α_lazy_q α_ref_q a x : ℝ) = S_lr.kernel a x)
    (t : ℕ) (f : Fin n → ℝ) :
    stationaryVariance π.prob (iterKernelAct S_lr t f) ≤
      (1 - (α_ref_q : ℝ)) ^ (2 * t) * stationaryVariance π.prob f := by
  have hker :
      S_lr.kernel =
        (lazyRefreshSource S π (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1).kernel := by
    ext a x
    rw [← hP_lr a x,
      lazyRefreshRationalKernel_cast S π P hP π_q hπ α_lazy_q α_ref_q hl0 hl1 hr0 hr1 a x]
  have hiter :
      ∀ (m : ℕ) (a x : Fin n),
        iterKernel S_lr m a x =
          iterKernel
            (lazyRefreshSource S π (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1) m a x := by
    intro m
    induction m with
    | zero =>
      intro a x
      rfl
    | succ m ih =>
      intro a x
      simp only [iterKernel_succ, hker, ih]
  have hact :
      iterKernelAct S_lr t f =
        iterKernelAct
          (lazyRefreshSource S π (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1) t f := by
    ext x
    simp only [iterKernelAct, hiter t _ x]
  rw [hact]
  exact stationaryVariance_iterKernelAct_lazyRefreshSource_le
    S π (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1 t f

/-- Exact $m$-step squared Frobenius norm decay `2 * (1 - (α_ref_q : ℝ)) ^ (2 * m)` for any
zero-mean `S`-fixed pure phase projector `phaseProjector π z` under `lazyRefreshSource`. -/
theorem lazyRefreshRationalCast_phase_iterate_frobenius_sq_re_of_sum_zero {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (α_lazy_q α_ref_q : ℚ)
    (hl0 : 0 ≤ (α_lazy_q : ℝ)) (hl1 : (α_lazy_q : ℝ) ≤ 1)
    (hr0 : 0 ≤ (α_ref_q : ℝ)) (hr1 : (α_ref_q : ℝ) ≤ 1)
    {z : Fin n → ℂ} (hz : UnitPhases z)
    (hmean : ∑ x : Fin n, (π.prob x : ℂ) * z x = 0)
    (hphase : weightedLift S π (phaseProjector π z) = phaseProjector π z)
    (m : ℕ) :
    let S_lr := lazyRefreshSource S π (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1
    let π_lr := lazyRefreshLaw S π (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1
    (Matrix.trace
      ((((weightedLift S_lr π_lr)^[m]) (phaseProjector π z - sourceTarget π)).conjTranspose *
        (((weightedLift S_lr π_lr)^[m]) (phaseProjector π z - sourceTarget π)))).re =
      2 * (1 - (α_ref_q : ℝ)) ^ (2 * m) ∧
    (Matrix.trace
      ((((weightedLift S_lr π_lr)^[m]) (phaseProjector π z) - sourceTarget π_lr).conjTranspose *
        (((weightedLift S_lr π_lr)^[m]) (phaseProjector π z) - sourceTarget π_lr))).re =
      2 * (1 - (α_ref_q : ℝ)) ^ (2 * m) := by
  dsimp only
  have hsub :
      ((weightedLift (lazyRefreshSource S π (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1)
          (lazyRefreshLaw S π (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1))^[m])
          (phaseProjector π z - sourceTarget π) =
        ((weightedLift (lazyRefreshSource S π (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1)
          (lazyRefreshLaw S π (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1))^[m])
          (phaseProjector π z) -
          sourceTarget (lazyRefreshLaw S π (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1) := by
    rw [weightedLift_iter_sub]
    congr 1
    exact weightedLift_iter_sourceTarget
      (lazyRefreshSource S π (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1)
      (lazyRefreshLaw S π (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1) m
  have h2 := lazyRefreshSource_phase_iterate_frobenius_sq_re_of_sum_zero
    S π (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1 hz hmean hphase m
  dsimp only at h2
  refine ⟨?_, h2⟩
  rwa [hsub]

/-- Exact Cesàro geometric-sum evaluation on any `S`-fixed pure phase deviation
`phaseProjector π z - sourceTarget π` under rational `lazyRefreshSource`. -/
theorem cesaroLift_lazyRefreshRationalCast_phaseDeviation {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (α_lazy_q α_ref_q : ℚ)
    (hl0 : 0 ≤ (α_lazy_q : ℝ)) (hl1 : (α_lazy_q : ℝ) ≤ 1)
    (hr0 : 0 ≤ (α_ref_q : ℝ)) (hr1 : (α_ref_q : ℝ) ≤ 1)
    {z : Fin n → ℂ} (hz : UnitPhases z)
    (hphase : weightedLift S π (phaseProjector π z) = phaseProjector π z)
    (t : ℕ) :
    cesaroLift
        (lazyRefreshSource S π (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1)
        (lazyRefreshLaw S π (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1) t
        (phaseProjector π z - sourceTarget π) =
      ((((t + 1 : ℝ)⁻¹ * ∑ s ∈ Finset.range (t + 1), (1 - (α_ref_q : ℝ)) ^ s : ℝ)) : ℂ) •
        (phaseProjector π z - sourceTarget π) :=
  cesaroLift_lazyRefreshSource_phaseDeviation
    S π (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1 hz hphase t

/-! ## Part 3: Master Shared-Register Lazy-Refresh Synthesis & Canonical `Fin 3` Specialization -/

/-- Flagship Wave 16A master synthesis for `lazyRefreshSource S π (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1`
on the shared physical register:
at `t := quantitativeMixingSteps N_ε B_c (K + 1)` under
`trajectoryCompilationPrecision t B_M K ≤ k`, unifies:
1. Rational and real detailed balance + complete positivity + simultaneous aperiodicity and
   Doeblin diagonal lower bound `(1 - α_ref_q) * α_lazy_q + α_ref_q * π.prob x ≤ S_lr.kernel x x`,
2. Zero quantum queries, legality, unitarity, and explicit gate bill for `allStatesCompiledBank`,
3. Cumulative sector-block and effective-coupling precision `≤ (1 / 2) ^ (K + 1)` + ideal and
   physical trajectory half-trace convergence `≤ (1 / 2) ^ (K + 1)` and `≤ (1 / 2) ^ K`,
4. Exact ideal Cesàro identification, conjugate-transpose and transpose equivariance, and exact
   von Neumann ergodic telescoping for `compiledCesaroChannel K_comp t`, plus the three-term
   superoperator decomposition `weightedLift_lazyRefreshSource`,
5. Exact two-parameter Dirichlet-form identity, unconditional Poincaré gap `α_ref_q`, sharpened
   Poincaré gap `α_ref_q + (1 - α_ref_q) * (1 - α_lazy_q) * γ`, and `(1 - α_ref_q) ^ (2 * t)`
   classical variance contraction,
6. Exact `2 * (1 - α_ref_q) ^ (2 * t)` quantum zero-mean phase-deviation squared Frobenius norm
   decay and exact geometric Cesàro phase contraction,
7. Precision-budgeted Cesàro channel entrywise (`≤ (1 / 2) ^ (K + 1)`), trace
   (`≤ n * (1 / 2) ^ (K + 1)` and `≤ n ^ 2 * (1 / 2) ^ (K + 1)`), and diagonal KMS
   (`≤ (‖π_x‖ + ‖π_a‖) * (1 / 2) ^ (K + 1)`) bounds. -/
theorem sharedRationalLazyRefresh_master_synthesis
    {R : Type*} [Fintype R] [DecidableEq R]
    {n D : ℕ} (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (hCP : CompletelyPositive (weightedMap S π))
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ)
    (π_q : Fin n → ℚ)
    (hC : ∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y)
    (hP : ∀ a x, (P a x : ℝ) = S.kernel a x)
    (hπ : ∀ x, (π_q x : ℝ) = π.prob x)
    (hDB_q : IsRationalDetailedBalanced P π_q)
    (α_lazy_q α_ref_q : ℚ)
    (hl0 : 0 ≤ (α_lazy_q : ℝ)) (hl1 : (α_lazy_q : ℝ) ≤ 1)
    (hr0 : 0 ≤ (α_ref_q : ℝ)) (hr1 : (α_ref_q : ℝ) ≤ 1)
    {N_ε B_c B_M K k : ℕ}
    (hk : trajectoryCompilationPrecision (quantitativeMixingSteps N_ε B_c (K + 1)) B_M K ≤ k)
    (T : RoundedTargets n)
    (hT : compileTargets n (lazyRefreshRationalCoupling C π_q α_lazy_q α_ref_q)
      (lazyRefreshRationalKernel P π_q α_lazy_q α_ref_q) k = some T)
    (s q : ℕ) (hq : sharedFullBankSelectorBits n T.registerBits k ≤ q)
    (hs : s - 1 ≤ sharedReflectWorkCount T.registerBits q)
    (hn_s : n ≤ 2 ^ s)
    (checked : Fin n → CheckedCompletion (2 ^ T.registerBits))
    (hchk : ∀ x : Fin n, compileCheckedBlock T k x = some (checked x))
    (hN : (1 : ℝ) ≤ (N_ε : ℝ) * (α_ref_q : ℝ))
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
              (Enc (((weightedLift
                (lazyRefreshSource S π (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1)
                (lazyRefreshLaw S π (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1))^[m]) A)) -
            Enc (((weightedLift
              (lazyRefreshSource S π (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1)
              (lazyRefreshLaw S π (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1))^[m + 1]) A)) / 2 ≤
        δ_step)
    (hδ_step : δ_step ≤ (2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2))) :
    let S_lr := lazyRefreshSource S π (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1
    let π_lr := lazyRefreshLaw S π (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1
    let r := T.registerBits
    let hn_r : n ≤ 2 ^ r :=
      (compileTargets_endpoint n (lazyRefreshRationalCoupling C π_q α_lazy_q α_ref_q)
        (lazyRefreshRationalKernel P π_q α_lazy_q α_ref_q) k T hT).2.2.2.2.1
    let w := allStatesBankWord s r q checked
    let U := allStatesBankIdealMatrix s r q checked
    let t := quantitativeMixingSteps N_ε B_c (K + 1)
    let K_comp := compiledStepKraus S_lr π_lr hn_r checked
    let K_ideal := idealStepKraus S_lr π_lr
      (lazyRefreshRationalKernel P π_q α_lazy_q α_ref_q) T
    (IsRationalDetailedBalanced
        (lazyRefreshRationalKernel P π_q α_lazy_q α_ref_q) π_q ∧
      S_lr.DetailedBalanced π.prob ∧
      CompletelyPositive (weightedMap S_lr π_lr) ∧
      ∀ x : Fin n,
        (1 - (α_ref_q : ℝ)) * (α_lazy_q : ℝ) + (α_ref_q : ℝ) * π.prob x ≤ S_lr.kernel x x) ∧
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
            |compiledStepCoupling S_lr hn_r checked a b x y - S_lr.coupling a b x y|) ≤
          (1 / 2 : ℝ) ^ (K + 1)) ∧
      (t : ℝ) * δ_step ≤ (1 / 2 : ℝ) ^ (K + 1) ∧
      Matrix.traceNorm (((weightedLift S_lr π_lr)^[t]) A - sourceTarget π) / 2 ≤
        (1 / 2 : ℝ) ^ (K + 1) ∧
      Matrix.traceNorm ((Φ_step^[t]) (Enc A) - Enc (sourceTarget π)) / 2 ≤
        (1 / 2 : ℝ) ^ K) ∧
    (compiledCesaroChannel K_ideal t A = cesaroLift S_lr π_lr t A ∧
      (∀ B : Operator n,
        weightedLift S_lr π_lr B =
          ((1 - (α_ref_q : ℝ) : ℝ) : ℂ) • (((α_lazy_q : ℝ) : ℂ) • B) +
            ((1 - (α_ref_q : ℝ) : ℝ) : ℂ) •
              (((1 - (α_lazy_q : ℝ) : ℝ) : ℂ) • weightedLift S π B) +
            ((α_ref_q : ℝ) : ℂ) • stationaryProjector π B ∧
        (compiledCesaroChannel K_comp t B).conjTranspose =
          compiledCesaroChannel K_comp t B.conjTranspose ∧
        (compiledCesaroChannel K_comp t B).transpose =
          compiledCesaroChannel K_comp t B.transpose ∧
        compiledCesaroChannel K_comp t B -
            stepKrausChannel K_comp (compiledCesaroChannel K_comp t B) =
          (((t + 1 : ℝ)⁻¹ : ℝ) : ℂ) • (B - ((stepKrausChannel K_comp)^[t + 1]) B))) ∧
    ((∀ f : Fin n → ℝ,
        dirichletForm S_lr π.prob f =
          (1 - (α_ref_q : ℝ)) * (1 - (α_lazy_q : ℝ)) * dirichletForm S π.prob f +
            (α_ref_q : ℝ) * stationaryVariance π.prob f ∧
        (α_ref_q : ℝ) * stationaryVariance π.prob f ≤ dirichletForm S_lr π.prob f ∧
        stationaryVariance π.prob (iterKernelAct S_lr t f) ≤
          (1 - (α_ref_q : ℝ)) ^ (2 * t) * stationaryVariance π.prob f) ∧
      (∀ {γ : ℝ},
        (∀ g : Fin n → ℝ, γ * stationaryVariance π.prob g ≤ dirichletForm S π.prob g) →
        ∀ f : Fin n → ℝ,
          ((α_ref_q : ℝ) + (1 - (α_ref_q : ℝ)) * (1 - (α_lazy_q : ℝ)) * γ) *
              stationaryVariance π.prob f ≤
            dirichletForm S_lr π.prob f)) ∧
    ((∀ z : Fin n → ℂ, UnitPhases z →
        ∑ x : Fin n, (π.prob x : ℂ) * z x = 0 →
        weightedLift S π (phaseProjector π z) = phaseProjector π z →
        (Matrix.trace
          ((((weightedLift S_lr π_lr)^[t]) (phaseProjector π z - sourceTarget π)).conjTranspose *
            (((weightedLift S_lr π_lr)^[t]) (phaseProjector π z - sourceTarget π)))).re =
          2 * (1 - (α_ref_q : ℝ)) ^ (2 * t)) ∧
      (∀ z : Fin n → ℂ, UnitPhases z →
        weightedLift S π (phaseProjector π z) = phaseProjector π z →
        cesaroLift S_lr π_lr t (phaseProjector π z - sourceTarget π) =
          ((((t + 1 : ℝ)⁻¹ *
            ∑ m ∈ Finset.range (t + 1), (1 - (α_ref_q : ℝ)) ^ m : ℝ)) : ℂ) •
            (phaseProjector π z - sourceTarget π))) ∧
    (∀ (Ψ : ℕ → Operator n → Operator n) (δ_t : ℝ),
      δ_t ≤ (t : ℝ) * ((2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2))) →
      (∀ (B : Operator n) (x y : Fin n),
        (∀ m ∈ Finset.range (t + 1),
          ‖(Ψ m B - ((weightedLift S_lr π_lr)^[m]) B) x y‖ ≤ δ_t) →
        ‖(cesaroChannelMap Ψ t B - cesaroLift S_lr π_lr t B) x y‖ ≤
          (1 / 2 : ℝ) ^ (K + 1)) ∧
      (∀ B : Operator n,
        (∀ (x : Fin n), ∀ m ∈ Finset.range (t + 1),
          ‖(Ψ m B - ((weightedLift S_lr π_lr)^[m]) B) x x‖ ≤ δ_t) →
        ‖Matrix.trace (cesaroChannelMap Ψ t B) - Matrix.trace B‖ ≤
          (n : ℝ) * (1 / 2 : ℝ) ^ (K + 1) ∧
        ‖Matrix.trace (cesaroChannelMap Ψ t B) - Matrix.trace B‖ ≤
          (n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ (K + 1)) ∧
      (∀ a x : Fin n,
        (∀ m ∈ Finset.range (t + 1),
          ‖(Ψ m (Matrix.single x x (1 : ℂ)) -
            ((weightedLift S_lr π_lr)^[m]) (Matrix.single x x (1 : ℂ))) a a‖ ≤ δ_t) →
        (∀ m ∈ Finset.range (t + 1),
          ‖(Ψ m (Matrix.single a a (1 : ℂ)) -
            ((weightedLift S_lr π_lr)^[m]) (Matrix.single a a (1 : ℂ))) x x‖ ≤ δ_t) →
        ‖(π.prob x : ℂ) * cesaroChannelMap Ψ t (Matrix.single x x (1 : ℂ)) a a -
          (π.prob a : ℂ) * cesaroChannelMap Ψ t (Matrix.single a a (1 : ℂ)) x x‖ ≤
          (‖(π.prob x : ℂ)‖ + ‖(π.prob a : ℂ)‖) * (1 / 2 : ℝ) ^ (K + 1))) := by
  dsimp only
  let S_lr := lazyRefreshSource S π (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1
  let π_lr := lazyRefreshLaw S π (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1
  have hDB : S.DetailedBalanced π.prob :=
    detailedBalanced_of_isRationalDetailedBalanced S π.prob P π_q hP hπ hDB_q
  have hDB_lr : S_lr.DetailedBalanced π.prob :=
    detailedBalanced_lazyRefreshSource S π (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1 hDB
  have hCP_lr : CompletelyPositive (weightedMap S_lr π_lr) :=
    completelyPositive_lazyRefreshSource S π (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1 hCP
  have hC_lr := lazyRefreshRationalCoupling_cast S π C hC π_q hπ α_lazy_q α_ref_q hl0 hl1 hr0 hr1
  have hP_lr := lazyRefreshRationalKernel_cast S π P hP π_q hπ α_lazy_q α_ref_q hl0 hl1 hr0 hr1
  have htraj := sharedRationalTrajectoryPrecision_synthesis (R := R)
    S_lr π_lr hCP_lr
    (lazyRefreshRationalCoupling C π_q α_lazy_q α_ref_q)
    (lazyRefreshRationalKernel P π_q α_lazy_q α_ref_q)
    hC_lr hP_lr hk T hT s q hq hs hn_s checked hchk
    hr0 hr1
    (fun x y _ => survival_one_lazyRefreshSource_le S π
      (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1 x y)
    hN hC0 hCB hmass A hA htr Enc hEnc Φ_step hcontract δ_step hlocal hδ_step
  dsimp only at htraj
  rcases htraj with ⟨hleg, hunitW, hunitU, hqueries, hgate,
    herr_blk, hcoupl, hstep_err, hideal_mix, _, hphys_mix⟩
  refine ⟨⟨isRationalDetailedBalanced_lazyRefreshRationalKernel α_lazy_q α_ref_q hDB_q,
      hDB_lr, hCP_lr,
      fun x => lazyRefreshSource_diag_ge S π (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1 x⟩,
    ⟨hleg, hunitW, hunitU, hqueries, hgate⟩,
    ⟨herr_blk, hcoupl, hstep_err, hideal_mix, hphys_mix⟩,
    ⟨compiledCesaroChannel_idealStepKraus_eq_cesaroLift
      S_lr π_lr
      (lazyRefreshRationalCoupling C π_q α_lazy_q α_ref_q)
      (lazyRefreshRationalKernel P π_q α_lazy_q α_ref_q)
      hC_lr hP_lr k T hT (quantitativeMixingSteps N_ε B_c (K + 1)) A,
     fun B =>
       ⟨weightedLift_lazyRefreshSource S π (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1 B,
        compiledCesaroChannel_conjTranspose _ _ B,
        compiledCesaroChannel_transpose _ _ _ _ _ B,
        compiledCesaroChannel_sub_stepKrausChannel_compiledCesaroChannel _ _ B⟩⟩,
    ⟨fun f =>
       ⟨dirichletForm_of_lazyRefreshRationalCast
          S S_lr π P π_q hP hπ α_lazy_q α_ref_q hl0 hl1 hr0 hr1 hP_lr f,
        poincare_inequality_of_lazyRefreshRationalCast
          S S_lr π P π_q hP hπ α_lazy_q α_ref_q hl0 hl1 hr0 hr1 hP_lr f,
        stationaryVariance_iterKernelAct_of_lazyRefreshRationalCast
          S S_lr π P π_q hP hπ α_lazy_q α_ref_q hl0 hl1 hr0 hr1 hP_lr
          (quantitativeMixingSteps N_ε B_c (K + 1)) f⟩,
     fun hpoinc f =>
       poincare_inequality_of_lazyRefreshRationalCast_sharpened
         S S_lr π P π_q hP hπ α_lazy_q α_ref_q hl0 hl1 hr0 hr1 hP_lr hpoinc f⟩,
    ⟨fun z hz hmean hphase =>
       (lazyRefreshRationalCast_phase_iterate_frobenius_sq_re_of_sum_zero
         S π α_lazy_q α_ref_q hl0 hl1 hr0 hr1 hz hmean hphase
         (quantitativeMixingSteps N_ε B_c (K + 1))).1,
     fun z hz hphase =>
       cesaroLift_lazyRefreshRationalCast_phaseDeviation
         S π α_lazy_q α_ref_q hl0 hl1 hr0 hr1 hz hphase
         (quantitativeMixingSteps N_ε B_c (K + 1))⟩,
    fun Ψ δ_t hδ_t =>
      let hbud := cesaroChannelMap_precision_budget S_lr π_lr hk Ψ δ_t hδ_t
      ⟨hbud.1, hbud.2.1, hbud.2.2 hDB_lr⟩⟩

/-- Concrete `Fin 3` instantiation of `sharedRationalLazyRefresh_master_synthesis`
for `lazyRefreshSwapRationalCoupling3 α_lazy_q α_ref_q` (`swapSource3`, `swapLaw3`,
`B_c = 2`, `C_dom = 3 ≤ 2 ^ 2`):
combines the $m$-step exponential survival bound `≤ if x = y then 0 else (1 - α_ref_q) ^ m`
with all 7 master conclusions of `sharedRationalLazyRefresh_master_synthesis` at
`t := quantitativeMixingSteps N_ε 2 (K + 1)`. -/
theorem sharedRationalLazyRefreshSwap3_master_synthesis
    {R : Type*} [Fintype R] [DecidableEq R]
    {D : ℕ} (α_lazy_q α_ref_q : ℚ)
    (hl0 : 0 ≤ (α_lazy_q : ℝ)) (hl1 : (α_lazy_q : ℝ) ≤ 1)
    (hr0 : 0 ≤ (α_ref_q : ℝ)) (hr1 : (α_ref_q : ℝ) ≤ 1)
    {N_ε B_M K k : ℕ}
    (hk : trajectoryCompilationPrecision (quantitativeMixingSteps N_ε 2 (K + 1)) B_M K ≤ k)
    (T : RoundedTargets 3)
    (hT : compileTargets 3 (lazyRefreshSwapRationalCoupling3 α_lazy_q α_ref_q)
      (lazyRefreshSwapRationalKernel3 α_lazy_q α_ref_q) k = some T)
    (s q : ℕ) (hq : sharedFullBankSelectorBits 3 T.registerBits k ≤ q)
    (hs : s - 1 ≤ sharedReflectWorkCount T.registerBits q)
    (hn_s : 3 ≤ 2 ^ s)
    (checked : Fin 3 → CheckedCompletion (2 ^ T.registerBits))
    (hchk : ∀ x : Fin 3, compileCheckedBlock T k x = some (checked x))
    (hN : (1 : ℝ) ≤ (N_ε : ℝ) * (α_ref_q : ℝ))
    (A : Operator 3) (hA : A.PosSemidef) (htr : Matrix.trace A = 1)
    (Enc : Operator 3 →ₗ[ℂ] Operator D)
    (hEnc : ∀ B : Operator 3, Matrix.traceNorm (Enc B) = Matrix.traceNorm B)
    (Φ_step : Operator D →ₗ[ℂ] Operator D)
    (hcontract : ∀ X : Operator D, Matrix.traceNorm (Φ_step X) ≤ Matrix.traceNorm X)
    (δ_step : ℝ)
    (hlocal : ∀ m : ℕ,
      Matrix.traceNorm
          (Φ_step
              (Enc (((weightedLift
                (lazyRefreshSource swapSource3 swapLaw3
                  (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1)
                (lazyRefreshLaw swapSource3 swapLaw3
                  (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1))^[m]) A)) -
            Enc (((weightedLift
              (lazyRefreshSource swapSource3 swapLaw3
                (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1)
              (lazyRefreshLaw swapSource3 swapLaw3
                (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1))^[m + 1]) A)) / 2 ≤
        δ_step)
    (hδ_step : δ_step ≤ (2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2))) :
    let S_lr := lazyRefreshSource swapSource3 swapLaw3 (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1
    let π_lr := lazyRefreshLaw swapSource3 swapLaw3 (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1
    let r := T.registerBits
    let hn_r : 3 ≤ 2 ^ r :=
      (compileTargets_endpoint 3 (lazyRefreshSwapRationalCoupling3 α_lazy_q α_ref_q)
        (lazyRefreshSwapRationalKernel3 α_lazy_q α_ref_q) k T hT).2.2.2.2.1
    let w := allStatesBankWord s r q checked
    let U := allStatesBankIdealMatrix s r q checked
    let t := quantitativeMixingSteps N_ε 2 (K + 1)
    let K_comp := compiledStepKraus S_lr π_lr hn_r checked
    let K_ideal := idealStepKraus S_lr π_lr
      (lazyRefreshSwapRationalKernel3 α_lazy_q α_ref_q) T
    (∀ (m : ℕ) (x y : Fin 3),
      SourcePair.survival S_lr m x y ≤ if x = y then 0 else (1 - (α_ref_q : ℝ)) ^ m) ∧
    (IsRationalDetailedBalanced
        (lazyRefreshSwapRationalKernel3 α_lazy_q α_ref_q) uniformRationalProb3 ∧
      S_lr.DetailedBalanced swapLaw3.prob ∧
      CompletelyPositive (weightedMap S_lr π_lr) ∧
      ∀ x : Fin 3,
        (1 - (α_ref_q : ℝ)) * (α_lazy_q : ℝ) + (α_ref_q : ℝ) * swapLaw3.prob x ≤ S_lr.kernel x x) ∧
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
            |compiledStepCoupling S_lr hn_r checked a b x y - S_lr.coupling a b x y|) ≤
          (1 / 2 : ℝ) ^ (K + 1)) ∧
      (t : ℝ) * δ_step ≤ (1 / 2 : ℝ) ^ (K + 1) ∧
      Matrix.traceNorm (((weightedLift S_lr π_lr)^[t]) A - sourceTarget swapLaw3) / 2 ≤
        (1 / 2 : ℝ) ^ (K + 1) ∧
      Matrix.traceNorm ((Φ_step^[t]) (Enc A) - Enc (sourceTarget swapLaw3)) / 2 ≤
        (1 / 2 : ℝ) ^ K) ∧
    (compiledCesaroChannel K_ideal t A = cesaroLift S_lr π_lr t A ∧
      (∀ B : Operator 3,
        weightedLift S_lr π_lr B =
          ((1 - (α_ref_q : ℝ) : ℝ) : ℂ) • (((α_lazy_q : ℝ) : ℂ) • B) +
            ((1 - (α_ref_q : ℝ) : ℝ) : ℂ) •
              (((1 - (α_lazy_q : ℝ) : ℝ) : ℂ) • weightedLift swapSource3 swapLaw3 B) +
            ((α_ref_q : ℝ) : ℂ) • stationaryProjector swapLaw3 B ∧
        (compiledCesaroChannel K_comp t B).conjTranspose =
          compiledCesaroChannel K_comp t B.conjTranspose ∧
        (compiledCesaroChannel K_comp t B).transpose =
          compiledCesaroChannel K_comp t B.transpose ∧
        compiledCesaroChannel K_comp t B -
            stepKrausChannel K_comp (compiledCesaroChannel K_comp t B) =
          (((t + 1 : ℝ)⁻¹ : ℝ) : ℂ) • (B - ((stepKrausChannel K_comp)^[t + 1]) B))) ∧
    ((∀ f : Fin 3 → ℝ,
        dirichletForm S_lr swapLaw3.prob f =
          (1 - (α_ref_q : ℝ)) * (1 - (α_lazy_q : ℝ)) * dirichletForm swapSource3 swapLaw3.prob f +
            (α_ref_q : ℝ) * stationaryVariance swapLaw3.prob f ∧
        (α_ref_q : ℝ) * stationaryVariance swapLaw3.prob f ≤ dirichletForm S_lr swapLaw3.prob f ∧
        stationaryVariance swapLaw3.prob (iterKernelAct S_lr t f) ≤
          (1 - (α_ref_q : ℝ)) ^ (2 * t) * stationaryVariance swapLaw3.prob f) ∧
      (∀ {γ : ℝ},
        (∀ g : Fin 3 → ℝ,
          γ * stationaryVariance swapLaw3.prob g ≤ dirichletForm swapSource3 swapLaw3.prob g) →
        ∀ f : Fin 3 → ℝ,
          ((α_ref_q : ℝ) + (1 - (α_ref_q : ℝ)) * (1 - (α_lazy_q : ℝ)) * γ) *
              stationaryVariance swapLaw3.prob f ≤
            dirichletForm S_lr swapLaw3.prob f)) ∧
    ((∀ z : Fin 3 → ℂ, UnitPhases z →
        ∑ x : Fin 3, (swapLaw3.prob x : ℂ) * z x = 0 →
        weightedLift swapSource3 swapLaw3 (phaseProjector swapLaw3 z) = phaseProjector swapLaw3 z →
        (Matrix.trace
          ((((weightedLift S_lr π_lr)^[t])
              (phaseProjector swapLaw3 z - sourceTarget swapLaw3)).conjTranspose *
            (((weightedLift S_lr π_lr)^[t])
              (phaseProjector swapLaw3 z - sourceTarget swapLaw3)))).re =
          2 * (1 - (α_ref_q : ℝ)) ^ (2 * t)) ∧
      (∀ z : Fin 3 → ℂ, UnitPhases z →
        weightedLift swapSource3 swapLaw3 (phaseProjector swapLaw3 z) = phaseProjector swapLaw3 z →
        cesaroLift S_lr π_lr t (phaseProjector swapLaw3 z - sourceTarget swapLaw3) =
          ((((t + 1 : ℝ)⁻¹ *
            ∑ m ∈ Finset.range (t + 1), (1 - (α_ref_q : ℝ)) ^ m : ℝ)) : ℂ) •
            (phaseProjector swapLaw3 z - sourceTarget swapLaw3))) ∧
    (∀ (Ψ : ℕ → Operator 3 → Operator 3) (δ_t : ℝ),
      δ_t ≤ (t : ℝ) * ((2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2))) →
      (∀ (B : Operator 3) (x y : Fin 3),
        (∀ m ∈ Finset.range (t + 1),
          ‖(Ψ m B - ((weightedLift S_lr π_lr)^[m]) B) x y‖ ≤ δ_t) →
        ‖(cesaroChannelMap Ψ t B - cesaroLift S_lr π_lr t B) x y‖ ≤
          (1 / 2 : ℝ) ^ (K + 1)) ∧
      (∀ B : Operator 3,
        (∀ (x : Fin 3), ∀ m ∈ Finset.range (t + 1),
          ‖(Ψ m B - ((weightedLift S_lr π_lr)^[m]) B) x x‖ ≤ δ_t) →
        ‖Matrix.trace (cesaroChannelMap Ψ t B) - Matrix.trace B‖ ≤
          (3 : ℝ) * (1 / 2 : ℝ) ^ (K + 1) ∧
        ‖Matrix.trace (cesaroChannelMap Ψ t B) - Matrix.trace B‖ ≤
          (3 : ℝ) ^ 2 * (1 / 2 : ℝ) ^ (K + 1)) ∧
      (∀ a x : Fin 3,
        (∀ m ∈ Finset.range (t + 1),
          ‖(Ψ m (Matrix.single x x (1 : ℂ)) -
            ((weightedLift S_lr π_lr)^[m]) (Matrix.single x x (1 : ℂ))) a a‖ ≤ δ_t) →
        (∀ m ∈ Finset.range (t + 1),
          ‖(Ψ m (Matrix.single a a (1 : ℂ)) -
            ((weightedLift S_lr π_lr)^[m]) (Matrix.single a a (1 : ℂ))) x x‖ ≤ δ_t) →
        ‖(swapLaw3.prob x : ℂ) * cesaroChannelMap Ψ t (Matrix.single x x (1 : ℂ)) a a -
          (swapLaw3.prob a : ℂ) * cesaroChannelMap Ψ t (Matrix.single a a (1 : ℂ)) x x‖ ≤
          (‖(swapLaw3.prob x : ℂ)‖ + ‖(swapLaw3.prob a : ℂ)‖) * (1 / 2 : ℝ) ^ (K + 1))) := by
  dsimp only
  have hmass : ∀ x : Fin 3, 1 ≤ (3 : ℝ) * swapLaw3.prob x := by
    intro x
    norm_num [swapLaw3]
  have hsyn := sharedRationalLazyRefresh_master_synthesis (R := R)
    swapSource3 swapLaw3 swapSource3_completelyPositive
    swapRationalCoupling3 swapRationalKernel3 uniformRationalProb3
    swapRationalCoupling3_cast swapRationalKernel3_cast uniformRationalProb3_cast
    isRationalDetailedBalanced_swapRationalKernel3
    α_lazy_q α_ref_q hl0 hl1 hr0 hr1 hk T hT s q hq hs hn_s checked hchk hN
    (C_dom := 3) (by norm_num) (by norm_num) hmass
    A hA htr Enc hEnc Φ_step hcontract δ_step hlocal hδ_step
  exact ⟨survival_lazyRefreshSource_le_pow
      swapSource3 swapLaw3 (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1,
    hsyn⟩

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.SharedRationalChannel

export QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern
  (lazyRefreshRationalCoupling
   lazyRefreshRationalKernel
   lazyRefreshRationalCoupling_cast
   lazyRefreshRationalKernel_cast
   isRationalDetailedBalanced_lazyRefreshRationalKernel
   lazyRefreshSwapRationalCoupling3
   lazyRefreshSwapRationalKernel3
   lazyRefreshSwapRationalCoupling3_cast
   lazyRefreshSwapRationalKernel3_cast
   isRationalDetailedBalanced_lazyRefreshSwapRationalKernel3
   dirichletForm_of_lazyRefreshRationalCast
   poincare_inequality_of_lazyRefreshRationalCast
   poincare_inequality_of_lazyRefreshRationalCast_sharpened
   stationaryVariance_iterKernelAct_of_lazyRefreshRationalCast
   lazyRefreshRationalCast_phase_iterate_frobenius_sq_re_of_sum_zero
   cesaroLift_lazyRefreshRationalCast_phaseDeviation
   sharedRationalLazyRefresh_master_synthesis
   sharedRationalLazyRefreshSwap3_master_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.SharedRationalChannel

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General

export DyadicPattern
  (lazyRefreshRationalCoupling
   lazyRefreshRationalKernel
   lazyRefreshRationalCoupling_cast
   lazyRefreshRationalKernel_cast
   isRationalDetailedBalanced_lazyRefreshRationalKernel
   lazyRefreshSwapRationalCoupling3
   lazyRefreshSwapRationalKernel3
   lazyRefreshSwapRationalCoupling3_cast
   lazyRefreshSwapRationalKernel3_cast
   isRationalDetailedBalanced_lazyRefreshSwapRationalKernel3
   dirichletForm_of_lazyRefreshRationalCast
   poincare_inequality_of_lazyRefreshRationalCast
   poincare_inequality_of_lazyRefreshRationalCast_sharpened
   stationaryVariance_iterKernelAct_of_lazyRefreshRationalCast
   lazyRefreshRationalCast_phase_iterate_frobenius_sq_re_of_sum_zero
   cesaroLift_lazyRefreshRationalCast_phaseDeviation
   sharedRationalLazyRefresh_master_synthesis
   sharedRationalLazyRefreshSwap3_master_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization.General

namespace QuantumAlgorithmResearch.CouplingCPCharacterization

export QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern
  (lazyRefreshRationalCoupling
   lazyRefreshRationalKernel
   lazyRefreshRationalCoupling_cast
   lazyRefreshRationalKernel_cast
   isRationalDetailedBalanced_lazyRefreshRationalKernel
   lazyRefreshSwapRationalCoupling3
   lazyRefreshSwapRationalKernel3
   lazyRefreshSwapRationalCoupling3_cast
   lazyRefreshSwapRationalKernel3_cast
   isRationalDetailedBalanced_lazyRefreshSwapRationalKernel3
   dirichletForm_of_lazyRefreshRationalCast
   poincare_inequality_of_lazyRefreshRationalCast
   poincare_inequality_of_lazyRefreshRationalCast_sharpened
   stationaryVariance_iterKernelAct_of_lazyRefreshRationalCast
   lazyRefreshRationalCast_phase_iterate_frobenius_sq_re_of_sum_zero
   cesaroLift_lazyRefreshRationalCast_phaseDeviation
   sharedRationalLazyRefresh_master_synthesis
   sharedRationalLazyRefreshSwap3_master_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.RationalLDL

export QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern
  (lazyRefreshRationalCoupling
   lazyRefreshRationalKernel
   lazyRefreshRationalCoupling_cast
   lazyRefreshRationalKernel_cast
   isRationalDetailedBalanced_lazyRefreshRationalKernel
   lazyRefreshSwapRationalCoupling3
   lazyRefreshSwapRationalKernel3
   lazyRefreshSwapRationalCoupling3_cast
   lazyRefreshSwapRationalKernel3_cast
   isRationalDetailedBalanced_lazyRefreshSwapRationalKernel3
   dirichletForm_of_lazyRefreshRationalCast
   poincare_inequality_of_lazyRefreshRationalCast
   poincare_inequality_of_lazyRefreshRationalCast_sharpened
   stationaryVariance_iterKernelAct_of_lazyRefreshRationalCast
   lazyRefreshRationalCast_phase_iterate_frobenius_sq_re_of_sum_zero
   cesaroLift_lazyRefreshRationalCast_phaseDeviation
   sharedRationalLazyRefresh_master_synthesis
   sharedRationalLazyRefreshSwap3_master_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization.RationalLDL
