import QuantumAlgorithmResearch.CouplingCPCharacterization.SharedRationalRayleighQuotientAndSpectralBridge
import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralReversibleEvenPowerPositivityAndDirichlet
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.AdaptiveCP.BranchTrace

/-! # Shared-register rational even-power positivity, iterated Dirichlet energy relaxation, and compiled Cesàro Dirichlet energy tracking

This module connects reversible even-power positivity $\langle f, P^{2t} f \rangle_\pi \ge 0$,
the $t$-step iterated Dirichlet energy `iterDirichletEnergy`, the reversible $2t$-step
variance-relaxation identity, and the Cesàro Dirichlet energy `cesaroDirichletEnergy`
(`GeneralReversibleEvenPowerPositivityAndDirichlet`) with the shared-register rational
compilation pipeline and compiled Cesàro inner-product tracking
(`SharedRationalRayleighQuotientAndSpectralBridge`):

1. **Rational-Cast Even-Power Positivity & $2t$-Step Variance Decomposition from `IsRationalDetailedBalanced`**:
   - Proves directly from `IsRationalDetailedBalanced P π_q`:
     `stationaryInner_iterKernelAct_two_mul_nonneg_of_rationalDetailedBalanced`,
     `stationaryVariance_iterKernelAct_eq_stationaryInner_two_mul_of_rationalDetailedBalanced`,
     `sq_stationaryExpectation_le_stationaryInner_iterKernelAct_two_mul_of_rationalDetailedBalanced`,
     `stationaryInner_iterKernelAct_two_mul_le_self_of_rationalDetailedBalanced`, and
     `stationaryInner_iterKernelAct_two_mul_anti_of_rationalDetailedBalanced`.
2. **Rational-Cast $t$-Step Iterated Dirichlet Energy, $2t$-Step Variance-Relaxation Identity, and Explicit Refresh / Lazy-Refresh Lower Bounds**:
   - Proves `iterDirichletEnergy_of_rationalCast`,
     `iterDirichletEnergy_two_mul_eq_variance_diff_of_rationalDetailedBalanced`,
     `iterDirichletEnergy_two_mul_nonneg_of_rationalDetailedBalanced`,
     `iterDirichletEnergy_two_mul_le_stationaryVariance_of_rationalDetailedBalanced`, and
     `iterDirichletEnergy_two_mul_mono_of_rationalDetailedBalanced`.
   - Proves explicit geometric lower bounds `(1 - (1 - α)^{2t}) * Var_π(f)` for rational refresh
     and lazy-refresh casts (`iterDirichletEnergy_two_mul_of_refreshRationalCast_ge`,
     `iterDirichletEnergy_two_mul_of_lazyRefreshRationalCast_ge`) and Cesàro Dirichlet energy
     identities (`cesaroDirichletEnergy_of_rationalCast`,
     `cesaroDirichletEnergy_eq_cesaro_iterDirichletEnergy_of_rationalCast`).
3. **Compiled `compiledCesaroChannel` Cesàro Dirichlet Energy Tracking & Precision Budget**:
   - Proves `compiled_cesaro_idealStepKraus_cesaroDirichletEnergy_eq`,
     `compiled_cesaro_cesaroDirichletEnergy_approx`, and
     `compiled_cesaro_cesaroDirichletEnergy_precision_budget` (`≤ (∑ x, |g x|) * (1 / 2) ^ (K + 1)`).
4. **Master Shared-Register Even-Power & Iterated Dirichlet Synthesis + Canonical `Fin 3` Specialization**:
   - Proves `sharedRationalEvenPowerAndIteratedDirichlet_master_synthesis` and its concrete `Fin 3`
     instantiation `sharedRationalRefreshSwap3_evenPowerDirichlet_synthesis`.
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
open QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralQuantumCoherenceDecayAndSpectralProjector
open QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralConvexMixturePoincareAndErgodicSynthesis
open QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralMultiStepDirichletAndCesaroVarianceBridge
open QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralReversibleRayleighQuotientAndSpectralGap
open QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralReversibleEvenPowerPositivityAndDirichlet
open QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
open QuantumAlgorithmResearch.CouplingCPCharacterization.RationalLDL
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator Kronecker ComplexOrder

/-! ## Section 1: Rational-Cast Even-Power Positivity & $2t$-Step Variance Decomposition from `IsRationalDetailedBalanced` -/

/-- Non-negativity `0 ≤ ⟨f, P^{2t} f⟩_π` of every even iterate `iterKernelAct S (2 * t)` derived
directly from rational detailed balance `IsRationalDetailedBalanced P π_q`. -/
theorem stationaryInner_iterKernelAct_two_mul_nonneg_of_rationalDetailedBalanced {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (P : Fin n → Fin n → ℚ) (π_q : Fin n → ℚ)
    (hP : ∀ a x : Fin n, (P a x : ℝ) = S.kernel a x)
    (hπ : ∀ x : Fin n, (π_q x : ℝ) = π.prob x)
    (hDB_q : IsRationalDetailedBalanced P π_q)
    (t : ℕ) (f : Fin n → ℝ) :
    0 ≤ stationaryInner π.prob f (iterKernelAct S (2 * t) f) :=
  stationaryInner_iterKernelAct_two_mul_nonneg S
    (fun x => le_of_lt (π.positive x))
    (detailedBalanced_of_isRationalDetailedBalanced S π.prob P π_q hP hπ hDB_q) t f

/-- Exact $2t$-step inner-product representation `Var_π(P^t f) = ⟨f, P^{2t} f⟩_π - (𝔼_π[f])^2`
derived directly from rational detailed balance `IsRationalDetailedBalanced P π_q`. -/
theorem stationaryVariance_iterKernelAct_eq_stationaryInner_two_mul_of_rationalDetailedBalanced {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (P : Fin n → Fin n → ℚ) (π_q : Fin n → ℚ)
    (hP : ∀ a x : Fin n, (P a x : ℝ) = S.kernel a x)
    (hπ : ∀ x : Fin n, (π_q x : ℝ) = π.prob x)
    (hDB_q : IsRationalDetailedBalanced P π_q)
    (t : ℕ) (f : Fin n → ℝ) :
    stationaryVariance π.prob (iterKernelAct S t f) =
      stationaryInner π.prob f (iterKernelAct S (2 * t) f) -
        (stationaryExpectation π.prob f) ^ 2 :=
  stationaryVariance_iterKernelAct_eq_stationaryInner_two_mul S π
    (detailedBalanced_of_isRationalDetailedBalanced S π.prob P π_q hP hπ hDB_q) t f

/-- Lower bound `(𝔼_π[f])^2 ≤ ⟨f, P^{2t} f⟩_π` derived directly from rational detailed balance
`IsRationalDetailedBalanced P π_q`. -/
theorem sq_stationaryExpectation_le_stationaryInner_iterKernelAct_two_mul_of_rationalDetailedBalanced {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (P : Fin n → Fin n → ℚ) (π_q : Fin n → ℚ)
    (hP : ∀ a x : Fin n, (P a x : ℝ) = S.kernel a x)
    (hπ : ∀ x : Fin n, (π_q x : ℝ) = π.prob x)
    (hDB_q : IsRationalDetailedBalanced P π_q)
    (t : ℕ) (f : Fin n → ℝ) :
    (stationaryExpectation π.prob f) ^ 2 ≤
      stationaryInner π.prob f (iterKernelAct S (2 * t) f) :=
  sq_stationaryExpectation_le_stationaryInner_iterKernelAct_two_mul S π
    (detailedBalanced_of_isRationalDetailedBalanced S π.prob P π_q hP hπ hDB_q) t f

/-- Upper bound `⟨f, P^{2t} f⟩_π ≤ ⟨f, f⟩_π` derived directly from rational detailed balance
`IsRationalDetailedBalanced P π_q`. -/
theorem stationaryInner_iterKernelAct_two_mul_le_self_of_rationalDetailedBalanced {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (P : Fin n → Fin n → ℚ) (π_q : Fin n → ℚ)
    (hP : ∀ a x : Fin n, (P a x : ℝ) = S.kernel a x)
    (hπ : ∀ x : Fin n, (π_q x : ℝ) = π.prob x)
    (hDB_q : IsRationalDetailedBalanced P π_q)
    (t : ℕ) (f : Fin n → ℝ) :
    stationaryInner π.prob f (iterKernelAct S (2 * t) f) ≤
      stationaryInner π.prob f f :=
  stationaryInner_iterKernelAct_two_mul_le_self S π
    (detailedBalanced_of_isRationalDetailedBalanced S π.prob P π_q hP hπ hDB_q) t f

/-- Antitonicity `⟨f, P^{2t} f⟩_π ≤ ⟨f, P^{2s} f⟩_π` (`s ≤ t`) derived directly from rational
detailed balance `IsRationalDetailedBalanced P π_q`. -/
theorem stationaryInner_iterKernelAct_two_mul_anti_of_rationalDetailedBalanced {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (P : Fin n → Fin n → ℚ) (π_q : Fin n → ℚ)
    (hP : ∀ a x : Fin n, (P a x : ℝ) = S.kernel a x)
    (hπ : ∀ x : Fin n, (π_q x : ℝ) = π.prob x)
    (hDB_q : IsRationalDetailedBalanced P π_q)
    {s t : ℕ} (hst : s ≤ t) (f : Fin n → ℝ) :
    stationaryInner π.prob f (iterKernelAct S (2 * t) f) ≤
      stationaryInner π.prob f (iterKernelAct S (2 * s) f) :=
  stationaryInner_iterKernelAct_two_mul_anti S π
    (detailedBalanced_of_isRationalDetailedBalanced S π.prob P π_q hP hπ hDB_q) hst f

/-! ## Section 2: Rational-Cast $t$-Step Iterated Dirichlet Energy, $2t$-Step Variance-Relaxation Identity, and Explicit Refresh / Lazy-Refresh Lower Bounds -/

/-- Expression of `iterDirichletEnergy S π_prob t f` via a rational stationary distribution
`π_q : Fin n → ℚ` casting to `π_prob`. -/
theorem iterDirichletEnergy_of_rationalCast {n : ℕ}
    (S : CouplingSource (Fin n)) (π_prob : Fin n → ℝ)
    (π_q : Fin n → ℚ) (hπ : ∀ x : Fin n, (π_q x : ℝ) = π_prob x)
    (t : ℕ) (f : Fin n → ℝ) :
    iterDirichletEnergy S π_prob t f =
      (∑ x : Fin n, (π_q x : ℝ) * f x * f x) -
        ∑ x : Fin n, (π_q x : ℝ) * f x * iterKernelAct S t f x := by
  unfold iterDirichletEnergy
  rw [stationaryInner_of_rationalCast π_prob π_q hπ f f,
    stationaryInner_of_rationalCast π_prob π_q hπ f (iterKernelAct S t f)]

/-- Exact $2t$-step variance-relaxation identity
`iterDirichletEnergy S π.prob (2 * t) f = stationaryVariance π.prob f - stationaryVariance π.prob (iterKernelAct S t f)`
derived directly from rational detailed balance `IsRationalDetailedBalanced P π_q`. -/
theorem iterDirichletEnergy_two_mul_eq_variance_diff_of_rationalDetailedBalanced {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (P : Fin n → Fin n → ℚ) (π_q : Fin n → ℚ)
    (hP : ∀ a x : Fin n, (P a x : ℝ) = S.kernel a x)
    (hπ : ∀ x : Fin n, (π_q x : ℝ) = π.prob x)
    (hDB_q : IsRationalDetailedBalanced P π_q)
    (t : ℕ) (f : Fin n → ℝ) :
    iterDirichletEnergy S π.prob (2 * t) f =
      stationaryVariance π.prob f -
        stationaryVariance π.prob (iterKernelAct S t f) :=
  iterDirichletEnergy_two_mul_eq_variance_diff S π
    (detailedBalanced_of_isRationalDetailedBalanced S π.prob P π_q hP hπ hDB_q) t f

/-- Non-negativity `0 ≤ iterDirichletEnergy S π.prob (2 * t) f` derived directly from rational
detailed balance `IsRationalDetailedBalanced P π_q`. -/
theorem iterDirichletEnergy_two_mul_nonneg_of_rationalDetailedBalanced {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (P : Fin n → Fin n → ℚ) (π_q : Fin n → ℚ)
    (hP : ∀ a x : Fin n, (P a x : ℝ) = S.kernel a x)
    (hπ : ∀ x : Fin n, (π_q x : ℝ) = π.prob x)
    (hDB_q : IsRationalDetailedBalanced P π_q)
    (t : ℕ) (f : Fin n → ℝ) :
    0 ≤ iterDirichletEnergy S π.prob (2 * t) f :=
  iterDirichletEnergy_two_mul_nonneg S π
    (detailedBalanced_of_isRationalDetailedBalanced S π.prob P π_q hP hπ hDB_q) t f

/-- Upper bound `iterDirichletEnergy S π.prob (2 * t) f ≤ stationaryVariance π.prob f` derived
directly from rational detailed balance `IsRationalDetailedBalanced P π_q`. -/
theorem iterDirichletEnergy_two_mul_le_stationaryVariance_of_rationalDetailedBalanced {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (P : Fin n → Fin n → ℚ) (π_q : Fin n → ℚ)
    (hP : ∀ a x : Fin n, (P a x : ℝ) = S.kernel a x)
    (hπ : ∀ x : Fin n, (π_q x : ℝ) = π.prob x)
    (hDB_q : IsRationalDetailedBalanced P π_q)
    (t : ℕ) (f : Fin n → ℝ) :
    iterDirichletEnergy S π.prob (2 * t) f ≤ stationaryVariance π.prob f :=
  iterDirichletEnergy_two_mul_le_stationaryVariance S π
    (detailedBalanced_of_isRationalDetailedBalanced S π.prob P π_q hP hπ hDB_q) t f

/-- Monotonicity `iterDirichletEnergy S π.prob (2 * s) f ≤ iterDirichletEnergy S π.prob (2 * t) f`
(`s ≤ t`) derived directly from rational detailed balance `IsRationalDetailedBalanced P π_q`. -/
theorem iterDirichletEnergy_two_mul_mono_of_rationalDetailedBalanced {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (P : Fin n → Fin n → ℚ) (π_q : Fin n → ℚ)
    (hP : ∀ a x : Fin n, (P a x : ℝ) = S.kernel a x)
    (hπ : ∀ x : Fin n, (π_q x : ℝ) = π.prob x)
    (hDB_q : IsRationalDetailedBalanced P π_q)
    {s t : ℕ} (hst : s ≤ t) (f : Fin n → ℝ) :
    iterDirichletEnergy S π.prob (2 * s) f ≤
      iterDirichletEnergy S π.prob (2 * t) f :=
  iterDirichletEnergy_two_mul_mono S π
    (detailedBalanced_of_isRationalDetailedBalanced S π.prob P π_q hP hπ hDB_q) hst f

/-- Quantitative $2t$-step iterated Dirichlet energy lower bound
`(1 - (1 - α_q) ^ (2 * t)) * stationaryVariance π.prob f ≤ iterDirichletEnergy S_ref π.prob (2 * t) f`
for any coupling `S_ref` whose one-copy kernel casts `refreshRationalKernel P π_q α_q`. -/
theorem iterDirichletEnergy_two_mul_of_refreshRationalCast_ge {n : ℕ}
    (S S_ref : CouplingSource (Fin n)) (π : StationaryLaw S)
    (P : Fin n → Fin n → ℚ) (π_q : Fin n → ℚ)
    (hP : ∀ a x : Fin n, (P a x : ℝ) = S.kernel a x)
    (hπ : ∀ x : Fin n, (π_q x : ℝ) = π.prob x)
    (hDB_q : IsRationalDetailedBalanced P π_q)
    (α_q : ℚ) (hα0 : 0 ≤ (α_q : ℝ)) (hα1 : (α_q : ℝ) ≤ 1)
    (hP_ref : ∀ a x : Fin n, (refreshRationalKernel P π_q α_q a x : ℝ) = S_ref.kernel a x)
    (t : ℕ) (f : Fin n → ℝ) :
    (1 - (1 - (α_q : ℝ)) ^ (2 * t)) * stationaryVariance π.prob f ≤
      iterDirichletEnergy S_ref π.prob (2 * t) f := by
  have hker : S_ref.kernel = (refreshSource S π (α_q : ℝ) hα0 hα1).kernel := by
    ext a x
    rw [← hP_ref a x, refreshRationalKernel_cast S π P hP π_q hπ α_q hα0 hα1 a x]
  have heq :
      iterDirichletEnergy S_ref π.prob (2 * t) f =
        iterDirichletEnergy (refreshSource S π (α_q : ℝ) hα0 hα1) π.prob (2 * t) f := by
    unfold iterDirichletEnergy
    rw [iterKernelAct_eq_of_kernel_eq hker (2 * t) f]
  rw [heq]
  exact iterDirichletEnergy_two_mul_refreshSource_ge S π (α_q : ℝ) hα0 hα1
    (detailedBalanced_of_isRationalDetailedBalanced S π.prob P π_q hP hπ hDB_q) t f

/-- Quantitative $2t$-step iterated Dirichlet energy lower bound
`(1 - (1 - α_ref_q) ^ (2 * t)) * stationaryVariance π.prob f ≤ iterDirichletEnergy S_lr π.prob (2 * t) f`
for any coupling `S_lr` whose one-copy kernel casts `lazyRefreshRationalKernel P π_q α_lazy_q α_ref_q`. -/
theorem iterDirichletEnergy_two_mul_of_lazyRefreshRationalCast_ge {n : ℕ}
    (S S_lr : CouplingSource (Fin n)) (π : StationaryLaw S)
    (P : Fin n → Fin n → ℚ) (π_q : Fin n → ℚ)
    (hP : ∀ a x : Fin n, (P a x : ℝ) = S.kernel a x)
    (hπ : ∀ x : Fin n, (π_q x : ℝ) = π.prob x)
    (hDB_q : IsRationalDetailedBalanced P π_q)
    (α_lazy_q α_ref_q : ℚ)
    (hl0 : 0 ≤ (α_lazy_q : ℝ)) (hl1 : (α_lazy_q : ℝ) ≤ 1)
    (hr0 : 0 ≤ (α_ref_q : ℝ)) (hr1 : (α_ref_q : ℝ) ≤ 1)
    (hP_lr : ∀ a x : Fin n,
      (lazyRefreshRationalKernel P π_q α_lazy_q α_ref_q a x : ℝ) = S_lr.kernel a x)
    (t : ℕ) (f : Fin n → ℝ) :
    (1 - (1 - (α_ref_q : ℝ)) ^ (2 * t)) * stationaryVariance π.prob f ≤
      iterDirichletEnergy S_lr π.prob (2 * t) f := by
  have hker :
      S_lr.kernel =
        (lazyRefreshSource S π (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1).kernel := by
    ext a x
    rw [← hP_lr a x,
      lazyRefreshRationalKernel_cast S π P hP π_q hπ α_lazy_q α_ref_q hl0 hl1 hr0 hr1 a x]
  have heq :
      iterDirichletEnergy S_lr π.prob (2 * t) f =
        iterDirichletEnergy
          (lazyRefreshSource S π (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1)
          π.prob (2 * t) f := by
    unfold iterDirichletEnergy
    rw [iterKernelAct_eq_of_kernel_eq hker (2 * t) f]
  rw [heq]
  exact iterDirichletEnergy_two_mul_lazyRefreshSource_ge
    S π (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1
    (detailedBalanced_of_isRationalDetailedBalanced S π.prob P π_q hP hπ hDB_q) t f

/-- Expression of `cesaroDirichletEnergy S π_prob t f` via a rational stationary distribution
`π_q : Fin n → ℚ` casting to `π_prob`. -/
theorem cesaroDirichletEnergy_of_rationalCast {n : ℕ}
    (S : CouplingSource (Fin n)) (π_prob : Fin n → ℝ)
    (π_q : Fin n → ℚ) (hπ : ∀ x : Fin n, (π_q x : ℝ) = π_prob x)
    (t : ℕ) (f : Fin n → ℝ) :
    cesaroDirichletEnergy S π_prob t f =
      (∑ x : Fin n, (π_q x : ℝ) * f x * f x) -
        ∑ x : Fin n, (π_q x : ℝ) * f x * cesaroKernelAct S t f x := by
  unfold cesaroDirichletEnergy
  rw [stationaryInner_of_rationalCast π_prob π_q hπ f f,
    stationaryInner_of_rationalCast π_prob π_q hπ f (cesaroKernelAct S t f)]

/-- Cesàro decomposition of `cesaroDirichletEnergy` as the $(t + 1)$-point time-average of
`iterDirichletEnergy` for a rational stationary distribution `fun x => (π_q x : ℝ)`. -/
theorem cesaroDirichletEnergy_eq_cesaro_iterDirichletEnergy_of_rationalCast {n : ℕ}
    (S : CouplingSource (Fin n)) (π_q : Fin n → ℚ)
    (t : ℕ) (f : Fin n → ℝ) :
    cesaroDirichletEnergy S (fun x => (π_q x : ℝ)) t f =
      (t + 1 : ℝ)⁻¹ *
        ∑ s ∈ Finset.range (t + 1), iterDirichletEnergy S (fun x => (π_q x : ℝ)) s f :=
  cesaroDirichletEnergy_eq_cesaro_iterDirichletEnergy S (fun x => (π_q x : ℝ)) t f

/-! ## Section 3: Compiled `compiledCesaroChannel` Cesàro Dirichlet Energy Tracking & Precision Budget -/

/-- Exact quantum–classical Cesàro Dirichlet energy identity for the ideal step-Kraus channel
`compiledCesaroChannel (idealStepKraus S π P T) t`:
`((stationaryInner π.prob g g : ℝ) : ℂ) - ∑ x, (g x : ℂ) * (compiledCesaroChannel (idealStepKraus S π P T) t D_g) x x = ((cesaroDirichletEnergy S π.prob t g : ℝ) : ℂ)`. -/
theorem compiled_cesaro_idealStepKraus_cesaroDirichletEnergy_eq {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ)
    (hC : ∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y)
    (hP : ∀ a x, (P a x : ℝ) = S.kernel a x)
    (k : ℕ) (T : RoundedTargets n) (hT : compileTargets n C P k = some T)
    (t : ℕ) (g : Fin n → ℝ) :
    ((stationaryInner π.prob g g : ℝ) : ℂ) -
        (∑ x : Fin n,
          (g x : ℂ) *
            (compiledCesaroChannel (idealStepKraus S π P T) t
              (Matrix.diagonal (fun z => (π.prob z : ℂ) * (g z : ℂ)))) x x) =
      ((cesaroDirichletEnergy S π.prob t g : ℝ) : ℂ) := by
  rw [compiled_cesaro_idealStepKraus_stationaryInner_eq S π C P hC hP k T hT t g g]
  unfold cesaroDirichletEnergy
  push_cast
  rfl

/-- Weighted diagonal approximation bound between the quantum compiled-Cesàro Dirichlet energy
estimator `((stationaryInner π.prob g g : ℝ) : ℂ) - ∑ x, (g x : ℂ) * (compiledCesaroChannel K t D_g) x x`
and the classical Cesàro Dirichlet energy `((cesaroDirichletEnergy S π.prob t g : ℝ) : ℂ)`. -/
theorem compiled_cesaro_cesaroDirichletEnergy_approx {n r : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (K : Fin (2 ^ r) → Matrix (Fin n) (Fin n) ℂ)
    (t : ℕ) (g : Fin n → ℝ) :
    ‖(((stationaryInner π.prob g g : ℝ) : ℂ) -
        (∑ x : Fin n,
          (g x : ℂ) *
            (compiledCesaroChannel K t
              (Matrix.diagonal (fun z => (π.prob z : ℂ) * (g z : ℂ)))) x x)) -
      ((cesaroDirichletEnergy S π.prob t g : ℝ) : ℂ)‖ ≤
      ∑ x : Fin n,
        |g x| *
          ‖(compiledCesaroChannel K t
              (Matrix.diagonal (fun z => (π.prob z : ℂ) * (g z : ℂ)))) x x -
            (cesaroLift S π t
              (Matrix.diagonal (fun z => (π.prob z : ℂ) * (g z : ℂ)))) x x‖ := by
  have hneg :
      (((stationaryInner π.prob g g : ℝ) : ℂ) -
          (∑ x : Fin n,
            (g x : ℂ) *
              (compiledCesaroChannel K t
                (Matrix.diagonal (fun z => (π.prob z : ℂ) * (g z : ℂ)))) x x)) -
        ((cesaroDirichletEnergy S π.prob t g : ℝ) : ℂ) =
      -((∑ x : Fin n,
            (g x : ℂ) *
              (compiledCesaroChannel K t
                (Matrix.diagonal (fun z => (π.prob z : ℂ) * (g z : ℂ)))) x x) -
        ((stationaryInner π.prob g (cesaroKernelAct S t g) : ℝ) : ℂ)) := by
    unfold cesaroDirichletEnergy
    push_cast
    ring
  rw [hneg, norm_neg]
  exact compiled_cesaro_stationaryInner_approx S π K t g g

/-- Logarithmic precision budget (`trajectoryCompilationPrecision t B_M K ≤ k`) for compiled
Cesàro tracking of `cesaroDirichletEnergy S π.prob t g`:
if each step $s \in \{0, \dots, t\}$ and diagonal index $x \in \mathrm{Fin}\,n$ satisfies
`‖(((stepKrausChannel K_comp)^[s]) D_g - ((weightedLift S π)^[s]) D_g) x x‖ ≤ δ_t`
with `δ_t ≤ (t : ℝ) * ((2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2)))`, then the compiled Cesàro
Dirichlet energy error is at most `(∑ x : Fin n, |g x|) * (1 / 2 : ℝ) ^ (K + 1)`. -/
theorem compiled_cesaro_cesaroDirichletEnergy_precision_budget {n r : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (K_comp : Fin (2 ^ r) → Matrix (Fin n) (Fin n) ℂ)
    {t B_M K k : ℕ}
    (hk : trajectoryCompilationPrecision t B_M K ≤ k)
    (δ_t : ℝ)
    (hδ_t : δ_t ≤ (t : ℝ) * ((2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2))))
    (g : Fin n → ℝ)
    (hstep : ∀ x : Fin n, ∀ s ∈ Finset.range (t + 1),
      ‖(((stepKrausChannel K_comp)^[s])
          (Matrix.diagonal (fun z => (π.prob z : ℂ) * (g z : ℂ))) -
        ((weightedLift S π)^[s])
          (Matrix.diagonal (fun z => (π.prob z : ℂ) * (g z : ℂ)))) x x‖ ≤ δ_t) :
    ‖(((stationaryInner π.prob g g : ℝ) : ℂ) -
        (∑ x : Fin n,
          (g x : ℂ) *
            (compiledCesaroChannel K_comp t
              (Matrix.diagonal (fun z => (π.prob z : ℂ) * (g z : ℂ)))) x x)) -
      ((cesaroDirichletEnergy S π.prob t g : ℝ) : ℂ)‖ ≤
      (∑ x : Fin n, |g x|) * (1 / 2 : ℝ) ^ (K + 1) := by
  have hneg :
      (((stationaryInner π.prob g g : ℝ) : ℂ) -
          (∑ x : Fin n,
            (g x : ℂ) *
              (compiledCesaroChannel K_comp t
                (Matrix.diagonal (fun z => (π.prob z : ℂ) * (g z : ℂ)))) x x)) -
        ((cesaroDirichletEnergy S π.prob t g : ℝ) : ℂ) =
      -((∑ x : Fin n,
            (g x : ℂ) *
              (compiledCesaroChannel K_comp t
                (Matrix.diagonal (fun z => (π.prob z : ℂ) * (g z : ℂ)))) x x) -
        ((stationaryInner π.prob g (cesaroKernelAct S t g) : ℝ) : ℂ)) := by
    unfold cesaroDirichletEnergy
    push_cast
    ring
  rw [hneg, norm_neg]
  exact compiled_cesaro_stationaryInner_precision_budget S π K_comp hk δ_t hδ_t g g hstep

/-! ## Section 4: Master Shared-Register Even-Power & Iterated Dirichlet Synthesis + Canonical `Fin 3` Specialization -/

/-- Flagship Wave 21A master synthesis for `lazyRefreshSource S π (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1`
compiled on the shared physical register from `lazyRefreshRationalCoupling C π_q α_lazy_q α_ref_q`
and `lazyRefreshRationalKernel P π_q α_lazy_q α_ref_q`:
at `t := quantitativeMixingSteps N_ε B_c (K + 1)` under
`trajectoryCompilationPrecision t B_M K ≤ k`, unifies:
1. Rational and real detailed balance, complete positivity, and simultaneous aperiodicity + Doeblin
   diagonal lower bound `(1 - α_ref_q) * α_lazy_q + α_ref_q * π.prob x ≤ S_lr.kernel x x`,
2. Zero quantum queries, legality, unitarity, and explicit gate bill for `allStatesBankWord`,
3. Cumulative sector-block and effective-coupling precision `≤ (1 / 2) ^ (K + 1)` + ideal and
   physical trajectory half-trace convergence `≤ (1 / 2) ^ (K + 1)` and `≤ (1 / 2) ^ K`,
4. Reversible even-power positivity `0 ≤ ⟨f, P_{lr}^{2t} f⟩_π`, the $2t$-step variance identity
   `Var_π(P_{lr}^t f) = ⟨f, P_{lr}^{2t} f⟩_π - (𝔼_π[f])^2`, two-sided sandwich and antitonicity,
   the $2t$-step iterated Dirichlet energy variance-relaxation identity
   `iterDirichletEnergy S_lr π.prob (2 * t) f = Var_π(f) - Var_π(P_{lr}^t f)`, non-negativity,
   monotonicity, explicit geometric lower bound `(1 - (1 - α_ref_q) ^ (2 * t)) * Var_π(f)`, and
   Cesàro time-average decomposition of `cesaroDirichletEnergy`,
5. Exact ideal compiled-Cesàro diagonal observable intertwining and Cesàro Dirichlet energy
   identity `((⟨g, g⟩_π : ℝ) : ℂ) - ∑ x, (g x : ℂ) * (compiledCesaroChannel K_ideal t D_g) x x = ((cesaroDirichletEnergy S_lr π.prob t g : ℝ) : ℂ)`,
6. Weighted diagonal compiled-Cesàro Dirichlet energy approximation bound
   `compiled_cesaro_cesaroDirichletEnergy_approx`,
7. Logarithmic precision-budgeted compiled Cesàro Dirichlet energy tracking
   `≤ (∑ x : Fin n, |g x|) * (1 / 2) ^ (K + 1)`. -/
theorem sharedRationalEvenPowerAndIteratedDirichlet_master_synthesis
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
    let P_lr := lazyRefreshRationalKernel P π_q α_lazy_q α_ref_q
    let r := T.registerBits
    let hn_r : n ≤ 2 ^ r :=
      (compileTargets_endpoint n (lazyRefreshRationalCoupling C π_q α_lazy_q α_ref_q)
        P_lr k T hT).2.2.2.2.1
    let w := allStatesBankWord s r q checked
    let U := allStatesBankIdealMatrix s r q checked
    let t := quantitativeMixingSteps N_ε B_c (K + 1)
    let K_comp := compiledStepKraus S_lr π_lr hn_r checked
    let K_ideal := idealStepKraus S_lr π_lr P_lr T
    (IsRationalDetailedBalanced P_lr π_q ∧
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
    (∀ f : Fin n → ℝ,
      0 ≤ stationaryInner π.prob f (iterKernelAct S_lr (2 * t) f) ∧
      stationaryVariance π.prob (iterKernelAct S_lr t f) =
        stationaryInner π.prob f (iterKernelAct S_lr (2 * t) f) -
          (stationaryExpectation π.prob f) ^ 2 ∧
      (stationaryExpectation π.prob f) ^ 2 ≤
        stationaryInner π.prob f (iterKernelAct S_lr (2 * t) f) ∧
      stationaryInner π.prob f (iterKernelAct S_lr (2 * t) f) ≤
        stationaryInner π.prob f f ∧
      iterDirichletEnergy S_lr π.prob (2 * t) f =
        stationaryVariance π.prob f - stationaryVariance π.prob (iterKernelAct S_lr t f) ∧
      0 ≤ iterDirichletEnergy S_lr π.prob (2 * t) f ∧
      iterDirichletEnergy S_lr π.prob (2 * t) f ≤ stationaryVariance π.prob f ∧
      (∀ {m : ℕ}, m ≤ t →
        iterDirichletEnergy S_lr π.prob (2 * m) f ≤
          iterDirichletEnergy S_lr π.prob (2 * t) f) ∧
      (1 - (1 - (α_ref_q : ℝ)) ^ (2 * t)) * stationaryVariance π.prob f ≤
        iterDirichletEnergy S_lr π.prob (2 * t) f ∧
      cesaroDirichletEnergy S_lr (fun x => (π_q x : ℝ)) t f =
        (t + 1 : ℝ)⁻¹ *
          ∑ m ∈ Finset.range (t + 1), iterDirichletEnergy S_lr (fun x => (π_q x : ℝ)) m f) ∧
    (∀ g : Fin n → ℝ,
      diagPart
          (compiledCesaroChannel K_ideal t
            (Matrix.diagonal (fun y => (π.prob y : ℂ) * (g y : ℂ)))) =
        Matrix.diagonal (fun a => ((π.prob a * cesaroKernelAct S_lr t g a : ℝ) : ℂ)) ∧
      ((stationaryInner π.prob g g : ℝ) : ℂ) -
          (∑ x : Fin n,
            (g x : ℂ) *
              (compiledCesaroChannel K_ideal t
                (Matrix.diagonal (fun z => (π.prob z : ℂ) * (g z : ℂ)))) x x) =
        ((cesaroDirichletEnergy S_lr π.prob t g : ℝ) : ℂ)) ∧
    (∀ g : Fin n → ℝ,
      ‖(((stationaryInner π.prob g g : ℝ) : ℂ) -
          (∑ x : Fin n,
            (g x : ℂ) *
              (compiledCesaroChannel K_comp t
                (Matrix.diagonal (fun z => (π.prob z : ℂ) * (g z : ℂ)))) x x)) -
        ((cesaroDirichletEnergy S_lr π.prob t g : ℝ) : ℂ)‖ ≤
        ∑ x : Fin n,
          |g x| *
            ‖(compiledCesaroChannel K_comp t
                (Matrix.diagonal (fun z => (π.prob z : ℂ) * (g z : ℂ)))) x x -
              (cesaroLift S_lr π_lr t
                (Matrix.diagonal (fun z => (π.prob z : ℂ) * (g z : ℂ)))) x x‖) ∧
    (∀ (δ_t : ℝ),
      δ_t ≤ (t : ℝ) * ((2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2))) →
      ∀ g : Fin n → ℝ,
        (∀ x : Fin n, ∀ m ∈ Finset.range (t + 1),
          ‖(((stepKrausChannel K_comp)^[m])
              (Matrix.diagonal (fun z => (π.prob z : ℂ) * (g z : ℂ))) -
            ((weightedLift S_lr π_lr)^[m])
              (Matrix.diagonal (fun z => (π.prob z : ℂ) * (g z : ℂ)))) x x‖ ≤ δ_t) →
        ‖(((stationaryInner π.prob g g : ℝ) : ℂ) -
            (∑ x : Fin n,
              (g x : ℂ) *
                (compiledCesaroChannel K_comp t
                  (Matrix.diagonal (fun z => (π.prob z : ℂ) * (g z : ℂ)))) x x)) -
          ((cesaroDirichletEnergy S_lr π.prob t g : ℝ) : ℂ)‖ ≤
          (∑ x : Fin n, |g x|) * (1 / 2 : ℝ) ^ (K + 1)) := by
  dsimp only
  let S_lr := lazyRefreshSource S π (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1
  let π_lr := lazyRefreshLaw S π (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1
  have hC_lr := lazyRefreshRationalCoupling_cast S π C hC π_q hπ α_lazy_q α_ref_q hl0 hl1 hr0 hr1
  have hP_lr := lazyRefreshRationalKernel_cast S π P hP π_q hπ α_lazy_q α_ref_q hl0 hl1 hr0 hr1
  have hDB_lr_q := isRationalDetailedBalanced_lazyRefreshRationalKernel α_lazy_q α_ref_q hDB_q
  have h20 := sharedRationalRayleighQuotientAndSpectral_master_synthesis (R := R)
    S π hCP C P π_q hC hP hπ hDB_q α_lazy_q α_ref_q hl0 hl1 hr0 hr1
    hk T hT s q hq hs hn_s checked hchk hN hC0 hCB hmass
    A hA htr Enc hEnc Φ_step hcontract δ_step hlocal hδ_step
  dsimp only at h20
  rcases h20 with ⟨hDB_part, hcirc_part, htraj_part, _, hideal_part, _, _⟩
  refine ⟨hDB_part, hcirc_part, htraj_part,
    fun f =>
      ⟨stationaryInner_iterKernelAct_two_mul_nonneg_of_rationalDetailedBalanced
         S_lr π_lr _ π_q hP_lr hπ hDB_lr_q _ f,
       stationaryVariance_iterKernelAct_eq_stationaryInner_two_mul_of_rationalDetailedBalanced
         S_lr π_lr _ π_q hP_lr hπ hDB_lr_q _ f,
       sq_stationaryExpectation_le_stationaryInner_iterKernelAct_two_mul_of_rationalDetailedBalanced
         S_lr π_lr _ π_q hP_lr hπ hDB_lr_q _ f,
       stationaryInner_iterKernelAct_two_mul_le_self_of_rationalDetailedBalanced
         S_lr π_lr _ π_q hP_lr hπ hDB_lr_q _ f,
       iterDirichletEnergy_two_mul_eq_variance_diff_of_rationalDetailedBalanced
         S_lr π_lr _ π_q hP_lr hπ hDB_lr_q _ f,
       iterDirichletEnergy_two_mul_nonneg_of_rationalDetailedBalanced
         S_lr π_lr _ π_q hP_lr hπ hDB_lr_q _ f,
       iterDirichletEnergy_two_mul_le_stationaryVariance_of_rationalDetailedBalanced
         S_lr π_lr _ π_q hP_lr hπ hDB_lr_q _ f,
       fun hm =>
         iterDirichletEnergy_two_mul_mono_of_rationalDetailedBalanced
           S_lr π_lr _ π_q hP_lr hπ hDB_lr_q hm f,
       iterDirichletEnergy_two_mul_of_lazyRefreshRationalCast_ge
         S S_lr π P π_q hP hπ hDB_q α_lazy_q α_ref_q hl0 hl1 hr0 hr1 hP_lr _ f,
       cesaroDirichletEnergy_eq_cesaro_iterDirichletEnergy_of_rationalCast S_lr π_q _ f⟩,
    fun g =>
      ⟨(hideal_part g g).1,
       compiled_cesaro_idealStepKraus_cesaroDirichletEnergy_eq
         S_lr π_lr _ _ hC_lr hP_lr k T hT _ g⟩,
    fun g =>
      compiled_cesaro_cesaroDirichletEnergy_approx S_lr π_lr _ _ g,
    fun δ_t hδ_t g hstep =>
      compiled_cesaro_cesaroDirichletEnergy_precision_budget
        S_lr π_lr _ hk δ_t hδ_t g hstep⟩

/-- Concrete `Fin 3` instantiation of `sharedRationalEvenPowerAndIteratedDirichlet_master_synthesis`
for `lazyRefreshSwapRationalCoupling3 α_lazy_q α_ref_q` (`swapSource3`, `swapLaw3`,
`B_c = 2`, `C_dom = 3 ≤ 2 ^ 2`):
combines the $m$-step exponential survival bound `≤ if x = y then 0 else (1 - α_ref_q) ^ m`
with all 7 master conclusions of `sharedRationalEvenPowerAndIteratedDirichlet_master_synthesis` at
`t := quantitativeMixingSteps N_ε 2 (K + 1)`. -/
theorem sharedRationalRefreshSwap3_evenPowerDirichlet_synthesis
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
    let P_lr := lazyRefreshSwapRationalKernel3 α_lazy_q α_ref_q
    let r := T.registerBits
    let hn_r : 3 ≤ 2 ^ r :=
      (compileTargets_endpoint 3 (lazyRefreshSwapRationalCoupling3 α_lazy_q α_ref_q)
        P_lr k T hT).2.2.2.2.1
    let w := allStatesBankWord s r q checked
    let U := allStatesBankIdealMatrix s r q checked
    let t := quantitativeMixingSteps N_ε 2 (K + 1)
    let K_comp := compiledStepKraus S_lr π_lr hn_r checked
    let K_ideal := idealStepKraus S_lr π_lr P_lr T
    (∀ (m : ℕ) (x y : Fin 3),
      SourcePair.survival S_lr m x y ≤ if x = y then 0 else (1 - (α_ref_q : ℝ)) ^ m) ∧
    (IsRationalDetailedBalanced P_lr uniformRationalProb3 ∧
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
    (∀ f : Fin 3 → ℝ,
      0 ≤ stationaryInner swapLaw3.prob f (iterKernelAct S_lr (2 * t) f) ∧
      stationaryVariance swapLaw3.prob (iterKernelAct S_lr t f) =
        stationaryInner swapLaw3.prob f (iterKernelAct S_lr (2 * t) f) -
          (stationaryExpectation swapLaw3.prob f) ^ 2 ∧
      (stationaryExpectation swapLaw3.prob f) ^ 2 ≤
        stationaryInner swapLaw3.prob f (iterKernelAct S_lr (2 * t) f) ∧
      stationaryInner swapLaw3.prob f (iterKernelAct S_lr (2 * t) f) ≤
        stationaryInner swapLaw3.prob f f ∧
      iterDirichletEnergy S_lr swapLaw3.prob (2 * t) f =
        stationaryVariance swapLaw3.prob f -
          stationaryVariance swapLaw3.prob (iterKernelAct S_lr t f) ∧
      0 ≤ iterDirichletEnergy S_lr swapLaw3.prob (2 * t) f ∧
      iterDirichletEnergy S_lr swapLaw3.prob (2 * t) f ≤
        stationaryVariance swapLaw3.prob f ∧
      (∀ {m : ℕ}, m ≤ t →
        iterDirichletEnergy S_lr swapLaw3.prob (2 * m) f ≤
          iterDirichletEnergy S_lr swapLaw3.prob (2 * t) f) ∧
      (1 - (1 - (α_ref_q : ℝ)) ^ (2 * t)) * stationaryVariance swapLaw3.prob f ≤
        iterDirichletEnergy S_lr swapLaw3.prob (2 * t) f ∧
      cesaroDirichletEnergy S_lr (fun x => (uniformRationalProb3 x : ℝ)) t f =
        (t + 1 : ℝ)⁻¹ *
          ∑ m ∈ Finset.range (t + 1),
            iterDirichletEnergy S_lr (fun x => (uniformRationalProb3 x : ℝ)) m f) ∧
    (∀ g : Fin 3 → ℝ,
      diagPart
          (compiledCesaroChannel K_ideal t
            (Matrix.diagonal (fun y => (swapLaw3.prob y : ℂ) * (g y : ℂ)))) =
        Matrix.diagonal (fun a => ((swapLaw3.prob a * cesaroKernelAct S_lr t g a : ℝ) : ℂ)) ∧
      ((stationaryInner swapLaw3.prob g g : ℝ) : ℂ) -
          (∑ x : Fin 3,
            (g x : ℂ) *
              (compiledCesaroChannel K_ideal t
                (Matrix.diagonal (fun z => (swapLaw3.prob z : ℂ) * (g z : ℂ)))) x x) =
        ((cesaroDirichletEnergy S_lr swapLaw3.prob t g : ℝ) : ℂ)) ∧
    (∀ g : Fin 3 → ℝ,
      ‖(((stationaryInner swapLaw3.prob g g : ℝ) : ℂ) -
          (∑ x : Fin 3,
            (g x : ℂ) *
              (compiledCesaroChannel K_comp t
                (Matrix.diagonal (fun z => (swapLaw3.prob z : ℂ) * (g z : ℂ)))) x x)) -
        ((cesaroDirichletEnergy S_lr swapLaw3.prob t g : ℝ) : ℂ)‖ ≤
        ∑ x : Fin 3,
          |g x| *
            ‖(compiledCesaroChannel K_comp t
                (Matrix.diagonal (fun z => (swapLaw3.prob z : ℂ) * (g z : ℂ)))) x x -
              (cesaroLift S_lr π_lr t
                (Matrix.diagonal (fun z => (swapLaw3.prob z : ℂ) * (g z : ℂ)))) x x‖) ∧
    (∀ (δ_t : ℝ),
      δ_t ≤ (t : ℝ) * ((2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2))) →
      ∀ g : Fin 3 → ℝ,
        (∀ x : Fin 3, ∀ m ∈ Finset.range (t + 1),
          ‖(((stepKrausChannel K_comp)^[m])
              (Matrix.diagonal (fun z => (swapLaw3.prob z : ℂ) * (g z : ℂ))) -
            ((weightedLift S_lr π_lr)^[m])
              (Matrix.diagonal (fun z => (swapLaw3.prob z : ℂ) * (g z : ℂ)))) x x‖ ≤ δ_t) →
        ‖(((stationaryInner swapLaw3.prob g g : ℝ) : ℂ) -
            (∑ x : Fin 3,
              (g x : ℂ) *
                (compiledCesaroChannel K_comp t
                  (Matrix.diagonal (fun z => (swapLaw3.prob z : ℂ) * (g z : ℂ)))) x x)) -
          ((cesaroDirichletEnergy S_lr swapLaw3.prob t g : ℝ) : ℂ)‖ ≤
          (∑ x : Fin 3, |g x|) * (1 / 2 : ℝ) ^ (K + 1)) := by
  dsimp only
  have hmass : ∀ x : Fin 3, 1 ≤ (3 : ℝ) * swapLaw3.prob x := by
    intro x
    norm_num [swapLaw3]
  have hsyn := sharedRationalEvenPowerAndIteratedDirichlet_master_synthesis (R := R)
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
  (stationaryInner_iterKernelAct_two_mul_nonneg_of_rationalDetailedBalanced
   stationaryVariance_iterKernelAct_eq_stationaryInner_two_mul_of_rationalDetailedBalanced
   sq_stationaryExpectation_le_stationaryInner_iterKernelAct_two_mul_of_rationalDetailedBalanced
   stationaryInner_iterKernelAct_two_mul_le_self_of_rationalDetailedBalanced
   stationaryInner_iterKernelAct_two_mul_anti_of_rationalDetailedBalanced
   iterDirichletEnergy_of_rationalCast
   iterDirichletEnergy_two_mul_eq_variance_diff_of_rationalDetailedBalanced
   iterDirichletEnergy_two_mul_nonneg_of_rationalDetailedBalanced
   iterDirichletEnergy_two_mul_le_stationaryVariance_of_rationalDetailedBalanced
   iterDirichletEnergy_two_mul_mono_of_rationalDetailedBalanced
   iterDirichletEnergy_two_mul_of_refreshRationalCast_ge
   iterDirichletEnergy_two_mul_of_lazyRefreshRationalCast_ge
   cesaroDirichletEnergy_of_rationalCast
   cesaroDirichletEnergy_eq_cesaro_iterDirichletEnergy_of_rationalCast
   compiled_cesaro_idealStepKraus_cesaroDirichletEnergy_eq
   compiled_cesaro_cesaroDirichletEnergy_approx
   compiled_cesaro_cesaroDirichletEnergy_precision_budget
   sharedRationalEvenPowerAndIteratedDirichlet_master_synthesis
   sharedRationalRefreshSwap3_evenPowerDirichlet_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.SharedRationalChannel

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General

export DyadicPattern
  (stationaryInner_iterKernelAct_two_mul_nonneg_of_rationalDetailedBalanced
   stationaryVariance_iterKernelAct_eq_stationaryInner_two_mul_of_rationalDetailedBalanced
   sq_stationaryExpectation_le_stationaryInner_iterKernelAct_two_mul_of_rationalDetailedBalanced
   stationaryInner_iterKernelAct_two_mul_le_self_of_rationalDetailedBalanced
   stationaryInner_iterKernelAct_two_mul_anti_of_rationalDetailedBalanced
   iterDirichletEnergy_of_rationalCast
   iterDirichletEnergy_two_mul_eq_variance_diff_of_rationalDetailedBalanced
   iterDirichletEnergy_two_mul_nonneg_of_rationalDetailedBalanced
   iterDirichletEnergy_two_mul_le_stationaryVariance_of_rationalDetailedBalanced
   iterDirichletEnergy_two_mul_mono_of_rationalDetailedBalanced
   iterDirichletEnergy_two_mul_of_refreshRationalCast_ge
   iterDirichletEnergy_two_mul_of_lazyRefreshRationalCast_ge
   cesaroDirichletEnergy_of_rationalCast
   cesaroDirichletEnergy_eq_cesaro_iterDirichletEnergy_of_rationalCast
   compiled_cesaro_idealStepKraus_cesaroDirichletEnergy_eq
   compiled_cesaro_cesaroDirichletEnergy_approx
   compiled_cesaro_cesaroDirichletEnergy_precision_budget
   sharedRationalEvenPowerAndIteratedDirichlet_master_synthesis
   sharedRationalRefreshSwap3_evenPowerDirichlet_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization.General

namespace QuantumAlgorithmResearch.CouplingCPCharacterization

export QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern
  (stationaryInner_iterKernelAct_two_mul_nonneg_of_rationalDetailedBalanced
   stationaryVariance_iterKernelAct_eq_stationaryInner_two_mul_of_rationalDetailedBalanced
   sq_stationaryExpectation_le_stationaryInner_iterKernelAct_two_mul_of_rationalDetailedBalanced
   stationaryInner_iterKernelAct_two_mul_le_self_of_rationalDetailedBalanced
   stationaryInner_iterKernelAct_two_mul_anti_of_rationalDetailedBalanced
   iterDirichletEnergy_of_rationalCast
   iterDirichletEnergy_two_mul_eq_variance_diff_of_rationalDetailedBalanced
   iterDirichletEnergy_two_mul_nonneg_of_rationalDetailedBalanced
   iterDirichletEnergy_two_mul_le_stationaryVariance_of_rationalDetailedBalanced
   iterDirichletEnergy_two_mul_mono_of_rationalDetailedBalanced
   iterDirichletEnergy_two_mul_of_refreshRationalCast_ge
   iterDirichletEnergy_two_mul_of_lazyRefreshRationalCast_ge
   cesaroDirichletEnergy_of_rationalCast
   cesaroDirichletEnergy_eq_cesaro_iterDirichletEnergy_of_rationalCast
   compiled_cesaro_idealStepKraus_cesaroDirichletEnergy_eq
   compiled_cesaro_cesaroDirichletEnergy_approx
   compiled_cesaro_cesaroDirichletEnergy_precision_budget
   sharedRationalEvenPowerAndIteratedDirichlet_master_synthesis
   sharedRationalRefreshSwap3_evenPowerDirichlet_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.RationalLDL

export QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern
  (stationaryInner_iterKernelAct_two_mul_nonneg_of_rationalDetailedBalanced
   stationaryVariance_iterKernelAct_eq_stationaryInner_two_mul_of_rationalDetailedBalanced
   sq_stationaryExpectation_le_stationaryInner_iterKernelAct_two_mul_of_rationalDetailedBalanced
   stationaryInner_iterKernelAct_two_mul_le_self_of_rationalDetailedBalanced
   stationaryInner_iterKernelAct_two_mul_anti_of_rationalDetailedBalanced
   iterDirichletEnergy_of_rationalCast
   iterDirichletEnergy_two_mul_eq_variance_diff_of_rationalDetailedBalanced
   iterDirichletEnergy_two_mul_nonneg_of_rationalDetailedBalanced
   iterDirichletEnergy_two_mul_le_stationaryVariance_of_rationalDetailedBalanced
   iterDirichletEnergy_two_mul_mono_of_rationalDetailedBalanced
   iterDirichletEnergy_two_mul_of_refreshRationalCast_ge
   iterDirichletEnergy_two_mul_of_lazyRefreshRationalCast_ge
   cesaroDirichletEnergy_of_rationalCast
   cesaroDirichletEnergy_eq_cesaro_iterDirichletEnergy_of_rationalCast
   compiled_cesaro_idealStepKraus_cesaroDirichletEnergy_eq
   compiled_cesaro_cesaroDirichletEnergy_approx
   compiled_cesaro_cesaroDirichletEnergy_precision_budget
   sharedRationalEvenPowerAndIteratedDirichlet_master_synthesis
   sharedRationalRefreshSwap3_evenPowerDirichlet_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization.RationalLDL
