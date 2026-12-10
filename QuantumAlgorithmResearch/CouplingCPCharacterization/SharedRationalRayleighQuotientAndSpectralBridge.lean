import QuantumAlgorithmResearch.CouplingCPCharacterization.SharedRationalCesaroObservableAndVarianceBridge
import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralReversibleRayleighQuotientAndSpectralGap
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.AdaptiveCP.BranchTrace

/-! # Shared-register rational Rayleigh quotients, reversible $L^2(\pi)$ self-adjointness, polarized Dirichlet forms, and compiled Cesàro inner-product tracking

This module connects the stationary weighted Hilbert inner product `stationaryInner`, reversible
self-adjointness of `kernelAct`/`iterKernelAct`/`cesaroKernelAct`, the polarized Dirichlet form
`dirichletBilinear`, and the Rayleigh-quotient Poincaré equivalence
(`GeneralReversibleRayleighQuotientAndSpectralGap`) with the shared-register rational compilation
pipeline and compiled Cesàro observable tracking
(`SharedRationalCesaroObservableAndVarianceBridge`):

1. **Rational-Cast Stationary Inner Product & Reversible Self-Adjointness from `IsRationalDetailedBalanced`**:
   - Proves `stationaryInner_of_rationalCast` and
     `stationaryVariance_eq_stationaryInner_sub_sq_of_rationalCast`.
   - Proves directly from `IsRationalDetailedBalanced P π_q`:
     `stationaryInner_kernelAct_selfAdjoint_of_rationalDetailedBalanced`,
     `stationaryInner_iterKernelAct_selfAdjoint_of_rationalDetailedBalanced`,
     `stationaryInner_iterKernelAct_self_eq_two_mul_of_rationalDetailedBalanced`, and
     `stationaryInner_cesaroKernelAct_selfAdjoint_of_rationalDetailedBalanced`.
2. **Rational-Cast Polarized Dirichlet Form & Explicit Rayleigh Quotient Upper Bounds**:
   - Proves `dirichletBilinear_of_rationalCast`,
     `dirichletForm_eq_stationaryInner_sub_kernelAct_of_rationalCast`,
     `dirichletBilinear_eq_stationaryInner_sub_kernelAct_of_rationalDetailedBalanced`, and
     `poincare_iff_rayleigh_upper_bound_of_rationalCast`.
   - Proves explicit Rayleigh covariance upper bounds:
     `rayleigh_upper_bound_of_refreshRationalCast`,
     `rayleigh_upper_bound_of_lazyRefreshRationalCast`,
     `rayleigh_upper_bound_of_lazyRefreshRationalCast_sharpened`, and
     `rayleigh_upper_bound_of_twoWayRationalCast`.
3. **Compiled `compiledCesaroChannel` Diagonal Observable Inner-Product Tracking & Precision Budget**:
   - Proves `compiled_cesaro_stationaryInner_approx` and
     `compiled_cesaro_stationaryInner_precision_budget` (`≤ (∑ x, |f x|) * (1 / 2) ^ (K + 1)`).
4. **Master Shared-Register Rayleigh Quotient & Spectral Synthesis + Canonical `Fin 3` Specialization**:
   - Proves `sharedRationalRayleighQuotientAndSpectral_master_synthesis` and its concrete `Fin 3`
     instantiation `sharedRationalRefreshSwap3_rayleigh_synthesis`.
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
open QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
open QuantumAlgorithmResearch.CouplingCPCharacterization.RationalLDL
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator Kronecker ComplexOrder

/-! ## Section 1: Rational-Cast Stationary Inner Product & Reversible Self-Adjointness from `IsRationalDetailedBalanced` -/

/-- Expression of `stationaryInner π_prob f g` via a rational stationary distribution
`π_q : Fin n → ℚ` casting to `π_prob`. -/
theorem stationaryInner_of_rationalCast {n : ℕ}
    (π_prob : Fin n → ℝ) (π_q : Fin n → ℚ)
    (hπ : ∀ x : Fin n, (π_q x : ℝ) = π_prob x)
    (f g : Fin n → ℝ) :
    stationaryInner π_prob f g = ∑ x : Fin n, (π_q x : ℝ) * f x * g x := by
  unfold stationaryInner
  apply Finset.sum_congr rfl
  intro x _
  rw [hπ x]

/-- Inner-product representation of `stationaryVariance` with respect to a rational stationary
distribution `fun x => (π_q x : ℝ)` casting to `π.prob`. -/
theorem stationaryVariance_eq_stationaryInner_sub_sq_of_rationalCast {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (π_q : Fin n → ℚ) (hπ : ∀ x : Fin n, (π_q x : ℝ) = π.prob x)
    (f : Fin n → ℝ) :
    stationaryVariance (fun x => (π_q x : ℝ)) f =
      stationaryInner (fun x => (π_q x : ℝ)) f f -
        (stationaryExpectation (fun x => (π_q x : ℝ)) f) ^ 2 := by
  have hprob : (fun x => (π_q x : ℝ)) = π.prob := by
    ext x
    exact hπ x
  rw [hprob]
  exact stationaryVariance_eq_stationaryInner_sub_sq π.normalized f

/-- Self-adjointness of `kernelAct S` with respect to `stationaryInner π_prob` derived directly
from rational detailed balance `IsRationalDetailedBalanced P π_q`. -/
theorem stationaryInner_kernelAct_selfAdjoint_of_rationalDetailedBalanced {n : ℕ}
    (S : CouplingSource (Fin n)) (π_prob : Fin n → ℝ)
    (P : Fin n → Fin n → ℚ) (π_q : Fin n → ℚ)
    (hP : ∀ a x : Fin n, (P a x : ℝ) = S.kernel a x)
    (hπ : ∀ x : Fin n, (π_q x : ℝ) = π_prob x)
    (hDB_q : IsRationalDetailedBalanced P π_q)
    (f g : Fin n → ℝ) :
    stationaryInner π_prob f (kernelAct S g) =
      stationaryInner π_prob (kernelAct S f) g :=
  stationaryInner_kernelAct_selfAdjoint S π_prob
    (detailedBalanced_of_isRationalDetailedBalanced S π_prob P π_q hP hπ hDB_q) f g

/-- Self-adjointness of `iterKernelAct S t` with respect to `stationaryInner π_prob` derived
directly from rational detailed balance `IsRationalDetailedBalanced P π_q`. -/
theorem stationaryInner_iterKernelAct_selfAdjoint_of_rationalDetailedBalanced {n : ℕ}
    (S : CouplingSource (Fin n)) (π_prob : Fin n → ℝ)
    (P : Fin n → Fin n → ℚ) (π_q : Fin n → ℚ)
    (hP : ∀ a x : Fin n, (P a x : ℝ) = S.kernel a x)
    (hπ : ∀ x : Fin n, (π_q x : ℝ) = π_prob x)
    (hDB_q : IsRationalDetailedBalanced P π_q)
    (t : ℕ) (f g : Fin n → ℝ) :
    stationaryInner π_prob f (iterKernelAct S t g) =
      stationaryInner π_prob (iterKernelAct S t f) g :=
  stationaryInner_iterKernelAct_selfAdjoint S π_prob
    (detailedBalanced_of_isRationalDetailedBalanced S π_prob P π_q hP hπ hDB_q) t f g

/-- $2t$-step reversible norm-square identity `⟨P^t f, P^t f⟩_π = ⟨f, P^{2t} f⟩_π` derived
directly from rational detailed balance `IsRationalDetailedBalanced P π_q`. -/
theorem stationaryInner_iterKernelAct_self_eq_two_mul_of_rationalDetailedBalanced {n : ℕ}
    (S : CouplingSource (Fin n)) (π_prob : Fin n → ℝ)
    (P : Fin n → Fin n → ℚ) (π_q : Fin n → ℚ)
    (hP : ∀ a x : Fin n, (P a x : ℝ) = S.kernel a x)
    (hπ : ∀ x : Fin n, (π_q x : ℝ) = π_prob x)
    (hDB_q : IsRationalDetailedBalanced P π_q)
    (t : ℕ) (f : Fin n → ℝ) :
    stationaryInner π_prob (iterKernelAct S t f) (iterKernelAct S t f) =
      stationaryInner π_prob f (iterKernelAct S (2 * t) f) :=
  stationaryInner_iterKernelAct_self_eq_two_mul S π_prob
    (detailedBalanced_of_isRationalDetailedBalanced S π_prob P π_q hP hπ hDB_q) t f

/-- Self-adjointness of `cesaroKernelAct S t` with respect to `stationaryInner π_prob` derived
directly from rational detailed balance `IsRationalDetailedBalanced P π_q`. -/
theorem stationaryInner_cesaroKernelAct_selfAdjoint_of_rationalDetailedBalanced {n : ℕ}
    (S : CouplingSource (Fin n)) (π_prob : Fin n → ℝ)
    (P : Fin n → Fin n → ℚ) (π_q : Fin n → ℚ)
    (hP : ∀ a x : Fin n, (P a x : ℝ) = S.kernel a x)
    (hπ : ∀ x : Fin n, (π_q x : ℝ) = π_prob x)
    (hDB_q : IsRationalDetailedBalanced P π_q)
    (t : ℕ) (f g : Fin n → ℝ) :
    stationaryInner π_prob f (cesaroKernelAct S t g) =
      stationaryInner π_prob (cesaroKernelAct S t f) g :=
  stationaryInner_cesaroKernelAct_selfAdjoint S π_prob
    (detailedBalanced_of_isRationalDetailedBalanced S π_prob P π_q hP hπ hDB_q) t f g


/-! ## Section 2: Rational-Cast Polarized Dirichlet Form & Explicit Rayleigh Quotient Upper Bounds -/

/-- Expression of the polarized Dirichlet form `dirichletBilinear S π_prob f g` via rational
kernel and stationary distribution casts `(P a x : ℝ)` and `(π_q x : ℝ)`. -/
theorem dirichletBilinear_of_rationalCast {n : ℕ}
    (S : CouplingSource (Fin n)) (π_prob : Fin n → ℝ)
    (P : Fin n → Fin n → ℚ) (π_q : Fin n → ℚ)
    (hP : ∀ a x : Fin n, (P a x : ℝ) = S.kernel a x)
    (hπ : ∀ x : Fin n, (π_q x : ℝ) = π_prob x)
    (f g : Fin n → ℝ) :
    dirichletBilinear S π_prob f g =
      (1 / 2 : ℝ) *
        ∑ a : Fin n, ∑ x : Fin n,
          (π_q x : ℝ) * (P a x : ℝ) * (f a - f x) * (g a - g x) := by
  unfold dirichletBilinear
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro x _
  rw [hπ x, hP a x]

/-- Operator representation of `dirichletForm` with respect to a rational stationary distribution
`fun x => (π_q x : ℝ)` casting to `π.prob`. -/
theorem dirichletForm_eq_stationaryInner_sub_kernelAct_of_rationalCast {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (π_q : Fin n → ℚ) (hπ : ∀ x : Fin n, (π_q x : ℝ) = π.prob x)
    (f : Fin n → ℝ) :
    dirichletForm S (fun x => (π_q x : ℝ)) f =
      stationaryInner (fun x => (π_q x : ℝ)) f f -
        stationaryInner (fun x => (π_q x : ℝ)) f (kernelAct S f) := by
  have hprob : (fun x => (π_q x : ℝ)) = π.prob := by
    ext x
    exact hπ x
  rw [hprob]
  exact dirichletForm_eq_stationaryInner_sub_kernelAct S π f

/-- Polarized Dirichlet form operator identity `dirichletBilinear S π_prob f g = ⟨f, g⟩_π - ⟨f, P g⟩_π`
derived directly from rational detailed balance `IsRationalDetailedBalanced P π_q`. -/
theorem dirichletBilinear_eq_stationaryInner_sub_kernelAct_of_rationalDetailedBalanced {n : ℕ}
    (S : CouplingSource (Fin n)) (π_prob : Fin n → ℝ)
    (P : Fin n → Fin n → ℚ) (π_q : Fin n → ℚ)
    (hP : ∀ a x : Fin n, (P a x : ℝ) = S.kernel a x)
    (hπ : ∀ x : Fin n, (π_q x : ℝ) = π_prob x)
    (hDB_q : IsRationalDetailedBalanced P π_q)
    (f g : Fin n → ℝ) :
    dirichletBilinear S π_prob f g =
      stationaryInner π_prob f g - stationaryInner π_prob f (kernelAct S g) :=
  dirichletBilinear_eq_stationaryInner_sub_kernelAct S π_prob
    (detailedBalanced_of_isRationalDetailedBalanced S π_prob P π_q hP hπ hDB_q) f g

/-- Equivalence between the Poincaré inequality with spectral gap `γ` and the Rayleigh covariance
upper bound with constant `1 - γ` for a rational stationary distribution `fun x => (π_q x : ℝ)`. -/
theorem poincare_iff_rayleigh_upper_bound_of_rationalCast {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (π_q : Fin n → ℚ) (hπ : ∀ x : Fin n, (π_q x : ℝ) = π.prob x)
    (γ : ℝ) (f : Fin n → ℝ) :
    γ * stationaryVariance (fun x => (π_q x : ℝ)) f ≤
        dirichletForm S (fun x => (π_q x : ℝ)) f ↔
      stationaryInner (fun x => (π_q x : ℝ)) f (kernelAct S f) -
          (stationaryExpectation (fun x => (π_q x : ℝ)) f) ^ 2 ≤
        (1 - γ) * stationaryVariance (fun x => (π_q x : ℝ)) f := by
  have hprob : (fun x => (π_q x : ℝ)) = π.prob := by
    ext x
    exact hπ x
  rw [hprob]
  exact poincare_iff_rayleigh_upper_bound S π γ f

/-- Explicit Rayleigh covariance upper bound with constant `1 - (α_q : ℝ)` for any coupling
`S_ref` whose one-copy kernel casts `refreshRationalKernel P π_q α_q`. -/
theorem rayleigh_upper_bound_of_refreshRationalCast {n : ℕ}
    (S S_ref : CouplingSource (Fin n)) (π : StationaryLaw S)
    (P : Fin n → Fin n → ℚ) (π_q : Fin n → ℚ)
    (hP : ∀ a x : Fin n, (P a x : ℝ) = S.kernel a x)
    (hπ : ∀ x : Fin n, (π_q x : ℝ) = π.prob x)
    (α_q : ℚ) (hα0 : 0 ≤ (α_q : ℝ)) (hα1 : (α_q : ℝ) ≤ 1)
    (hP_ref : ∀ a x : Fin n, (refreshRationalKernel P π_q α_q a x : ℝ) = S_ref.kernel a x)
    (f : Fin n → ℝ) :
    stationaryInner π.prob f (kernelAct S_ref f) - (stationaryExpectation π.prob f) ^ 2 ≤
      (1 - (α_q : ℝ)) * stationaryVariance π.prob f := by
  have hker : S_ref.kernel = (refreshSource S π (α_q : ℝ) hα0 hα1).kernel := by
    ext a x
    rw [← hP_ref a x, refreshRationalKernel_cast S π P hP π_q hπ α_q hα0 hα1 a x]
  have hact : kernelAct S_ref f = kernelAct (refreshSource S π (α_q : ℝ) hα0 hα1) f := by
    ext x
    simp only [kernelAct, hker]
  rw [hact]
  exact (poincare_iff_rayleigh_upper_bound
    (refreshSource S π (α_q : ℝ) hα0 hα1) (refreshLaw S π (α_q : ℝ) hα0 hα1) (α_q : ℝ) f).mp
    (poincare_inequality_refreshSource S π (α_q : ℝ) hα0 hα1 f)

/-- Unconditional Rayleigh covariance upper bound with constant `1 - (α_ref_q : ℝ)` for any
coupling `S_lr` whose one-copy kernel casts `lazyRefreshRationalKernel P π_q α_lazy_q α_ref_q`. -/
theorem rayleigh_upper_bound_of_lazyRefreshRationalCast {n : ℕ}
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
    stationaryInner π.prob f (kernelAct S_lr f) - (stationaryExpectation π.prob f) ^ 2 ≤
      (1 - (α_ref_q : ℝ)) * stationaryVariance π.prob f := by
  have hker :
      S_lr.kernel =
        (lazyRefreshSource S π (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1).kernel := by
    ext a x
    rw [← hP_lr a x,
      lazyRefreshRationalKernel_cast S π P hP π_q hπ α_lazy_q α_ref_q hl0 hl1 hr0 hr1 a x]
  have hact :
      kernelAct S_lr f =
        kernelAct (lazyRefreshSource S π (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1) f := by
    ext x
    simp only [kernelAct, hker]
  rw [hact]
  exact (poincare_iff_rayleigh_upper_bound
    (lazyRefreshSource S π (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1)
    (lazyRefreshLaw S π (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1)
    (α_ref_q : ℝ) f).mp
    (poincare_inequality_lazyRefreshSource S π (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1 f)

/-- Sharpened Rayleigh covariance upper bound with constant
`1 - ((α_ref_q : ℝ) + (1 - (α_ref_q : ℝ)) * (1 - (α_lazy_q : ℝ)) * γ)` for any coupling `S_lr`
whose one-copy kernel casts `lazyRefreshRationalKernel P π_q α_lazy_q α_ref_q` when `S` has
Poincaré constant `γ`. -/
theorem rayleigh_upper_bound_of_lazyRefreshRationalCast_sharpened {n : ℕ}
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
    stationaryInner π.prob f (kernelAct S_lr f) - (stationaryExpectation π.prob f) ^ 2 ≤
      (1 - ((α_ref_q : ℝ) + (1 - (α_ref_q : ℝ)) * (1 - (α_lazy_q : ℝ)) * γ)) *
        stationaryVariance π.prob f := by
  have hker :
      S_lr.kernel =
        (lazyRefreshSource S π (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1).kernel := by
    ext a x
    rw [← hP_lr a x,
      lazyRefreshRationalKernel_cast S π P hP π_q hπ α_lazy_q α_ref_q hl0 hl1 hr0 hr1 a x]
  have hact :
      kernelAct S_lr f =
        kernelAct (lazyRefreshSource S π (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1) f := by
    ext x
    simp only [kernelAct, hker]
  rw [hact]
  exact (poincare_iff_rayleigh_upper_bound
    (lazyRefreshSource S π (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1)
    (lazyRefreshLaw S π (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1)
    ((α_ref_q : ℝ) + (1 - (α_ref_q : ℝ)) * (1 - (α_lazy_q : ℝ)) * γ) f).mp
    (poincare_inequality_of_lazyRefreshRationalCast_sharpened
      S (lazyRefreshSource S π (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1)
      π P π_q hP hπ α_lazy_q α_ref_q hl0 hl1 hr0 hr1
      (lazyRefreshRationalKernel_cast S π P hP π_q hπ α_lazy_q α_ref_q hl0 hl1 hr0 hr1)
      hpoinc f)

/-- Additive two-way Rayleigh covariance upper bound with constant
`1 - ((1 - (α_q : ℝ)) * γ₀ + (α_q : ℝ) * γ₁)` for `twoWaySource S₀ S₁ (α_q : ℝ) hα0 hα1`. -/
theorem rayleigh_upper_bound_of_twoWayRationalCast {n : ℕ}
    (S₀ S₁ : CouplingSource (Fin n))
    (α_q : ℚ) (hα0 : 0 ≤ (α_q : ℝ)) (hα1 : (α_q : ℝ) ≤ 1)
    (π₀ : StationaryLaw S₀) (π₁ : StationaryLaw S₁) (hprob : π₀.prob = π₁.prob)
    {γ₀ γ₁ : ℝ} {f : Fin n → ℝ}
    (h₀ : γ₀ * stationaryVariance π₀.prob f ≤ dirichletForm S₀ π₀.prob f)
    (h₁ : γ₁ * stationaryVariance π₀.prob f ≤ dirichletForm S₁ π₀.prob f) :
    stationaryInner π₀.prob f (kernelAct (twoWaySource S₀ S₁ (α_q : ℝ) hα0 hα1) f) -
        (stationaryExpectation π₀.prob f) ^ 2 ≤
      (1 - ((1 - (α_q : ℝ)) * γ₀ + (α_q : ℝ) * γ₁)) * stationaryVariance π₀.prob f :=
  (poincare_iff_rayleigh_upper_bound
    (twoWaySource S₀ S₁ (α_q : ℝ) hα0 hα1)
    (twoWayLaw S₀ S₁ (α_q : ℝ) hα0 hα1 π₀ π₁ hprob)
    ((1 - (α_q : ℝ)) * γ₀ + (α_q : ℝ) * γ₁) f).mp
    (poincare_inequality_twoWaySource S₀ S₁ (α_q : ℝ) hα0 hα1 π₀.prob h₀ h₁)

/-! ## Section 3: Compiled `compiledCesaroChannel` Diagonal Observable Inner-Product Tracking & Precision Budget -/

/-- Exact quantum–classical Cesàro inner-product identity for the ideal step-Kraus channel
`compiledCesaroChannel (idealStepKraus S π P T) t`:
`∑ x, (f x : ℂ) * (compiledCesaroChannel (idealStepKraus S π P T) t D_g) x x = ((stationaryInner π.prob f (cesaroKernelAct S t g) : ℝ) : ℂ)`. -/
theorem compiled_cesaro_idealStepKraus_stationaryInner_eq {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ)
    (hC : ∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y)
    (hP : ∀ a x, (P a x : ℝ) = S.kernel a x)
    (k : ℕ) (T : RoundedTargets n) (hT : compileTargets n C P k = some T)
    (t : ℕ) (f g : Fin n → ℝ) :
    (∑ x : Fin n,
        (f x : ℂ) *
          (compiledCesaroChannel (idealStepKraus S π P T) t
            (Matrix.diagonal (fun z => (π.prob z : ℂ) * (g z : ℂ)))) x x) =
      ((stationaryInner π.prob f (cesaroKernelAct S t g) : ℝ) : ℂ) := by
  rw [compiledCesaroChannel_idealStepKraus_eq_cesaroLift S π C P hC hP k T hT]
  unfold stationaryInner
  push_cast
  apply Finset.sum_congr rfl
  intro x _
  rw [cesaroLift_diagonal_classical_observable S π t g x]
  push_cast
  ring

/-- Weighted diagonal approximation bound between the quantum compiled-Cesàro observable pairing
`∑ x, (f x : ℂ) * (compiledCesaroChannel K t D_g) x x` and the classical stationary inner product
`((stationaryInner π.prob f (cesaroKernelAct S t g) : ℝ) : ℂ)`. -/
theorem compiled_cesaro_stationaryInner_approx {n r : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (K : Fin (2 ^ r) → Matrix (Fin n) (Fin n) ℂ)
    (t : ℕ) (f g : Fin n → ℝ) :
    ‖(∑ x : Fin n,
        (f x : ℂ) *
          (compiledCesaroChannel K t
            (Matrix.diagonal (fun z => (π.prob z : ℂ) * (g z : ℂ)))) x x) -
      ((stationaryInner π.prob f (cesaroKernelAct S t g) : ℝ) : ℂ)‖ ≤
      ∑ x : Fin n,
        |f x| *
          ‖(compiledCesaroChannel K t
              (Matrix.diagonal (fun z => (π.prob z : ℂ) * (g z : ℂ)))) x x -
            (cesaroLift S π t
              (Matrix.diagonal (fun z => (π.prob z : ℂ) * (g z : ℂ)))) x x‖ := by
  have hinner :
      ((stationaryInner π.prob f (cesaroKernelAct S t g) : ℝ) : ℂ) =
        ∑ x : Fin n, (f x : ℂ) * ((π.prob x * cesaroKernelAct S t g x : ℝ) : ℂ) := by
    unfold stationaryInner
    push_cast
    apply Finset.sum_congr rfl
    intro x _
    ring
  have hdiff :
      (∑ x : Fin n,
          (f x : ℂ) *
            (compiledCesaroChannel K t
              (Matrix.diagonal (fun z => (π.prob z : ℂ) * (g z : ℂ)))) x x) -
        ((stationaryInner π.prob f (cesaroKernelAct S t g) : ℝ) : ℂ) =
        ∑ x : Fin n,
          (f x : ℂ) *
            ((compiledCesaroChannel K t
                (Matrix.diagonal (fun z => (π.prob z : ℂ) * (g z : ℂ)))) x x -
              ((π.prob x * cesaroKernelAct S t g x : ℝ) : ℂ)) := by
    rw [hinner, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x _
    ring
  rw [hdiff]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro x _
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    compiled_cesaro_diagonal_observable_diag_approx S π K t g x]

/-- Logarithmic precision budget (`trajectoryCompilationPrecision t B_M K ≤ k`) for compiled
Cesàro tracking of the stationary inner product `stationaryInner π.prob f (cesaroKernelAct S t g)`:
if each step $s \in \{0, \dots, t\}$ and diagonal index $x \in \mathrm{Fin}\,n$ satisfies
`‖(((stepKrausChannel K_comp)^[s]) D_g - ((weightedLift S π)^[s]) D_g) x x‖ ≤ δ_t`
with `δ_t ≤ (t : ℝ) * ((2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2)))`, then the compiled Cesàro
inner-product error is at most `(∑ x : Fin n, |f x|) * (1 / 2 : ℝ) ^ (K + 1)`. -/
theorem compiled_cesaro_stationaryInner_precision_budget {n r : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (K_comp : Fin (2 ^ r) → Matrix (Fin n) (Fin n) ℂ)
    {t B_M K k : ℕ}
    (hk : trajectoryCompilationPrecision t B_M K ≤ k)
    (δ_t : ℝ)
    (hδ_t : δ_t ≤ (t : ℝ) * ((2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2))))
    (f g : Fin n → ℝ)
    (hstep : ∀ x : Fin n, ∀ s ∈ Finset.range (t + 1),
      ‖(((stepKrausChannel K_comp)^[s])
          (Matrix.diagonal (fun z => (π.prob z : ℂ) * (g z : ℂ))) -
        ((weightedLift S π)^[s])
          (Matrix.diagonal (fun z => (π.prob z : ℂ) * (g z : ℂ)))) x x‖ ≤ δ_t) :
    ‖(∑ x : Fin n,
        (f x : ℂ) *
          (compiledCesaroChannel K_comp t
            (Matrix.diagonal (fun z => (π.prob z : ℂ) * (g z : ℂ)))) x x) -
      ((stationaryInner π.prob f (cesaroKernelAct S t g) : ℝ) : ℂ)‖ ≤
      (∑ x : Fin n, |f x|) * (1 / 2 : ℝ) ^ (K + 1) := by
  refine (compiled_cesaro_stationaryInner_approx S π K_comp t f g).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum ?_
  intro x _
  have hdiag :=
    (compiled_cesaro_diagonal_observable_precision_budget
      S π K_comp hk δ_t hδ_t g x x (hstep x)).2
  rw [Matrix.sub_apply] at hdiag
  exact mul_le_mul_of_nonneg_left hdiag (abs_nonneg (f x))

/-! ## Section 4: Master Shared-Register Rayleigh Quotient & Spectral Synthesis + Canonical `Fin 3` Specialization -/

/-- Flagship Wave 20A master synthesis for `lazyRefreshSource S π (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1`
compiled on the shared physical register from `lazyRefreshRationalCoupling C π_q α_lazy_q α_ref_q`
and `lazyRefreshRationalKernel P π_q α_lazy_q α_ref_q`:
at `t := quantitativeMixingSteps N_ε B_c (K + 1)` under
`trajectoryCompilationPrecision t B_M K ≤ k`, unifies:
1. Rational and real detailed balance, complete positivity, and simultaneous aperiodicity + Doeblin
   diagonal lower bound `(1 - α_ref_q) * α_lazy_q + α_ref_q * π.prob x ≤ S_lr.kernel x x`,
2. Zero quantum queries, legality, unitarity, and explicit gate bill for `allStatesBankWord`,
3. Cumulative sector-block and effective-coupling precision `≤ (1 / 2) ^ (K + 1)` + ideal and
   physical trajectory half-trace convergence `≤ (1 / 2) ^ (K + 1)` and `≤ (1 / 2) ^ K`,
4. Reversible $L^2(\pi)$ self-adjointness of `kernelAct S_lr`, `iterKernelAct S_lr t`, and
   `cesaroKernelAct S_lr t`, the $2t$-step reversible norm-square identity, the polarized
   Dirichlet form identity `dirichletBilinear S_lr π.prob f g = ⟨f, g⟩_π - ⟨f, P_{lr} g⟩_π`,
   unconditional and sharpened Rayleigh covariance upper bounds, and geometric-sum Cesàro
   variance contraction,
5. Exact ideal compiled-Cesàro diagonal observable intertwining and stationary inner-product
   identity `∑ x, (f x : ℂ) * (compiledCesaroChannel K_ideal t D_g) x x = ⟨f, A_t g⟩_π`,
6. Weighted diagonal compiled-Cesàro inner-product approximation bound
   `compiled_cesaro_stationaryInner_approx`,
7. Logarithmic precision-budgeted compiled Cesàro inner-product tracking
   `≤ (∑ x : Fin n, |f x|) * (1 / 2) ^ (K + 1)` and diagonal observable tracking
   `≤ (1 / 2) ^ (K + 1)`. -/
theorem sharedRationalRayleighQuotientAndSpectral_master_synthesis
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
    (∀ f g : Fin n → ℝ,
      stationaryInner π.prob f (kernelAct S_lr g) =
        stationaryInner π.prob (kernelAct S_lr f) g ∧
      stationaryInner π.prob f (iterKernelAct S_lr t g) =
        stationaryInner π.prob (iterKernelAct S_lr t f) g ∧
      stationaryInner π.prob (iterKernelAct S_lr t f) (iterKernelAct S_lr t f) =
        stationaryInner π.prob f (iterKernelAct S_lr (2 * t) f) ∧
      stationaryInner π.prob f (cesaroKernelAct S_lr t g) =
        stationaryInner π.prob (cesaroKernelAct S_lr t f) g ∧
      dirichletBilinear S_lr π.prob f g =
        stationaryInner π.prob f g - stationaryInner π.prob f (kernelAct S_lr g) ∧
      stationaryInner π.prob f (kernelAct S_lr f) - (stationaryExpectation π.prob f) ^ 2 ≤
        (1 - (α_ref_q : ℝ)) * stationaryVariance π.prob f ∧
      (∀ {γ : ℝ},
        (∀ h : Fin n → ℝ, γ * stationaryVariance π.prob h ≤ dirichletForm S π.prob h) →
        stationaryInner π.prob f (kernelAct S_lr f) - (stationaryExpectation π.prob f) ^ 2 ≤
          (1 - ((α_ref_q : ℝ) + (1 - (α_ref_q : ℝ)) * (1 - (α_lazy_q : ℝ)) * γ)) *
            stationaryVariance π.prob f) ∧
      stationaryVariance π.prob (cesaroKernelAct S_lr t f) ≤
        ((t + 1 : ℝ)⁻¹ * ∑ m ∈ Finset.range (t + 1), (1 - (α_ref_q : ℝ)) ^ (2 * m)) *
          stationaryVariance π.prob f) ∧
    (∀ f g : Fin n → ℝ,
      diagPart
          (compiledCesaroChannel K_ideal t
            (Matrix.diagonal (fun y => (π.prob y : ℂ) * (f y : ℂ)))) =
        Matrix.diagonal (fun a => ((π.prob a * cesaroKernelAct S_lr t f a : ℝ) : ℂ)) ∧
      (∑ x : Fin n,
          (f x : ℂ) *
            (compiledCesaroChannel K_ideal t
              (Matrix.diagonal (fun z => (π.prob z : ℂ) * (g z : ℂ)))) x x) =
        ((stationaryInner π.prob f (cesaroKernelAct S_lr t g) : ℝ) : ℂ)) ∧
    (∀ f g : Fin n → ℝ,
      ‖(∑ x : Fin n,
          (f x : ℂ) *
            (compiledCesaroChannel K_comp t
              (Matrix.diagonal (fun z => (π.prob z : ℂ) * (g z : ℂ)))) x x) -
        ((stationaryInner π.prob f (cesaroKernelAct S_lr t g) : ℝ) : ℂ)‖ ≤
        ∑ x : Fin n,
          |f x| *
            ‖(compiledCesaroChannel K_comp t
                (Matrix.diagonal (fun z => (π.prob z : ℂ) * (g z : ℂ)))) x x -
              (cesaroLift S_lr π_lr t
                (Matrix.diagonal (fun z => (π.prob z : ℂ) * (g z : ℂ)))) x x‖) ∧
    (∀ (δ_t : ℝ),
      δ_t ≤ (t : ℝ) * ((2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2))) →
      ∀ f g : Fin n → ℝ,
        (∀ x : Fin n, ∀ m ∈ Finset.range (t + 1),
          ‖(((stepKrausChannel K_comp)^[m])
              (Matrix.diagonal (fun z => (π.prob z : ℂ) * (g z : ℂ))) -
            ((weightedLift S_lr π_lr)^[m])
              (Matrix.diagonal (fun z => (π.prob z : ℂ) * (g z : ℂ)))) x x‖ ≤ δ_t) →
        ‖(∑ x : Fin n,
            (f x : ℂ) *
              (compiledCesaroChannel K_comp t
                (Matrix.diagonal (fun z => (π.prob z : ℂ) * (g z : ℂ)))) x x) -
          ((stationaryInner π.prob f (cesaroKernelAct S_lr t g) : ℝ) : ℂ)‖ ≤
          (∑ x : Fin n, |f x|) * (1 / 2 : ℝ) ^ (K + 1)) := by
  dsimp only
  let S_lr := lazyRefreshSource S π (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1
  let π_lr := lazyRefreshLaw S π (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1
  have hC_lr := lazyRefreshRationalCoupling_cast S π C hC π_q hπ α_lazy_q α_ref_q hl0 hl1 hr0 hr1
  have hP_lr := lazyRefreshRationalKernel_cast S π P hP π_q hπ α_lazy_q α_ref_q hl0 hl1 hr0 hr1
  have hDB_lr_q := isRationalDetailedBalanced_lazyRefreshRationalKernel α_lazy_q α_ref_q hDB_q
  have h19 := sharedRationalCesaroObservableAndVariance_master_synthesis (R := R)
    S π hCP C P π_q hC hP hπ hDB_q α_lazy_q α_ref_q hl0 hl1 hr0 hr1
    hk T hT s q hq hs hn_s checked hchk hN hC0 hCB hmass
    A hA htr Enc hEnc Φ_step hcontract δ_step hlocal hδ_step
  dsimp only at h19
  rcases h19 with ⟨hDB_part, hcirc_part, htraj_part, hvar_part, hideal_part, _, _⟩
  refine ⟨hDB_part, hcirc_part, htraj_part,
    fun f g =>
      ⟨stationaryInner_kernelAct_selfAdjoint_of_rationalDetailedBalanced
         S_lr π.prob _ π_q hP_lr hπ hDB_lr_q f g,
       stationaryInner_iterKernelAct_selfAdjoint_of_rationalDetailedBalanced
         S_lr π.prob _ π_q hP_lr hπ hDB_lr_q _ f g,
       stationaryInner_iterKernelAct_self_eq_two_mul_of_rationalDetailedBalanced
         S_lr π.prob _ π_q hP_lr hπ hDB_lr_q _ f,
       stationaryInner_cesaroKernelAct_selfAdjoint_of_rationalDetailedBalanced
         S_lr π.prob _ π_q hP_lr hπ hDB_lr_q _ f g,
       dirichletBilinear_eq_stationaryInner_sub_kernelAct_of_rationalDetailedBalanced
         S_lr π.prob _ π_q hP_lr hπ hDB_lr_q f g,
       rayleigh_upper_bound_of_lazyRefreshRationalCast
         S S_lr π P π_q hP hπ α_lazy_q α_ref_q hl0 hl1 hr0 hr1 hP_lr f,
       fun hpoinc =>
         rayleigh_upper_bound_of_lazyRefreshRationalCast_sharpened
           S S_lr π P π_q hP hπ α_lazy_q α_ref_q hl0 hl1 hr0 hr1 hP_lr hpoinc f,
       (hvar_part f).2.2.2.2.2⟩,
    fun f g =>
      ⟨hideal_part.1 f,
       compiled_cesaro_idealStepKraus_stationaryInner_eq
         S_lr π_lr _ _ hC_lr hP_lr k T hT _ f g⟩,
    fun f g =>
      compiled_cesaro_stationaryInner_approx S_lr π_lr _ _ f g,
    fun δ_t hδ_t f g hstep =>
      compiled_cesaro_stationaryInner_precision_budget
        S_lr π_lr _ hk δ_t hδ_t f g hstep⟩

/-- Concrete `Fin 3` instantiation of `sharedRationalRayleighQuotientAndSpectral_master_synthesis`
for `lazyRefreshSwapRationalCoupling3 α_lazy_q α_ref_q` (`swapSource3`, `swapLaw3`,
`B_c = 2`, `C_dom = 3 ≤ 2 ^ 2`):
combines the $m$-step exponential survival bound `≤ if x = y then 0 else (1 - α_ref_q) ^ m`
with all 7 master conclusions of `sharedRationalRayleighQuotientAndSpectral_master_synthesis` at
`t := quantitativeMixingSteps N_ε 2 (K + 1)`. -/
theorem sharedRationalRefreshSwap3_rayleigh_synthesis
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
    (∀ f g : Fin 3 → ℝ,
      stationaryInner swapLaw3.prob f (kernelAct S_lr g) =
        stationaryInner swapLaw3.prob (kernelAct S_lr f) g ∧
      stationaryInner swapLaw3.prob f (iterKernelAct S_lr t g) =
        stationaryInner swapLaw3.prob (iterKernelAct S_lr t f) g ∧
      stationaryInner swapLaw3.prob (iterKernelAct S_lr t f) (iterKernelAct S_lr t f) =
        stationaryInner swapLaw3.prob f (iterKernelAct S_lr (2 * t) f) ∧
      stationaryInner swapLaw3.prob f (cesaroKernelAct S_lr t g) =
        stationaryInner swapLaw3.prob (cesaroKernelAct S_lr t f) g ∧
      dirichletBilinear S_lr swapLaw3.prob f g =
        stationaryInner swapLaw3.prob f g - stationaryInner swapLaw3.prob f (kernelAct S_lr g) ∧
      stationaryInner swapLaw3.prob f (kernelAct S_lr f) -
          (stationaryExpectation swapLaw3.prob f) ^ 2 ≤
        (1 - (α_ref_q : ℝ)) * stationaryVariance swapLaw3.prob f ∧
      (∀ {γ : ℝ},
        (∀ h : Fin 3 → ℝ, γ * stationaryVariance swapLaw3.prob h ≤ dirichletForm swapSource3 swapLaw3.prob h) →
        stationaryInner swapLaw3.prob f (kernelAct S_lr f) -
            (stationaryExpectation swapLaw3.prob f) ^ 2 ≤
          (1 - ((α_ref_q : ℝ) + (1 - (α_ref_q : ℝ)) * (1 - (α_lazy_q : ℝ)) * γ)) *
            stationaryVariance swapLaw3.prob f) ∧
      stationaryVariance swapLaw3.prob (cesaroKernelAct S_lr t f) ≤
        ((t + 1 : ℝ)⁻¹ * ∑ m ∈ Finset.range (t + 1), (1 - (α_ref_q : ℝ)) ^ (2 * m)) *
          stationaryVariance swapLaw3.prob f) ∧
    (∀ f g : Fin 3 → ℝ,
      diagPart
          (compiledCesaroChannel K_ideal t
            (Matrix.diagonal (fun y => (swapLaw3.prob y : ℂ) * (f y : ℂ)))) =
        Matrix.diagonal (fun a => ((swapLaw3.prob a * cesaroKernelAct S_lr t f a : ℝ) : ℂ)) ∧
      (∑ x : Fin 3,
          (f x : ℂ) *
            (compiledCesaroChannel K_ideal t
              (Matrix.diagonal (fun z => (swapLaw3.prob z : ℂ) * (g z : ℂ)))) x x) =
        ((stationaryInner swapLaw3.prob f (cesaroKernelAct S_lr t g) : ℝ) : ℂ)) ∧
    (∀ f g : Fin 3 → ℝ,
      ‖(∑ x : Fin 3,
          (f x : ℂ) *
            (compiledCesaroChannel K_comp t
              (Matrix.diagonal (fun z => (swapLaw3.prob z : ℂ) * (g z : ℂ)))) x x) -
        ((stationaryInner swapLaw3.prob f (cesaroKernelAct S_lr t g) : ℝ) : ℂ)‖ ≤
        ∑ x : Fin 3,
          |f x| *
            ‖(compiledCesaroChannel K_comp t
                (Matrix.diagonal (fun z => (swapLaw3.prob z : ℂ) * (g z : ℂ)))) x x -
              (cesaroLift S_lr π_lr t
                (Matrix.diagonal (fun z => (swapLaw3.prob z : ℂ) * (g z : ℂ)))) x x‖) ∧
    (∀ (δ_t : ℝ),
      δ_t ≤ (t : ℝ) * ((2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2))) →
      ∀ f g : Fin 3 → ℝ,
        (∀ x : Fin 3, ∀ m ∈ Finset.range (t + 1),
          ‖(((stepKrausChannel K_comp)^[m])
              (Matrix.diagonal (fun z => (swapLaw3.prob z : ℂ) * (g z : ℂ))) -
            ((weightedLift S_lr π_lr)^[m])
              (Matrix.diagonal (fun z => (swapLaw3.prob z : ℂ) * (g z : ℂ)))) x x‖ ≤ δ_t) →
        ‖(∑ x : Fin 3,
            (f x : ℂ) *
              (compiledCesaroChannel K_comp t
                (Matrix.diagonal (fun z => (swapLaw3.prob z : ℂ) * (g z : ℂ)))) x x) -
          ((stationaryInner swapLaw3.prob f (cesaroKernelAct S_lr t g) : ℝ) : ℂ)‖ ≤
          (∑ x : Fin 3, |f x|) * (1 / 2 : ℝ) ^ (K + 1)) := by
  dsimp only
  have hmass : ∀ x : Fin 3, 1 ≤ (3 : ℝ) * swapLaw3.prob x := by
    intro x
    norm_num [swapLaw3]
  have hsyn := sharedRationalRayleighQuotientAndSpectral_master_synthesis (R := R)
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
  (stationaryInner_of_rationalCast
   stationaryVariance_eq_stationaryInner_sub_sq_of_rationalCast
   stationaryInner_kernelAct_selfAdjoint_of_rationalDetailedBalanced
   stationaryInner_iterKernelAct_selfAdjoint_of_rationalDetailedBalanced
   stationaryInner_iterKernelAct_self_eq_two_mul_of_rationalDetailedBalanced
   stationaryInner_cesaroKernelAct_selfAdjoint_of_rationalDetailedBalanced
   dirichletBilinear_of_rationalCast
   dirichletForm_eq_stationaryInner_sub_kernelAct_of_rationalCast
   dirichletBilinear_eq_stationaryInner_sub_kernelAct_of_rationalDetailedBalanced
   poincare_iff_rayleigh_upper_bound_of_rationalCast
   rayleigh_upper_bound_of_refreshRationalCast
   rayleigh_upper_bound_of_lazyRefreshRationalCast
   rayleigh_upper_bound_of_lazyRefreshRationalCast_sharpened
   rayleigh_upper_bound_of_twoWayRationalCast
   compiled_cesaro_idealStepKraus_stationaryInner_eq
   compiled_cesaro_stationaryInner_approx
   compiled_cesaro_stationaryInner_precision_budget
   sharedRationalRayleighQuotientAndSpectral_master_synthesis
   sharedRationalRefreshSwap3_rayleigh_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.SharedRationalChannel

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General

export DyadicPattern
  (stationaryInner_of_rationalCast
   stationaryVariance_eq_stationaryInner_sub_sq_of_rationalCast
   stationaryInner_kernelAct_selfAdjoint_of_rationalDetailedBalanced
   stationaryInner_iterKernelAct_selfAdjoint_of_rationalDetailedBalanced
   stationaryInner_iterKernelAct_self_eq_two_mul_of_rationalDetailedBalanced
   stationaryInner_cesaroKernelAct_selfAdjoint_of_rationalDetailedBalanced
   dirichletBilinear_of_rationalCast
   dirichletForm_eq_stationaryInner_sub_kernelAct_of_rationalCast
   dirichletBilinear_eq_stationaryInner_sub_kernelAct_of_rationalDetailedBalanced
   poincare_iff_rayleigh_upper_bound_of_rationalCast
   rayleigh_upper_bound_of_refreshRationalCast
   rayleigh_upper_bound_of_lazyRefreshRationalCast
   rayleigh_upper_bound_of_lazyRefreshRationalCast_sharpened
   rayleigh_upper_bound_of_twoWayRationalCast
   compiled_cesaro_idealStepKraus_stationaryInner_eq
   compiled_cesaro_stationaryInner_approx
   compiled_cesaro_stationaryInner_precision_budget
   sharedRationalRayleighQuotientAndSpectral_master_synthesis
   sharedRationalRefreshSwap3_rayleigh_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization.General

namespace QuantumAlgorithmResearch.CouplingCPCharacterization

export QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern
  (stationaryInner_of_rationalCast
   stationaryVariance_eq_stationaryInner_sub_sq_of_rationalCast
   stationaryInner_kernelAct_selfAdjoint_of_rationalDetailedBalanced
   stationaryInner_iterKernelAct_selfAdjoint_of_rationalDetailedBalanced
   stationaryInner_iterKernelAct_self_eq_two_mul_of_rationalDetailedBalanced
   stationaryInner_cesaroKernelAct_selfAdjoint_of_rationalDetailedBalanced
   dirichletBilinear_of_rationalCast
   dirichletForm_eq_stationaryInner_sub_kernelAct_of_rationalCast
   dirichletBilinear_eq_stationaryInner_sub_kernelAct_of_rationalDetailedBalanced
   poincare_iff_rayleigh_upper_bound_of_rationalCast
   rayleigh_upper_bound_of_refreshRationalCast
   rayleigh_upper_bound_of_lazyRefreshRationalCast
   rayleigh_upper_bound_of_lazyRefreshRationalCast_sharpened
   rayleigh_upper_bound_of_twoWayRationalCast
   compiled_cesaro_idealStepKraus_stationaryInner_eq
   compiled_cesaro_stationaryInner_approx
   compiled_cesaro_stationaryInner_precision_budget
   sharedRationalRayleighQuotientAndSpectral_master_synthesis
   sharedRationalRefreshSwap3_rayleigh_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.RationalLDL

export QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern
  (stationaryInner_of_rationalCast
   stationaryVariance_eq_stationaryInner_sub_sq_of_rationalCast
   stationaryInner_kernelAct_selfAdjoint_of_rationalDetailedBalanced
   stationaryInner_iterKernelAct_selfAdjoint_of_rationalDetailedBalanced
   stationaryInner_iterKernelAct_self_eq_two_mul_of_rationalDetailedBalanced
   stationaryInner_cesaroKernelAct_selfAdjoint_of_rationalDetailedBalanced
   dirichletBilinear_of_rationalCast
   dirichletForm_eq_stationaryInner_sub_kernelAct_of_rationalCast
   dirichletBilinear_eq_stationaryInner_sub_kernelAct_of_rationalDetailedBalanced
   poincare_iff_rayleigh_upper_bound_of_rationalCast
   rayleigh_upper_bound_of_refreshRationalCast
   rayleigh_upper_bound_of_lazyRefreshRationalCast
   rayleigh_upper_bound_of_lazyRefreshRationalCast_sharpened
   rayleigh_upper_bound_of_twoWayRationalCast
   compiled_cesaro_idealStepKraus_stationaryInner_eq
   compiled_cesaro_stationaryInner_approx
   compiled_cesaro_stationaryInner_precision_budget
   sharedRationalRayleighQuotientAndSpectral_master_synthesis
   sharedRationalRefreshSwap3_rayleigh_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization.RationalLDL
