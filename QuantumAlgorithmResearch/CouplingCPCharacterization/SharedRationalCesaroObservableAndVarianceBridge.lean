import QuantumAlgorithmResearch.CouplingCPCharacterization.SharedRationalTwoWayMixtureAndCesaroBridge
import QuantumAlgorithmResearch.CouplingCPCharacterization.SharedRationalDiagonalOffDiagonalDecoupling
import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralMultiStepDirichletAndCesaroVarianceBridge
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.AdaptiveCP.BranchTrace

/-! # Shared-register rational Cesàro observable time-averages, multi-step variance contraction, and quantum–classical Cesàro intertwining

This module connects the classical $t$-step Cesàro observable average `cesaroKernelAct`,
classical ergodic telescoping, multi-step variance monotonicity, Cesàro variance contraction,
and exact quantum–classical diagonal Cesàro intertwining
(`GeneralMultiStepDirichletAndCesaroVarianceBridge`) with the shared-register rational LDL
compilation pipeline, compiled Cesàro channels, and logarithmic precision schedules
(`SharedRationalTwoWayMixtureAndCesaroBridge`, `SharedRationalDiagonalOffDiagonalDecoupling`):

1. **Rational-Cast Classical Cesàro Observable Identities & Variance Contraction**:
   - Proves kernel-invariance helpers (`iterKernelAct_eq_of_kernel_eq`,
     `cesaroKernelAct_eq_of_kernel_eq`), expectation preservation
     `stationaryExpectation_cesaroKernelAct_of_rationalCast`, and classical ergodic telescoping
     `cesaroKernelAct_sub_kernelAct_cesaroKernelAct_of_rationalCast` and
     `cesaroKernelAct_sub_cesaroKernelAct_kernelAct_of_rationalCast`.
   - Proves the exact closed-form evaluation `cesaroKernelAct_of_coalescingRationalCast` on
     any coupling whose one-copy kernel casts `coalescingRationalKernel π_q`.
   - Proves Cesàro variance contraction `stationaryVariance_cesaroKernelAct_of_rationalCast_le_sum`,
     `stationaryVariance_cesaroKernelAct_of_rationalCast_le`,
     `stationaryVariance_cesaroKernelAct_of_refreshRationalCast_le`, and
     `stationaryVariance_cesaroKernelAct_of_lazyRefreshRationalCast_le`.
2. **Compiled `compiledCesaroChannel` Diagonal Classical Observable Intertwining & Precision Budget**:
   - Proves exact ideal compiled-Cesàro intertwining
     `diagPart_compiledCesaroChannel_idealStepKraus_diagonal_observable`.
   - Proves `compiled_cesaro_diagonal_observable_entry_approx`,
     `compiled_cesaro_diagonal_observable_diag_approx`,
     `compiled_cesaro_diagonal_observable_offDiag_approx`, and the logarithmic precision-budget
     bound `compiled_cesaro_diagonal_observable_precision_budget` (`≤ (1 / 2 : ℝ) ^ (K + 1)`).
3. **Master Shared-Register Cesàro Observable & Variance Synthesis + Canonical `Fin 3` Specialization**:
   - Proves `sharedRationalCesaroObservableAndVariance_master_synthesis` and its concrete `Fin 3`
     instantiation `sharedRationalRefreshSwap3_cesaroObservable_synthesis`.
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
open QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
open QuantumAlgorithmResearch.CouplingCPCharacterization.RationalLDL
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator Kronecker ComplexOrder

/-! ## Section 1: Rational-Cast Classical Cesàro Observable Identities & Variance Contraction -/

/-- If two couplings `S, S'` have identical one-copy transition kernels, then their $s$-step
observable actions `iterKernelAct S s` and `iterKernelAct S' s` coincide for all $s \in \mathbb{N}$. -/
theorem iterKernelAct_eq_of_kernel_eq {n : ℕ}
    {S S' : CouplingSource (Fin n)} (hker : S.kernel = S'.kernel)
    (s : ℕ) (f : Fin n → ℝ) :
    iterKernelAct S s f = iterKernelAct S' s f := by
  have hiter : ∀ (m : ℕ) (a x : Fin n), iterKernel S m a x = iterKernel S' m a x := by
    intro m
    induction m with
    | zero =>
      intro a x
      rfl
    | succ m ih =>
      intro a x
      simp only [iterKernel_succ, hker, ih]
  ext x
  simp only [iterKernelAct, hiter s _ x]

/-- If two couplings `S, S'` have identical one-copy transition kernels, then their $t$-step
Cesàro observable averages `cesaroKernelAct S t` and `cesaroKernelAct S' t` coincide. -/
theorem cesaroKernelAct_eq_of_kernel_eq {n : ℕ}
    {S S' : CouplingSource (Fin n)} (hker : S.kernel = S'.kernel)
    (t : ℕ) (f : Fin n → ℝ) :
    cesaroKernelAct S t f = cesaroKernelAct S' t f := by
  ext x
  unfold cesaroKernelAct
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  rw [iterKernelAct_eq_of_kernel_eq hker s f]

/-- Expectation preservation of `cesaroKernelAct S t f` expressed via a rational stationary
distribution `π_q : Fin n → ℚ` casting to `π.prob`. -/
theorem stationaryExpectation_cesaroKernelAct_of_rationalCast {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (π_q : Fin n → ℚ) (hπ : ∀ x : Fin n, (π_q x : ℝ) = π.prob x)
    (t : ℕ) (f : Fin n → ℝ) :
    stationaryExpectation π.prob (cesaroKernelAct S t f) =
      ∑ x : Fin n, (π_q x : ℝ) * f x := by
  rw [stationaryExpectation_cesaroKernelAct S π t f]
  unfold stationaryExpectation
  apply Finset.sum_congr rfl
  intro x _
  rw [hπ x]

/-- Left-action classical ergodic telescoping identity for `cesaroKernelAct S t f` expressed via
a rational kernel table `P : Fin n → Fin n → ℚ` casting to `S.kernel`. -/
theorem cesaroKernelAct_sub_kernelAct_cesaroKernelAct_of_rationalCast {n : ℕ}
    (S : CouplingSource (Fin n))
    (P : Fin n → Fin n → ℚ) (hP : ∀ a x : Fin n, (P a x : ℝ) = S.kernel a x)
    (t : ℕ) (f : Fin n → ℝ) (x : Fin n) :
    cesaroKernelAct S t f x - ∑ a : Fin n, (P a x : ℝ) * cesaroKernelAct S t f a =
      (t + 1 : ℝ)⁻¹ * (f x - iterKernelAct S (t + 1) f x) := by
  have hact :
      (∑ a : Fin n, (P a x : ℝ) * cesaroKernelAct S t f a) =
        kernelAct S (cesaroKernelAct S t f) x := by
    unfold kernelAct
    apply Finset.sum_congr rfl
    intro a _
    rw [hP a x]
  rw [hact]
  exact cesaroKernelAct_sub_kernelAct_cesaroKernelAct S t f x

/-- Right-action classical ergodic telescoping identity for `cesaroKernelAct S t f` expressed via
a rational kernel table `P : Fin n → Fin n → ℚ` casting to `S.kernel`. -/
theorem cesaroKernelAct_sub_cesaroKernelAct_kernelAct_of_rationalCast {n : ℕ}
    (S : CouplingSource (Fin n))
    (P : Fin n → Fin n → ℚ) (hP : ∀ a x : Fin n, (P a x : ℝ) = S.kernel a x)
    (t : ℕ) (f : Fin n → ℝ) (x : Fin n) :
    cesaroKernelAct S t f x -
        cesaroKernelAct S t (fun y => ∑ a : Fin n, (P a y : ℝ) * f a) x =
      (t + 1 : ℝ)⁻¹ * (f x - iterKernelAct S (t + 1) f x) := by
  have hact :
      (fun y => ∑ a : Fin n, (P a y : ℝ) * f a) = kernelAct S f := by
    ext y
    unfold kernelAct
    apply Finset.sum_congr rfl
    intro a _
    rw [hP a y]
  rw [hact]
  exact cesaroKernelAct_sub_cesaroKernelAct_kernelAct S t f x

/-- Exact closed-form evaluation of `cesaroKernelAct S t f x` for any coupling `S` whose
one-copy kernel casts `coalescingRationalKernel π_q`:
`cesaroKernelAct S t f x = (t + 1)⁻¹ * f x + (t / (t + 1)) * (∑ y, (π_q y : ℝ) * f y)`. -/
theorem cesaroKernelAct_of_coalescingRationalCast {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (π_q : Fin n → ℚ) (hπ : ∀ x : Fin n, (π_q x : ℝ) = π.prob x)
    (hP : ∀ a x : Fin n, (coalescingRationalKernel π_q a x : ℝ) = S.kernel a x)
    (t : ℕ) (f : Fin n → ℝ) (x : Fin n) :
    cesaroKernelAct S t f x =
      (t + 1 : ℝ)⁻¹ * f x +
        ((t : ℝ) / (t + 1 : ℝ)) * (∑ y : Fin n, (π_q y : ℝ) * f y) := by
  have hker :
      S.kernel = (coalescingSource π.prob π.positive π.normalized).kernel := by
    ext a y
    rw [← hP a y,
      coalescingRationalKernel_cast π.prob π.positive π.normalized π_q hπ a y]
  have hces := congr_fun (cesaroKernelAct_eq_of_kernel_eq hker t f) x
  rw [hces, cesaroKernelAct_coalescingSource π.prob π.positive π.normalized t f x]
  have hexp :
      stationaryExpectation π.prob f = ∑ y : Fin n, (π_q y : ℝ) * f y := by
    unfold stationaryExpectation
    apply Finset.sum_congr rfl
    intro y _
    rw [hπ y]
  rw [hexp]
  ring

/-- Convexity of stationary variance under `cesaroKernelAct S t f` expressed with respect to
a rational stationary distribution `fun x => (π_q x : ℝ)`. -/
theorem stationaryVariance_cesaroKernelAct_of_rationalCast_le_sum {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (π_q : Fin n → ℚ) (hπ : ∀ x : Fin n, (π_q x : ℝ) = π.prob x)
    (t : ℕ) (f : Fin n → ℝ) :
    stationaryVariance (fun x => (π_q x : ℝ)) (cesaroKernelAct S t f) ≤
      (t + 1 : ℝ)⁻¹ *
        ∑ s ∈ Finset.range (t + 1),
          stationaryVariance (fun x => (π_q x : ℝ)) (iterKernelAct S s f) := by
  have hprob : (fun x => (π_q x : ℝ)) = π.prob := by
    ext x
    exact hπ x
  rw [hprob]
  exact stationaryVariance_cesaroKernelAct_le_sum S π t f

/-- Unconditional $L^2(\pi)$ variance non-expansion for `cesaroKernelAct S t f` expressed with
respect to a rational stationary distribution `fun x => (π_q x : ℝ)`. -/
theorem stationaryVariance_cesaroKernelAct_of_rationalCast_le {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (π_q : Fin n → ℚ) (hπ : ∀ x : Fin n, (π_q x : ℝ) = π.prob x)
    (t : ℕ) (f : Fin n → ℝ) :
    stationaryVariance (fun x => (π_q x : ℝ)) (cesaroKernelAct S t f) ≤
      stationaryVariance (fun x => (π_q x : ℝ)) f := by
  have hprob : (fun x => (π_q x : ℝ)) = π.prob := by
    ext x
    exact hπ x
  rw [hprob]
  exact stationaryVariance_cesaroKernelAct_le S π t f

/-- Quantitative Cesàro variance contraction for any coupling `S_ref` whose one-copy kernel
casts `refreshRationalKernel P π_q α_q`:
`stationaryVariance π.prob (cesaroKernelAct S_ref t f) ≤ ((t + 1)⁻¹ * ∑ s ∈ Finset.range (t + 1), (1 - α_q) ^ (2 * s)) * stationaryVariance π.prob f`. -/
theorem stationaryVariance_cesaroKernelAct_of_refreshRationalCast_le {n : ℕ}
    (S S_ref : CouplingSource (Fin n)) (π : StationaryLaw S)
    (P : Fin n → Fin n → ℚ) (π_q : Fin n → ℚ)
    (hP : ∀ a x : Fin n, (P a x : ℝ) = S.kernel a x)
    (hπ : ∀ x : Fin n, (π_q x : ℝ) = π.prob x)
    (α_q : ℚ) (hα0 : 0 ≤ (α_q : ℝ)) (hα1 : (α_q : ℝ) ≤ 1)
    (hP_ref : ∀ a x : Fin n, (refreshRationalKernel P π_q α_q a x : ℝ) = S_ref.kernel a x)
    (t : ℕ) (f : Fin n → ℝ) :
    stationaryVariance π.prob (cesaroKernelAct S_ref t f) ≤
      ((t + 1 : ℝ)⁻¹ * ∑ s ∈ Finset.range (t + 1), (1 - (α_q : ℝ)) ^ (2 * s)) *
        stationaryVariance π.prob f := by
  have hker : S_ref.kernel = (refreshSource S π (α_q : ℝ) hα0 hα1).kernel := by
    ext a x
    rw [← hP_ref a x, refreshRationalKernel_cast S π P hP π_q hπ α_q hα0 hα1 a x]
  rw [cesaroKernelAct_eq_of_kernel_eq hker t f]
  exact stationaryVariance_cesaroKernelAct_refreshSource_le S π (α_q : ℝ) hα0 hα1 t f

/-- Quantitative Cesàro variance contraction for any coupling `S_lr` whose one-copy kernel
casts `lazyRefreshRationalKernel P π_q α_lazy_q α_ref_q`:
`stationaryVariance π.prob (cesaroKernelAct S_lr t f) ≤ ((t + 1)⁻¹ * ∑ s ∈ Finset.range (t + 1), (1 - α_ref_q) ^ (2 * s)) * stationaryVariance π.prob f`. -/
theorem stationaryVariance_cesaroKernelAct_of_lazyRefreshRationalCast_le {n : ℕ}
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
    stationaryVariance π.prob (cesaroKernelAct S_lr t f) ≤
      ((t + 1 : ℝ)⁻¹ * ∑ s ∈ Finset.range (t + 1), (1 - (α_ref_q : ℝ)) ^ (2 * s)) *
        stationaryVariance π.prob f := by
  have hker :
      S_lr.kernel =
        (lazyRefreshSource S π (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1).kernel := by
    ext a x
    rw [← hP_lr a x,
      lazyRefreshRationalKernel_cast S π P hP π_q hπ α_lazy_q α_ref_q hl0 hl1 hr0 hr1 a x]
  rw [cesaroKernelAct_eq_of_kernel_eq hker t f]
  exact stationaryVariance_cesaroKernelAct_lazyRefreshSource_le
    S π (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1 t f

/-! ## Section 2: Compiled `compiledCesaroChannel` Diagonal Classical Observable Intertwining & Precision Budget -/

/-- Exact quantum–classical diagonal Cesàro intertwining for the ideal step-Kraus channel
`compiledCesaroChannel (idealStepKraus S π P T) t`:
`diagPart (compiledCesaroChannel (idealStepKraus S π P T) t (Matrix.diagonal (fun y => (π.prob y : ℂ) * (f y : ℂ)))) = Matrix.diagonal (fun a => ((π.prob a * cesaroKernelAct S t f a : ℝ) : ℂ))`. -/
theorem diagPart_compiledCesaroChannel_idealStepKraus_diagonal_observable {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ)
    (hC : ∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y)
    (hP : ∀ a x, (P a x : ℝ) = S.kernel a x)
    (k : ℕ) (T : RoundedTargets n) (hT : compileTargets n C P k = some T)
    (t : ℕ) (f : Fin n → ℝ) :
    diagPart
        (compiledCesaroChannel (idealStepKraus S π P T) t
          (Matrix.diagonal (fun y => (π.prob y : ℂ) * (f y : ℂ)))) =
      Matrix.diagonal (fun a => ((π.prob a * cesaroKernelAct S t f a : ℝ) : ℂ)) := by
  rw [compiledCesaroChannel_idealStepKraus_eq_cesaroLift S π C P hC hP k T hT,
    diagPart_cesaroLift_diagonal_classical_observable]

/-- Entrywise bound between `diagPart (compiledCesaroChannel K t (Matrix.diagonal (fun z => (π.prob z : ℂ) * (f z : ℂ)))) x y`
and the classical Cesàro diagonal matrix `Matrix.diagonal (fun a => ((π.prob a * cesaroKernelAct S t f a : ℝ) : ℂ)) x y`,
bounded by the Cesàro channel deviation from `cesaroLift S π t`. -/
theorem compiled_cesaro_diagonal_observable_entry_approx {n r : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (K : Fin (2 ^ r) → Matrix (Fin n) (Fin n) ℂ)
    (t : ℕ) (f : Fin n → ℝ) (x y : Fin n) :
    ‖(diagPart
        (compiledCesaroChannel K t
          (Matrix.diagonal (fun z => (π.prob z : ℂ) * (f z : ℂ))))) x y -
      (Matrix.diagonal
        (fun a => ((π.prob a * cesaroKernelAct S t f a : ℝ) : ℂ))) x y‖ ≤
      ‖(compiledCesaroChannel K t
          (Matrix.diagonal (fun z => (π.prob z : ℂ) * (f z : ℂ)))) x y -
        (cesaroLift S π t
          (Matrix.diagonal (fun z => (π.prob z : ℂ) * (f z : ℂ)))) x y‖ := by
  rw [← diagPart_cesaroLift_diagonal_classical_observable S π t f]
  exact norm_diagPart_sub_le _ _ x y

/-- Exact identification of the diagonal entry `(x, x)` error between
`compiledCesaroChannel K t (Matrix.diagonal (fun z => (π.prob z : ℂ) * (f z : ℂ)))` and
`((π.prob x * cesaroKernelAct S t f x : ℝ) : ℂ)` with the Cesàro channel deviation from
`cesaroLift S π t`. -/
theorem compiled_cesaro_diagonal_observable_diag_approx {n r : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (K : Fin (2 ^ r) → Matrix (Fin n) (Fin n) ℂ)
    (t : ℕ) (f : Fin n → ℝ) (x : Fin n) :
    ‖(compiledCesaroChannel K t
        (Matrix.diagonal (fun z => (π.prob z : ℂ) * (f z : ℂ)))) x x -
      ((π.prob x * cesaroKernelAct S t f x : ℝ) : ℂ)‖ =
      ‖(compiledCesaroChannel K t
          (Matrix.diagonal (fun z => (π.prob z : ℂ) * (f z : ℂ)))) x x -
        (cesaroLift S π t
          (Matrix.diagonal (fun z => (π.prob z : ℂ) * (f z : ℂ)))) x x‖ := by
  rw [cesaroLift_diagonal_classical_observable S π t f x]

/-- Off-diagonal entries (`x ≠ y`) of `diagPart (compiledCesaroChannel K t (Matrix.diagonal ...))`
vanish identically (`norm = 0`). -/
theorem compiled_cesaro_diagonal_observable_offDiag_approx {n r : ℕ}
    (π_prob : Fin n → ℝ)
    (K : Fin (2 ^ r) → Matrix (Fin n) (Fin n) ℂ)
    (t : ℕ) (f : Fin n → ℝ) {x y : Fin n} (hxy : x ≠ y) :
    ‖(diagPart
        (compiledCesaroChannel K t
          (Matrix.diagonal (fun z => (π_prob z : ℂ) * (f z : ℂ))))) x y‖ = 0 := by
  rw [diagPart_apply_ne _ hxy, norm_zero]

/-- Logarithmic precision budget (`trajectoryCompilationPrecision t B_M K ≤ k`) for compiled
Cesàro tracking of the classical observable time-average `cesaroKernelAct S t f`:
if each step $s \in \{0, \dots, t\}$ satisfies
`‖(((stepKrausChannel K_comp)^[s]) D_f - ((weightedLift S π)^[s]) D_f) x y‖ ≤ δ_t`
with `δ_t ≤ (t : ℝ) * ((2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2)))`, then both the full entrywise
`diagPart` error and (when `x = y`) the diagonal observable error are at most
`(1 / 2 : ℝ) ^ (K + 1)`. -/
theorem compiled_cesaro_diagonal_observable_precision_budget {n r : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (K_comp : Fin (2 ^ r) → Matrix (Fin n) (Fin n) ℂ)
    {t B_M K k : ℕ}
    (hk : trajectoryCompilationPrecision t B_M K ≤ k)
    (δ_t : ℝ)
    (hδ_t : δ_t ≤ (t : ℝ) * ((2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2))))
    (f : Fin n → ℝ) (x y : Fin n)
    (hstep : ∀ s ∈ Finset.range (t + 1),
      ‖(((stepKrausChannel K_comp)^[s])
          (Matrix.diagonal (fun z => (π.prob z : ℂ) * (f z : ℂ))) -
        ((weightedLift S π)^[s])
          (Matrix.diagonal (fun z => (π.prob z : ℂ) * (f z : ℂ)))) x y‖ ≤ δ_t) :
    ‖(diagPart
        (compiledCesaroChannel K_comp t
          (Matrix.diagonal (fun z => (π.prob z : ℂ) * (f z : ℂ))))) x y -
      (Matrix.diagonal
        (fun a => ((π.prob a * cesaroKernelAct S t f a : ℝ) : ℂ))) x y‖ ≤
      (1 / 2 : ℝ) ^ (K + 1) ∧
    ‖(compiledCesaroChannel K_comp t
        (Matrix.diagonal (fun z => (π.prob z : ℂ) * (f z : ℂ))) -
      cesaroLift S π t
        (Matrix.diagonal (fun z => (π.prob z : ℂ) * (f z : ℂ)))) x y‖ ≤
      (1 / 2 : ℝ) ^ (K + 1) := by
  have hces :
      ‖(compiledCesaroChannel K_comp t
          (Matrix.diagonal (fun z => (π.prob z : ℂ) * (f z : ℂ))) -
        cesaroLift S π t
          (Matrix.diagonal (fun z => (π.prob z : ℂ) * (f z : ℂ)))) x y‖ ≤
        (1 / 2 : ℝ) ^ (K + 1) := by
    rw [compiledCesaroChannel_eq_cesaroChannelMap]
    exact (cesaroChannelMap_precision_budget S π hk
      (fun s => (stepKrausChannel K_comp)^[s]) δ_t hδ_t).1
      (Matrix.diagonal (fun z => (π.prob z : ℂ) * (f z : ℂ))) x y hstep
  refine ⟨?_, hces⟩
  refine (compiled_cesaro_diagonal_observable_entry_approx S π K_comp t f x y).trans ?_
  rwa [← Matrix.sub_apply]

/-! ## Section 3: Master Shared-Register Cesàro Observable & Variance Synthesis + Canonical `Fin 3` Specialization -/

/-- Flagship Wave 19A master synthesis for `lazyRefreshSource S π (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1`
compiled on the shared physical register from `lazyRefreshRationalCoupling C π_q α_lazy_q α_ref_q`
and `lazyRefreshRationalKernel P π_q α_lazy_q α_ref_q`:
at `t := quantitativeMixingSteps N_ε B_c (K + 1)` under
`trajectoryCompilationPrecision t B_M K ≤ k`, unifies:
1. Rational and real detailed balance, complete positivity, and simultaneous aperiodicity + Doeblin
   diagonal lower bound `(1 - α_ref_q) * α_lazy_q + α_ref_q * π.prob x ≤ S_lr.kernel x x`,
2. Zero quantum queries, legality, unitarity, and explicit gate bill for `allStatesBankWord`,
3. Cumulative sector-block and effective-coupling precision `≤ (1 / 2) ^ (K + 1)` + ideal and
   physical trajectory half-trace convergence `≤ (1 / 2) ^ (K + 1)` and `≤ (1 / 2) ^ K`,
4. Classical Cesàro observable expectation preservation, left/right ergodic telescoping,
   multi-step variance monotonicity, Cesàro variance convexity, unconditional Cesàro variance
   non-expansion, and geometric-sum Cesàro variance contraction
   `≤ ((t + 1)⁻¹ * ∑ s ∈ Finset.range (t + 1), (1 - α_ref_q) ^ (2 * s)) * Var_π(f)`,
5. Exact ideal compiled-Cesàro diagonal observable intertwining and diagonal-coherence decoupling,
6. Entrywise, diagonal, and off-diagonal compiled Cesàro observable tracking bounds for
   `compiledCesaroChannel K_comp t`,
7. Precision-budgeted compiled Cesàro observable tracking and coherence decoupling
   `≤ (1 / 2) ^ (K + 1)`. -/
theorem sharedRationalCesaroObservableAndVariance_master_synthesis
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
      stationaryExpectation π.prob (cesaroKernelAct S_lr t f) =
        ∑ x : Fin n, (π_q x : ℝ) * f x ∧
      (∀ x : Fin n,
        cesaroKernelAct S_lr t f x - ∑ a : Fin n, (P_lr a x : ℝ) * cesaroKernelAct S_lr t f a =
          (t + 1 : ℝ)⁻¹ * (f x - iterKernelAct S_lr (t + 1) f x)) ∧
      (∀ {m : ℕ}, m ≤ t →
        stationaryVariance π.prob (iterKernelAct S_lr t f) ≤
          stationaryVariance π.prob (iterKernelAct S_lr m f)) ∧
      stationaryVariance (fun x => (π_q x : ℝ)) (cesaroKernelAct S_lr t f) ≤
        (t + 1 : ℝ)⁻¹ *
          ∑ m ∈ Finset.range (t + 1),
            stationaryVariance (fun x => (π_q x : ℝ)) (iterKernelAct S_lr m f) ∧
      stationaryVariance (fun x => (π_q x : ℝ)) (cesaroKernelAct S_lr t f) ≤
        stationaryVariance (fun x => (π_q x : ℝ)) f ∧
      stationaryVariance π.prob (cesaroKernelAct S_lr t f) ≤
        ((t + 1 : ℝ)⁻¹ * ∑ m ∈ Finset.range (t + 1), (1 - (α_ref_q : ℝ)) ^ (2 * m)) *
          stationaryVariance π.prob f) ∧
    ((∀ f : Fin n → ℝ,
        diagPart
            (compiledCesaroChannel K_ideal t
              (Matrix.diagonal (fun y => (π.prob y : ℂ) * (f y : ℂ)))) =
          Matrix.diagonal (fun a => ((π.prob a * cesaroKernelAct S_lr t f a : ℝ) : ℂ))) ∧
      (∀ B : Operator n,
        diagPart (compiledCesaroChannel K_ideal t (offDiagPart B)) = 0 ∧
        diagPart (compiledCesaroChannel K_ideal t B) =
          diagPart (compiledCesaroChannel K_ideal t (diagPart B)))) ∧
    (∀ (f : Fin n → ℝ) (x y : Fin n),
      ‖(diagPart
          (compiledCesaroChannel K_comp t
            (Matrix.diagonal (fun z => (π.prob z : ℂ) * (f z : ℂ))))) x y -
        (Matrix.diagonal
          (fun a => ((π.prob a * cesaroKernelAct S_lr t f a : ℝ) : ℂ))) x y‖ ≤
        ‖(compiledCesaroChannel K_comp t
            (Matrix.diagonal (fun z => (π.prob z : ℂ) * (f z : ℂ)))) x y -
          (cesaroLift S_lr π_lr t
            (Matrix.diagonal (fun z => (π.prob z : ℂ) * (f z : ℂ)))) x y‖ ∧
      ‖(compiledCesaroChannel K_comp t
          (Matrix.diagonal (fun z => (π.prob z : ℂ) * (f z : ℂ)))) x x -
        ((π.prob x * cesaroKernelAct S_lr t f x : ℝ) : ℂ)‖ =
        ‖(compiledCesaroChannel K_comp t
            (Matrix.diagonal (fun z => (π.prob z : ℂ) * (f z : ℂ)))) x x -
          (cesaroLift S_lr π_lr t
            (Matrix.diagonal (fun z => (π.prob z : ℂ) * (f z : ℂ)))) x x‖) ∧
    (∀ (δ_t : ℝ),
      δ_t ≤ (t : ℝ) * ((2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2))) →
      (∀ (f : Fin n → ℝ) (x y : Fin n),
        (∀ m ∈ Finset.range (t + 1),
          ‖(((stepKrausChannel K_comp)^[m])
              (Matrix.diagonal (fun z => (π.prob z : ℂ) * (f z : ℂ))) -
            ((weightedLift S_lr π_lr)^[m])
              (Matrix.diagonal (fun z => (π.prob z : ℂ) * (f z : ℂ)))) x y‖ ≤ δ_t) →
        ‖(diagPart
            (compiledCesaroChannel K_comp t
              (Matrix.diagonal (fun z => (π.prob z : ℂ) * (f z : ℂ))))) x y -
          (Matrix.diagonal
            (fun a => ((π.prob a * cesaroKernelAct S_lr t f a : ℝ) : ℂ))) x y‖ ≤
          (1 / 2 : ℝ) ^ (K + 1) ∧
        ‖(compiledCesaroChannel K_comp t
            (Matrix.diagonal (fun z => (π.prob z : ℂ) * (f z : ℂ))) -
          cesaroLift S_lr π_lr t
            (Matrix.diagonal (fun z => (π.prob z : ℂ) * (f z : ℂ)))) x y‖ ≤
          (1 / 2 : ℝ) ^ (K + 1)) ∧
      (∀ (B : Operator n) (x y : Fin n),
        (∀ m ∈ Finset.range (t + 1),
          ‖(((stepKrausChannel K_comp)^[m]) (offDiagPart B) -
            ((weightedLift S_lr π_lr)^[m]) (offDiagPart B)) x y‖ ≤ δ_t) →
        ‖(diagPart (compiledCesaroChannel K_comp t (offDiagPart B))) x y‖ ≤
          (1 / 2 : ℝ) ^ (K + 1))) := by
  dsimp only
  let S_lr := lazyRefreshSource S π (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1
  let π_lr := lazyRefreshLaw S π (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1
  have hC_lr := lazyRefreshRationalCoupling_cast S π C hC π_q hπ α_lazy_q α_ref_q hl0 hl1 hr0 hr1
  have hP_lr := lazyRefreshRationalKernel_cast S π P hP π_q hπ α_lazy_q α_ref_q hl0 hl1 hr0 hr1
  have h17 := sharedRationalDiagonalCoherenceDecoupling_master_synthesis (R := R)
    S π hCP C P π_q hC hP hπ hDB_q α_lazy_q α_ref_q hl0 hl1 hr0 hr1
    hk T hT s q hq hs hn_s checked hchk hN hC0 hCB hmass
    A hA htr Enc hEnc Φ_step hcontract δ_step hlocal hδ_step
  dsimp only at h17
  rcases h17 with ⟨hDB_part, hcirc_part, htraj_part, _, _, hces_part, _⟩
  refine ⟨hDB_part, hcirc_part, htraj_part,
    fun f =>
      ⟨stationaryExpectation_cesaroKernelAct_of_rationalCast S_lr π_lr π_q hπ _ f,
       fun x => cesaroKernelAct_sub_kernelAct_cesaroKernelAct_of_rationalCast S_lr _ hP_lr _ f x,
       fun hm => stationaryVariance_iterKernelAct_mono S_lr π_lr hm f,
       stationaryVariance_cesaroKernelAct_of_rationalCast_le_sum S_lr π_lr π_q hπ _ f,
       stationaryVariance_cesaroKernelAct_of_rationalCast_le S_lr π_lr π_q hπ _ f,
       stationaryVariance_cesaroKernelAct_of_lazyRefreshRationalCast_le
         S S_lr π P π_q hP hπ α_lazy_q α_ref_q hl0 hl1 hr0 hr1 hP_lr _ f⟩,
    ⟨fun f =>
       diagPart_compiledCesaroChannel_idealStepKraus_diagonal_observable
         S_lr π_lr _ _ hC_lr hP_lr k T hT _ f,
     fun B =>
       ⟨diagPart_compiledCesaroChannel_idealStepKraus_offDiagPart_eq_zero
          S_lr π_lr _ _ hC_lr hP_lr k T hT _ B,
        diagPart_compiledCesaroChannel_idealStepKraus_eq_diagPart
          S_lr π_lr _ _ hC_lr hP_lr k T hT _ B⟩⟩,
    fun f x y =>
      ⟨compiled_cesaro_diagonal_observable_entry_approx S_lr π_lr _ _ f x y,
       compiled_cesaro_diagonal_observable_diag_approx S_lr π_lr _ _ f x⟩,
    fun δ_t hδ_t =>
      ⟨fun f x y hstep =>
         compiled_cesaro_diagonal_observable_precision_budget
           S_lr π_lr _ hk δ_t hδ_t f x y hstep,
       (hces_part δ_t hδ_t).1⟩⟩

/-- Concrete `Fin 3` instantiation of `sharedRationalCesaroObservableAndVariance_master_synthesis`
for `lazyRefreshSwapRationalCoupling3 α_lazy_q α_ref_q` (`swapSource3`, `swapLaw3`,
`B_c = 2`, `C_dom = 3 ≤ 2 ^ 2`):
combines the $m$-step exponential survival bound `≤ if x = y then 0 else (1 - α_ref_q) ^ m`
with all 7 master conclusions of `sharedRationalCesaroObservableAndVariance_master_synthesis` at
`t := quantitativeMixingSteps N_ε 2 (K + 1)`. -/
theorem sharedRationalRefreshSwap3_cesaroObservable_synthesis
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
      stationaryExpectation swapLaw3.prob (cesaroKernelAct S_lr t f) =
        ∑ x : Fin 3, (uniformRationalProb3 x : ℝ) * f x ∧
      (∀ x : Fin 3,
        cesaroKernelAct S_lr t f x - ∑ a : Fin 3, (P_lr a x : ℝ) * cesaroKernelAct S_lr t f a =
          (t + 1 : ℝ)⁻¹ * (f x - iterKernelAct S_lr (t + 1) f x)) ∧
      (∀ {m : ℕ}, m ≤ t →
        stationaryVariance swapLaw3.prob (iterKernelAct S_lr t f) ≤
          stationaryVariance swapLaw3.prob (iterKernelAct S_lr m f)) ∧
      stationaryVariance (fun x => (uniformRationalProb3 x : ℝ)) (cesaroKernelAct S_lr t f) ≤
        (t + 1 : ℝ)⁻¹ *
          ∑ m ∈ Finset.range (t + 1),
            stationaryVariance (fun x => (uniformRationalProb3 x : ℝ)) (iterKernelAct S_lr m f) ∧
      stationaryVariance (fun x => (uniformRationalProb3 x : ℝ)) (cesaroKernelAct S_lr t f) ≤
        stationaryVariance (fun x => (uniformRationalProb3 x : ℝ)) f ∧
      stationaryVariance swapLaw3.prob (cesaroKernelAct S_lr t f) ≤
        ((t + 1 : ℝ)⁻¹ * ∑ m ∈ Finset.range (t + 1), (1 - (α_ref_q : ℝ)) ^ (2 * m)) *
          stationaryVariance swapLaw3.prob f) ∧
    ((∀ f : Fin 3 → ℝ,
        diagPart
            (compiledCesaroChannel K_ideal t
              (Matrix.diagonal (fun y => (swapLaw3.prob y : ℂ) * (f y : ℂ)))) =
          Matrix.diagonal (fun a => ((swapLaw3.prob a * cesaroKernelAct S_lr t f a : ℝ) : ℂ))) ∧
      (∀ B : Operator 3,
        diagPart (compiledCesaroChannel K_ideal t (offDiagPart B)) = 0 ∧
        diagPart (compiledCesaroChannel K_ideal t B) =
          diagPart (compiledCesaroChannel K_ideal t (diagPart B)))) ∧
    (∀ (f : Fin 3 → ℝ) (x y : Fin 3),
      ‖(diagPart
          (compiledCesaroChannel K_comp t
            (Matrix.diagonal (fun z => (swapLaw3.prob z : ℂ) * (f z : ℂ))))) x y -
        (Matrix.diagonal
          (fun a => ((swapLaw3.prob a * cesaroKernelAct S_lr t f a : ℝ) : ℂ))) x y‖ ≤
        ‖(compiledCesaroChannel K_comp t
            (Matrix.diagonal (fun z => (swapLaw3.prob z : ℂ) * (f z : ℂ)))) x y -
          (cesaroLift S_lr π_lr t
            (Matrix.diagonal (fun z => (swapLaw3.prob z : ℂ) * (f z : ℂ)))) x y‖ ∧
      ‖(compiledCesaroChannel K_comp t
          (Matrix.diagonal (fun z => (swapLaw3.prob z : ℂ) * (f z : ℂ)))) x x -
        ((swapLaw3.prob x * cesaroKernelAct S_lr t f x : ℝ) : ℂ)‖ =
        ‖(compiledCesaroChannel K_comp t
            (Matrix.diagonal (fun z => (swapLaw3.prob z : ℂ) * (f z : ℂ)))) x x -
          (cesaroLift S_lr π_lr t
            (Matrix.diagonal (fun z => (swapLaw3.prob z : ℂ) * (f z : ℂ)))) x x‖) ∧
    (∀ (δ_t : ℝ),
      δ_t ≤ (t : ℝ) * ((2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2))) →
      (∀ (f : Fin 3 → ℝ) (x y : Fin 3),
        (∀ m ∈ Finset.range (t + 1),
          ‖(((stepKrausChannel K_comp)^[m])
              (Matrix.diagonal (fun z => (swapLaw3.prob z : ℂ) * (f z : ℂ))) -
            ((weightedLift S_lr π_lr)^[m])
              (Matrix.diagonal (fun z => (swapLaw3.prob z : ℂ) * (f z : ℂ)))) x y‖ ≤ δ_t) →
        ‖(diagPart
            (compiledCesaroChannel K_comp t
              (Matrix.diagonal (fun z => (swapLaw3.prob z : ℂ) * (f z : ℂ))))) x y -
          (Matrix.diagonal
            (fun a => ((swapLaw3.prob a * cesaroKernelAct S_lr t f a : ℝ) : ℂ))) x y‖ ≤
          (1 / 2 : ℝ) ^ (K + 1) ∧
        ‖(compiledCesaroChannel K_comp t
            (Matrix.diagonal (fun z => (swapLaw3.prob z : ℂ) * (f z : ℂ))) -
          cesaroLift S_lr π_lr t
            (Matrix.diagonal (fun z => (swapLaw3.prob z : ℂ) * (f z : ℂ)))) x y‖ ≤
          (1 / 2 : ℝ) ^ (K + 1)) ∧
      (∀ (B : Operator 3) (x y : Fin 3),
        (∀ m ∈ Finset.range (t + 1),
          ‖(((stepKrausChannel K_comp)^[m]) (offDiagPart B) -
            ((weightedLift S_lr π_lr)^[m]) (offDiagPart B)) x y‖ ≤ δ_t) →
        ‖(diagPart (compiledCesaroChannel K_comp t (offDiagPart B))) x y‖ ≤
          (1 / 2 : ℝ) ^ (K + 1))) := by
  dsimp only
  have hmass : ∀ x : Fin 3, 1 ≤ (3 : ℝ) * swapLaw3.prob x := by
    intro x
    norm_num [swapLaw3]
  have hsyn := sharedRationalCesaroObservableAndVariance_master_synthesis (R := R)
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
  (iterKernelAct_eq_of_kernel_eq
   cesaroKernelAct_eq_of_kernel_eq
   stationaryExpectation_cesaroKernelAct_of_rationalCast
   cesaroKernelAct_sub_kernelAct_cesaroKernelAct_of_rationalCast
   cesaroKernelAct_sub_cesaroKernelAct_kernelAct_of_rationalCast
   cesaroKernelAct_of_coalescingRationalCast
   stationaryVariance_cesaroKernelAct_of_rationalCast_le_sum
   stationaryVariance_cesaroKernelAct_of_rationalCast_le
   stationaryVariance_cesaroKernelAct_of_refreshRationalCast_le
   stationaryVariance_cesaroKernelAct_of_lazyRefreshRationalCast_le
   diagPart_compiledCesaroChannel_idealStepKraus_diagonal_observable
   compiled_cesaro_diagonal_observable_entry_approx
   compiled_cesaro_diagonal_observable_diag_approx
   compiled_cesaro_diagonal_observable_offDiag_approx
   compiled_cesaro_diagonal_observable_precision_budget
   sharedRationalCesaroObservableAndVariance_master_synthesis
   sharedRationalRefreshSwap3_cesaroObservable_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.SharedRationalChannel

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General

export DyadicPattern
  (iterKernelAct_eq_of_kernel_eq
   cesaroKernelAct_eq_of_kernel_eq
   stationaryExpectation_cesaroKernelAct_of_rationalCast
   cesaroKernelAct_sub_kernelAct_cesaroKernelAct_of_rationalCast
   cesaroKernelAct_sub_cesaroKernelAct_kernelAct_of_rationalCast
   cesaroKernelAct_of_coalescingRationalCast
   stationaryVariance_cesaroKernelAct_of_rationalCast_le_sum
   stationaryVariance_cesaroKernelAct_of_rationalCast_le
   stationaryVariance_cesaroKernelAct_of_refreshRationalCast_le
   stationaryVariance_cesaroKernelAct_of_lazyRefreshRationalCast_le
   diagPart_compiledCesaroChannel_idealStepKraus_diagonal_observable
   compiled_cesaro_diagonal_observable_entry_approx
   compiled_cesaro_diagonal_observable_diag_approx
   compiled_cesaro_diagonal_observable_offDiag_approx
   compiled_cesaro_diagonal_observable_precision_budget
   sharedRationalCesaroObservableAndVariance_master_synthesis
   sharedRationalRefreshSwap3_cesaroObservable_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization.General

namespace QuantumAlgorithmResearch.CouplingCPCharacterization

export QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern
  (iterKernelAct_eq_of_kernel_eq
   cesaroKernelAct_eq_of_kernel_eq
   stationaryExpectation_cesaroKernelAct_of_rationalCast
   cesaroKernelAct_sub_kernelAct_cesaroKernelAct_of_rationalCast
   cesaroKernelAct_sub_cesaroKernelAct_kernelAct_of_rationalCast
   cesaroKernelAct_of_coalescingRationalCast
   stationaryVariance_cesaroKernelAct_of_rationalCast_le_sum
   stationaryVariance_cesaroKernelAct_of_rationalCast_le
   stationaryVariance_cesaroKernelAct_of_refreshRationalCast_le
   stationaryVariance_cesaroKernelAct_of_lazyRefreshRationalCast_le
   diagPart_compiledCesaroChannel_idealStepKraus_diagonal_observable
   compiled_cesaro_diagonal_observable_entry_approx
   compiled_cesaro_diagonal_observable_diag_approx
   compiled_cesaro_diagonal_observable_offDiag_approx
   compiled_cesaro_diagonal_observable_precision_budget
   sharedRationalCesaroObservableAndVariance_master_synthesis
   sharedRationalRefreshSwap3_cesaroObservable_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.RationalLDL

export QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern
  (iterKernelAct_eq_of_kernel_eq
   cesaroKernelAct_eq_of_kernel_eq
   stationaryExpectation_cesaroKernelAct_of_rationalCast
   cesaroKernelAct_sub_kernelAct_cesaroKernelAct_of_rationalCast
   cesaroKernelAct_sub_cesaroKernelAct_kernelAct_of_rationalCast
   cesaroKernelAct_of_coalescingRationalCast
   stationaryVariance_cesaroKernelAct_of_rationalCast_le_sum
   stationaryVariance_cesaroKernelAct_of_rationalCast_le
   stationaryVariance_cesaroKernelAct_of_refreshRationalCast_le
   stationaryVariance_cesaroKernelAct_of_lazyRefreshRationalCast_le
   diagPart_compiledCesaroChannel_idealStepKraus_diagonal_observable
   compiled_cesaro_diagonal_observable_entry_approx
   compiled_cesaro_diagonal_observable_diag_approx
   compiled_cesaro_diagonal_observable_offDiag_approx
   compiled_cesaro_diagonal_observable_precision_budget
   sharedRationalCesaroObservableAndVariance_master_synthesis
   sharedRationalRefreshSwap3_cesaroObservable_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization.RationalLDL
