import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralErgodicAndSpectralSynthesis
import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralPerturbedPhaseAndMixingSynthesis
import Qatlib.Foundations.PureStateMath.MixedState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdaptiveCP.BranchTrace

/-!
# Classical-to-quantum observable bridge, $L^2(\pi)$ variance contraction, Poincaré inequalities, and pure-phase decay for `refreshSource`

This module establishes the spectral-variance and observable-evolution bridge for general
Markov couplings `S : CouplingSource Ω` and their Doeblin reset/refresh perturbations
`refreshSource S π α hα0 hα1`:
1. **Stationary expectation, stationary variance, and Markov kernel action on observables**:
   - Defines `stationaryExpectation π_prob f`, `stationaryVariance π_prob f`, one-step Markov
     action `kernelAct S f`, and $t$-step Markov action `iterKernelAct S t f`.
   - Proves exact stationarity preservation `stationaryExpectation_kernelAct` and
     `stationaryExpectation_iterKernelAct`, the classical-to-quantum diagonal observable bridge
     `weightedLift_iter_diagonal_classical_observable`, unconditional $L^2(\pi)$ variance
     non-expansion `stationaryVariance_kernelAct_le`, and geometric $L^2(\pi)$ variance
     contraction `stationaryVariance_iterKernelAct_refreshSource_le` at rate `(1 - α) ^ (2 * t)`.
2. **Exact Dirichlet-variance identities and unconditional Poincaré inequality for `refreshSource`**:
   - Identifies `dirichletForm` of `coalescingSource` and `independentSource` with
     `stationaryVariance π_prob f`.
   - Proves the exact decomposition `dirichletForm_refreshSource` and the unconditional
     Poincaré inequality `α * stationaryVariance π.prob f ≤ dirichletForm (refreshSource ...) π.prob f`,
     as well as spectral-gap combination rules for `refreshSource` and `lazySource`.
3. **Pure-state phase contraction for `refreshSource` and master synthesis**:
   - Proves `weightedLift_coalescingSource_eq_trace_smul_sourceTarget` and `weightedLift_refreshSource`
     for arbitrary matrices `A`.
   - Proves exact `(1 - α) ^ m` pure-phase deviation scaling and `(1 - α) ^ (2 * m)` squared
     Frobenius decay for `refreshSource` without requiring equal one-copy kernels.
   - Packages all results into `general_spectral_contraction_and_variance_master_synthesis`.
-/

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General

set_option autoImplicit false

open Matrix
open scoped BigOperators ComplexOrder


variable {Ω : Type*} [Fintype Ω]

/-! ## 1. Stationary expectation, stationary variance, and Markov kernel action on observables -/

/-- Stationary expectation `𝔼_π[f] = ∑ x, π_prob x * f x` of a real observable `f : Ω → ℝ`. -/
noncomputable def stationaryExpectation (π_prob : Ω → ℝ) (f : Ω → ℝ) : ℝ :=
  ∑ x : Ω, π_prob x * f x

/-- Stationary variance `Var_π(f) = ∑ x, π_prob x * (f x - 𝔼_π[f]) ^ 2` of a real observable `f : Ω → ℝ`. -/
noncomputable def stationaryVariance (π_prob : Ω → ℝ) (f : Ω → ℝ) : ℝ :=
  ∑ x : Ω, π_prob x * (f x - stationaryExpectation π_prob f) ^ 2

/-- Expectation of a constant function under a normalized distribution `π_prob`. -/
theorem stationaryExpectation_const {π_prob : Ω → ℝ}
    (hnorm : ∑ x : Ω, π_prob x = 1) (c : ℝ) :
    stationaryExpectation π_prob (fun _ => c) = c := by
  dsimp [stationaryExpectation]
  rw [← Finset.sum_mul, hnorm, one_mul]

/-- Linearity of `stationaryExpectation` under addition. -/
theorem stationaryExpectation_add (π_prob : Ω → ℝ) (f g : Ω → ℝ) :
    stationaryExpectation π_prob (fun x => f x + g x) =
      stationaryExpectation π_prob f + stationaryExpectation π_prob g := by
  dsimp [stationaryExpectation]
  simp only [mul_add, Finset.sum_add_distrib]

/-- Linearity of `stationaryExpectation` under scalar multiplication. -/
theorem stationaryExpectation_smul (π_prob : Ω → ℝ) (c : ℝ) (f : Ω → ℝ) :
    stationaryExpectation π_prob (fun x => c * f x) =
      c * stationaryExpectation π_prob f := by
  dsimp [stationaryExpectation]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  ring

/-- Linearity of `stationaryExpectation` under subtraction. -/
theorem stationaryExpectation_sub (π_prob : Ω → ℝ) (f g : Ω → ℝ) :
    stationaryExpectation π_prob (fun x => f x - g x) =
      stationaryExpectation π_prob f - stationaryExpectation π_prob g := by
  dsimp [stationaryExpectation]
  simp only [mul_sub, Finset.sum_sub_distrib]

/-- `stationaryVariance π_prob f` is non-negative whenever `π_prob` is entrywise non-negative. -/
theorem stationaryVariance_nonneg {π_prob : Ω → ℝ}
    (hpos : ∀ x : Ω, 0 ≤ π_prob x) (f : Ω → ℝ) :
    0 ≤ stationaryVariance π_prob f := by
  apply Finset.sum_nonneg
  intro x _
  exact mul_nonneg (hpos x) (sq_nonneg _)

/-- Variance of a constant function under a normalized distribution vanishes. -/
theorem stationaryVariance_const_eq_zero {π_prob : Ω → ℝ}
    (hnorm : ∑ x : Ω, π_prob x = 1) (c : ℝ) :
    stationaryVariance π_prob (fun _ => c) = 0 := by
  dsimp [stationaryVariance]
  rw [stationaryExpectation_const hnorm c]
  simp

/-- Translation invariance of `stationaryVariance` under adding a constant `c`. -/
theorem stationaryVariance_add_const {π_prob : Ω → ℝ}
    (hnorm : ∑ x : Ω, π_prob x = 1) (f : Ω → ℝ) (c : ℝ) :
    stationaryVariance π_prob (fun x => f x + c) = stationaryVariance π_prob f := by
  dsimp [stationaryVariance]
  rw [stationaryExpectation_add, stationaryExpectation_const hnorm c]
  apply Finset.sum_congr rfl
  intro x _
  ring

/-- Quadratic scaling of `stationaryVariance` under scalar multiplication. -/
theorem stationaryVariance_smul (π_prob : Ω → ℝ) (c : ℝ) (f : Ω → ℝ) :
    stationaryVariance π_prob (fun x => c * f x) = c ^ 2 * stationaryVariance π_prob f := by
  dsimp [stationaryVariance]
  rw [stationaryExpectation_smul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  ring

/-- Classical variance decomposition `Var_π(f) = 𝔼_π[f^2] - (𝔼_π[f])^2` for normalized `π_prob`. -/
theorem stationaryVariance_eq_expectation_sq_sub_sq_expectation
    {π_prob : Ω → ℝ} (hnorm : ∑ x : Ω, π_prob x = 1) (f : Ω → ℝ) :
    stationaryVariance π_prob f =
      stationaryExpectation π_prob (fun x => (f x) ^ 2) -
        (stationaryExpectation π_prob f) ^ 2 := by
  set μ := stationaryExpectation π_prob f
  have hterm (x : Ω) :
      π_prob x * (f x - μ) ^ 2 =
        π_prob x * (f x) ^ 2 - 2 * μ * (π_prob x * f x) + π_prob x * μ ^ 2 := by ring
  change (∑ x : Ω, π_prob x * (f x - μ) ^ 2) =
    (∑ x : Ω, π_prob x * (f x) ^ 2) - μ ^ 2
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul, hnorm]
  change (∑ x : Ω, π_prob x * f x ^ 2) - 2 * μ * μ + 1 * μ ^ 2 =
    (∑ x : Ω, π_prob x * f x ^ 2) - μ ^ 2
  ring

variable [DecidableEq Ω]

/-- One-step Markov kernel action `(P f)(x) = ∑ a, S.kernel a x * f a` on a real observable `f : Ω → ℝ`. -/
def kernelAct (S : CouplingSource Ω) (f : Ω → ℝ) (x : Ω) : ℝ :=
  ∑ a : Ω, S.kernel a x * f a

/-- $t$-step Markov kernel action `(P^t f)(x) = ∑ a, iterKernel S t a x * f a` on a real observable `f : Ω → ℝ`. -/
def iterKernelAct (S : CouplingSource Ω) (t : ℕ) (f : Ω → ℝ) (x : Ω) : ℝ :=
  ∑ a : Ω, iterKernel S t a x * f a

/-- `kernelAct S` fixes constant functions. -/
@[simp] theorem kernelAct_const (S : CouplingSource Ω) (c : ℝ) (x : Ω) :
    kernelAct S (fun _ => c) x = c := by
  dsimp [kernelAct]
  rw [← Finset.sum_mul, S.stochastic x, one_mul]

/-- At $t = 0$, `iterKernelAct S 0` is the identity on observables. -/
@[simp] theorem iterKernelAct_zero (S : CouplingSource Ω) (f : Ω → ℝ) (x : Ω) :
    iterKernelAct S 0 f x = f x := by
  simp [iterKernelAct, iterKernel]

/-- At $t = 1$, `iterKernelAct S 1` coincides with `kernelAct S`. -/
@[simp] theorem iterKernelAct_one (S : CouplingSource Ω) (f : Ω → ℝ) (x : Ω) :
    iterKernelAct S 1 f x = kernelAct S f x := by
  simp [iterKernelAct, kernelAct]

/-- Semigroup step relation for `iterKernelAct`:
`iterKernelAct S (t + 1) f x = kernelAct S (iterKernelAct S t f) x`. -/
theorem iterKernelAct_succ_apply (S : CouplingSource Ω) (t : ℕ) (f : Ω → ℝ) (x : Ω) :
    iterKernelAct S (t + 1) f x = kernelAct S (iterKernelAct S t f) x := by
  dsimp [iterKernelAct, kernelAct]
  calc
    ∑ a : Ω, iterKernel S (t + 1) a x * f a =
        ∑ a : Ω, ∑ y : Ω, (iterKernel S t a y * S.kernel y x) * f a := by
      apply Finset.sum_congr rfl
      intro a _
      rw [iterKernel_succ_right, Finset.sum_mul]
    _ = ∑ y : Ω, S.kernel y x * ∑ a : Ω, iterKernel S t a y * f a := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      ring

/-- `kernelAct S` preserves `stationaryExpectation π.prob` for any `π : StationaryLaw S`. -/
theorem stationaryExpectation_kernelAct (S : CouplingSource Ω) (π : StationaryLaw S)
    (f : Ω → ℝ) :
    stationaryExpectation π.prob (kernelAct S f) = stationaryExpectation π.prob f := by
  dsimp [stationaryExpectation, kernelAct]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  have hterm :
      ∑ x : Ω, π.prob x * (S.kernel a x * f a) =
        (∑ x : Ω, S.kernel a x * π.prob x) * f a := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    ring
  rw [hterm, π.stationary a]

/-- `iterKernelAct S t` preserves `stationaryExpectation π.prob` at every step $t \in \mathbb{N}$. -/
theorem stationaryExpectation_iterKernelAct (S : CouplingSource Ω) (π : StationaryLaw S)
    (t : ℕ) (f : Ω → ℝ) :
    stationaryExpectation π.prob (iterKernelAct S t f) = stationaryExpectation π.prob f := by
  induction t with
  | zero =>
    dsimp [stationaryExpectation]
    simp only [iterKernelAct_zero]
  | succ t ih =>
    have hfun : iterKernelAct S (t + 1) f = kernelAct S (iterKernelAct S t f) := by
      ext x
      exact iterKernelAct_succ_apply S t f x
    rw [hfun, stationaryExpectation_kernelAct S π, ih]

/-- Exact quantum-to-classical diagonal observable bridge:
evolving the stationary-weighted diagonal operator `Diag(a ↦ π(a) f(a))` for $t$ steps under
`weightedLift S π` yields `(π.prob x : ℂ) * (iterKernelAct S t f x : ℂ)` on the diagonal. -/
theorem weightedLift_iter_diagonal_classical_observable
    (S : CouplingSource Ω) (π : StationaryLaw S)
    (t : ℕ) (f : Ω → ℝ) (x : Ω) :
    ((weightedLift S π)^[t]) (Matrix.diagonal (fun a => (π.prob a : ℂ) * (f a : ℂ))) x x =
      (π.prob x : ℂ) * (iterKernelAct S t f x : ℂ) := by
  rw [weightedLift_iter_diagonal]
  dsimp [iterKernelAct]
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Matrix.diagonal_apply_eq]
  have ha : (π.prob a : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt (π.positive a)
  calc
    (π.prob x : ℂ) / (π.prob a : ℂ) * (iterKernel S t a x : ℂ) * ((π.prob a : ℂ) * (f a : ℂ)) =
      ((π.prob x : ℂ) / (π.prob a : ℂ) * (π.prob a : ℂ)) *
        ((iterKernel S t a x : ℂ) * (f a : ℂ)) := by ring
    _ = (π.prob x : ℂ) * ((iterKernel S t a x : ℂ) * (f a : ℂ)) := by
      rw [div_mul_cancel₀ _ ha]

/-- Pointwise Jensen / Cauchy–Schwarz inequality for `kernelAct S`:
`(kernelAct S g x) ^ 2 ≤ kernelAct S (fun a => (g a) ^ 2) x`. -/
theorem kernelAct_sq_le_kernelAct_sq (S : CouplingSource Ω) (g : Ω → ℝ) (x : Ω) :
    (kernelAct S g x) ^ 2 ≤ kernelAct S (fun a => (g a) ^ 2) x := by
  set μ := kernelAct S g x
  have hnonneg : 0 ≤ ∑ a : Ω, S.kernel a x * (g a - μ) ^ 2 := by
    apply Finset.sum_nonneg
    intro a _
    exact mul_nonneg (kernel_nonneg S a x) (sq_nonneg _)
  have hid :
      ∑ a : Ω, S.kernel a x * (g a - μ) ^ 2 =
        kernelAct S (fun a => (g a) ^ 2) x - μ ^ 2 := by
    have hterm (a : Ω) :
        S.kernel a x * (g a - μ) ^ 2 =
          S.kernel a x * (g a) ^ 2 - 2 * μ * (S.kernel a x * g a) +
            S.kernel a x * μ ^ 2 := by ring
    change (∑ a : Ω, S.kernel a x * (g a - μ) ^ 2) =
      (∑ a : Ω, S.kernel a x * (g a) ^ 2) - μ ^ 2
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul, S.stochastic x]
    change (∑ a : Ω, S.kernel a x * g a ^ 2) - 2 * μ * μ + 1 * μ ^ 2 =
      (∑ a : Ω, S.kernel a x * g a ^ 2) - μ ^ 2
    ring
  linarith

/-- Unconditional $L^2(\pi)$ variance non-expansion for `kernelAct S`:
`stationaryVariance π.prob (kernelAct S f) ≤ stationaryVariance π.prob f`. -/
theorem stationaryVariance_kernelAct_le (S : CouplingSource Ω) (π : StationaryLaw S)
    (f : Ω → ℝ) :
    stationaryVariance π.prob (kernelAct S f) ≤ stationaryVariance π.prob f := by
  set μ := stationaryExpectation π.prob f
  have hshift (x : Ω) :
      kernelAct S f x - μ = kernelAct S (fun a => f a - μ) x := by
    dsimp [kernelAct]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, S.stochastic x, one_mul]
  have hle :
      stationaryVariance π.prob (kernelAct S f) ≤
        stationaryExpectation π.prob (kernelAct S (fun a => (f a - μ) ^ 2)) := by
    unfold stationaryVariance
    rw [stationaryExpectation_kernelAct S π f]
    unfold stationaryExpectation
    apply Finset.sum_le_sum
    intro x _
    change π.prob x * (kernelAct S f x - μ) ^ 2 ≤
      π.prob x * kernelAct S (fun a => (f a - μ) ^ 2) x
    rw [hshift x]
    exact mul_le_mul_of_nonneg_left
      (kernelAct_sq_le_kernelAct_sq S (fun a => f a - μ) x)
      (le_of_lt (π.positive x))
  rwa [stationaryExpectation_kernelAct S π (fun a => (f a - μ) ^ 2)] at hle

/-- Exact decomposition of `kernelAct` for `refreshSource S π α hα0 hα1`:
`kernelAct (refreshSource ...) f x = (1 - α) * kernelAct S f x + α * stationaryExpectation π.prob f`. -/
theorem kernelAct_refreshSource (S : CouplingSource Ω) (π : StationaryLaw S)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (f : Ω → ℝ) (x : Ω) :
    kernelAct (refreshSource S π α hα0 hα1) f x =
      (1 - α) * kernelAct S f x + α * stationaryExpectation π.prob f := by
  dsimp [kernelAct, refreshSource, twoWaySource, coalescingSource, stationaryExpectation]
  have hterm (a : Ω) :
      ((1 - α) * S.kernel a x + α * π.prob a) * f a =
        (1 - α) * (S.kernel a x * f a) + α * (π.prob a * f a) := by ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- Exact one-step variance scaling of `kernelAct` under `refreshSource`:
`stationaryVariance π.prob (kernelAct (refreshSource ...) f) = (1 - α) ^ 2 * stationaryVariance π.prob (kernelAct S f)`. -/
theorem stationaryVariance_kernelAct_refreshSource_eq
    (S : CouplingSource Ω) (π : StationaryLaw S)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (f : Ω → ℝ) :
    stationaryVariance π.prob (kernelAct (refreshSource S π α hα0 hα1) f) =
      (1 - α) ^ 2 * stationaryVariance π.prob (kernelAct S f) := by
  have hfun :
      kernelAct (refreshSource S π α hα0 hα1) f =
        fun x => (1 - α) * kernelAct S f x + α * stationaryExpectation π.prob f := by
    ext x
    exact kernelAct_refreshSource S π α hα0 hα1 f x
  rw [hfun, stationaryVariance_add_const π.normalized, stationaryVariance_smul]

/-- Unconditional one-step $L^2(\pi)$ variance contraction for `refreshSource`:
`stationaryVariance π.prob (kernelAct (refreshSource ...) f) ≤ (1 - α) ^ 2 * stationaryVariance π.prob f`. -/
theorem stationaryVariance_kernelAct_refreshSource_le
    (S : CouplingSource Ω) (π : StationaryLaw S)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (f : Ω → ℝ) :
    stationaryVariance π.prob (kernelAct (refreshSource S π α hα0 hα1) f) ≤
      (1 - α) ^ 2 * stationaryVariance π.prob f := by
  rw [stationaryVariance_kernelAct_refreshSource_eq]
  exact mul_le_mul_of_nonneg_left (stationaryVariance_kernelAct_le S π f) (sq_nonneg _)

/-- Unconditional $t$-step geometric $L^2(\pi)$ variance contraction for `refreshSource`:
`stationaryVariance π.prob (iterKernelAct (refreshSource ...) t f) ≤ (1 - α) ^ (2 * t) * stationaryVariance π.prob f`. -/
theorem stationaryVariance_iterKernelAct_refreshSource_le
    (S : CouplingSource Ω) (π : StationaryLaw S)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (t : ℕ) (f : Ω → ℝ) :
    stationaryVariance π.prob (iterKernelAct (refreshSource S π α hα0 hα1) t f) ≤
      (1 - α) ^ (2 * t) * stationaryVariance π.prob f := by
  induction t with
  | zero =>
    have hfun : iterKernelAct (refreshSource S π α hα0 hα1) 0 f = f := by
      ext x
      exact iterKernelAct_zero _ f x
    rw [hfun, mul_zero, pow_zero, one_mul]
  | succ t ih =>
    have hfun :
        iterKernelAct (refreshSource S π α hα0 hα1) (t + 1) f =
          kernelAct (refreshSource S π α hα0 hα1)
            (iterKernelAct (refreshSource S π α hα0 hα1) t f) := by
      ext x
      exact iterKernelAct_succ_apply _ t f x
    rw [hfun]
    calc
      stationaryVariance π.prob
          (kernelAct (refreshSource S π α hα0 hα1)
            (iterKernelAct (refreshSource S π α hα0 hα1) t f)) ≤
        (1 - α) ^ 2 *
          stationaryVariance π.prob (iterKernelAct (refreshSource S π α hα0 hα1) t f) :=
        stationaryVariance_kernelAct_refreshSource_le S π α hα0 hα1 _
      _ ≤ (1 - α) ^ 2 * ((1 - α) ^ (2 * t) * stationaryVariance π.prob f) :=
        mul_le_mul_of_nonneg_left ih (sq_nonneg _)
      _ = (1 - α) ^ (2 * (t + 1)) * stationaryVariance π.prob f := by
        rw [← mul_assoc, ← pow_add, mul_add, mul_one, add_comm 2 (2 * t)]

/-! ## 2. Exact Poincaré / spectral-gap identities & unconditional Poincaré inequality for `refreshSource` -/

/-- For `coalescingSource`, `dirichletForm` equals `stationaryVariance π_prob f`. -/
theorem dirichletForm_coalescingSource_eq_stationaryVariance
    (π_prob : Ω → ℝ) (hpos : ∀ x : Ω, 0 < π_prob x)
    (hnorm : ∑ x : Ω, π_prob x = 1) (f : Ω → ℝ) :
    dirichletForm (coalescingSource π_prob hpos hnorm) π_prob f =
      stationaryVariance π_prob f :=
  dirichletForm_coalescingSource_eq_variance π_prob hpos hnorm f

/-- For `independentSource`, `dirichletForm` equals `stationaryVariance π_prob f`. -/
theorem dirichletForm_independentSource_eq_stationaryVariance
    (π_prob : Ω → ℝ) (hpos : ∀ x : Ω, 0 < π_prob x)
    (hnorm : ∑ x : Ω, π_prob x = 1) (f : Ω → ℝ) :
    dirichletForm (independentSource π_prob hpos hnorm) π_prob f =
      stationaryVariance π_prob f :=
  dirichletForm_coalescingSource_eq_variance π_prob hpos hnorm f

/-- Exact Dirichlet-variance decomposition for `refreshSource S π α hα0 hα1`:
`dirichletForm (refreshSource ...) π.prob f = (1 - α) * dirichletForm S π.prob f + α * stationaryVariance π.prob f`. -/
theorem dirichletForm_refreshSource
    (S : CouplingSource Ω) (π : StationaryLaw S)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (f : Ω → ℝ) :
    dirichletForm (refreshSource S π α hα0 hα1) π.prob f =
      (1 - α) * dirichletForm S π.prob f + α * stationaryVariance π.prob f := by
  dsimp [refreshSource]
  rw [dirichletForm_twoWaySource,
    dirichletForm_coalescingSource_eq_stationaryVariance π.prob π.positive π.normalized f]

/-- Unconditional Poincaré inequality for `refreshSource S π α hα0 hα1`:
`α * stationaryVariance π.prob f ≤ dirichletForm (refreshSource S π α hα0 hα1) π.prob f`. -/
theorem poincare_inequality_refreshSource
    (S : CouplingSource Ω) (π : StationaryLaw S)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (f : Ω → ℝ) :
    α * stationaryVariance π.prob f ≤
      dirichletForm (refreshSource S π α hα0 hα1) π.prob f := by
  rw [dirichletForm_refreshSource]
  have hdir : 0 ≤ (1 - α) * dirichletForm S π.prob f :=
    mul_nonneg (sub_nonneg.mpr hα1)
      (dirichletForm_nonneg S (fun x => le_of_lt (π.positive x)) f)
  linarith

/-- Spectral-gap boost under `refreshSource`: if `S` satisfies a Poincaré inequality with
constant `gap`, then `refreshSource S π α hα0 hα1` satisfies a Poincaré inequality with
constant `(1 - α) * gap + α`. -/
theorem poincare_inequality_refreshSource_of_poincare
    (S : CouplingSource Ω) (π : StationaryLaw S)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {gap : ℝ}
    (hpoinc : ∀ g : Ω → ℝ, gap * stationaryVariance π.prob g ≤ dirichletForm S π.prob g)
    (f : Ω → ℝ) :
    ((1 - α) * gap + α) * stationaryVariance π.prob f ≤
      dirichletForm (refreshSource S π α hα0 hα1) π.prob f := by
  rw [dirichletForm_refreshSource]
  have h1 : (1 - α) * (gap * stationaryVariance π.prob f) ≤ (1 - α) * dirichletForm S π.prob f :=
    mul_le_mul_of_nonneg_left (hpoinc f) (sub_nonneg.mpr hα1)
  linarith

/-- Spectral-gap scaling under `lazySource`: if `S` satisfies a Poincaré inequality with
constant `gap`, then `lazySource S α hα0 hα1` satisfies a Poincaré inequality with
constant `α * gap`. -/
theorem poincare_inequality_lazySource
    (S : CouplingSource Ω) (π_prob : Ω → ℝ)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {gap : ℝ}
    (hpoinc : ∀ g : Ω → ℝ, gap * stationaryVariance π_prob g ≤ dirichletForm S π_prob g)
    (f : Ω → ℝ) :
    (α * gap) * stationaryVariance π_prob f ≤
      dirichletForm (lazySource S α hα0 hα1) π_prob f := by
  rw [dirichletForm_lazySource]
  have h1 : α * (gap * stationaryVariance π_prob f) ≤ α * dirichletForm S π_prob f :=
    mul_le_mul_of_nonneg_left (hpoinc f) hα0
  linarith

/-! ## 3. Pure-state phase contraction for `refreshSource` & master spectral-variance-ergodic synthesis -/

/-- `weightedLift` of `coalescingSource` is the rank-1 quantum reset channel
`A ↦ (Matrix.trace A) • sourceTarget`. -/
theorem weightedLift_coalescingSource_eq_trace_smul_sourceTarget
    (π_prob : Ω → ℝ) (hpos : ∀ x : Ω, 0 < π_prob x) (hsum : ∑ x : Ω, π_prob x = 1)
    (A : Matrix Ω Ω ℂ) :
    weightedLift (coalescingSource π_prob hpos hsum) (coalescingLaw π_prob hpos hsum) A =
      (Matrix.trace A) • sourceTarget (coalescingLaw π_prob hpos hsum) := by
  ext x y
  simp only [weightedLift, coalescingSource, Matrix.smul_apply, smul_eq_mul,
    Matrix.trace, Matrix.diag_apply, sourceTarget, sourceAmplitude_star]
  have hinner (a : Ω) :
      (∑ b : Ω,
        (sourceAmplitude (coalescingLaw π_prob hpos hsum) x *
          sourceAmplitude (coalescingLaw π_prob hpos hsum) y) /
          (sourceAmplitude (coalescingLaw π_prob hpos hsum) a *
            sourceAmplitude (coalescingLaw π_prob hpos hsum) b) *
          ((if a = b then π_prob a else 0 : ℝ) : ℂ) * A a b) =
        A a a * (sourceAmplitude (coalescingLaw π_prob hpos hsum) x *
          sourceAmplitude (coalescingLaw π_prob hpos hsum) y) := by
    have hterm (b : Ω) :
        (sourceAmplitude (coalescingLaw π_prob hpos hsum) x *
          sourceAmplitude (coalescingLaw π_prob hpos hsum) y) /
          (sourceAmplitude (coalescingLaw π_prob hpos hsum) a *
            sourceAmplitude (coalescingLaw π_prob hpos hsum) b) *
          ((if a = b then π_prob a else 0 : ℝ) : ℂ) * A a b =
        if a = b then
          (sourceAmplitude (coalescingLaw π_prob hpos hsum) x *
            sourceAmplitude (coalescingLaw π_prob hpos hsum) y) /
            (sourceAmplitude (coalescingLaw π_prob hpos hsum) a *
              sourceAmplitude (coalescingLaw π_prob hpos hsum) a) *
            (π_prob a : ℂ) * A a a
        else 0 := by
      split_ifs with hab
      · subst hab; rfl
      · simp
    simp only [hterm, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    have hsq :
        sourceAmplitude (coalescingLaw π_prob hpos hsum) a *
          sourceAmplitude (coalescingLaw π_prob hpos hsum) a = (π_prob a : ℂ) := by
      simpa only [sq, coalescingLaw] using sourceAmplitude_sq (coalescingLaw π_prob hpos hsum) a
    have ha : (π_prob a : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt (hpos a)
    rw [hsq, div_mul_cancel₀ _ ha, mul_comm]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl (fun a _ => hinner a)

/-- Exact superoperator decomposition of `weightedLift` for `refreshSource S π α hα0 hα1`
on arbitrary matrices `A : Matrix Ω Ω ℂ`. -/
theorem weightedLift_refreshSource
    (S : CouplingSource Ω) (π : StationaryLaw S)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (A : Matrix Ω Ω ℂ) :
    weightedLift (refreshSource S π α hα0 hα1) (refreshLaw S π α hα0 hα1) A =
      ((1 - α : ℝ) : ℂ) • weightedLift S π A +
        (α : ℂ) • ((Matrix.trace A) • sourceTarget π) := by
  dsimp only [refreshSource, refreshLaw]
  rw [weightedLift_twoWaySource,
    weightedLift_coalescingSource_eq_trace_smul_sourceTarget]
  rfl

/-- One-step eigenrelation for any `S`-fixed `phaseProjector π z` under `refreshSource`:
`weightedLift (refreshSource ...) (phaseProjector π z - sourceTarget π) = (1 - α) • (phaseProjector π z - sourceTarget π)`. -/
theorem weightedLift_refreshSource_phaseDeviation
    (S : CouplingSource Ω) (π : StationaryLaw S)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {z : Ω → ℂ} (hz : UnitPhases z)
    (hphase : weightedLift S π (phaseProjector π z) = phaseProjector π z) :
    weightedLift (refreshSource S π α hα0 hα1) (refreshLaw S π α hα0 hα1)
        (phaseProjector π z - sourceTarget π) =
      ((1 - α : ℝ) : ℂ) • (phaseProjector π z - sourceTarget π) := by
  rw [weightedLift_refreshSource, weightedLift_sub, hphase, weightedLift_target π,
    Matrix.trace_sub, (phaseProjector_density π z hz).2.1, sourceTarget_trace π,
    sub_self, zero_smul, smul_zero, add_zero]

/-- Exact `m`-step pure-phase deviation trajectory under `refreshSource S π α hα0 hα1`
(valid for any `S` without requiring `S.kernel` to equal the rank-1 refresh kernel). -/
theorem iterated_weightedLift_refreshSource_phaseDeviation
    (S : CouplingSource Ω) (π : StationaryLaw S)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {z : Ω → ℂ} (hz : UnitPhases z)
    (hphase : weightedLift S π (phaseProjector π z) = phaseProjector π z)
    (m : ℕ) :
    ((weightedLift (refreshSource S π α hα0 hα1) (refreshLaw S π α hα0 hα1))^[m])
        (phaseProjector π z) - sourceTarget π =
      (((1 - α) ^ m : ℝ) : ℂ) • (phaseProjector π z - sourceTarget π) := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    have hstep :
        ((weightedLift (refreshSource S π α hα0 hα1) (refreshLaw S π α hα0 hα1))^[m + 1])
            (phaseProjector π z) - sourceTarget π =
          weightedLift (refreshSource S π α hα0 hα1) (refreshLaw S π α hα0 hα1)
            (((weightedLift (refreshSource S π α hα0 hα1) (refreshLaw S π α hα0 hα1))^[m])
              (phaseProjector π z) - sourceTarget π) := by
      rw [Function.iterate_succ_apply', weightedLift_sub]
      congr 1
      exact (weightedLift_target (refreshLaw S π α hα0 hα1)).symm
    rw [hstep, ih, weightedLift_smul,
      weightedLift_refreshSource_phaseDeviation S π α hα0 hα1 hz hphase,
      smul_smul, ← Complex.ofReal_mul, ← pow_succ]

/-- Exact `m`-step squared Frobenius distance of an `S`-fixed `phaseProjector π z`
under `refreshSource S π α hα0 hα1`:
equals `2 * (1 - Complex.normSq (∑ x : Ω, (π.prob x : ℂ) * z x)) * (1 - α) ^ (2 * m)`. -/
theorem refreshSource_phase_iterate_frobenius_sq_re
    (S : CouplingSource Ω) (π : StationaryLaw S)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {z : Ω → ℂ} (hz : UnitPhases z)
    (hphase : weightedLift S π (phaseProjector π z) = phaseProjector π z)
    (m : ℕ) :
    let S_ref := refreshSource S π α hα0 hα1
    let π_ref := refreshLaw S π α hα0 hα1
    (Matrix.trace
      ((((weightedLift S_ref π_ref)^[m]) (phaseProjector π z) - sourceTarget π_ref).conjTranspose *
        (((weightedLift S_ref π_ref)^[m]) (phaseProjector π z) - sourceTarget π_ref))).re =
      2 * (1 - Complex.normSq (∑ x : Ω, (π.prob x : ℂ) * z x)) * (1 - α) ^ (2 * m) := by
  dsimp only
  have htarget : sourceTarget (refreshLaw S π α hα0 hα1) = sourceTarget π := rfl
  rw [htarget,
    iterated_weightedLift_refreshSource_phaseDeviation S π α hα0 hα1 hz hphase m,
    ← phaseDeviation]
  have hsmul :
      ((((1 - α) ^ m : ℝ) : ℂ) • phaseDeviation π z).conjTranspose *
          ((((1 - α) ^ m : ℝ) : ℂ) • phaseDeviation π z) =
        (((1 - α) ^ (2 * m) : ℝ) : ℂ) •
          ((phaseDeviation π z).conjTranspose * phaseDeviation π z) := by
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul,
      ← sq, ← pow_mul, mul_comm m 2]
  rw [hsmul, Matrix.trace_smul, phaseDeviation_frobenius_sq π hz, smul_eq_mul,
    ← Complex.ofReal_mul, Complex.ofReal_re, mul_comm]

/-- Zero-mean specialization of `refreshSource_phase_iterate_frobenius_sq_re`. -/
theorem refreshSource_phase_iterate_frobenius_sq_re_of_sum_zero
    (S : CouplingSource Ω) (π : StationaryLaw S)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {z : Ω → ℂ} (hz : UnitPhases z)
    (hmean : ∑ x : Ω, (π.prob x : ℂ) * z x = 0)
    (hphase : weightedLift S π (phaseProjector π z) = phaseProjector π z)
    (m : ℕ) :
    let S_ref := refreshSource S π α hα0 hα1
    let π_ref := refreshLaw S π α hα0 hα1
    (Matrix.trace
      ((((weightedLift S_ref π_ref)^[m]) (phaseProjector π z) - sourceTarget π_ref).conjTranspose *
        (((weightedLift S_ref π_ref)^[m]) (phaseProjector π z) - sourceTarget π_ref))).re =
      2 * (1 - α) ^ (2 * m) := by
  dsimp only
  rw [refreshSource_phase_iterate_frobenius_sq_re S π α hα0 hα1 hz hphase m,
    hmean, Complex.normSq_zero, sub_zero, mul_one]

/-- Master spectral-contraction, variance, and ergodic synthesis for `refreshSource S π α hα0 hα1`:
unifies the exact Dirichlet-variance identity, unconditional Poincaré inequality,
$t$-step geometric $L^2(\pi)$ variance contraction, quantum-to-classical diagonal observable
bridge, pure-state phase Frobenius contraction, `diagonalTarget` deficit/Frobenius decay,
and `(1 / 2)^K` arbitrary-density trace-distance mixing at `quantitativeMixingSteps N_ε B_c K`. -/
theorem general_spectral_contraction_and_variance_master_synthesis {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    let S_ref := refreshSource S π α hα0 hα1
    let π_ref := refreshLaw S π α hα0 hα1
    (∀ f : Fin n → ℝ,
      dirichletForm S_ref π.prob f =
        (1 - α) * dirichletForm S π.prob f + α * stationaryVariance π.prob f) ∧
    (∀ f : Fin n → ℝ,
      α * stationaryVariance π.prob f ≤ dirichletForm S_ref π.prob f) ∧
    (∀ (t : ℕ) (f : Fin n → ℝ),
      stationaryVariance π.prob (iterKernelAct S_ref t f) ≤
        (1 - α) ^ (2 * t) * stationaryVariance π.prob f) ∧
    (∀ (t : ℕ) (f : Fin n → ℝ) (x : Fin n),
      ((weightedLift S_ref π_ref)^[t])
          (Matrix.diagonal (fun a => (π.prob a : ℂ) * (f a : ℂ))) x x =
        (π.prob x : ℂ) * (iterKernelAct S_ref t f x : ℂ)) ∧
    (∀ (z : Fin n → ℂ), UnitPhases z →
      weightedLift S π (phaseProjector π z) = phaseProjector π z →
      ∀ m : ℕ,
        ((weightedLift S_ref π_ref)^[m]) (phaseProjector π z) - sourceTarget π =
          (((1 - α) ^ m : ℝ) : ℂ) • (phaseProjector π z - sourceTarget π) ∧
        (Matrix.trace
          ((((weightedLift S_ref π_ref)^[m]) (phaseProjector π z) - sourceTarget π_ref).conjTranspose *
            (((weightedLift S_ref π_ref)^[m]) (phaseProjector π z) - sourceTarget π_ref))).re =
          2 * (1 - Complex.normSq (∑ x : Fin n, (π.prob x : ℂ) * z x)) * (1 - α) ^ (2 * m)) ∧
    (∀ m : ℕ,
      1 - (Matrix.trace (sourceTarget π_ref * ((weightedLift S_ref π_ref)^[m]) (diagonalTarget π_ref))).re ≤
        (1 - ∑ x : Fin n, (π.prob x) ^ 2) * (1 - α) ^ m ∧
      (Matrix.trace
        ((((weightedLift S_ref π_ref)^[m]) (diagonalTarget π_ref) - sourceTarget π_ref).conjTranspose *
          (((weightedLift S_ref π_ref)^[m]) (diagonalTarget π_ref) - sourceTarget π_ref))).re ≤
        (1 - ∑ x : Fin n, (π.prob x) ^ 2) * (1 - α) ^ (2 * m)) ∧
    (∀ (_hCP : CompletelyPositive (weightedMap S π))
       {C_dom : ℝ} {N_ε B_c : ℕ}
       (_hN : (1 : ℝ) ≤ (N_ε : ℝ) * α)
       (_hC0 : 0 ≤ C_dom) (_hCB : C_dom ≤ (2 : ℝ) ^ B_c)
       (_hmass : ∀ x : Fin n, 1 ≤ C_dom * π.prob x) (K : ℕ),
       CompletelyPositive (weightedMap S_ref π_ref) ∧
       ∀ A : Operator n, A.PosSemidef → Matrix.trace A = 1 →
         Matrix.traceNorm
             (((weightedLift S_ref π_ref)^[quantitativeMixingSteps N_ε B_c K]) A -
               sourceTarget π) / 2 ≤
           (1 / 2 : ℝ) ^ K) := by
  dsimp only
  refine ⟨fun f => dirichletForm_refreshSource S π α hα0 hα1 f,
    fun f => poincare_inequality_refreshSource S π α hα0 hα1 f,
    fun t f => stationaryVariance_iterKernelAct_refreshSource_le S π α hα0 hα1 t f,
    fun t f x => weightedLift_iter_diagonal_classical_observable
      (refreshSource S π α hα0 hα1) (refreshLaw S π α hα0 hα1) t f x,
    fun z hz hphase m =>
      ⟨iterated_weightedLift_refreshSource_phaseDeviation S π α hα0 hα1 hz hphase m,
       refreshSource_phase_iterate_frobenius_sq_re S π α hα0 hα1 hz hphase m⟩,
    fun m => diagonalTarget_mixing_rate_of_step_one_le
      (refreshSource S π α hα0 hα1) (refreshLaw S π α hα0 hα1) (sub_nonneg.mpr hα1)
      (fun x y _ => survival_one_refreshSource_le S π α hα0 hα1 x y) m,
    fun hCP _ _ _ hN hC0 hCB hmass K => ?_⟩
  have hquant := refreshSource_quantitative_step_complexity S π hCP α hα0 hα1 hN hC0 hCB hmass
  exact ⟨hquant.1, fun A hA htr => (hquant.2.2 K A hA htr).1⟩

end QuantumAlgorithmResearch.CouplingCPCharacterization.General

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralSpectralContractionAndVarianceBridge

set_option autoImplicit false

export QuantumAlgorithmResearch.CouplingCPCharacterization.General
  (stationaryExpectation
   stationaryVariance
   kernelAct
   iterKernelAct
   stationaryExpectation_const
   stationaryExpectation_add
   stationaryExpectation_smul
   stationaryExpectation_sub
   stationaryVariance_nonneg
   stationaryVariance_const_eq_zero
   stationaryVariance_add_const
   stationaryVariance_smul
   stationaryVariance_eq_expectation_sq_sub_sq_expectation
   kernelAct_const
   iterKernelAct_zero
   iterKernelAct_one
   iterKernelAct_succ_apply
   stationaryExpectation_kernelAct
   stationaryExpectation_iterKernelAct
   weightedLift_iter_diagonal_classical_observable
   kernelAct_sq_le_kernelAct_sq
   stationaryVariance_kernelAct_le
   kernelAct_refreshSource
   stationaryVariance_kernelAct_refreshSource_eq
   stationaryVariance_kernelAct_refreshSource_le
   stationaryVariance_iterKernelAct_refreshSource_le
   dirichletForm_coalescingSource_eq_stationaryVariance
   dirichletForm_independentSource_eq_stationaryVariance
   dirichletForm_refreshSource
   poincare_inequality_refreshSource
   poincare_inequality_refreshSource_of_poincare
   poincare_inequality_lazySource
   weightedLift_coalescingSource_eq_trace_smul_sourceTarget
   weightedLift_coalescingSource_phaseProjector
   weightedLift_refreshSource
   weightedLift_refreshSource_phaseDeviation
   iterated_weightedLift_refreshSource_phaseDeviation
   refreshSource_phase_iterate_frobenius_sq_re
   refreshSource_phase_iterate_frobenius_sq_re_of_sum_zero
   general_spectral_contraction_and_variance_master_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralSpectralContractionAndVarianceBridge

namespace QuantumAlgorithmResearch.CouplingCPCharacterization

set_option autoImplicit false

export QuantumAlgorithmResearch.CouplingCPCharacterization.General
  (stationaryExpectation
   stationaryVariance
   kernelAct
   iterKernelAct
   stationaryExpectation_const
   stationaryExpectation_add
   stationaryExpectation_smul
   stationaryExpectation_sub
   stationaryVariance_nonneg
   stationaryVariance_const_eq_zero
   stationaryVariance_add_const
   stationaryVariance_smul
   stationaryVariance_eq_expectation_sq_sub_sq_expectation
   kernelAct_const
   iterKernelAct_zero
   iterKernelAct_one
   iterKernelAct_succ_apply
   stationaryExpectation_kernelAct
   stationaryExpectation_iterKernelAct
   weightedLift_iter_diagonal_classical_observable
   kernelAct_sq_le_kernelAct_sq
   stationaryVariance_kernelAct_le
   kernelAct_refreshSource
   stationaryVariance_kernelAct_refreshSource_eq
   stationaryVariance_kernelAct_refreshSource_le
   stationaryVariance_iterKernelAct_refreshSource_le
   dirichletForm_coalescingSource_eq_stationaryVariance
   dirichletForm_independentSource_eq_stationaryVariance
   dirichletForm_refreshSource
   poincare_inequality_refreshSource
   poincare_inequality_refreshSource_of_poincare
   poincare_inequality_lazySource
   weightedLift_coalescingSource_eq_trace_smul_sourceTarget
   weightedLift_coalescingSource_phaseProjector
   weightedLift_refreshSource
   weightedLift_refreshSource_phaseDeviation
   iterated_weightedLift_refreshSource_phaseDeviation
   refreshSource_phase_iterate_frobenius_sq_re
   refreshSource_phase_iterate_frobenius_sq_re_of_sum_zero
   general_spectral_contraction_and_variance_master_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization
