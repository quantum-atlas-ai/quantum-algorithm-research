import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralDetailedBalanceAndQuantumFibreSynthesis
import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralUniformMinorizationAndErgodicBridge
import Qatlib.Foundations.PureStateMath.MixedState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdaptiveCP.BranchTrace

/-!
# Multi-step ergodic-spectral synthesis, iterated KMS duality, and classical Dirichlet forms

This module unifies the multi-step algebraic, spectral, and ergodic properties of
the stationary-ratio quantum lift `weightedLift S π`:
1. **Multi-step iteration preservation of Hilbert–Schmidt self-adjointness and trace orthogonality**:
   - Under `S.AmplitudeReversible π.prob`, every iterate `(weightedLift S π)^[t]` is
     self-adjoint with respect to the Hilbert–Schmidt inner product
     (`trace_conjTranspose_weightedLift_iter_mul_eq`).
   - For every coupling `S` and stationary law `π`, `(weightedLift S π)^[t]` preserves
     trace (`trace_weightedLift_iter_eq_trace`), commutes with subtracting the stationary
     projection `(Matrix.trace A) • sourceTarget π` (`weightedLift_iter_sub_sourceTarget`),
     and keeps the deviation trace-free (`trace_weightedLift_iter_sub_sourceTarget_eq_zero`).
2. **Multi-step classical kernel (`iterKernel`), $t$-step detailed balance, and $t$-step KMS diagonal symmetry**:
   - Defines the $t$-step one-copy Markov kernel `iterKernel S t a x` and proves
     Chapman–Kolmogorov right-step composition (`iterKernel_succ_right`), non-negativity,
     stochasticity (`iterKernel_stochastic`), and stationarity (`iterKernel_stationary`).
   - Proves that one-step detailed balance `S.DetailedBalanced π_prob` implies $t$-step
     detailed balance (`detailedBalanced_iterKernel`) for all $t \in \mathbb{N}$.
   - Proves the exact $t$-step diagonal entry formula (`weightedLift_iter_diagonal`) for
     arbitrary matrices $A$ and deduces $t$-step diagonal KMS symmetry
     (`weightedLift_iter_diagonal_kms_symmetry`).
   - Defines the classical Dirichlet energy form `dirichletForm S π_prob f` and proves
     non-negativity, vanishing on constants, affine linearity under `twoWaySource`,
     scaling under `lazySource`, and the exact variance identity for `coalescingSource`
     (`dirichletForm_coalescingSource_eq_variance`).
3. **Master Ergodic-Spectral Synthesis (`general_ergodic_and_spectral_master_synthesis`)**:
   - Combines unconditional $t$-step Hermitian/trace preservation, $t$-step detailed-balance
     KMS symmetry, Dirichlet-form scaling, $t$-step Hilbert–Schmidt self-adjointness,
     and quantitative `(1 / 2)^K` trace-distance mixing for `refreshSource`.
-/

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General

set_option autoImplicit false

open Matrix
open scoped BigOperators ComplexOrder


variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-! ## 1. Multi-step Hilbert–Schmidt self-adjointness and trace orthogonality -/

/-- Under `AmplitudeReversible`, every iterate `(weightedLift S π)^[t]` is Hilbert–Schmidt
self-adjoint: `tr(A† L^t(B)) = tr((L^t(A))† B)`. -/
theorem trace_conjTranspose_weightedLift_iter_mul_eq
    (S : CouplingSource Ω) (π : StationaryLaw S)
    (hAR : S.AmplitudeReversible π.prob) (t : ℕ) (A B : Matrix Ω Ω ℂ) :
    Matrix.trace (A.conjTranspose * ((weightedLift S π)^[t]) B) =
      Matrix.trace ((((weightedLift S π)^[t]) A).conjTranspose * B) := by
  induction t generalizing A B with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply',
      trace_conjTranspose_weightedLift_mul_eq S π hAR A (((weightedLift S π)^[t]) B),
      ih (weightedLift S π A) B, ← Function.iterate_succ_apply]

/-- Trace preservation of `weightedLift S π` with explicit source argument `S`. -/
theorem trace_weightedLift_eq_trace (S : CouplingSource Ω) (π : StationaryLaw S)
    (A : Matrix Ω Ω ℂ) :
    Matrix.trace (weightedLift S π A) = Matrix.trace A :=
  weightedLift_trace π A

/-- Every iterate `(weightedLift S π)^[t]` preserves matrix trace. -/
theorem trace_weightedLift_iter_eq_trace (S : CouplingSource Ω) (π : StationaryLaw S)
    (t : ℕ) (A : Matrix Ω Ω ℂ) :
    Matrix.trace (((weightedLift S π)^[t]) A) = Matrix.trace A := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', weightedLift_trace π, ih]

/-- `(weightedLift S π)^[t]` preserves matrix subtraction on `Matrix Ω Ω ℂ`. -/
theorem weightedLift_iter_sub (S : CouplingSource Ω) (π : StationaryLaw S)
    (t : ℕ) (A B : Matrix Ω Ω ℂ) :
    ((weightedLift S π)^[t]) (A - B) =
      ((weightedLift S π)^[t]) A - ((weightedLift S π)^[t]) B := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [Function.iterate_succ_apply', ih]
    exact (weightedMap S π).map_sub _ _

/-- `(weightedLift S π)^[t]` preserves complex scalar multiplication on `Matrix Ω Ω ℂ`. -/
theorem weightedLift_iter_smul (S : CouplingSource Ω) (π : StationaryLaw S)
    (t : ℕ) (c : ℂ) (A : Matrix Ω Ω ℂ) :
    ((weightedLift S π)^[t]) (c • A) = c • ((weightedLift S π)^[t]) A := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact (weightedMap S π).map_smul c _

/-- Every iterate `(weightedLift S π)^[t]` fixes `sourceTarget π`. -/
theorem weightedLift_iter_sourceTarget (S : CouplingSource Ω) (π : StationaryLaw S)
    (t : ℕ) :
    ((weightedLift S π)^[t]) (sourceTarget π) = sourceTarget π := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih, weightedLift_target π]

/-- `(weightedLift S π)^[t]` commutes with subtracting the trace-matched stationary
component `(Matrix.trace A) • sourceTarget π`. -/
theorem weightedLift_iter_sub_sourceTarget (S : CouplingSource Ω) (π : StationaryLaw S)
    (t : ℕ) (A : Matrix Ω Ω ℂ) :
    ((weightedLift S π)^[t]) (A - (Matrix.trace A) • sourceTarget π) =
      ((weightedLift S π)^[t]) A - (Matrix.trace A) • sourceTarget π := by
  rw [weightedLift_iter_sub, weightedLift_iter_smul, weightedLift_iter_sourceTarget]

/-- The deviation `((weightedLift S π)^[t]) A - (Matrix.trace A) • sourceTarget π` has
zero trace at every step `t : ℕ`. -/
theorem trace_weightedLift_iter_sub_sourceTarget_eq_zero
    (S : CouplingSource Ω) (π : StationaryLaw S) (t : ℕ) (A : Matrix Ω Ω ℂ) :
    Matrix.trace (((weightedLift S π)^[t]) A - (Matrix.trace A) • sourceTarget π) = 0 := by
  rw [Matrix.trace_sub, trace_weightedLift_iter_eq_trace, Matrix.trace_smul,
    sourceTarget_trace π, smul_eq_mul, mul_one, sub_self]

/-! ## 2. Multi-step classical kernel (`iterKernel`), $t$-step KMS symmetry, and Dirichlet form -/

/-- The $t$-step one-copy Markov transition kernel of `S`. -/
def iterKernel (S : CouplingSource Ω) : ℕ → Ω → Ω → ℝ
  | 0, a, x => if a = x then 1 else 0
  | t + 1, a, x => ∑ y : Ω, S.kernel a y * iterKernel S t y x

@[simp] theorem iterKernel_zero (S : CouplingSource Ω) (a x : Ω) :
    iterKernel S 0 a x = if a = x then 1 else 0 :=
  rfl

@[simp] theorem iterKernel_succ (S : CouplingSource Ω) (t : ℕ) (a x : Ω) :
    iterKernel S (t + 1) a x = ∑ y : Ω, S.kernel a y * iterKernel S t y x :=
  rfl

/-- At $t = 1$, `iterKernel S 1` coincides with `S.kernel`. -/
@[simp] theorem iterKernel_one (S : CouplingSource Ω) (a x : Ω) :
    iterKernel S 1 a x = S.kernel a x := by
  simp [iterKernel]

/-- Right-step Chapman–Kolmogorov equation for `iterKernel`. -/
theorem iterKernel_succ_right (S : CouplingSource Ω) (t : ℕ) (a x : Ω) :
    iterKernel S (t + 1) a x = ∑ y : Ω, iterKernel S t a y * S.kernel y x := by
  induction t generalizing a x with
  | zero =>
    simp [iterKernel]
  | succ t ih =>
    simp only [iterKernel_succ]
    calc
      ∑ y : Ω, S.kernel a y * ∑ z : Ω, S.kernel y z * iterKernel S t z x =
          ∑ y : Ω, S.kernel a y * ∑ z : Ω, iterKernel S t y z * S.kernel z x := by
        apply Finset.sum_congr rfl
        intro y _
        rw [← iterKernel_succ, ih y x]
      _ = ∑ z : Ω, (∑ y : Ω, S.kernel a y * iterKernel S t y z) * S.kernel z x := by
        simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
        exact Finset.sum_comm
      _ = _ := rfl

/-- `iterKernel S t` is entrywise non-negative for all $t \in \mathbb{N}$. -/
theorem iterKernel_nonneg (S : CouplingSource Ω) (t : ℕ) (a x : Ω) :
    0 ≤ iterKernel S t a x := by
  induction t generalizing a x with
  | zero =>
    dsimp [iterKernel]
    split_ifs <;> norm_num
  | succ t ih =>
    apply Finset.sum_nonneg
    intro y _
    exact mul_nonneg (kernel_nonneg S a y) (ih y x)

/-- `iterKernel S t` is column-stochastic (`∑ a, iterKernel S t a x = 1`) for all $t \in \mathbb{N}$. -/
theorem iterKernel_stochastic (S : CouplingSource Ω) (t : ℕ) (x : Ω) :
    ∑ a : Ω, iterKernel S t a x = 1 := by
  induction t generalizing x with
  | zero =>
    simp [iterKernel]
  | succ t ih =>
    simp only [iterKernel_succ]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, S.stochastic, one_mul]
    exact ih x

/-- Any stationary law `π` of `S` is stationary for `iterKernel S t` for all $t \in \mathbb{N}$. -/
theorem iterKernel_stationary (S : CouplingSource Ω) (π : StationaryLaw S)
    (t : ℕ) (a : Ω) :
    ∑ x : Ω, iterKernel S t a x * π.prob x = π.prob a := by
  induction t generalizing a with
  | zero =>
    simp [iterKernel]
  | succ t ih =>
    simp only [iterKernel_succ, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp_rw [mul_assoc, ← Finset.mul_sum, ih]
    exact π.stationary a

/-- One-step detailed balance `S.DetailedBalanced π_prob` implies $t$-step detailed balance
for `iterKernel S t` at every step $t \in \mathbb{N}$. -/
theorem detailedBalanced_iterKernel (S : CouplingSource Ω) (π_prob : Ω → ℝ)
    (hDB : S.DetailedBalanced π_prob) (t : ℕ) (a x : Ω) :
    π_prob x * iterKernel S t a x = π_prob a * iterKernel S t x a := by
  induction t generalizing a x with
  | zero =>
    dsimp [iterKernel]
    by_cases hax : a = x
    · subst hax; rfl
    · have hxa : x ≠ a := Ne.symm hax
      simp [hax, hxa]
  | succ t ih =>
    rw [iterKernel_succ, iterKernel_succ_right S t x a, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    have hyx := ih y x
    have hay := hDB a y
    calc
      π_prob x * (S.kernel a y * iterKernel S t y x) =
          S.kernel a y * (π_prob x * iterKernel S t y x) := by ring
      _ = S.kernel a y * (π_prob y * iterKernel S t x y) := by rw [hyx]
      _ = (π_prob y * S.kernel a y) * iterKernel S t x y := by ring
      _ = (π_prob a * S.kernel y a) * iterKernel S t x y := by rw [hay]
      _ = π_prob a * (iterKernel S t x y * S.kernel y a) := by ring

/-- Autonomous $t$-step diagonal entry formula for `(weightedLift S π)^[t] A` in terms
of `iterKernel S t`, valid for every matrix `A : Matrix Ω Ω ℂ`. -/
theorem weightedLift_iter_diagonal (S : CouplingSource Ω) (π : StationaryLaw S)
    (t : ℕ) (A : Matrix Ω Ω ℂ) (x : Ω) :
    ((weightedLift S π)^[t]) A x x =
      ∑ a : Ω, ((π.prob x : ℂ) / (π.prob a : ℂ)) * (iterKernel S t a x : ℂ) * A a a := by
  induction t generalizing x with
  | zero =>
    simp only [Function.iterate_zero_apply, iterKernel_zero,
      apply_ite (fun r : ℝ => (r : ℂ)), Complex.ofReal_one, Complex.ofReal_zero,
      mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have hx : (π.prob x : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt (π.positive x)
    rw [div_self hx, one_mul]
  | succ t ih =>
    rw [Function.iterate_succ_apply', weightedLift_diagonal]
    simp_rw [ih, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    have hterm (y : Ω) :
        (π.prob x : ℂ) / (π.prob y : ℂ) * (S.kernel y x : ℂ) *
            ((π.prob y : ℂ) / (π.prob a : ℂ) * (iterKernel S t a y : ℂ) * A a a) =
          (π.prob x : ℂ) / (π.prob a : ℂ) *
            ((iterKernel S t a y * S.kernel y x : ℝ) : ℂ) * A a a := by
      have hy : (π.prob y : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt (π.positive y)
      push_cast
      calc
        (π.prob x : ℂ) / (π.prob y : ℂ) * (S.kernel y x : ℂ) *
            ((π.prob y : ℂ) / (π.prob a : ℂ) * (iterKernel S t a y : ℂ) * A a a) =
          ((π.prob x : ℂ) / (π.prob y : ℂ) * (π.prob y : ℂ)) / (π.prob a : ℂ) *
            ((iterKernel S t a y : ℂ) * (S.kernel y x : ℂ)) * A a a := by ring
        _ = (π.prob x : ℂ) / (π.prob a : ℂ) *
            ((iterKernel S t a y : ℂ) * (S.kernel y x : ℂ)) * A a a := by
          rw [div_mul_cancel₀ _ hy]
    simp_rw [hterm, ← Finset.sum_mul, ← Finset.mul_sum, ← Complex.ofReal_sum,
      ← iterKernel_succ_right]

/-- Multi-step ($t$-step) diagonal KMS symmetry of `(weightedLift S π)^[t]` on
stationary-weighted diagonal basis units `Matrix.single x x (π.prob x : ℂ)`. -/
theorem weightedLift_iter_diagonal_kms_symmetry (S : CouplingSource Ω) (π : StationaryLaw S)
    (hDB : S.DetailedBalanced π.prob) (t : ℕ) (a x : Ω) :
    ((weightedLift S π)^[t]) (Matrix.single x x (π.prob x : ℂ)) a a =
      ((weightedLift S π)^[t]) (Matrix.single a a (π.prob a : ℂ)) x x := by
  rw [weightedLift_iter_diagonal, weightedLift_iter_diagonal]
  simp only [Matrix.single_apply, and_self, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have hx : (π.prob x : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt (π.positive x)
  have ha : (π.prob a : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt (π.positive a)
  have h_db :
      (π.prob x : ℂ) * (iterKernel S t a x : ℂ) =
        (π.prob a : ℂ) * (iterKernel S t x a : ℂ) := by
    exact_mod_cast detailedBalanced_iterKernel S π.prob hDB t a x
  calc
    (π.prob a : ℂ) / (π.prob x : ℂ) * (iterKernel S t x a : ℂ) * (π.prob x : ℂ) =
        ((π.prob a : ℂ) / (π.prob x : ℂ) * (π.prob x : ℂ)) * (iterKernel S t x a : ℂ) := by ring
    _ = (π.prob a : ℂ) * (iterKernel S t x a : ℂ) := by rw [div_mul_cancel₀ _ hx]
    _ = (π.prob x : ℂ) * (iterKernel S t a x : ℂ) := h_db.symm
    _ = ((π.prob x : ℂ) / (π.prob a : ℂ) * (π.prob a : ℂ)) * (iterKernel S t a x : ℂ) := by
        rw [div_mul_cancel₀ _ ha]
    _ = (π.prob x : ℂ) / (π.prob a : ℂ) * (iterKernel S t a x : ℂ) * (π.prob a : ℂ) := by ring

/-- Classical Dirichlet energy form of `S.kernel` with respect to `π_prob`:
`dirichletForm S π_prob f = (1 / 2) ∑ a, ∑ x, π_prob x * S.kernel a x * (f a - f x)^2`. -/
noncomputable def dirichletForm (S : CouplingSource Ω) (π_prob : Ω → ℝ) (f : Ω → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ a : Ω, ∑ x : Ω, π_prob x * S.kernel a x * (f a - f x) ^ 2

/-- The classical Dirichlet form is non-negative whenever `π_prob` is non-negative. -/
theorem dirichletForm_nonneg (S : CouplingSource Ω) {π_prob : Ω → ℝ}
    (hpos : ∀ x : Ω, 0 ≤ π_prob x) (f : Ω → ℝ) :
    0 ≤ dirichletForm S π_prob f := by
  apply mul_nonneg (by norm_num)
  apply Finset.sum_nonneg
  intro a _
  apply Finset.sum_nonneg
  intro x _
  exact mul_nonneg (mul_nonneg (hpos x) (kernel_nonneg S a x)) (sq_nonneg (f a - f x))

/-- The classical Dirichlet form vanishes on constant functions. -/
@[simp] theorem dirichletForm_const_eq_zero (S : CouplingSource Ω) (π_prob : Ω → ℝ)
    (c : ℝ) :
    dirichletForm S π_prob (fun _ => c) = 0 := by
  simp [dirichletForm]

/-- Affine linearity of `dirichletForm` under two-way convex combinations `twoWaySource`. -/
theorem dirichletForm_twoWaySource (S₀ S₁ : CouplingSource Ω)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (π_prob : Ω → ℝ) (f : Ω → ℝ) :
    dirichletForm (twoWaySource S₀ S₁ α hα0 hα1) π_prob f =
      (1 - α) * dirichletForm S₀ π_prob f + α * dirichletForm S₁ π_prob f := by
  dsimp [dirichletForm, twoWaySource]
  have hterm (a x : Ω) :
      π_prob x * ((1 - α) * S₀.kernel a x + α * S₁.kernel a x) * (f a - f x) ^ 2 =
        (1 - α) * (π_prob x * S₀.kernel a x * (f a - f x) ^ 2) +
          α * (π_prob x * S₁.kernel a x * (f a - f x) ^ 2) := by ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- The Dirichlet form of `identitySource` vanishes identically. -/
@[simp] theorem dirichletForm_identitySource_eq_zero (π_prob : Ω → ℝ) (f : Ω → ℝ) :
    dirichletForm (identitySource (Ω := Ω)) π_prob f = 0 := by
  dsimp [dirichletForm, identitySource]
  simp

/-- Scaling of `dirichletForm` under lazy couplings `lazySource`. -/
theorem dirichletForm_lazySource (S : CouplingSource Ω)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (π_prob : Ω → ℝ) (f : Ω → ℝ) :
    dirichletForm (lazySource S α hα0 hα1) π_prob f =
      α * dirichletForm S π_prob f := by
  dsimp [lazySource]
  rw [dirichletForm_twoWaySource, dirichletForm_identitySource_eq_zero, mul_zero, zero_add]

/-- For `coalescingSource` (or any rank-1 refresh kernel `P(a, x) = π_prob(a)`),
the Dirichlet form equals the stationary variance of `f`. -/
theorem dirichletForm_coalescingSource_eq_variance
    (π_prob : Ω → ℝ) (hpos : ∀ x : Ω, 0 < π_prob x)
    (hnorm : ∑ x : Ω, π_prob x = 1) (f : Ω → ℝ) :
    dirichletForm (coalescingSource π_prob hpos hnorm) π_prob f =
      ∑ x : Ω, π_prob x * (f x - ∑ y : Ω, π_prob y * f y) ^ 2 := by
  set μ : ℝ := ∑ y : Ω, π_prob y * f y
  set V : ℝ := ∑ x : Ω, π_prob x * (f x - μ) ^ 2
  have hzero : ∑ x : Ω, π_prob x * (f x - μ) = 0 := by
    calc
      ∑ x : Ω, π_prob x * (f x - μ) =
          (∑ x : Ω, π_prob x * f x) - (∑ x : Ω, π_prob x) * μ := by
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      _ = 0 := by rw [hnorm, one_mul, sub_self]
  have hinner (a : Ω) :
      ∑ x : Ω, π_prob x * (f a - f x) ^ 2 = (f a - μ) ^ 2 + V := by
    have hpoint (x : Ω) :
        π_prob x * (f a - f x) ^ 2 =
          π_prob x * (f a - μ) ^ 2 + π_prob x * (f x - μ) ^ 2 -
            2 * (f a - μ) * (π_prob x * (f x - μ)) := by ring
    simp_rw [hpoint, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, ← Finset.mul_sum, hnorm, hzero]
    ring
  dsimp [dirichletForm, coalescingSource]
  have houter (a : Ω) :
      (∑ x : Ω, π_prob x * π_prob a * (f a - f x) ^ 2) =
        π_prob a * ((f a - μ) ^ 2 + V) := by
    calc
      ∑ x : Ω, π_prob x * π_prob a * (f a - f x) ^ 2 =
          π_prob a * ∑ x : Ω, π_prob x * (f a - f x) ^ 2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        ring
      _ = π_prob a * ((f a - μ) ^ 2 + V) := by rw [hinner a]
  simp_rw [houter, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hnorm]
  change (1 / 2 : ℝ) * (V + 1 * V) = V
  ring

/-! ## 3. Master Ergodic-Spectral Synthesis -/

/-- Master ergodic-spectral synthesis theorem for `weightedLift S π`:
unifies unconditional $t$-step Hermitian/trace preservation, $t$-step detailed-balance
KMS symmetry and Dirichlet-form scaling, $t$-step Hilbert–Schmidt self-adjointness under
`AmplitudeReversible`, and quantitative `(1 / 2)^K` trace-distance mixing for
detailed-balanced `refreshSource` perturbations. -/
theorem general_ergodic_and_spectral_master_synthesis {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (t : ℕ) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ((∀ A : Operator n, A.IsHermitian → (((weightedLift S π)^[t]) A).IsHermitian) ∧
      (∀ A : Operator n,
        Matrix.trace (((weightedLift S π)^[t]) A - (Matrix.trace A) • sourceTarget π) = 0)) ∧
    (S.DetailedBalanced π.prob →
      (∀ a x : Fin n, π.prob x * iterKernel S t a x = π.prob a * iterKernel S t x a) ∧
      (∀ a x : Fin n,
        ((weightedLift S π)^[t]) (Matrix.single x x (π.prob x : ℂ)) a a =
          ((weightedLift S π)^[t]) (Matrix.single a a (π.prob a : ℂ)) x x) ∧
      (∀ f : Fin n → ℝ,
        dirichletForm (lazySource S α hα0 hα1) π.prob f =
          α * dirichletForm S π.prob f)) ∧
    (S.AmplitudeReversible π.prob →
      ∀ A B : Operator n,
        Matrix.trace (A.conjTranspose * ((weightedLift S π)^[t]) B) =
          Matrix.trace ((((weightedLift S π)^[t]) A).conjTranspose * B)) ∧
    (∀ (_hDB : S.DetailedBalanced π.prob)
       (_hCP : CompletelyPositive (weightedMap S π))
       {C_dom : ℝ} {N_ε B_c : ℕ}
       (_hN : (1 : ℝ) ≤ (N_ε : ℝ) * α)
       (_hC0 : 0 ≤ C_dom) (_hCB : C_dom ≤ (2 : ℝ) ^ B_c)
       (_hmass : ∀ x : Fin n, 1 ≤ C_dom * π.prob x) (K : ℕ),
       (refreshSource S π α hα0 hα1).DetailedBalanced π.prob ∧
       (∀ a x : Fin n,
         ((weightedLift (refreshSource S π α hα0 hα1) (refreshLaw S π α hα0 hα1))^[t])
             (Matrix.single x x (π.prob x : ℂ)) a a =
           ((weightedLift (refreshSource S π α hα0 hα1) (refreshLaw S π α hα0 hα1))^[t])
             (Matrix.single a a (π.prob a : ℂ)) x x) ∧
       CompletelyPositive
         (weightedMap (refreshSource S π α hα0 hα1) (refreshLaw S π α hα0 hα1)) ∧
       (∀ A : Operator n, A.PosSemidef → Matrix.trace A = 1 →
         Matrix.traceNorm
             (((weightedLift (refreshSource S π α hα0 hα1)
                 (refreshLaw S π α hα0 hα1))^[quantitativeMixingSteps N_ε B_c K]) A -
               sourceTarget (refreshLaw S π α hα0 hα1)) / 2 ≤
           (1 / 2 : ℝ) ^ K)) := by
  refine ⟨⟨fun _ hA => weightedLift_iter_isHermitian S π t hA,
      fun A => trace_weightedLift_iter_sub_sourceTarget_eq_zero S π t A⟩,
    fun hDB => ⟨fun a x => detailedBalanced_iterKernel S π.prob hDB t a x,
      fun a x => weightedLift_iter_diagonal_kms_symmetry S π hDB t a x,
      fun f => dirichletForm_lazySource S α hα0 hα1 π.prob f⟩,
    fun hAR A B => trace_conjTranspose_weightedLift_iter_mul_eq S π hAR t A B,
    fun hDB hCP _ _ _ hN hC0 hCB hmass K => ?_⟩
  have hsynth := detailedBalanced_refreshSource_quantitative_synthesis
    S π hDB hCP hα0 hα1 hN hC0 hCB hmass K
  exact ⟨hsynth.1,
    fun a x => weightedLift_iter_diagonal_kms_symmetry
      (refreshSource S π α hα0 hα1) (refreshLaw S π α hα0 hα1) hsynth.1 t a x,
    hsynth.2.2.2.1,
    hsynth.2.2.2.2⟩

end QuantumAlgorithmResearch.CouplingCPCharacterization.General

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralErgodicAndSpectralSynthesis

set_option autoImplicit false

export QuantumAlgorithmResearch.CouplingCPCharacterization.General
  (trace_conjTranspose_weightedLift_iter_mul_eq
   trace_weightedLift_eq_trace
   trace_weightedLift_iter_eq_trace
   weightedLift_iter_sub
   weightedLift_iter_smul
   weightedLift_iter_sourceTarget
   weightedLift_iter_sub_sourceTarget
   trace_weightedLift_iter_sub_sourceTarget_eq_zero
   iterKernel
   iterKernel_zero
   iterKernel_succ
   iterKernel_one
   iterKernel_succ_right
   iterKernel_nonneg
   iterKernel_stochastic
   iterKernel_stationary
   detailedBalanced_iterKernel
   weightedLift_iter_diagonal
   weightedLift_iter_diagonal_kms_symmetry
   dirichletForm
   dirichletForm_nonneg
   dirichletForm_const_eq_zero
   dirichletForm_twoWaySource
   dirichletForm_identitySource_eq_zero
   dirichletForm_lazySource
   dirichletForm_coalescingSource_eq_variance
   general_ergodic_and_spectral_master_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralErgodicAndSpectralSynthesis

namespace QuantumAlgorithmResearch.CouplingCPCharacterization

set_option autoImplicit false

export QuantumAlgorithmResearch.CouplingCPCharacterization.General
  (trace_conjTranspose_weightedLift_iter_mul_eq
   trace_weightedLift_eq_trace
   trace_weightedLift_iter_eq_trace
   weightedLift_iter_sub
   weightedLift_iter_smul
   weightedLift_iter_sourceTarget
   weightedLift_iter_sub_sourceTarget
   trace_weightedLift_iter_sub_sourceTarget_eq_zero
   iterKernel
   iterKernel_zero
   iterKernel_succ
   iterKernel_one
   iterKernel_succ_right
   iterKernel_nonneg
   iterKernel_stochastic
   iterKernel_stationary
   detailedBalanced_iterKernel
   weightedLift_iter_diagonal
   weightedLift_iter_diagonal_kms_symmetry
   dirichletForm
   dirichletForm_nonneg
   dirichletForm_const_eq_zero
   dirichletForm_twoWaySource
   dirichletForm_identitySource_eq_zero
   dirichletForm_lazySource
   dirichletForm_coalescingSource_eq_variance
   general_ergodic_and_spectral_master_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization
