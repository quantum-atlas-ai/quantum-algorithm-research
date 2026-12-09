import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralConvexMixturePoincareAndErgodicSynthesis
set_option backward.isDefEq.respectTransparency false
/-!
# Classical Cesàro time-average operator, multi-step variance monotonicity, and quantum–classical Cesàro intertwining bridge

This module establishes the classical Cesàro observable time-average operator `cesaroKernelAct`,
its exact quantum–classical diagonal intertwining with `cesaroLift`, and multi-step / Cesàro
$L^2(\pi)$ variance contraction:
1. **Classical $t$-Step Cesàro Observable Average (`cesaroKernelAct`) & Ergodic Telescoping**:
   - Defines `cesaroKernelAct S t f x = (t + 1)⁻¹ * ∑ s ∈ Finset.range (t + 1), iterKernelAct S s f x`.
   - Proves base evaluation `cesaroKernelAct_zero`, linearity (`cesaroKernelAct_add`,
     `cesaroKernelAct_smul`, `cesaroKernelAct_sub`), constant preservation (`cesaroKernelAct_const`),
     and stationary expectation preservation (`stationaryExpectation_cesaroKernelAct`).
   - Proves commutation `kernelAct_cesaroKernelAct` and the exact classical von Neumann ergodic
     telescoping identities `cesaroKernelAct_sub_cesaroKernelAct_kernelAct` and
     `cesaroKernelAct_sub_kernelAct_cesaroKernelAct`, plus closed-form evaluation on
     `coalescingSource` (`cesaroKernelAct_coalescingSource`).
2. **Quantum–Classical Diagonal Cesàro Intertwining**:
   - Proves `cesaroLift_diagonal_classical_observable`: evolving the stationary-weighted
     diagonal observable `Matrix.diagonal (fun y => (π.prob y : ℂ) * (f y : ℂ))` under
     `cesaroLift S π t` yields `((π.prob a * cesaroKernelAct S t f a : ℝ) : ℂ)` on the diagonal.
   - Proves `diagPart_cesaroLift_diagonal_classical_observable` and off-diagonal vanishing
     of `diagPart` (`cesaroLift_diagonal_classical_observable_offDiag`).
3. **Multi-Step Variance Monotonicity & Cesàro Variance Contraction**:
   - Proves step-by-step and multi-step variance monotonicity (`stationaryVariance_iterKernelAct_succ_le`,
     `stationaryVariance_iterKernelAct_mono`, `stationaryVariance_iterKernelAct_le`).
   - Proves the finite-horizon Cesàro Cauchy–Schwarz inequality (`cesaro_range_sq_le_sum_sq`)
     and deduces `stationaryVariance_cesaroKernelAct_le_sum`, `stationaryVariance_cesaroKernelAct_le`,
     `stationaryVariance_cesaroKernelAct_refreshSource_le`, and
     `stationaryVariance_cesaroKernelAct_lazyRefreshSource_le`.
4. **Master Synthesis (`general_multiStep_cesaro_variance_and_intertwining_synthesis`)**:
   - Packages all Cesàro expectation, telescoping, quantum–classical intertwining, and
     variance contraction results into a single theorem.
-/

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General

set_option autoImplicit false

open Matrix
open scoped BigOperators ComplexOrder


variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-! ## 1. Classical $t$-Step Cesàro Observable Average (`cesaroKernelAct`) & Ergodic Telescoping -/

/-- Right-step action identity for `iterKernelAct`:
`iterKernelAct S s (kernelAct S f) x = iterKernelAct S (s + 1) f x`. -/
theorem iterKernelAct_kernelAct_eq_succ (S : CouplingSource Ω) (s : ℕ) (f : Ω → ℝ) (x : Ω) :
    iterKernelAct S s (kernelAct S f) x = iterKernelAct S (s + 1) f x := by
  dsimp [iterKernelAct, kernelAct]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  ring

/-- `kernelAct S` and `iterKernelAct S s` commute on observables. -/
theorem kernelAct_iterKernelAct_comm (S : CouplingSource Ω) (s : ℕ) (f : Ω → ℝ) (x : Ω) :
    kernelAct S (iterKernelAct S s f) x = iterKernelAct S s (kernelAct S f) x := by
  rw [← iterKernelAct_succ_apply, iterKernelAct_kernelAct_eq_succ]

/-- Classical $t$-step Cesàro time-average of an observable `f : Ω → ℝ` under `S`:
`cesaroKernelAct S t f x = (t + 1)⁻¹ * ∑ s ∈ Finset.range (t + 1), iterKernelAct S s f x`. -/
noncomputable def cesaroKernelAct (S : CouplingSource Ω) (t : ℕ) (f : Ω → ℝ) (x : Ω) : ℝ :=
  (t + 1 : ℝ)⁻¹ * ∑ s ∈ Finset.range (t + 1), iterKernelAct S s f x

/-- At $t = 0$, `cesaroKernelAct S 0 f x = f x`. -/
@[simp] theorem cesaroKernelAct_zero (S : CouplingSource Ω) (f : Ω → ℝ) (x : Ω) :
    cesaroKernelAct S 0 f x = f x := by
  simp [cesaroKernelAct]

/-- Linearity of `iterKernelAct` under observable addition. -/
theorem iterKernelAct_add (S : CouplingSource Ω) (s : ℕ) (f g : Ω → ℝ) (x : Ω) :
    iterKernelAct S s (fun y => f y + g y) x =
      iterKernelAct S s f x + iterKernelAct S s g x := by
  dsimp [iterKernelAct]
  simp only [mul_add, Finset.sum_add_distrib]

/-- Linearity of `iterKernelAct` under real scalar multiplication. -/
theorem iterKernelAct_smul (S : CouplingSource Ω) (s : ℕ) (c : ℝ) (f : Ω → ℝ) (x : Ω) :
    iterKernelAct S s (fun y => c * f y) x = c * iterKernelAct S s f x := by
  dsimp [iterKernelAct]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  ring

/-- `iterKernelAct S s` fixes constant functions for every $s \in \mathbb{N}$. -/
@[simp] theorem iterKernelAct_const (S : CouplingSource Ω) (s : ℕ) (c : ℝ) (x : Ω) :
    iterKernelAct S s (fun _ => c) x = c := by
  dsimp [iterKernelAct]
  rw [← Finset.sum_mul, iterKernel_stochastic S s x, one_mul]

/-- Linearity of `cesaroKernelAct` under observable addition. -/
theorem cesaroKernelAct_add (S : CouplingSource Ω) (t : ℕ) (f g : Ω → ℝ) (x : Ω) :
    cesaroKernelAct S t (fun y => f y + g y) x =
      cesaroKernelAct S t f x + cesaroKernelAct S t g x := by
  dsimp [cesaroKernelAct]
  simp_rw [iterKernelAct_add, Finset.sum_add_distrib]
  ring

/-- Linearity of `cesaroKernelAct` under real scalar multiplication. -/
theorem cesaroKernelAct_smul (S : CouplingSource Ω) (t : ℕ) (c : ℝ) (f : Ω → ℝ) (x : Ω) :
    cesaroKernelAct S t (fun y => c * f y) x = c * cesaroKernelAct S t f x := by
  dsimp [cesaroKernelAct]
  simp_rw [iterKernelAct_smul, ← Finset.mul_sum]
  ring

/-- Linearity of `cesaroKernelAct` under observable subtraction. -/
theorem cesaroKernelAct_sub (S : CouplingSource Ω) (t : ℕ) (f g : Ω → ℝ) (x : Ω) :
    cesaroKernelAct S t (fun y => f y - g y) x =
      cesaroKernelAct S t f x - cesaroKernelAct S t g x := by
  have hsub : (fun y => f y - g y) = (fun y => f y + (-1 : ℝ) * g y) := by
    ext y; ring
  rw [hsub, cesaroKernelAct_add, cesaroKernelAct_smul]
  ring

/-- `cesaroKernelAct S t` fixes constant functions for every $t \in \mathbb{N}$. -/
@[simp] theorem cesaroKernelAct_const (S : CouplingSource Ω) (t : ℕ) (c : ℝ) (x : Ω) :
    cesaroKernelAct S t (fun _ => c) x = c := by
  dsimp [cesaroKernelAct]
  simp_rw [iterKernelAct_const]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc]
  have hne : (t : ℝ) + 1 ≠ 0 := by positivity
  have hmul : (t + 1 : ℝ)⁻¹ * ((t + 1 : ℕ) : ℝ) = 1 := by
    push_cast
    exact inv_mul_cancel₀ hne
  rw [hmul, one_mul]

/-- `cesaroKernelAct S t` preserves `stationaryExpectation π.prob` for every `t : ℕ`. -/
theorem stationaryExpectation_cesaroKernelAct
    (S : CouplingSource Ω) (π : StationaryLaw S) (t : ℕ) (f : Ω → ℝ) :
    stationaryExpectation π.prob (cesaroKernelAct S t f) =
      stationaryExpectation π.prob f := by
  unfold stationaryExpectation cesaroKernelAct
  simp_rw [← mul_assoc, Finset.mul_sum]
  have hcomm :
      (∑ x : Ω, ∑ s ∈ Finset.range (t + 1), π.prob x * (t + 1 : ℝ)⁻¹ * iterKernelAct S s f x) =
        (t + 1 : ℝ)⁻¹ * ∑ s ∈ Finset.range (t + 1), stationaryExpectation π.prob (iterKernelAct S s f) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    unfold stationaryExpectation
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    ring
  rw [hcomm]
  simp_rw [stationaryExpectation_iterKernelAct S π]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc]
  have hne : (t : ℝ) + 1 ≠ 0 := by positivity
  have hmul : (t + 1 : ℝ)⁻¹ * ((t + 1 : ℕ) : ℝ) = 1 := by
    push_cast
    exact inv_mul_cancel₀ hne
  rw [hmul, one_mul]
  rfl

/-- `kernelAct S` commutes with `cesaroKernelAct S t`. -/
theorem kernelAct_cesaroKernelAct (S : CouplingSource Ω) (t : ℕ) (f : Ω → ℝ) (x : Ω) :
    kernelAct S (cesaroKernelAct S t f) x = cesaroKernelAct S t (kernelAct S f) x := by
  calc
    kernelAct S (cesaroKernelAct S t f) x =
        ∑ a : Ω, S.kernel a x * ((t + 1 : ℝ)⁻¹ * ∑ s ∈ Finset.range (t + 1), iterKernelAct S s f a) := rfl
    _ = ∑ a : Ω, ∑ s ∈ Finset.range (t + 1), (t + 1 : ℝ)⁻¹ * (S.kernel a x * iterKernelAct S s f a) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [← mul_assoc, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      ring
    _ = ∑ s ∈ Finset.range (t + 1), ∑ a : Ω, (t + 1 : ℝ)⁻¹ * (S.kernel a x * iterKernelAct S s f a) :=
      Finset.sum_comm
    _ = (t + 1 : ℝ)⁻¹ * ∑ s ∈ Finset.range (t + 1), kernelAct S (iterKernelAct S s f) x := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      exact (Finset.mul_sum _ _ _).symm
    _ = cesaroKernelAct S t (kernelAct S f) x := by
      dsimp only [cesaroKernelAct]
      congr 1
      apply Finset.sum_congr rfl
      intro s _
      exact kernelAct_iterKernelAct_comm S s f x

/-- Unnormalized classical ergodic telescoping identity:
`(∑_{s=0}^t (P^s f)(x)) - (∑_{s=0}^t (P^{s+1} f)(x)) = f x - (P^{t+1} f)(x)`. -/
theorem sum_range_iterKernelAct_sub_succ (S : CouplingSource Ω) (t : ℕ) (f : Ω → ℝ) (x : Ω) :
    (∑ s ∈ Finset.range (t + 1), iterKernelAct S s f x) -
        (∑ s ∈ Finset.range (t + 1), iterKernelAct S (s + 1) f x) =
      f x - iterKernelAct S (t + 1) f x := by
  induction t with
  | zero =>
    simp
  | succ t ih =>
    rw [Finset.sum_range_succ _ (t + 1), Finset.sum_range_succ _ (t + 1)]
    linarith

/-- Classical von Neumann ergodic telescoping identity (right-action form):
`cesaroKernelAct S t f x - cesaroKernelAct S t (kernelAct S f) x = (t + 1)⁻¹ * (f x - iterKernelAct S (t + 1) f x)`. -/
theorem cesaroKernelAct_sub_cesaroKernelAct_kernelAct
    (S : CouplingSource Ω) (t : ℕ) (f : Ω → ℝ) (x : Ω) :
    cesaroKernelAct S t f x - cesaroKernelAct S t (kernelAct S f) x =
      (t + 1 : ℝ)⁻¹ * (f x - iterKernelAct S (t + 1) f x) := by
  unfold cesaroKernelAct
  simp_rw [iterKernelAct_kernelAct_eq_succ]
  rw [← mul_sub, sum_range_iterKernelAct_sub_succ]

/-- Classical von Neumann ergodic telescoping identity (left-action form):
`cesaroKernelAct S t f x - kernelAct S (cesaroKernelAct S t f) x = (t + 1)⁻¹ * (f x - iterKernelAct S (t + 1) f x)`. -/
theorem cesaroKernelAct_sub_kernelAct_cesaroKernelAct
    (S : CouplingSource Ω) (t : ℕ) (f : Ω → ℝ) (x : Ω) :
    cesaroKernelAct S t f x - kernelAct S (cesaroKernelAct S t f) x =
      (t + 1 : ℝ)⁻¹ * (f x - iterKernelAct S (t + 1) f x) := by
  rw [kernelAct_cesaroKernelAct, cesaroKernelAct_sub_cesaroKernelAct_kernelAct]

/-- `kernelAct` of `coalescingSource` projects every observable `f` to its constant
stationary expectation `stationaryExpectation π_prob f`. -/
@[simp] theorem kernelAct_coalescingSource
    (π_prob : Ω → ℝ) (hpos : ∀ x : Ω, 0 < π_prob x) (hsum : ∑ x : Ω, π_prob x = 1)
    (f : Ω → ℝ) (x : Ω) :
    kernelAct (coalescingSource π_prob hpos hsum) f x = stationaryExpectation π_prob f := by
  rfl

/-- Every positive iterate `s + 1` of `iterKernelAct` on `coalescingSource` equals
`stationaryExpectation π_prob f`. -/
@[simp] theorem iterKernelAct_succ_coalescingSource
    (π_prob : Ω → ℝ) (hpos : ∀ x : Ω, 0 < π_prob x) (hsum : ∑ x : Ω, π_prob x = 1)
    (s : ℕ) (f : Ω → ℝ) (x : Ω) :
    iterKernelAct (coalescingSource π_prob hpos hsum) (s + 1) f x =
      stationaryExpectation π_prob f := by
  rw [← iterKernelAct_kernelAct_eq_succ]
  have hfun :
      kernelAct (coalescingSource π_prob hpos hsum) f =
        fun _ => stationaryExpectation π_prob f := by
    ext y
    rfl
  rw [hfun, iterKernelAct_const]

/-- Exact closed-form formula for `cesaroKernelAct` on `coalescingSource`:
`cesaroKernelAct (coalescingSource ...) t f x = (t + 1)⁻¹ * (f x + t * stationaryExpectation π_prob f)`. -/
theorem cesaroKernelAct_coalescingSource
    (π_prob : Ω → ℝ) (hpos : ∀ x : Ω, 0 < π_prob x) (hsum : ∑ x : Ω, π_prob x = 1)
    (t : ℕ) (f : Ω → ℝ) (x : Ω) :
    cesaroKernelAct (coalescingSource π_prob hpos hsum) t f x =
      (t + 1 : ℝ)⁻¹ * (f x + (t : ℝ) * stationaryExpectation π_prob f) := by
  unfold cesaroKernelAct
  congr 1
  rw [Finset.sum_range_succ'
    (fun s => iterKernelAct (coalescingSource π_prob hpos hsum) s f x) t]
  simp only [iterKernelAct_zero, iterKernelAct_succ_coalescingSource,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, add_comm]

/-! ## 2. Quantum–Classical Diagonal Cesàro Intertwining -/

/-- Exact quantum–classical diagonal Cesàro intertwining:
evolving the stationary-weighted diagonal observable `Matrix.diagonal (fun y => (π₀.prob y : ℂ) * (f y : ℂ))`
under `cesaroLift S π₀ t` yields `((π₀.prob a * cesaroKernelAct S t f a : ℝ) : ℂ)` at `(a, a)`. -/
theorem cesaroLift_diagonal_classical_observable
    (S : CouplingSource Ω) (π₀ : StationaryLaw S)
    (t : ℕ) (f : Ω → ℝ) (a : Ω) :
    cesaroLift S π₀ t (Matrix.diagonal (fun y => (π₀.prob y : ℂ) * (f y : ℂ))) a a =
      ((π₀.prob a * cesaroKernelAct S t f a : ℝ) : ℂ) := by
  unfold cesaroLift cesaroKernelAct
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
    weightedLift_iter_diagonal_classical_observable]
  push_cast
  rw [← Finset.mul_sum]
  ring

/-- `diagPart` of `cesaroLift S π₀ t` on the stationary-weighted diagonal observable
`Matrix.diagonal (fun y => (π₀.prob y : ℂ) * (f y : ℂ))` equals the diagonal matrix of
`π₀.prob a * cesaroKernelAct S t f a`. -/
theorem diagPart_cesaroLift_diagonal_classical_observable
    (S : CouplingSource Ω) (π₀ : StationaryLaw S)
    (t : ℕ) (f : Ω → ℝ) :
    diagPart (cesaroLift S π₀ t (Matrix.diagonal (fun y => (π₀.prob y : ℂ) * (f y : ℂ)))) =
      Matrix.diagonal (fun a => ((π₀.prob a * cesaroKernelAct S t f a : ℝ) : ℂ)) := by
  ext a b
  by_cases hab : a = b
  · subst hab
    rw [diagPart_apply_eq, Matrix.diagonal_apply_eq, cesaroLift_diagonal_classical_observable]
  · rw [diagPart_apply_ne _ hab, Matrix.diagonal_apply_ne _ hab]

/-- Off-diagonal entries of `diagPart (cesaroLift S π₀ t (Matrix.diagonal ...))` vanish. -/
theorem cesaroLift_diagonal_classical_observable_offDiag
    (S : CouplingSource Ω) (π₀ : StationaryLaw S)
    (t : ℕ) (f : Ω → ℝ) {a b : Ω} (hab : a ≠ b) :
    diagPart (cesaroLift S π₀ t (Matrix.diagonal (fun y => (π₀.prob y : ℂ) * (f y : ℂ)))) a b = 0 :=
  diagPart_apply_ne _ hab

/-! ## 3. Multi-Step Variance Monotonicity & Cesàro Variance Contraction -/

/-- Step-by-step variance non-increase along `iterKernelAct`:
`stationaryVariance π₀.prob (iterKernelAct S (t + 1) f) ≤ stationaryVariance π₀.prob (iterKernelAct S t f)`. -/
theorem stationaryVariance_iterKernelAct_succ_le
    (S : CouplingSource Ω) (π₀ : StationaryLaw S) (t : ℕ) (f : Ω → ℝ) :
    stationaryVariance π₀.prob (iterKernelAct S (t + 1) f) ≤
      stationaryVariance π₀.prob (iterKernelAct S t f) := by
  have hfun : iterKernelAct S (t + 1) f = kernelAct S (iterKernelAct S t f) := by
    ext x
    exact iterKernelAct_succ_apply S t f x
  rw [hfun]
  exact stationaryVariance_kernelAct_le S π₀ (iterKernelAct S t f)

/-- Multi-step variance monotonicity along `iterKernelAct`:
if `s ≤ t`, then `stationaryVariance π₀.prob (iterKernelAct S t f) ≤ stationaryVariance π₀.prob (iterKernelAct S s f)`. -/
theorem stationaryVariance_iterKernelAct_mono
    (S : CouplingSource Ω) (π₀ : StationaryLaw S) {s t : ℕ} (hst : s ≤ t) (f : Ω → ℝ) :
    stationaryVariance π₀.prob (iterKernelAct S t f) ≤
      stationaryVariance π₀.prob (iterKernelAct S s f) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hst
  induction d with
  | zero =>
    simp
  | succ d ih =>
    rw [Nat.add_succ]
    exact (stationaryVariance_iterKernelAct_succ_le S π₀ (s + d) f).trans
      (ih (Nat.le_add_right s d))

/-- Unconditional $t$-step variance non-expansion for `iterKernelAct`:
`stationaryVariance π₀.prob (iterKernelAct S t f) ≤ stationaryVariance π₀.prob f`. -/
theorem stationaryVariance_iterKernelAct_le
    (S : CouplingSource Ω) (π₀ : StationaryLaw S) (t : ℕ) (f : Ω → ℝ) :
    stationaryVariance π₀.prob (iterKernelAct S t f) ≤
      stationaryVariance π₀.prob f := by
  have h := stationaryVariance_iterKernelAct_mono S π₀ (Nat.zero_le t) f
  have h0 : iterKernelAct S 0 f = f := by
    ext x
    exact iterKernelAct_zero S f x
  rwa [h0] at h

/-- Finite-horizon Cesàro Jensen / Cauchy–Schwarz inequality on `Finset.range (t + 1)`:
`((t + 1)⁻¹ * ∑ s ∈ Finset.range (t + 1), g s) ^ 2 ≤ (t + 1)⁻¹ * ∑ s ∈ Finset.range (t + 1), (g s) ^ 2`. -/
theorem cesaro_range_sq_le_sum_sq (t : ℕ) (g : ℕ → ℝ) :
    ((t + 1 : ℝ)⁻¹ * ∑ s ∈ Finset.range (t + 1), g s) ^ 2 ≤
      (t + 1 : ℝ)⁻¹ * ∑ s ∈ Finset.range (t + 1), (g s) ^ 2 := by
  set μ : ℝ := (t + 1 : ℝ)⁻¹ * ∑ s ∈ Finset.range (t + 1), g s
  have hne : (t : ℝ) + 1 ≠ 0 := by positivity
  have hsum_g : ∑ s ∈ Finset.range (t + 1), g s = (t + 1 : ℝ) * μ := by
    dsimp [μ]
    rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  have hnonneg : 0 ≤ ∑ s ∈ Finset.range (t + 1), (g s - μ) ^ 2 := by
    apply Finset.sum_nonneg
    intro s _
    exact sq_nonneg _
  have hid :
      ∑ s ∈ Finset.range (t + 1), (g s - μ) ^ 2 =
        (∑ s ∈ Finset.range (t + 1), (g s) ^ 2) - (t + 1 : ℝ) * μ ^ 2 := by
    have hterm (s : ℕ) : (g s - μ) ^ 2 = (g s) ^ 2 - 2 * μ * g s + μ ^ 2 := by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, hsum_g]
    push_cast
    ring
  have hle : (t + 1 : ℝ) * μ ^ 2 ≤ ∑ s ∈ Finset.range (t + 1), (g s) ^ 2 := by
    linarith
  calc
    μ ^ 2 = (t + 1 : ℝ)⁻¹ * ((t + 1 : ℝ) * μ ^ 2) := by
      rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    _ ≤ (t + 1 : ℝ)⁻¹ * ∑ s ∈ Finset.range (t + 1), (g s) ^ 2 :=
      mul_le_mul_of_nonneg_left hle (by positivity)

/-- Convexity of stationary variance under the Cesàro time-average `cesaroKernelAct`:
`stationaryVariance π₀.prob (cesaroKernelAct S t f) ≤ (t + 1)⁻¹ * ∑ s ∈ Finset.range (t + 1), stationaryVariance π₀.prob (iterKernelAct S s f)`. -/
theorem stationaryVariance_cesaroKernelAct_le_sum
    (S : CouplingSource Ω) (π₀ : StationaryLaw S) (t : ℕ) (f : Ω → ℝ) :
    stationaryVariance π₀.prob (cesaroKernelAct S t f) ≤
      (t + 1 : ℝ)⁻¹ *
        ∑ s ∈ Finset.range (t + 1), stationaryVariance π₀.prob (iterKernelAct S s f) := by
  set μ := stationaryExpectation π₀.prob f
  have hne : (t : ℝ) + 1 ≠ 0 := by positivity
  have hmul : (t + 1 : ℝ)⁻¹ * ((t + 1 : ℕ) : ℝ) = 1 := by
    push_cast
    exact inv_mul_cancel₀ hne
  have hshift (x : Ω) :
      cesaroKernelAct S t f x - μ =
        (t + 1 : ℝ)⁻¹ * ∑ s ∈ Finset.range (t + 1), (iterKernelAct S s f x - μ) := by
    unfold cesaroKernelAct
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_sub, ← mul_assoc, hmul, one_mul]
  unfold stationaryVariance
  rw [stationaryExpectation_cesaroKernelAct S π₀ t f]
  have hpoint (x : Ω) :
      π₀.prob x * (cesaroKernelAct S t f x - μ) ^ 2 ≤
        π₀.prob x *
          ((t + 1 : ℝ)⁻¹ * ∑ s ∈ Finset.range (t + 1), (iterKernelAct S s f x - μ) ^ 2) := by
    rw [hshift x]
    exact mul_le_mul_of_nonneg_left
      (cesaro_range_sq_le_sum_sq t (fun s => iterKernelAct S s f x - μ))
      (le_of_lt (π₀.positive x))
  refine (Finset.sum_le_sum (fun x _ => hpoint x)).trans (le_of_eq ?_)
  simp_rw [← mul_assoc, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  rw [stationaryExpectation_iterKernelAct S π₀ s f]
  apply Finset.sum_congr rfl
  intro x _
  ring

/-- Unconditional $L^2(\pi)$ variance non-expansion for `cesaroKernelAct`:
`stationaryVariance π₀.prob (cesaroKernelAct S t f) ≤ stationaryVariance π₀.prob f`. -/
theorem stationaryVariance_cesaroKernelAct_le
    (S : CouplingSource Ω) (π₀ : StationaryLaw S) (t : ℕ) (f : Ω → ℝ) :
    stationaryVariance π₀.prob (cesaroKernelAct S t f) ≤
      stationaryVariance π₀.prob f := by
  have hsum :
      ∑ s ∈ Finset.range (t + 1), stationaryVariance π₀.prob (iterKernelAct S s f) ≤
        ((t + 1 : ℕ) : ℝ) * stationaryVariance π₀.prob f := by
    calc
      ∑ s ∈ Finset.range (t + 1), stationaryVariance π₀.prob (iterKernelAct S s f) ≤
          ∑ _s ∈ Finset.range (t + 1), stationaryVariance π₀.prob f :=
        Finset.sum_le_sum (fun s _ => stationaryVariance_iterKernelAct_le S π₀ s f)
      _ = ((t + 1 : ℕ) : ℝ) * stationaryVariance π₀.prob f := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hne : (t : ℝ) + 1 ≠ 0 := by positivity
  have hmul : (t + 1 : ℝ)⁻¹ * ((t + 1 : ℕ) : ℝ) = 1 := by
    push_cast
    exact inv_mul_cancel₀ hne
  calc
    stationaryVariance π₀.prob (cesaroKernelAct S t f) ≤
        (t + 1 : ℝ)⁻¹ *
          ∑ s ∈ Finset.range (t + 1), stationaryVariance π₀.prob (iterKernelAct S s f) :=
      stationaryVariance_cesaroKernelAct_le_sum S π₀ t f
    _ ≤ (t + 1 : ℝ)⁻¹ * (((t + 1 : ℕ) : ℝ) * stationaryVariance π₀.prob f) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = stationaryVariance π₀.prob f := by
      rw [← mul_assoc, hmul, one_mul]

/-- Quantitative Cesàro variance contraction for `refreshSource S π₀ α hα0 hα1`:
`stationaryVariance π₀.prob (cesaroKernelAct (refreshSource ...) t f) ≤ ((t + 1)⁻¹ * ∑ s ∈ Finset.range (t + 1), (1 - α) ^ (2 * s)) * stationaryVariance π₀.prob f`. -/
theorem stationaryVariance_cesaroKernelAct_refreshSource_le
    (S : CouplingSource Ω) (π₀ : StationaryLaw S)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (t : ℕ) (f : Ω → ℝ) :
    stationaryVariance π₀.prob
        (cesaroKernelAct (refreshSource S π₀ α hα0 hα1) t f) ≤
      ((t + 1 : ℝ)⁻¹ * ∑ s ∈ Finset.range (t + 1), (1 - α) ^ (2 * s)) *
        stationaryVariance π₀.prob f := by
  have hsum :
      ∑ s ∈ Finset.range (t + 1),
          stationaryVariance π₀.prob (iterKernelAct (refreshSource S π₀ α hα0 hα1) s f) ≤
        (∑ s ∈ Finset.range (t + 1), (1 - α) ^ (2 * s)) * stationaryVariance π₀.prob f := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum
      (fun s _ => stationaryVariance_iterKernelAct_refreshSource_le S π₀ α hα0 hα1 s f)
  calc
    stationaryVariance π₀.prob (cesaroKernelAct (refreshSource S π₀ α hα0 hα1) t f) ≤
        (t + 1 : ℝ)⁻¹ *
          ∑ s ∈ Finset.range (t + 1),
            stationaryVariance π₀.prob (iterKernelAct (refreshSource S π₀ α hα0 hα1) s f) :=
      stationaryVariance_cesaroKernelAct_le_sum
        (refreshSource S π₀ α hα0 hα1) (refreshLaw S π₀ α hα0 hα1) t f
    _ ≤ (t + 1 : ℝ)⁻¹ *
          ((∑ s ∈ Finset.range (t + 1), (1 - α) ^ (2 * s)) * stationaryVariance π₀.prob f) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = ((t + 1 : ℝ)⁻¹ * ∑ s ∈ Finset.range (t + 1), (1 - α) ^ (2 * s)) *
          stationaryVariance π₀.prob f := by
      ring

/-- Quantitative Cesàro variance contraction for `lazyRefreshSource`:
`stationaryVariance π₀.prob (cesaroKernelAct (lazyRefreshSource ...) t f) ≤ ((t + 1)⁻¹ * ∑ s ∈ Finset.range (t + 1), (1 - α_ref) ^ (2 * s)) * stationaryVariance π₀.prob f`. -/
theorem stationaryVariance_cesaroKernelAct_lazyRefreshSource_le
    (S : CouplingSource Ω) (π₀ : StationaryLaw S)
    (α_lazy α_ref : ℝ) (hl0 : 0 ≤ α_lazy) (hl1 : α_lazy ≤ 1)
    (hr0 : 0 ≤ α_ref) (hr1 : α_ref ≤ 1) (t : ℕ) (f : Ω → ℝ) :
    stationaryVariance π₀.prob
        (cesaroKernelAct (lazyRefreshSource S π₀ α_lazy α_ref hl0 hl1 hr0 hr1) t f) ≤
      ((t + 1 : ℝ)⁻¹ * ∑ s ∈ Finset.range (t + 1), (1 - α_ref) ^ (2 * s)) *
        stationaryVariance π₀.prob f :=
  stationaryVariance_cesaroKernelAct_refreshSource_le
    (lazySource S (1 - α_lazy) (sub_nonneg.mpr hl1) (sub_le_self 1 hl0))
    (lazyLaw S (1 - α_lazy) (sub_nonneg.mpr hl1) (sub_le_self 1 hl0) π₀)
    α_ref hr0 hr1 t f

/-! ## 4. Master Synthesis Theorem -/

/-- Master synthesis theorem for `cesaroKernelAct`, quantum–classical diagonal Cesàro
intertwining, multi-step variance monotonicity, and Cesàro variance contraction. -/
theorem general_multiStep_cesaro_variance_and_intertwining_synthesis
    (S : CouplingSource Ω) (π₀ : StationaryLaw S)
    (α_lazy α_ref : ℝ) (hl0 : 0 ≤ α_lazy) (hl1 : α_lazy ≤ 1)
    (hr0 : 0 ≤ α_ref) (hr1 : α_ref ≤ 1) (t : ℕ) (f : Ω → ℝ) :
    (stationaryExpectation π₀.prob (cesaroKernelAct S t f) =
       stationaryExpectation π₀.prob f ∧
     ∀ x : Ω,
       cesaroKernelAct S t f x - kernelAct S (cesaroKernelAct S t f) x =
         (t + 1 : ℝ)⁻¹ * (f x - iterKernelAct S (t + 1) f x)) ∧
    ((∀ a : Ω,
        cesaroLift S π₀ t (Matrix.diagonal (fun y => (π₀.prob y : ℂ) * (f y : ℂ))) a a =
          ((π₀.prob a * cesaroKernelAct S t f a : ℝ) : ℂ)) ∧
     diagPart (cesaroLift S π₀ t (Matrix.diagonal (fun y => (π₀.prob y : ℂ) * (f y : ℂ)))) =
       Matrix.diagonal (fun a => ((π₀.prob a * cesaroKernelAct S t f a : ℝ) : ℂ))) ∧
    ((∀ {s : ℕ}, s ≤ t →
        stationaryVariance π₀.prob (iterKernelAct S t f) ≤
          stationaryVariance π₀.prob (iterKernelAct S s f)) ∧
     stationaryVariance π₀.prob (cesaroKernelAct S t f) ≤
       (t + 1 : ℝ)⁻¹ *
         ∑ s ∈ Finset.range (t + 1), stationaryVariance π₀.prob (iterKernelAct S s f) ∧
     stationaryVariance π₀.prob (cesaroKernelAct S t f) ≤
       stationaryVariance π₀.prob f) ∧
    (stationaryVariance π₀.prob
        (cesaroKernelAct (refreshSource S π₀ α_ref hr0 hr1) t f) ≤
       ((t + 1 : ℝ)⁻¹ * ∑ s ∈ Finset.range (t + 1), (1 - α_ref) ^ (2 * s)) *
         stationaryVariance π₀.prob f ∧
     stationaryVariance π₀.prob
        (cesaroKernelAct (lazyRefreshSource S π₀ α_lazy α_ref hl0 hl1 hr0 hr1) t f) ≤
       ((t + 1 : ℝ)⁻¹ * ∑ s ∈ Finset.range (t + 1), (1 - α_ref) ^ (2 * s)) *
         stationaryVariance π₀.prob f) :=
  ⟨⟨stationaryExpectation_cesaroKernelAct S π₀ t f,
    fun x => cesaroKernelAct_sub_kernelAct_cesaroKernelAct S t f x⟩,
   ⟨fun a => cesaroLift_diagonal_classical_observable S π₀ t f a,
    diagPart_cesaroLift_diagonal_classical_observable S π₀ t f⟩,
   ⟨fun hst => stationaryVariance_iterKernelAct_mono S π₀ hst f,
    stationaryVariance_cesaroKernelAct_le_sum S π₀ t f,
    stationaryVariance_cesaroKernelAct_le S π₀ t f⟩,
   ⟨stationaryVariance_cesaroKernelAct_refreshSource_le S π₀ α_ref hr0 hr1 t f,
    stationaryVariance_cesaroKernelAct_lazyRefreshSource_le
      S π₀ α_lazy α_ref hl0 hl1 hr0 hr1 t f⟩⟩

end QuantumAlgorithmResearch.CouplingCPCharacterization.General

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralMultiStepDirichletAndCesaroVarianceBridge

set_option autoImplicit false

export QuantumAlgorithmResearch.CouplingCPCharacterization.General
  (iterKernelAct_kernelAct_eq_succ
   kernelAct_iterKernelAct_comm
   cesaroKernelAct
   cesaroKernelAct_zero
   iterKernelAct_add
   iterKernelAct_smul
   iterKernelAct_const
   cesaroKernelAct_add
   cesaroKernelAct_smul
   cesaroKernelAct_sub
   cesaroKernelAct_const
   stationaryExpectation_cesaroKernelAct
   kernelAct_cesaroKernelAct
   sum_range_iterKernelAct_sub_succ
   cesaroKernelAct_sub_cesaroKernelAct_kernelAct
   cesaroKernelAct_sub_kernelAct_cesaroKernelAct
   kernelAct_coalescingSource
   iterKernelAct_succ_coalescingSource
   cesaroKernelAct_coalescingSource
   cesaroLift_diagonal_classical_observable
   diagPart_cesaroLift_diagonal_classical_observable
   cesaroLift_diagonal_classical_observable_offDiag
   stationaryVariance_iterKernelAct_succ_le
   stationaryVariance_iterKernelAct_mono
   stationaryVariance_iterKernelAct_le
   cesaro_range_sq_le_sum_sq
   stationaryVariance_cesaroKernelAct_le_sum
   stationaryVariance_cesaroKernelAct_le
   stationaryVariance_cesaroKernelAct_refreshSource_le
   stationaryVariance_cesaroKernelAct_lazyRefreshSource_le
   general_multiStep_cesaro_variance_and_intertwining_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralMultiStepDirichletAndCesaroVarianceBridge

namespace QuantumAlgorithmResearch.CouplingCPCharacterization

set_option autoImplicit false

export QuantumAlgorithmResearch.CouplingCPCharacterization.General
  (iterKernelAct_kernelAct_eq_succ
   kernelAct_iterKernelAct_comm
   cesaroKernelAct
   cesaroKernelAct_zero
   iterKernelAct_add
   iterKernelAct_smul
   iterKernelAct_const
   cesaroKernelAct_add
   cesaroKernelAct_smul
   cesaroKernelAct_sub
   cesaroKernelAct_const
   stationaryExpectation_cesaroKernelAct
   kernelAct_cesaroKernelAct
   sum_range_iterKernelAct_sub_succ
   cesaroKernelAct_sub_cesaroKernelAct_kernelAct
   cesaroKernelAct_sub_kernelAct_cesaroKernelAct
   kernelAct_coalescingSource
   iterKernelAct_succ_coalescingSource
   cesaroKernelAct_coalescingSource
   cesaroLift_diagonal_classical_observable
   diagPart_cesaroLift_diagonal_classical_observable
   cesaroLift_diagonal_classical_observable_offDiag
   stationaryVariance_iterKernelAct_succ_le
   stationaryVariance_iterKernelAct_mono
   stationaryVariance_iterKernelAct_le
   cesaro_range_sq_le_sum_sq
   stationaryVariance_cesaroKernelAct_le_sum
   stationaryVariance_cesaroKernelAct_le
   stationaryVariance_cesaroKernelAct_refreshSource_le
   stationaryVariance_cesaroKernelAct_lazyRefreshSource_le
   general_multiStep_cesaro_variance_and_intertwining_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization
