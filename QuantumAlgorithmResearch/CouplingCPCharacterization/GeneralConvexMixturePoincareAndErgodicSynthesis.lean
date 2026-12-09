import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralQuantumCoherenceDecayAndSpectralProjector
import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralReversibleSpectralAndLazyRefreshBridge
set_option backward.isDefEq.respectTransparency false
/-!
# General two-way convex mixture Poincaré inequalities, exact variance reduction identity, and quantum coherence synthesis

This module establishes the classical spectral-variance and quantum coherence convexity theory
for general two-way convex coupling mixtures `twoWaySource S₀ S₁ α hα0 hα1`:
1. **Kernel Action and Exact 1-Step Variance Convexity / Reduction Identity for `twoWaySource`**:
   - Proves `kernel_twoWaySource`, `kernelAct_twoWaySource`, and expectation preservation
     `stationaryExpectation_kernelAct_twoWaySource`.
   - Proves the elementary identity `convex_sq_sub_identity` and lifts it to the exact 1-step
     variance reduction identity `stationaryVariance_kernelAct_twoWaySource_diff_eq`:
     `(1 - α) Var_π(P₀ f) + α Var_π(P₁ f) - Var_π(P_α f) = α (1 - α) ∑ x, π(x) (P₀ f(x) - P₁ f(x))^2`.
   - Deduces unconditional 1-step variance convexity `stationaryVariance_kernelAct_twoWaySource_le`
     and convex contraction combination `stationaryVariance_kernelAct_twoWaySource_le_of_contraction`.
2. **Additive and One-Sided Poincaré Inequalities for `twoWaySource`**:
   - Proves the two-sided additive Poincaré inequality `poincare_inequality_twoWaySource`
     (combining spectral gaps `γ₀` and `γ₁` into `(1 - α) * γ₀ + α * γ₁`) and the one-sided
     Poincaré inequalities `poincare_inequality_twoWaySource_left` and
     `poincare_inequality_twoWaySource_right`.
   - Recovers the Poincaré inequalities for `refreshSource` and `lazySource` as direct
     corollaries of `poincare_inequality_twoWaySource`.
3. **Quantum Channel `diagPart` / `offDiagPart` Convex Linearity and Coherence Contraction**:
   - Proves `diagPart_weightedLift_twoWaySource` and `offDiagPart_weightedLift_twoWaySource`.
   - Defines `frobeniusNormSq A = ∑ x, ∑ y, ‖A x y‖ ^ 2`, equates it with
     `(Matrix.trace (A.conjTranspose * A)).re`, and proves entrywise norm convexity
     `norm_offDiagPart_weightedLift_twoWaySource_apply_le`, squared Frobenius convexity
     `frobeniusNormSq_offDiagPart_weightedLift_twoWaySource_le`, and convex coherence
     contraction `frobeniusNormSq_offDiagPart_weightedLift_twoWaySource_of_survival`.
4. **Master Synthesis (`general_twoWay_convex_poincare_and_coherence_synthesis`)**:
   - Unifies the exact 1-step variance reduction identity, additive/one-sided Poincaré
     inequalities, `diagPart`/`offDiagPart` convex linearity, and squared Frobenius
     coherence convexity for `twoWaySource`.
-/

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General

set_option autoImplicit false

open Matrix
open scoped BigOperators ComplexOrder


variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-! ## 1. Kernel Action and Exact 1-Step Variance Convexity / Reduction Identity for `twoWaySource` -/

/-- One-copy transition kernel of `twoWaySource S₀ S₁ α hα0 hα1`. -/
@[simp] theorem kernel_twoWaySource (S₀ S₁ : CouplingSource Ω)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (a x : Ω) :
    (twoWaySource S₀ S₁ α hα0 hα1).kernel a x =
      (1 - α) * S₀.kernel a x + α * S₁.kernel a x := rfl

/-- Convex linearity of the one-step Markov observable action `kernelAct` under `twoWaySource`. -/
theorem kernelAct_twoWaySource (S₀ S₁ : CouplingSource Ω)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (f : Ω → ℝ) (x : Ω) :
    kernelAct (twoWaySource S₀ S₁ α hα0 hα1) f x =
      (1 - α) * kernelAct S₀ f x + α * kernelAct S₁ f x := by
  dsimp [kernelAct, twoWaySource]
  have hterm (a : Ω) :
      ((1 - α) * S₀.kernel a x + α * S₁.kernel a x) * f a =
        (1 - α) * (S₀.kernel a x * f a) + α * (S₁.kernel a x * f a) := by ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- Convex linearity of `stationaryExpectation` composed with `kernelAct` under `twoWaySource`. -/
theorem stationaryExpectation_kernelAct_twoWaySource_eq
    (S₀ S₁ : CouplingSource Ω) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (π_prob : Ω → ℝ) (f : Ω → ℝ) :
    stationaryExpectation π_prob (kernelAct (twoWaySource S₀ S₁ α hα0 hα1) f) =
      (1 - α) * stationaryExpectation π_prob (kernelAct S₀ f) +
        α * stationaryExpectation π_prob (kernelAct S₁ f) := by
  have hfun :
      kernelAct (twoWaySource S₀ S₁ α hα0 hα1) f =
        fun x => (1 - α) * kernelAct S₀ f x + α * kernelAct S₁ f x := by
    ext x
    exact kernelAct_twoWaySource S₀ S₁ α hα0 hα1 f x
  rw [hfun, stationaryExpectation_add, stationaryExpectation_smul, stationaryExpectation_smul]

/-- Preservation of `stationaryExpectation` under `kernelAct (twoWaySource S₀ S₁ α hα0 hα1)`
when `π₀ : StationaryLaw S₀` and `π₁ : StationaryLaw S₁` share `π₀.prob = π₁.prob`. -/
theorem stationaryExpectation_kernelAct_twoWaySource
    (S₀ S₁ : CouplingSource Ω) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (π₀ : StationaryLaw S₀) (π₁ : StationaryLaw S₁) (hprob : π₀.prob = π₁.prob)
    (f : Ω → ℝ) :
    stationaryExpectation π₀.prob (kernelAct (twoWaySource S₀ S₁ α hα0 hα1) f) =
      stationaryExpectation π₀.prob f :=
  stationaryExpectation_kernelAct
    (twoWaySource S₀ S₁ α hα0 hα1)
    (twoWayLaw S₀ S₁ α hα0 hα1 π₀ π₁ hprob) f

/-- Exact algebraic identity quantifying the strict convexity of the square function:
`(1 - α) * u^2 + α * v^2 - ((1 - α) * u + α * v)^2 = α * (1 - α) * (u - v)^2`. -/
theorem convex_sq_sub_identity (α u v : ℝ) :
    (1 - α) * u ^ 2 + α * v ^ 2 - ((1 - α) * u + α * v) ^ 2 =
      α * (1 - α) * (u - v) ^ 2 := by
  ring

/-- Exact 1-step convex variance reduction identity for `twoWaySource`:
`(1 - α) Var_π(P₀ f) + α Var_π(P₁ f) - Var_π(P_α f) = α (1 - α) ∑ x, π(x) (P₀ f(x) - P₁ f(x))^2`. -/
theorem stationaryVariance_kernelAct_twoWaySource_diff_eq
    (S₀ S₁ : CouplingSource Ω) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (π₀ : StationaryLaw S₀) (π₁ : StationaryLaw S₁) (hprob : π₀.prob = π₁.prob)
    (f : Ω → ℝ) :
    (1 - α) * stationaryVariance π₀.prob (kernelAct S₀ f) +
        α * stationaryVariance π₀.prob (kernelAct S₁ f) -
        stationaryVariance π₀.prob (kernelAct (twoWaySource S₀ S₁ α hα0 hα1) f) =
      α * (1 - α) * ∑ x : Ω, π₀.prob x * (kernelAct S₀ f x - kernelAct S₁ f x) ^ 2 := by
  have hexp₀ : stationaryExpectation π₀.prob (kernelAct S₀ f) = stationaryExpectation π₀.prob f :=
    stationaryExpectation_kernelAct S₀ π₀ f
  have hexp₁ : stationaryExpectation π₀.prob (kernelAct S₁ f) = stationaryExpectation π₀.prob f := by
    rw [hprob, stationaryExpectation_kernelAct S₁ π₁ f]
  have hexpα :
      stationaryExpectation π₀.prob (kernelAct (twoWaySource S₀ S₁ α hα0 hα1) f) =
        stationaryExpectation π₀.prob f :=
    stationaryExpectation_kernelAct_twoWaySource S₀ S₁ α hα0 hα1 π₀ π₁ hprob f
  unfold stationaryVariance
  rw [hexp₀, hexp₁, hexpα]
  set μ := stationaryExpectation π₀.prob f
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [kernelAct_twoWaySource]
  have hpoint := convex_sq_sub_identity α (kernelAct S₀ f x - μ) (kernelAct S₁ f x - μ)
  linear_combination π₀.prob x * hpoint

/-- Convexity of 1-step output variance under `twoWaySource`:
`Var_π(P_α f) ≤ (1 - α) Var_π(P₀ f) + α Var_π(P₁ f)`. -/
theorem stationaryVariance_kernelAct_twoWaySource_le
    (S₀ S₁ : CouplingSource Ω) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (π₀ : StationaryLaw S₀) (π₁ : StationaryLaw S₁) (hprob : π₀.prob = π₁.prob)
    (f : Ω → ℝ) :
    stationaryVariance π₀.prob (kernelAct (twoWaySource S₀ S₁ α hα0 hα1) f) ≤
      (1 - α) * stationaryVariance π₀.prob (kernelAct S₀ f) +
        α * stationaryVariance π₀.prob (kernelAct S₁ f) := by
  have hdiff := stationaryVariance_kernelAct_twoWaySource_diff_eq S₀ S₁ α hα0 hα1 π₀ π₁ hprob f
  have hnonneg :
      0 ≤ α * (1 - α) * ∑ x : Ω, π₀.prob x * (kernelAct S₀ f x - kernelAct S₁ f x) ^ 2 := by
    apply mul_nonneg (mul_nonneg hα0 (sub_nonneg.mpr hα1))
    apply Finset.sum_nonneg
    intro x _
    exact mul_nonneg (le_of_lt (π₀.positive x)) (sq_nonneg _)
  linarith

/-- Convex combination of 1-step variance contraction rates under `twoWaySource`. -/
theorem stationaryVariance_kernelAct_twoWaySource_le_of_contraction
    (S₀ S₁ : CouplingSource Ω) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (π₀ : StationaryLaw S₀) (π₁ : StationaryLaw S₁) (hprob : π₀.prob = π₁.prob)
    {c₀ c₁ : ℝ} {f : Ω → ℝ}
    (hc₀ : stationaryVariance π₀.prob (kernelAct S₀ f) ≤ c₀ * stationaryVariance π₀.prob f)
    (hc₁ : stationaryVariance π₀.prob (kernelAct S₁ f) ≤ c₁ * stationaryVariance π₀.prob f) :
    stationaryVariance π₀.prob (kernelAct (twoWaySource S₀ S₁ α hα0 hα1) f) ≤
      ((1 - α) * c₀ + α * c₁) * stationaryVariance π₀.prob f := by
  have hconv := stationaryVariance_kernelAct_twoWaySource_le S₀ S₁ α hα0 hα1 π₀ π₁ hprob f
  have h0 :
      (1 - α) * stationaryVariance π₀.prob (kernelAct S₀ f) ≤
        (1 - α) * (c₀ * stationaryVariance π₀.prob f) :=
    mul_le_mul_of_nonneg_left hc₀ (sub_nonneg.mpr hα1)
  have h1 :
      α * stationaryVariance π₀.prob (kernelAct S₁ f) ≤
        α * (c₁ * stationaryVariance π₀.prob f) :=
    mul_le_mul_of_nonneg_left hc₁ hα0
  linarith

/-! ## 2. Additive and One-Sided Poincaré Inequalities for `twoWaySource` -/

/-- Two-sided additive Poincaré inequality for `twoWaySource`:
if `S₀` has Poincaré constant `γ₀` and `S₁` has Poincaré constant `γ₁` at `f`, then
`twoWaySource S₀ S₁ α hα0 hα1` has Poincaré constant `(1 - α) * γ₀ + α * γ₁` at `f`. -/
theorem poincare_inequality_twoWaySource
    (S₀ S₁ : CouplingSource Ω) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (π_prob : Ω → ℝ) {γ₀ γ₁ : ℝ} {f : Ω → ℝ}
    (h₀ : γ₀ * stationaryVariance π_prob f ≤ dirichletForm S₀ π_prob f)
    (h₁ : γ₁ * stationaryVariance π_prob f ≤ dirichletForm S₁ π_prob f) :
    ((1 - α) * γ₀ + α * γ₁) * stationaryVariance π_prob f ≤
      dirichletForm (twoWaySource S₀ S₁ α hα0 hα1) π_prob f := by
  rw [dirichletForm_twoWaySource]
  have hmul₀ :
      (1 - α) * (γ₀ * stationaryVariance π_prob f) ≤ (1 - α) * dirichletForm S₀ π_prob f :=
    mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr hα1)
  have hmul₁ :
      α * (γ₁ * stationaryVariance π_prob f) ≤ α * dirichletForm S₁ π_prob f :=
    mul_le_mul_of_nonneg_left h₁ hα0
  linarith

/-- Left one-sided Poincaré inequality for `twoWaySource`:
requires only a Poincaré inequality for `S₀` and non-negativity of `dirichletForm S₁ π_prob f`. -/
theorem poincare_inequality_twoWaySource_left
    (S₀ S₁ : CouplingSource Ω) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {π_prob : Ω → ℝ} (hpos : ∀ x : Ω, 0 ≤ π_prob x)
    {γ₀ : ℝ} {f : Ω → ℝ}
    (h₀ : γ₀ * stationaryVariance π_prob f ≤ dirichletForm S₀ π_prob f) :
    ((1 - α) * γ₀) * stationaryVariance π_prob f ≤
      dirichletForm (twoWaySource S₀ S₁ α hα0 hα1) π_prob f := by
  have h :=
    poincare_inequality_twoWaySource S₀ S₁ α hα0 hα1 π_prob h₀
      (by rw [zero_mul]; exact dirichletForm_nonneg S₁ hpos f)
  linarith

/-- Right one-sided Poincaré inequality for `twoWaySource`:
requires only a Poincaré inequality for `S₁` and non-negativity of `dirichletForm S₀ π_prob f`. -/
theorem poincare_inequality_twoWaySource_right
    (S₀ S₁ : CouplingSource Ω) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {π_prob : Ω → ℝ} (hpos : ∀ x : Ω, 0 ≤ π_prob x)
    {γ₁ : ℝ} {f : Ω → ℝ}
    (h₁ : γ₁ * stationaryVariance π_prob f ≤ dirichletForm S₁ π_prob f) :
    (α * γ₁) * stationaryVariance π_prob f ≤
      dirichletForm (twoWaySource S₀ S₁ α hα0 hα1) π_prob f := by
  have h :=
    poincare_inequality_twoWaySource S₀ S₁ α hα0 hα1 π_prob
      (by rw [zero_mul]; exact dirichletForm_nonneg S₀ hpos f) h₁
  linarith

/-- Recovery of `poincare_inequality_refreshSource` as a direct corollary of
`poincare_inequality_twoWaySource_right` with `γ₁ = 1`. -/
theorem poincare_inequality_refreshSource_via_twoWay
    (S : CouplingSource Ω) (π : StationaryLaw S)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (f : Ω → ℝ) :
    α * stationaryVariance π.prob f ≤
      dirichletForm (refreshSource S π α hα0 hα1) π.prob f := by
  dsimp [refreshSource]
  have h :=
    poincare_inequality_twoWaySource_right S
      (coalescingSource π.prob π.positive π.normalized) α hα0 hα1
      (fun x => le_of_lt (π.positive x))
      (by
        rw [one_mul,
          dirichletForm_coalescingSource_eq_stationaryVariance π.prob π.positive π.normalized f])
  linarith

/-- Recovery of `poincare_inequality_refreshSource_of_poincare` as a direct corollary of
`poincare_inequality_twoWaySource` with `γ₀ = gap` and `γ₁ = 1`. -/
theorem poincare_inequality_refreshSource_of_poincare_via_twoWay
    (S : CouplingSource Ω) (π : StationaryLaw S)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {gap : ℝ}
    (hpoinc : ∀ g : Ω → ℝ, gap * stationaryVariance π.prob g ≤ dirichletForm S π.prob g)
    (f : Ω → ℝ) :
    ((1 - α) * gap + α) * stationaryVariance π.prob f ≤
      dirichletForm (refreshSource S π α hα0 hα1) π.prob f := by
  dsimp [refreshSource]
  have h :=
    poincare_inequality_twoWaySource S
      (coalescingSource π.prob π.positive π.normalized) α hα0 hα1 π.prob (hpoinc f)
      (by
        rw [one_mul,
          dirichletForm_coalescingSource_eq_stationaryVariance π.prob π.positive π.normalized f])
  linarith

/-- Recovery of `poincare_inequality_lazySource` as a direct corollary of
`poincare_inequality_twoWaySource` with `γ₀ = 0` (`dirichletForm_identitySource_eq_zero`)
and `γ₁ = gap`. -/
theorem poincare_inequality_lazySource_via_twoWay
    (S : CouplingSource Ω) (π_prob : Ω → ℝ)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {gap : ℝ}
    (hpoinc : ∀ g : Ω → ℝ, gap * stationaryVariance π_prob g ≤ dirichletForm S π_prob g)
    (f : Ω → ℝ) :
    (α * gap) * stationaryVariance π_prob f ≤
      dirichletForm (lazySource S α hα0 hα1) π_prob f := by
  dsimp [lazySource]
  have h :=
    poincare_inequality_twoWaySource (identitySource Ω) S α hα0 hα1 π_prob
      (by rw [zero_mul, dirichletForm_identitySource_eq_zero]) (hpoinc f)
  linarith

/-! ## 3. Quantum Channel `diagPart` / `offDiagPart` Convex Linearity and Coherence Bounds for `twoWaySource` -/

/-- Convex linearity of `diagPart ∘ weightedLift` across `twoWaySource`. -/
theorem diagPart_weightedLift_twoWaySource
    (S₀ S₁ : CouplingSource Ω) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (π₀ : StationaryLaw S₀) (π₁ : StationaryLaw S₁) (hprob : π₀.prob = π₁.prob)
    (A : Matrix Ω Ω ℂ) :
    diagPart (weightedLift (twoWaySource S₀ S₁ α hα0 hα1)
        (twoWayLaw S₀ S₁ α hα0 hα1 π₀ π₁ hprob) A) =
      ((1 - α : ℝ) : ℂ) • diagPart (weightedLift S₀ π₀ A) +
        (α : ℂ) • diagPart (weightedLift S₁ π₁ A) := by
  rw [weightedLift_twoWaySource, diagPart_add, diagPart_smul, diagPart_smul]

/-- Convex linearity of `offDiagPart ∘ weightedLift` across `twoWaySource`. -/
theorem offDiagPart_weightedLift_twoWaySource
    (S₀ S₁ : CouplingSource Ω) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (π₀ : StationaryLaw S₀) (π₁ : StationaryLaw S₁) (hprob : π₀.prob = π₁.prob)
    (A : Matrix Ω Ω ℂ) :
    offDiagPart (weightedLift (twoWaySource S₀ S₁ α hα0 hα1)
        (twoWayLaw S₀ S₁ α hα0 hα1 π₀ π₁ hprob) A) =
      ((1 - α : ℝ) : ℂ) • offDiagPart (weightedLift S₀ π₀ A) +
        (α : ℂ) • offDiagPart (weightedLift S₁ π₁ A) := by
  rw [weightedLift_twoWaySource, offDiagPart_add, offDiagPart_smul, offDiagPart_smul]

/-- Triangle-inequality convexity of the complex norm for `0 ≤ α ≤ 1`. -/
theorem complex_convex_norm_le {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (z w : ℂ) :
    ‖((1 - α : ℝ) : ℂ) * z + (α : ℂ) * w‖ ≤ (1 - α) * ‖z‖ + α * ‖w‖ := by
  have h1 : ‖((1 - α : ℝ) : ℂ)‖ = 1 - α := by
    rw [Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hα1)]
  have h2 : ‖(α : ℂ)‖ = α := by
    rw [Complex.norm_real, Real.norm_of_nonneg hα0]
  calc
    ‖((1 - α : ℝ) : ℂ) * z + (α : ℂ) * w‖ ≤
        ‖((1 - α : ℝ) : ℂ) * z‖ + ‖(α : ℂ) * w‖ := norm_add_le _ _
    _ = (1 - α) * ‖z‖ + α * ‖w‖ := by rw [norm_mul, norm_mul, h1, h2]

/-- Convexity of the squared complex norm for `0 ≤ α ≤ 1`, proved via `convex_sq_sub_identity`. -/
theorem complex_convex_norm_sq_le {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (z w : ℂ) :
    ‖((1 - α : ℝ) : ℂ) * z + (α : ℂ) * w‖ ^ 2 ≤
      (1 - α) * ‖z‖ ^ 2 + α * ‖w‖ ^ 2 := by
  have hnorm := complex_convex_norm_le hα0 hα1 z w
  have hsq :
      ‖((1 - α : ℝ) : ℂ) * z + (α : ℂ) * w‖ ^ 2 ≤
        ((1 - α) * ‖z‖ + α * ‖w‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hconv :
      (1 - α) * ‖z‖ ^ 2 + α * ‖w‖ ^ 2 - ((1 - α) * ‖z‖ + α * ‖w‖) ^ 2 =
        α * (1 - α) * (‖z‖ - ‖w‖) ^ 2 :=
    convex_sq_sub_identity α ‖z‖ ‖w‖
  have hdiff : 0 ≤ α * (1 - α) * (‖z‖ - ‖w‖) ^ 2 :=
    mul_nonneg (mul_nonneg hα0 (sub_nonneg.mpr hα1)) (sq_nonneg _)
  linarith

/-- Entrywise norm convexity of `offDiagPart (weightedLift (twoWaySource ...) ... A)`. -/
theorem norm_offDiagPart_weightedLift_twoWaySource_apply_le
    (S₀ S₁ : CouplingSource Ω) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (π₀ : StationaryLaw S₀) (π₁ : StationaryLaw S₁) (hprob : π₀.prob = π₁.prob)
    (A : Matrix Ω Ω ℂ) (x y : Ω) :
    ‖(offDiagPart (weightedLift (twoWaySource S₀ S₁ α hα0 hα1)
        (twoWayLaw S₀ S₁ α hα0 hα1 π₀ π₁ hprob) A)) x y‖ ≤
      (1 - α) * ‖(offDiagPart (weightedLift S₀ π₀ A)) x y‖ +
        α * ‖(offDiagPart (weightedLift S₁ π₁ A)) x y‖ := by
  rw [offDiagPart_weightedLift_twoWaySource, Matrix.add_apply,
    Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
  exact complex_convex_norm_le hα0 hα1 _ _

/-- Entrywise squared Frobenius norm `frobeniusNormSq A = ∑ x, ∑ y, ‖A x y‖ ^ 2`. -/
noncomputable def frobeniusNormSq (A : Matrix Ω Ω ℂ) : ℝ :=
  ∑ x : Ω, ∑ y : Ω, ‖A x y‖ ^ 2

omit [DecidableEq Ω] in
/-- `frobeniusNormSq A` is always non-negative. -/
theorem frobeniusNormSq_nonneg (A : Matrix Ω Ω ℂ) :
    0 ≤ frobeniusNormSq A := by
  apply Finset.sum_nonneg
  intro x _
  apply Finset.sum_nonneg
  intro y _
  exact sq_nonneg _

omit [DecidableEq Ω] in
/-- `frobeniusNormSq A` coincides with the Hilbert–Schmidt trace expression
`(Matrix.trace (A.conjTranspose * A)).re`. -/
theorem frobeniusNormSq_eq_trace_conjTranspose_mul_re (A : Matrix Ω Ω ℂ) :
    frobeniusNormSq A = (Matrix.trace (A.conjTranspose * A)).re := by
  unfold frobeniusNormSq
  have hentry (z : ℂ) : ‖z‖ ^ 2 = (star z * z).re := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [Complex.mul_re]
  simp_rw [hentry]
  rw [Finset.sum_comm]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Complex.re_sum]

/-- Pythagorean decomposition of `frobeniusNormSq` into `diagPart` and `offDiagPart`. -/
theorem frobeniusNormSq_eq_diagPart_add_offDiagPart (A : Matrix Ω Ω ℂ) :
    frobeniusNormSq A =
      frobeniusNormSq (diagPart A) + frobeniusNormSq (offDiagPart A) := by
  simp only [frobeniusNormSq_eq_trace_conjTranspose_mul_re]
  exact frobNormSq_eq_diagPart_add_offDiagPart A

/-- Convexity of the squared Frobenius norm of the off-diagonal coherence part under `twoWaySource`. -/
theorem frobeniusNormSq_offDiagPart_weightedLift_twoWaySource_le
    (S₀ S₁ : CouplingSource Ω) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (π₀ : StationaryLaw S₀) (π₁ : StationaryLaw S₁) (hprob : π₀.prob = π₁.prob)
    (A : Matrix Ω Ω ℂ) :
    frobeniusNormSq
        (offDiagPart (weightedLift (twoWaySource S₀ S₁ α hα0 hα1)
          (twoWayLaw S₀ S₁ α hα0 hα1 π₀ π₁ hprob) A)) ≤
      (1 - α) * frobeniusNormSq (offDiagPart (weightedLift S₀ π₀ A)) +
        α * frobeniusNormSq (offDiagPart (weightedLift S₁ π₁ A)) := by
  unfold frobeniusNormSq
  simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  apply Finset.sum_le_sum
  intro y _
  rw [offDiagPart_weightedLift_twoWaySource, Matrix.add_apply,
    Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
  exact complex_convex_norm_sq_le hα0 hα1 _ _

/-- Convex combination of off-diagonal squared Frobenius contraction bounds under `twoWaySource`. -/
theorem frobeniusNormSq_offDiagPart_weightedLift_twoWaySource_of_survival
    (S₀ S₁ : CouplingSource Ω) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (π₀ : StationaryLaw S₀) (π₁ : StationaryLaw S₁) (hprob : π₀.prob = π₁.prob)
    {c₀ c₁ : ℝ} {A : Matrix Ω Ω ℂ}
    (hc₀ : frobeniusNormSq (offDiagPart (weightedLift S₀ π₀ A)) ≤
      c₀ * frobeniusNormSq (offDiagPart A))
    (hc₁ : frobeniusNormSq (offDiagPart (weightedLift S₁ π₁ A)) ≤
      c₁ * frobeniusNormSq (offDiagPart A)) :
    frobeniusNormSq
        (offDiagPart (weightedLift (twoWaySource S₀ S₁ α hα0 hα1)
          (twoWayLaw S₀ S₁ α hα0 hα1 π₀ π₁ hprob) A)) ≤
      ((1 - α) * c₀ + α * c₁) * frobeniusNormSq (offDiagPart A) := by
  have hconv := frobeniusNormSq_offDiagPart_weightedLift_twoWaySource_le S₀ S₁ α hα0 hα1 π₀ π₁ hprob A
  have h0 :
      (1 - α) * frobeniusNormSq (offDiagPart (weightedLift S₀ π₀ A)) ≤
        (1 - α) * (c₀ * frobeniusNormSq (offDiagPart A)) :=
    mul_le_mul_of_nonneg_left hc₀ (sub_nonneg.mpr hα1)
  have h1 :
      α * frobeniusNormSq (offDiagPart (weightedLift S₁ π₁ A)) ≤
        α * (c₁ * frobeniusNormSq (offDiagPart A)) :=
    mul_le_mul_of_nonneg_left hc₁ hα0
  linarith

/-! ## 4. Master Synthesis Theorem -/

/-- Master synthesis theorem for general two-way convex mixtures `twoWaySource`:
bundles the exact 1-step variance reduction identity, variance convexity, two-sided
and one-sided Poincaré inequalities, `diagPart`/`offDiagPart` convex linearity, and
squared Frobenius off-diagonal coherence convexity. -/
theorem general_twoWay_convex_poincare_and_coherence_synthesis
    (S₀ S₁ : CouplingSource Ω) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (π₀ : StationaryLaw S₀) (π₁ : StationaryLaw S₁) (hprob : π₀.prob = π₁.prob)
    (f : Ω → ℝ) (A : Matrix Ω Ω ℂ) :
    let S_α := twoWaySource S₀ S₁ α hα0 hα1
    let π_α := twoWayLaw S₀ S₁ α hα0 hα1 π₀ π₁ hprob
    (stationaryExpectation π₀.prob (kernelAct S_α f) = stationaryExpectation π₀.prob f ∧
     (1 - α) * stationaryVariance π₀.prob (kernelAct S₀ f) +
         α * stationaryVariance π₀.prob (kernelAct S₁ f) -
         stationaryVariance π₀.prob (kernelAct S_α f) =
       α * (1 - α) * ∑ x : Ω, π₀.prob x * (kernelAct S₀ f x - kernelAct S₁ f x) ^ 2 ∧
     stationaryVariance π₀.prob (kernelAct S_α f) ≤
       (1 - α) * stationaryVariance π₀.prob (kernelAct S₀ f) +
         α * stationaryVariance π₀.prob (kernelAct S₁ f)) ∧
    ((∀ {γ₀ γ₁ : ℝ},
        γ₀ * stationaryVariance π₀.prob f ≤ dirichletForm S₀ π₀.prob f →
        γ₁ * stationaryVariance π₀.prob f ≤ dirichletForm S₁ π₀.prob f →
        ((1 - α) * γ₀ + α * γ₁) * stationaryVariance π₀.prob f ≤
          dirichletForm S_α π₀.prob f) ∧
     (∀ {γ₀ : ℝ},
        γ₀ * stationaryVariance π₀.prob f ≤ dirichletForm S₀ π₀.prob f →
        ((1 - α) * γ₀) * stationaryVariance π₀.prob f ≤ dirichletForm S_α π₀.prob f) ∧
     (∀ {γ₁ : ℝ},
        γ₁ * stationaryVariance π₀.prob f ≤ dirichletForm S₁ π₀.prob f →
        (α * γ₁) * stationaryVariance π₀.prob f ≤ dirichletForm S_α π₀.prob f)) ∧
    (diagPart (weightedLift S_α π_α A) =
       ((1 - α : ℝ) : ℂ) • diagPart (weightedLift S₀ π₀ A) +
         (α : ℂ) • diagPart (weightedLift S₁ π₁ A) ∧
     offDiagPart (weightedLift S_α π_α A) =
       ((1 - α : ℝ) : ℂ) • offDiagPart (weightedLift S₀ π₀ A) +
         (α : ℂ) • offDiagPart (weightedLift S₁ π₁ A) ∧
     frobeniusNormSq (offDiagPart (weightedLift S_α π_α A)) ≤
       (1 - α) * frobeniusNormSq (offDiagPart (weightedLift S₀ π₀ A)) +
         α * frobeniusNormSq (offDiagPart (weightedLift S₁ π₁ A))) :=
  ⟨⟨stationaryExpectation_kernelAct_twoWaySource S₀ S₁ α hα0 hα1 π₀ π₁ hprob f,
    stationaryVariance_kernelAct_twoWaySource_diff_eq S₀ S₁ α hα0 hα1 π₀ π₁ hprob f,
    stationaryVariance_kernelAct_twoWaySource_le S₀ S₁ α hα0 hα1 π₀ π₁ hprob f⟩,
   ⟨fun h₀ h₁ => poincare_inequality_twoWaySource S₀ S₁ α hα0 hα1 π₀.prob h₀ h₁,
    fun h₀ =>
      poincare_inequality_twoWaySource_left S₀ S₁ α hα0 hα1
        (fun x => le_of_lt (π₀.positive x)) h₀,
    fun h₁ =>
      poincare_inequality_twoWaySource_right S₀ S₁ α hα0 hα1
        (fun x => le_of_lt (π₀.positive x)) h₁⟩,
   ⟨diagPart_weightedLift_twoWaySource S₀ S₁ α hα0 hα1 π₀ π₁ hprob A,
    offDiagPart_weightedLift_twoWaySource S₀ S₁ α hα0 hα1 π₀ π₁ hprob A,
    frobeniusNormSq_offDiagPart_weightedLift_twoWaySource_le S₀ S₁ α hα0 hα1 π₀ π₁ hprob A⟩⟩

end QuantumAlgorithmResearch.CouplingCPCharacterization.General

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralConvexMixturePoincareAndErgodicSynthesis

set_option autoImplicit false

export QuantumAlgorithmResearch.CouplingCPCharacterization.General
  (kernel_twoWaySource
   kernelAct_twoWaySource
   stationaryExpectation_kernelAct_twoWaySource_eq
   stationaryExpectation_kernelAct_twoWaySource
   convex_sq_sub_identity
   stationaryVariance_kernelAct_twoWaySource_diff_eq
   stationaryVariance_kernelAct_twoWaySource_le
   stationaryVariance_kernelAct_twoWaySource_le_of_contraction
   poincare_inequality_twoWaySource
   poincare_inequality_twoWaySource_left
   poincare_inequality_twoWaySource_right
   poincare_inequality_refreshSource_via_twoWay
   poincare_inequality_refreshSource_of_poincare_via_twoWay
   poincare_inequality_lazySource_via_twoWay
   diagPart_weightedLift_twoWaySource
   offDiagPart_weightedLift_twoWaySource
   complex_convex_norm_le
   complex_convex_norm_sq_le
   norm_offDiagPart_weightedLift_twoWaySource_apply_le
   frobeniusNormSq
   frobeniusNormSq_nonneg
   frobeniusNormSq_eq_trace_conjTranspose_mul_re
   frobeniusNormSq_eq_diagPart_add_offDiagPart
   frobeniusNormSq_offDiagPart_weightedLift_twoWaySource_le
   frobeniusNormSq_offDiagPart_weightedLift_twoWaySource_of_survival
   general_twoWay_convex_poincare_and_coherence_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralConvexMixturePoincareAndErgodicSynthesis

namespace QuantumAlgorithmResearch.CouplingCPCharacterization

set_option autoImplicit false

export QuantumAlgorithmResearch.CouplingCPCharacterization.General
  (kernel_twoWaySource
   kernelAct_twoWaySource
   stationaryExpectation_kernelAct_twoWaySource_eq
   stationaryExpectation_kernelAct_twoWaySource
   convex_sq_sub_identity
   stationaryVariance_kernelAct_twoWaySource_diff_eq
   stationaryVariance_kernelAct_twoWaySource_le
   stationaryVariance_kernelAct_twoWaySource_le_of_contraction
   poincare_inequality_twoWaySource
   poincare_inequality_twoWaySource_left
   poincare_inequality_twoWaySource_right
   poincare_inequality_refreshSource_via_twoWay
   poincare_inequality_refreshSource_of_poincare_via_twoWay
   poincare_inequality_lazySource_via_twoWay
   diagPart_weightedLift_twoWaySource
   offDiagPart_weightedLift_twoWaySource
   complex_convex_norm_le
   complex_convex_norm_sq_le
   norm_offDiagPart_weightedLift_twoWaySource_apply_le
   frobeniusNormSq
   frobeniusNormSq_nonneg
   frobeniusNormSq_eq_trace_conjTranspose_mul_re
   frobeniusNormSq_eq_diagPart_add_offDiagPart
   frobeniusNormSq_offDiagPart_weightedLift_twoWaySource_le
   frobeniusNormSq_offDiagPart_weightedLift_twoWaySource_of_survival
   general_twoWay_convex_poincare_and_coherence_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization
