import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralConvexMixturePoincareAndErgodicSynthesis
set_option backward.isDefEq.respectTransparency false
/-! # Regression tests for general two-way convex mixture Poincaré inequalities, exact variance reduction identity, and quantum coherence synthesis -/

namespace QuantumAlgorithmResearchTests.CouplingCPConvexMixturePoincareRegression

set_option autoImplicit false
set_option warningAsError true


open QuantumAlgorithmResearch.CouplingCPCharacterization
open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralConvexMixturePoincareAndErgodicSynthesis
open Matrix
open scoped BigOperators ComplexOrder

#check (kernel_twoWaySource :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S₀ S₁ : CouplingSource Ω)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (a x : Ω),
    (twoWaySource S₀ S₁ α hα0 hα1).kernel a x =
      (1 - α) * S₀.kernel a x + α * S₁.kernel a x)

#check (kernelAct_twoWaySource :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S₀ S₁ : CouplingSource Ω)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (f : Ω → ℝ) (x : Ω),
    kernelAct (twoWaySource S₀ S₁ α hα0 hα1) f x =
      (1 - α) * kernelAct S₀ f x + α * kernelAct S₁ f x)

#check (stationaryExpectation_kernelAct_twoWaySource_eq :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S₀ S₁ : CouplingSource Ω)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (π_prob : Ω → ℝ) (f : Ω → ℝ),
    stationaryExpectation π_prob (kernelAct (twoWaySource S₀ S₁ α hα0 hα1) f) =
      (1 - α) * stationaryExpectation π_prob (kernelAct S₀ f) +
        α * stationaryExpectation π_prob (kernelAct S₁ f))

#check (stationaryExpectation_kernelAct_twoWaySource :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S₀ S₁ : CouplingSource Ω)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (π₀ : StationaryLaw S₀) (π₁ : StationaryLaw S₁) (_hprob : π₀.prob = π₁.prob)
    (f : Ω → ℝ),
    stationaryExpectation π₀.prob (kernelAct (twoWaySource S₀ S₁ α hα0 hα1) f) =
      stationaryExpectation π₀.prob f)

#check (convex_sq_sub_identity :
  ∀ (α u v : ℝ),
    (1 - α) * u ^ 2 + α * v ^ 2 - ((1 - α) * u + α * v) ^ 2 =
      α * (1 - α) * (u - v) ^ 2)

#check (stationaryVariance_kernelAct_twoWaySource_diff_eq :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S₀ S₁ : CouplingSource Ω)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (π₀ : StationaryLaw S₀) (π₁ : StationaryLaw S₁) (_hprob : π₀.prob = π₁.prob)
    (f : Ω → ℝ),
    (1 - α) * stationaryVariance π₀.prob (kernelAct S₀ f) +
        α * stationaryVariance π₀.prob (kernelAct S₁ f) -
        stationaryVariance π₀.prob (kernelAct (twoWaySource S₀ S₁ α hα0 hα1) f) =
      α * (1 - α) * ∑ x : Ω, π₀.prob x * (kernelAct S₀ f x - kernelAct S₁ f x) ^ 2)

#check (stationaryVariance_kernelAct_twoWaySource_le :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S₀ S₁ : CouplingSource Ω)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (π₀ : StationaryLaw S₀) (π₁ : StationaryLaw S₁) (_hprob : π₀.prob = π₁.prob)
    (f : Ω → ℝ),
    stationaryVariance π₀.prob (kernelAct (twoWaySource S₀ S₁ α hα0 hα1) f) ≤
      (1 - α) * stationaryVariance π₀.prob (kernelAct S₀ f) +
        α * stationaryVariance π₀.prob (kernelAct S₁ f))

#check (stationaryVariance_kernelAct_twoWaySource_le_of_contraction :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S₀ S₁ : CouplingSource Ω)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (π₀ : StationaryLaw S₀) (π₁ : StationaryLaw S₁) (_hprob : π₀.prob = π₁.prob)
    {c₀ c₁ : ℝ} {f : Ω → ℝ},
    stationaryVariance π₀.prob (kernelAct S₀ f) ≤ c₀ * stationaryVariance π₀.prob f →
    stationaryVariance π₀.prob (kernelAct S₁ f) ≤ c₁ * stationaryVariance π₀.prob f →
    stationaryVariance π₀.prob (kernelAct (twoWaySource S₀ S₁ α hα0 hα1) f) ≤
      ((1 - α) * c₀ + α * c₁) * stationaryVariance π₀.prob f)

#check (poincare_inequality_twoWaySource :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S₀ S₁ : CouplingSource Ω)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (π_prob : Ω → ℝ) {γ₀ γ₁ : ℝ} {f : Ω → ℝ},
    γ₀ * stationaryVariance π_prob f ≤ dirichletForm S₀ π_prob f →
    γ₁ * stationaryVariance π_prob f ≤ dirichletForm S₁ π_prob f →
    ((1 - α) * γ₀ + α * γ₁) * stationaryVariance π_prob f ≤
      dirichletForm (twoWaySource S₀ S₁ α hα0 hα1) π_prob f)

#check (poincare_inequality_twoWaySource_left :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S₀ S₁ : CouplingSource Ω)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {π_prob : Ω → ℝ} (_hpos : ∀ x : Ω, 0 ≤ π_prob x)
    {γ₀ : ℝ} {f : Ω → ℝ},
    γ₀ * stationaryVariance π_prob f ≤ dirichletForm S₀ π_prob f →
    ((1 - α) * γ₀) * stationaryVariance π_prob f ≤
      dirichletForm (twoWaySource S₀ S₁ α hα0 hα1) π_prob f)

#check (poincare_inequality_twoWaySource_right :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S₀ S₁ : CouplingSource Ω)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {π_prob : Ω → ℝ} (_hpos : ∀ x : Ω, 0 ≤ π_prob x)
    {γ₁ : ℝ} {f : Ω → ℝ},
    γ₁ * stationaryVariance π_prob f ≤ dirichletForm S₁ π_prob f →
    (α * γ₁) * stationaryVariance π_prob f ≤
      dirichletForm (twoWaySource S₀ S₁ α hα0 hα1) π_prob f)

#check (poincare_inequality_refreshSource_via_twoWay :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (f : Ω → ℝ),
    α * stationaryVariance π.prob f ≤
      dirichletForm (refreshSource S π α hα0 hα1) π.prob f)

#check (poincare_inequality_refreshSource_of_poincare_via_twoWay :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {gap : ℝ},
    (∀ g : Ω → ℝ, gap * stationaryVariance π.prob g ≤ dirichletForm S π.prob g) →
    ∀ f : Ω → ℝ,
      ((1 - α) * gap + α) * stationaryVariance π.prob f ≤
        dirichletForm (refreshSource S π α hα0 hα1) π.prob f)

#check (poincare_inequality_lazySource_via_twoWay :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π_prob : Ω → ℝ) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {gap : ℝ},
    (∀ g : Ω → ℝ, gap * stationaryVariance π_prob g ≤ dirichletForm S π_prob g) →
    ∀ f : Ω → ℝ,
      (α * gap) * stationaryVariance π_prob f ≤
        dirichletForm (lazySource S α hα0 hα1) π_prob f)

#check (diagPart_weightedLift_twoWaySource :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S₀ S₁ : CouplingSource Ω)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (π₀ : StationaryLaw S₀) (π₁ : StationaryLaw S₁) (hprob : π₀.prob = π₁.prob)
    (A : Matrix Ω Ω ℂ),
    diagPart (weightedLift (twoWaySource S₀ S₁ α hα0 hα1)
        (twoWayLaw S₀ S₁ α hα0 hα1 π₀ π₁ hprob) A) =
      ((1 - α : ℝ) : ℂ) • diagPart (weightedLift S₀ π₀ A) +
        (α : ℂ) • diagPart (weightedLift S₁ π₁ A))

#check (offDiagPart_weightedLift_twoWaySource :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S₀ S₁ : CouplingSource Ω)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (π₀ : StationaryLaw S₀) (π₁ : StationaryLaw S₁) (hprob : π₀.prob = π₁.prob)
    (A : Matrix Ω Ω ℂ),
    offDiagPart (weightedLift (twoWaySource S₀ S₁ α hα0 hα1)
        (twoWayLaw S₀ S₁ α hα0 hα1 π₀ π₁ hprob) A) =
      ((1 - α : ℝ) : ℂ) • offDiagPart (weightedLift S₀ π₀ A) +
        (α : ℂ) • offDiagPart (weightedLift S₁ π₁ A))

#check (complex_convex_norm_le :
  ∀ {α : ℝ} (_hα0 : 0 ≤ α) (_hα1 : α ≤ 1) (z w : ℂ),
    ‖((1 - α : ℝ) : ℂ) * z + (α : ℂ) * w‖ ≤ (1 - α) * ‖z‖ + α * ‖w‖)

#check (complex_convex_norm_sq_le :
  ∀ {α : ℝ} (_hα0 : 0 ≤ α) (_hα1 : α ≤ 1) (z w : ℂ),
    ‖((1 - α : ℝ) : ℂ) * z + (α : ℂ) * w‖ ^ 2 ≤
      (1 - α) * ‖z‖ ^ 2 + α * ‖w‖ ^ 2)

#check (norm_offDiagPart_weightedLift_twoWaySource_apply_le :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S₀ S₁ : CouplingSource Ω)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (π₀ : StationaryLaw S₀) (π₁ : StationaryLaw S₁) (hprob : π₀.prob = π₁.prob)
    (A : Matrix Ω Ω ℂ) (x y : Ω),
    ‖(offDiagPart (weightedLift (twoWaySource S₀ S₁ α hα0 hα1)
        (twoWayLaw S₀ S₁ α hα0 hα1 π₀ π₁ hprob) A)) x y‖ ≤
      (1 - α) * ‖(offDiagPart (weightedLift S₀ π₀ A)) x y‖ +
        α * ‖(offDiagPart (weightedLift S₁ π₁ A)) x y‖)

#check (frobeniusNormSq :
  ∀ {Ω : Type*} [Fintype Ω], Matrix Ω Ω ℂ → ℝ)

#check (frobeniusNormSq_nonneg :
  ∀ {Ω : Type*} [Fintype Ω] (A : Matrix Ω Ω ℂ), 0 ≤ frobeniusNormSq A)

#check (frobeniusNormSq_eq_trace_conjTranspose_mul_re :
  ∀ {Ω : Type*} [Fintype Ω] (A : Matrix Ω Ω ℂ),
    frobeniusNormSq A = (Matrix.trace (A.conjTranspose * A)).re)

#check (frobeniusNormSq_eq_diagPart_add_offDiagPart :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (A : Matrix Ω Ω ℂ),
    frobeniusNormSq A =
      frobeniusNormSq (diagPart A) + frobeniusNormSq (offDiagPart A))

#check (frobeniusNormSq_offDiagPart_weightedLift_twoWaySource_le :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S₀ S₁ : CouplingSource Ω)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (π₀ : StationaryLaw S₀) (π₁ : StationaryLaw S₁) (hprob : π₀.prob = π₁.prob)
    (A : Matrix Ω Ω ℂ),
    frobeniusNormSq
        (offDiagPart (weightedLift (twoWaySource S₀ S₁ α hα0 hα1)
          (twoWayLaw S₀ S₁ α hα0 hα1 π₀ π₁ hprob) A)) ≤
      (1 - α) * frobeniusNormSq (offDiagPart (weightedLift S₀ π₀ A)) +
        α * frobeniusNormSq (offDiagPart (weightedLift S₁ π₁ A)))

#check (frobeniusNormSq_offDiagPart_weightedLift_twoWaySource_of_survival :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S₀ S₁ : CouplingSource Ω)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (π₀ : StationaryLaw S₀) (π₁ : StationaryLaw S₁) (hprob : π₀.prob = π₁.prob)
    {c₀ c₁ : ℝ} {A : Matrix Ω Ω ℂ},
    frobeniusNormSq (offDiagPart (weightedLift S₀ π₀ A)) ≤
      c₀ * frobeniusNormSq (offDiagPart A) →
    frobeniusNormSq (offDiagPart (weightedLift S₁ π₁ A)) ≤
      c₁ * frobeniusNormSq (offDiagPart A) →
    frobeniusNormSq
        (offDiagPart (weightedLift (twoWaySource S₀ S₁ α hα0 hα1)
          (twoWayLaw S₀ S₁ α hα0 hα1 π₀ π₁ hprob) A)) ≤
      ((1 - α) * c₀ + α * c₁) * frobeniusNormSq (offDiagPart A))

#check (general_twoWay_convex_poincare_and_coherence_synthesis :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S₀ S₁ : CouplingSource Ω)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (π₀ : StationaryLaw S₀) (π₁ : StationaryLaw S₁) (hprob : π₀.prob = π₁.prob)
    (f : Ω → ℝ) (A : Matrix Ω Ω ℂ),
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
         α * frobeniusNormSq (offDiagPart (weightedLift S₁ π₁ A))))

/-- Concrete `Fin 3` regression theorem on `twoWaySource (identitySource (Fin 3)) swapSource3`:
verifies exact 1-step variance reduction, `offDiagPart` convex linearity, and squared
Frobenius off-diagonal coherence convexity. -/
theorem twoWay_identity_swap3_example
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (f : Fin 3 → ℝ) (A : Matrix (Fin 3) (Fin 3) ℂ) :
    let π_id := identityLaw swapLaw3.prob swapLaw3.positive swapLaw3.normalized
    let S_α := twoWaySource (identitySource (Fin 3)) swapSource3 α hα0 hα1
    let π_α := twoWayLaw (identitySource (Fin 3)) swapSource3 α hα0 hα1 π_id swapLaw3 rfl
    (1 - α) * stationaryVariance swapLaw3.prob (kernelAct (identitySource (Fin 3)) f) +
        α * stationaryVariance swapLaw3.prob (kernelAct swapSource3 f) -
        stationaryVariance swapLaw3.prob (kernelAct S_α f) =
      α * (1 - α) *
        ∑ x : Fin 3, swapLaw3.prob x *
          (kernelAct (identitySource (Fin 3)) f x - kernelAct swapSource3 f x) ^ 2 ∧
    offDiagPart (weightedLift S_α π_α A) =
      ((1 - α : ℝ) : ℂ) • offDiagPart (weightedLift (identitySource (Fin 3)) π_id A) +
        (α : ℂ) • offDiagPart (weightedLift swapSource3 swapLaw3 A) ∧
    frobeniusNormSq (offDiagPart (weightedLift S_α π_α A)) ≤
      (1 - α) * frobeniusNormSq (offDiagPart (weightedLift (identitySource (Fin 3)) π_id A)) +
        α * frobeniusNormSq (offDiagPart (weightedLift swapSource3 swapLaw3 A)) :=
  let π_id := identityLaw swapLaw3.prob swapLaw3.positive swapLaw3.normalized
  ⟨stationaryVariance_kernelAct_twoWaySource_diff_eq
      (identitySource (Fin 3)) swapSource3 α hα0 hα1 π_id swapLaw3 rfl f,
   offDiagPart_weightedLift_twoWaySource
      (identitySource (Fin 3)) swapSource3 α hα0 hα1 π_id swapLaw3 rfl A,
   frobeniusNormSq_offDiagPart_weightedLift_twoWaySource_le
      (identitySource (Fin 3)) swapSource3 α hα0 hα1 π_id swapLaw3 rfl A⟩

/-- Concrete `Fin 3` regression theorem on `twoWaySource swapSource3 (coalescingSource ...)`:
verifies exact 1-step variance reduction, the Poincaré inequality via `twoWaySource`,
and squared Frobenius off-diagonal coherence convexity. -/
theorem twoWay_swap3_coalescing_example
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (f : Fin 3 → ℝ) (A : Matrix (Fin 3) (Fin 3) ℂ) :
    let S_coal := coalescingSource swapLaw3.prob swapLaw3.positive swapLaw3.normalized
    let π_coal := coalescingLaw swapLaw3.prob swapLaw3.positive swapLaw3.normalized
    let S_α := twoWaySource swapSource3 S_coal α hα0 hα1
    let π_α := twoWayLaw swapSource3 S_coal α hα0 hα1 swapLaw3 π_coal rfl
    (1 - α) * stationaryVariance swapLaw3.prob (kernelAct swapSource3 f) +
        α * stationaryVariance swapLaw3.prob (kernelAct S_coal f) -
        stationaryVariance swapLaw3.prob (kernelAct S_α f) =
      α * (1 - α) *
        ∑ x : Fin 3, swapLaw3.prob x *
          (kernelAct swapSource3 f x - kernelAct S_coal f x) ^ 2 ∧
    α * stationaryVariance swapLaw3.prob f ≤ dirichletForm S_α swapLaw3.prob f ∧
    frobeniusNormSq (offDiagPart (weightedLift S_α π_α A)) ≤
      (1 - α) * frobeniusNormSq (offDiagPart (weightedLift swapSource3 swapLaw3 A)) +
        α * frobeniusNormSq (offDiagPart (weightedLift S_coal π_coal A)) :=
  let S_coal := coalescingSource swapLaw3.prob swapLaw3.positive swapLaw3.normalized
  let π_coal := coalescingLaw swapLaw3.prob swapLaw3.positive swapLaw3.normalized
  ⟨stationaryVariance_kernelAct_twoWaySource_diff_eq
      swapSource3 S_coal α hα0 hα1 swapLaw3 π_coal rfl f,
   poincare_inequality_refreshSource_via_twoWay swapSource3 swapLaw3 α hα0 hα1 f,
   frobeniusNormSq_offDiagPart_weightedLift_twoWaySource_le
      swapSource3 S_coal α hα0 hα1 swapLaw3 π_coal rfl A⟩

#print axioms kernel_twoWaySource
#print axioms kernelAct_twoWaySource
#print axioms stationaryExpectation_kernelAct_twoWaySource_eq
#print axioms stationaryExpectation_kernelAct_twoWaySource
#print axioms convex_sq_sub_identity
#print axioms stationaryVariance_kernelAct_twoWaySource_diff_eq
#print axioms stationaryVariance_kernelAct_twoWaySource_le
#print axioms stationaryVariance_kernelAct_twoWaySource_le_of_contraction
#print axioms poincare_inequality_twoWaySource
#print axioms poincare_inequality_twoWaySource_left
#print axioms poincare_inequality_twoWaySource_right
#print axioms poincare_inequality_refreshSource_via_twoWay
#print axioms poincare_inequality_refreshSource_of_poincare_via_twoWay
#print axioms poincare_inequality_lazySource_via_twoWay
#print axioms diagPart_weightedLift_twoWaySource
#print axioms offDiagPart_weightedLift_twoWaySource
#print axioms complex_convex_norm_le
#print axioms complex_convex_norm_sq_le
#print axioms norm_offDiagPart_weightedLift_twoWaySource_apply_le
#print axioms frobeniusNormSq
#print axioms frobeniusNormSq_nonneg
#print axioms frobeniusNormSq_eq_trace_conjTranspose_mul_re
#print axioms frobeniusNormSq_eq_diagPart_add_offDiagPart
#print axioms frobeniusNormSq_offDiagPart_weightedLift_twoWaySource_le
#print axioms frobeniusNormSq_offDiagPart_weightedLift_twoWaySource_of_survival
#print axioms general_twoWay_convex_poincare_and_coherence_synthesis
#print axioms twoWay_identity_swap3_example
#print axioms twoWay_swap3_coalescing_example

end QuantumAlgorithmResearchTests.CouplingCPConvexMixturePoincareRegression
