import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralReversibleRayleighQuotientAndSpectralGap
set_option backward.isDefEq.respectTransparency false
/-! # Regression tests for stationary weighted Hilbert inner product, reversible self-adjointness, polarized Dirichlet form, and Rayleigh quotient spectral-gap calculus -/

namespace QuantumAlgorithmResearchTests.CouplingCPRayleighQuotientSpectralGapRegression

set_option autoImplicit false
set_option warningAsError true


open QuantumAlgorithmResearch.CouplingCPCharacterization
open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralReversibleRayleighQuotientAndSpectralGap
open Matrix
open scoped BigOperators ComplexOrder

#check (stationaryInner :
  ∀ {Ω : Type*} [Fintype Ω], (Ω → ℝ) → (Ω → ℝ) → (Ω → ℝ) → ℝ)

#check (stationaryInner_comm :
  ∀ {Ω : Type*} [Fintype Ω] (π_prob : Ω → ℝ) (f g : Ω → ℝ),
    stationaryInner π_prob f g = stationaryInner π_prob g f)

#check (stationaryInner_self_nonneg :
  ∀ {Ω : Type*} [Fintype Ω] {π_prob : Ω → ℝ},
    (∀ x : Ω, 0 ≤ π_prob x) → ∀ f : Ω → ℝ, 0 ≤ stationaryInner π_prob f f)

#check (stationaryInner_add_left :
  ∀ {Ω : Type*} [Fintype Ω] (π_prob : Ω → ℝ) (f₁ f₂ g : Ω → ℝ),
    stationaryInner π_prob (fun x => f₁ x + f₂ x) g =
      stationaryInner π_prob f₁ g + stationaryInner π_prob f₂ g)

#check (stationaryInner_add_right :
  ∀ {Ω : Type*} [Fintype Ω] (π_prob : Ω → ℝ) (f g₁ g₂ : Ω → ℝ),
    stationaryInner π_prob f (fun x => g₁ x + g₂ x) =
      stationaryInner π_prob f g₁ + stationaryInner π_prob f g₂)

#check (stationaryInner_smul_left :
  ∀ {Ω : Type*} [Fintype Ω] (π_prob : Ω → ℝ) (c : ℝ) (f g : Ω → ℝ),
    stationaryInner π_prob (fun x => c * f x) g =
      c * stationaryInner π_prob f g)

#check (stationaryInner_smul_right :
  ∀ {Ω : Type*} [Fintype Ω] (π_prob : Ω → ℝ) (c : ℝ) (f g : Ω → ℝ),
    stationaryInner π_prob f (fun x => c * g x) =
      c * stationaryInner π_prob f g)

#check (stationaryInner_sub_left :
  ∀ {Ω : Type*} [Fintype Ω] (π_prob : Ω → ℝ) (f₁ f₂ g : Ω → ℝ),
    stationaryInner π_prob (fun x => f₁ x - f₂ x) g =
      stationaryInner π_prob f₁ g - stationaryInner π_prob f₂ g)

#check (stationaryInner_sub_right :
  ∀ {Ω : Type*} [Fintype Ω] (π_prob : Ω → ℝ) (f g₁ g₂ : Ω → ℝ),
    stationaryInner π_prob f (fun x => g₁ x - g₂ x) =
      stationaryInner π_prob f g₁ - stationaryInner π_prob f g₂)

#check (stationaryInner_const_left :
  ∀ {Ω : Type*} [Fintype Ω] (π_prob : Ω → ℝ) (c : ℝ) (g : Ω → ℝ),
    stationaryInner π_prob (fun _ => c) g = c * stationaryExpectation π_prob g)

#check (stationaryInner_const_right :
  ∀ {Ω : Type*} [Fintype Ω] (π_prob : Ω → ℝ) (f : Ω → ℝ) (c : ℝ),
    stationaryInner π_prob f (fun _ => c) = c * stationaryExpectation π_prob f)

#check (stationaryVariance_eq_stationaryInner_centered :
  ∀ {Ω : Type*} [Fintype Ω] (π_prob : Ω → ℝ) (f : Ω → ℝ),
    stationaryVariance π_prob f =
      stationaryInner π_prob
        (fun x => f x - stationaryExpectation π_prob f)
        (fun x => f x - stationaryExpectation π_prob f))

#check (stationaryVariance_eq_stationaryInner_sub_sq :
  ∀ {Ω : Type*} [Fintype Ω] {π_prob : Ω → ℝ},
    ∑ x : Ω, π_prob x = 1 → ∀ f : Ω → ℝ,
    stationaryVariance π_prob f =
      stationaryInner π_prob f f - (stationaryExpectation π_prob f) ^ 2)

#check (stationaryInner_kernelAct_selfAdjoint :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π_prob : Ω → ℝ),
    S.DetailedBalanced π_prob → ∀ f g : Ω → ℝ,
    stationaryInner π_prob f (kernelAct S g) =
      stationaryInner π_prob (kernelAct S f) g)

#check (stationaryInner_iterKernelAct_selfAdjoint :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π_prob : Ω → ℝ),
    S.DetailedBalanced π_prob → ∀ (t : ℕ) (f g : Ω → ℝ),
    stationaryInner π_prob f (iterKernelAct S t g) =
      stationaryInner π_prob (iterKernelAct S t f) g)

#check (iterKernelAct_add_steps :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (s t : ℕ) (f : Ω → ℝ) (x : Ω),
    iterKernelAct S (s + t) f x = iterKernelAct S s (iterKernelAct S t f) x)

#check (stationaryInner_iterKernelAct_self_eq_two_mul :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π_prob : Ω → ℝ),
    S.DetailedBalanced π_prob → ∀ (t : ℕ) (f : Ω → ℝ),
    stationaryInner π_prob (iterKernelAct S t f) (iterKernelAct S t f) =
      stationaryInner π_prob f (iterKernelAct S (2 * t) f))

#check (stationaryInner_cesaroKernelAct_selfAdjoint :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π_prob : Ω → ℝ),
    S.DetailedBalanced π_prob → ∀ (t : ℕ) (f g : Ω → ℝ),
    stationaryInner π_prob f (cesaroKernelAct S t g) =
      stationaryInner π_prob (cesaroKernelAct S t f) g)

#check (dirichletBilinear :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω],
    CouplingSource Ω → (Ω → ℝ) → (Ω → ℝ) → (Ω → ℝ) → ℝ)

#check (dirichletBilinear_comm :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π_prob : Ω → ℝ) (f g : Ω → ℝ),
    dirichletBilinear S π_prob f g = dirichletBilinear S π_prob g f)

#check (dirichletBilinear_self_eq_dirichletForm :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π_prob : Ω → ℝ) (f : Ω → ℝ),
    dirichletBilinear S π_prob f f = dirichletForm S π_prob f)

#check (dirichletForm_eq_stationaryInner_sub_kernelAct :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (f : Ω → ℝ),
    dirichletForm S π.prob f =
      stationaryInner π.prob f f - stationaryInner π.prob f (kernelAct S f))

#check (dirichletForm_eq_stationaryInner_sub_kernelAct_right :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (f : Ω → ℝ),
    dirichletForm S π.prob f =
      stationaryInner π.prob f (fun x => f x - kernelAct S f x))

#check (dirichletBilinear_eq_stationaryInner_sub_kernelAct :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π_prob : Ω → ℝ),
    S.DetailedBalanced π_prob → ∀ f g : Ω → ℝ,
    dirichletBilinear S π_prob f g =
      stationaryInner π_prob f g - stationaryInner π_prob f (kernelAct S g))

#check (dirichletBilinear_eq_stationaryInner_sub_kernelAct_right :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π_prob : Ω → ℝ),
    S.DetailedBalanced π_prob → ∀ f g : Ω → ℝ,
    dirichletBilinear S π_prob f g =
      stationaryInner π_prob f (fun x => g x - kernelAct S g x))

#check (dirichletForm_shift_const :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π_prob : Ω → ℝ) (f : Ω → ℝ) (c : ℝ),
    dirichletForm S π_prob (fun x => f x - c) = dirichletForm S π_prob f)

#check (dirichletForm_eq_stationaryVariance_sub_cov :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (f : Ω → ℝ),
    dirichletForm S π.prob f =
      stationaryVariance π.prob f -
        (stationaryInner π.prob f (kernelAct S f) - (stationaryExpectation π.prob f) ^ 2))

#check (poincare_iff_rayleigh_upper_bound :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (γ : ℝ) (f : Ω → ℝ),
    γ * stationaryVariance π.prob f ≤ dirichletForm S π.prob f ↔
      stationaryInner π.prob f (kernelAct S f) - (stationaryExpectation π.prob f) ^ 2 ≤
        (1 - γ) * stationaryVariance π.prob f)

#check (stationaryInner_kernelAct_coalescingSource :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (π_prob : Ω → ℝ) (hpos : ∀ x : Ω, 0 < π_prob x) (hsum : ∑ x : Ω, π_prob x = 1)
    (f g : Ω → ℝ),
    stationaryInner π_prob f (kernelAct (coalescingSource π_prob hpos hsum) g) =
      stationaryExpectation π_prob f * stationaryExpectation π_prob g)

#check (stationaryInner_kernelAct_twoWaySource :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S₀ S₁ : CouplingSource Ω)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (π_prob : Ω → ℝ) (f g : Ω → ℝ),
    stationaryInner π_prob f (kernelAct (twoWaySource S₀ S₁ α hα0 hα1) g) =
      (1 - α) * stationaryInner π_prob f (kernelAct S₀ g) +
        α * stationaryInner π_prob f (kernelAct S₁ g))

#check (general_reversible_rayleigh_quotient_and_spectral_gap_synthesis :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (γ : ℝ) (t : ℕ) (f g : Ω → ℝ),
    (stationaryVariance π.prob f =
       stationaryInner π.prob
         (fun x => f x - stationaryExpectation π.prob f)
         (fun x => f x - stationaryExpectation π.prob f) ∧
     stationaryVariance π.prob f =
       stationaryInner π.prob f f - (stationaryExpectation π.prob f) ^ 2) ∧
    (S.DetailedBalanced π.prob →
      stationaryInner π.prob f (kernelAct S g) = stationaryInner π.prob (kernelAct S f) g ∧
      stationaryInner π.prob f (iterKernelAct S t g) =
        stationaryInner π.prob (iterKernelAct S t f) g ∧
      stationaryInner π.prob (iterKernelAct S t f) (iterKernelAct S t f) =
        stationaryInner π.prob f (iterKernelAct S (2 * t) f) ∧
      stationaryInner π.prob f (cesaroKernelAct S t g) =
        stationaryInner π.prob (cesaroKernelAct S t f) g ∧
      dirichletBilinear S π.prob f g =
        stationaryInner π.prob f g - stationaryInner π.prob f (kernelAct S g)) ∧
    (dirichletBilinear S π.prob f f = dirichletForm S π.prob f ∧
     dirichletForm S π.prob f =
       stationaryInner π.prob f f - stationaryInner π.prob f (kernelAct S f) ∧
     dirichletForm S π.prob f =
       stationaryInner π.prob f (fun x => f x - kernelAct S f x) ∧
     (γ * stationaryVariance π.prob f ≤ dirichletForm S π.prob f ↔
       stationaryInner π.prob f (kernelAct S f) - (stationaryExpectation π.prob f) ^ 2 ≤
         (1 - γ) * stationaryVariance π.prob f)))

/-- Concrete `Fin 3` regression theorem on `swapSource3` and `swapLaw3` exercising
reversible self-adjointness of `kernelAct`/`iterKernelAct`/`cesaroKernelAct`, the
$2t$-step norm identity, and the polarized Dirichlet bilinear operator formula. -/
theorem rayleigh_swap3_example
    (t : ℕ) (f g : Fin 3 → ℝ) :
    stationaryInner swapLaw3.prob f (kernelAct swapSource3 g) =
      stationaryInner swapLaw3.prob (kernelAct swapSource3 f) g ∧
    stationaryInner swapLaw3.prob (iterKernelAct swapSource3 t f) (iterKernelAct swapSource3 t f) =
      stationaryInner swapLaw3.prob f (iterKernelAct swapSource3 (2 * t) f) ∧
    stationaryInner swapLaw3.prob f (cesaroKernelAct swapSource3 t g) =
      stationaryInner swapLaw3.prob (cesaroKernelAct swapSource3 t f) g ∧
    dirichletBilinear swapSource3 swapLaw3.prob f g =
      stationaryInner swapLaw3.prob f g -
        stationaryInner swapLaw3.prob f (kernelAct swapSource3 g) :=
  ⟨stationaryInner_kernelAct_selfAdjoint swapSource3 swapLaw3.prob detailedBalanced_swapSource3 f g,
   stationaryInner_iterKernelAct_self_eq_two_mul swapSource3 swapLaw3.prob
     detailedBalanced_swapSource3 t f,
   stationaryInner_cesaroKernelAct_selfAdjoint swapSource3 swapLaw3.prob
     detailedBalanced_swapSource3 t f g,
   dirichletBilinear_eq_stationaryInner_sub_kernelAct swapSource3 swapLaw3.prob
     detailedBalanced_swapSource3 f g⟩

/-- Concrete `Fin 3` regression theorem on `refreshSource swapSource3 swapLaw3`:
deduces the Rayleigh covariance bound `≤ (1 - α) * stationaryVariance` directly from
`poincare_iff_rayleigh_upper_bound` and `poincare_inequality_refreshSource`. -/
theorem rayleigh_refresh_swap3_example
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (f : Fin 3 → ℝ) :
    let S_ref := refreshSource swapSource3 swapLaw3 α hα0 hα1
    stationaryInner swapLaw3.prob f (kernelAct S_ref f) -
        (stationaryExpectation swapLaw3.prob f) ^ 2 ≤
      (1 - α) * stationaryVariance swapLaw3.prob f :=
  (poincare_iff_rayleigh_upper_bound
    (refreshSource swapSource3 swapLaw3 α hα0 hα1)
    (refreshLaw swapSource3 swapLaw3 α hα0 hα1) α f).mp
    (poincare_inequality_refreshSource swapSource3 swapLaw3 α hα0 hα1 f)

#print axioms stationaryInner
#print axioms stationaryInner_comm
#print axioms stationaryInner_self_nonneg
#print axioms stationaryInner_add_left
#print axioms stationaryInner_add_right
#print axioms stationaryInner_smul_left
#print axioms stationaryInner_smul_right
#print axioms stationaryInner_sub_left
#print axioms stationaryInner_sub_right
#print axioms stationaryInner_const_left
#print axioms stationaryInner_const_right
#print axioms stationaryVariance_eq_stationaryInner_centered
#print axioms stationaryVariance_eq_stationaryInner_sub_sq
#print axioms stationaryInner_kernelAct_selfAdjoint
#print axioms stationaryInner_iterKernelAct_selfAdjoint
#print axioms iterKernelAct_add_steps
#print axioms stationaryInner_iterKernelAct_self_eq_two_mul
#print axioms stationaryInner_cesaroKernelAct_selfAdjoint
#print axioms dirichletBilinear
#print axioms dirichletBilinear_comm
#print axioms dirichletBilinear_self_eq_dirichletForm
#print axioms dirichletForm_eq_stationaryInner_sub_kernelAct
#print axioms dirichletForm_eq_stationaryInner_sub_kernelAct_right
#print axioms dirichletBilinear_eq_stationaryInner_sub_kernelAct
#print axioms dirichletBilinear_eq_stationaryInner_sub_kernelAct_right
#print axioms dirichletForm_shift_const
#print axioms dirichletForm_eq_stationaryVariance_sub_cov
#print axioms poincare_iff_rayleigh_upper_bound
#print axioms stationaryInner_kernelAct_coalescingSource
#print axioms stationaryInner_kernelAct_twoWaySource
#print axioms general_reversible_rayleigh_quotient_and_spectral_gap_synthesis
#print axioms rayleigh_swap3_example
#print axioms rayleigh_refresh_swap3_example

end QuantumAlgorithmResearchTests.CouplingCPRayleighQuotientSpectralGapRegression
