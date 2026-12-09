import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralReversibleEvenPowerPositivityAndDirichlet
set_option backward.isDefEq.respectTransparency false
/-! # Regression tests for reversible even-power positivity, $t$-step iterated Dirichlet energy, monotone energy relaxation, and Cesàro Dirichlet energy -/

namespace QuantumAlgorithmResearchTests.CouplingCPEvenPowerPositivityDirichletRegression

set_option autoImplicit false
set_option warningAsError true


open QuantumAlgorithmResearch.CouplingCPCharacterization
open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralReversibleEvenPowerPositivityAndDirichlet
open Matrix
open scoped BigOperators ComplexOrder

#check (stationaryInner_iterKernelAct_two_mul_nonneg :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    {π_prob : Ω → ℝ},
    (∀ x : Ω, 0 ≤ π_prob x) → S.DetailedBalanced π_prob →
    ∀ (t : ℕ) (f : Ω → ℝ),
    0 ≤ stationaryInner π_prob f (iterKernelAct S (2 * t) f))

#check (stationaryVariance_iterKernelAct_eq_stationaryInner_two_mul :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S),
    S.DetailedBalanced π.prob → ∀ (t : ℕ) (f : Ω → ℝ),
    stationaryVariance π.prob (iterKernelAct S t f) =
      stationaryInner π.prob f (iterKernelAct S (2 * t) f) -
        (stationaryExpectation π.prob f) ^ 2)

#check (sq_stationaryExpectation_le_stationaryInner_iterKernelAct_two_mul :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S),
    S.DetailedBalanced π.prob → ∀ (t : ℕ) (f : Ω → ℝ),
    (stationaryExpectation π.prob f) ^ 2 ≤
      stationaryInner π.prob f (iterKernelAct S (2 * t) f))

#check (stationaryInner_iterKernelAct_two_mul_le_self :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S),
    S.DetailedBalanced π.prob → ∀ (t : ℕ) (f : Ω → ℝ),
    stationaryInner π.prob f (iterKernelAct S (2 * t) f) ≤
      stationaryInner π.prob f f)

#check (stationaryInner_iterKernelAct_two_mul_anti :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S),
    S.DetailedBalanced π.prob → ∀ {s t : ℕ}, s ≤ t → ∀ (f : Ω → ℝ),
    stationaryInner π.prob f (iterKernelAct S (2 * t) f) ≤
      stationaryInner π.prob f (iterKernelAct S (2 * s) f))

#check (iterKernelAct_sub :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (s : ℕ) (f g : Ω → ℝ) (x : Ω),
    iterKernelAct S s (fun y => f y - g y) x =
      iterKernelAct S s f x - iterKernelAct S s g x)

#check (iterDirichletEnergy :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω],
    CouplingSource Ω → (Ω → ℝ) → ℕ → (Ω → ℝ) → ℝ)

#check (iterDirichletEnergy_zero :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π_prob : Ω → ℝ) (f : Ω → ℝ),
    iterDirichletEnergy S π_prob 0 f = 0)

#check (iterDirichletEnergy_one :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (f : Ω → ℝ),
    iterDirichletEnergy S π.prob 1 f = dirichletForm S π.prob f)

#check (iterDirichletEnergy_eq_stationaryInner_sub_right :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π_prob : Ω → ℝ) (t : ℕ) (f : Ω → ℝ),
    iterDirichletEnergy S π_prob t f =
      stationaryInner π_prob f (fun x => f x - iterKernelAct S t f x))

#check (iterDirichletEnergy_shift_const :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (t : ℕ) (f : Ω → ℝ) (c : ℝ),
    iterDirichletEnergy S π.prob t (fun x => f x - c) =
      iterDirichletEnergy S π.prob t f)

#check (iterDirichletEnergy_eq_stationaryVariance_sub_cov :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (t : ℕ) (f : Ω → ℝ),
    iterDirichletEnergy S π.prob t f =
      stationaryVariance π.prob f -
        (stationaryInner π.prob f (iterKernelAct S t f) -
          (stationaryExpectation π.prob f) ^ 2))

#check (iterDirichletEnergy_two_mul_eq_variance_diff :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S),
    S.DetailedBalanced π.prob → ∀ (t : ℕ) (f : Ω → ℝ),
    iterDirichletEnergy S π.prob (2 * t) f =
      stationaryVariance π.prob f -
        stationaryVariance π.prob (iterKernelAct S t f))

#check (iterDirichletEnergy_two_mul_nonneg :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S),
    S.DetailedBalanced π.prob → ∀ (t : ℕ) (f : Ω → ℝ),
    0 ≤ iterDirichletEnergy S π.prob (2 * t) f)

#check (iterDirichletEnergy_two_mul_le_stationaryVariance :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S),
    S.DetailedBalanced π.prob → ∀ (t : ℕ) (f : Ω → ℝ),
    iterDirichletEnergy S π.prob (2 * t) f ≤ stationaryVariance π.prob f)

#check (iterDirichletEnergy_two_mul_mono :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S),
    S.DetailedBalanced π.prob → ∀ {s t : ℕ}, s ≤ t → ∀ (f : Ω → ℝ),
    iterDirichletEnergy S π.prob (2 * s) f ≤
      iterDirichletEnergy S π.prob (2 * t) f)

#check (iterDirichletEnergy_two_mul_refreshSource_ge :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1),
    S.DetailedBalanced π.prob → ∀ (t : ℕ) (f : Ω → ℝ),
    (1 - (1 - α) ^ (2 * t)) * stationaryVariance π.prob f ≤
      iterDirichletEnergy (refreshSource S π α hα0 hα1) π.prob (2 * t) f)

#check (iterDirichletEnergy_two_mul_lazyRefreshSource_ge :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (α_lazy α_ref : ℝ)
    (hl0 : 0 ≤ α_lazy) (hl1 : α_lazy ≤ 1)
    (hr0 : 0 ≤ α_ref) (hr1 : α_ref ≤ 1),
    S.DetailedBalanced π.prob → ∀ (t : ℕ) (f : Ω → ℝ),
    (1 - (1 - α_ref) ^ (2 * t)) * stationaryVariance π.prob f ≤
      iterDirichletEnergy
        (lazyRefreshSource S π α_lazy α_ref hl0 hl1 hr0 hr1) π.prob (2 * t) f)

#check (cesaroDirichletEnergy :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω],
    CouplingSource Ω → (Ω → ℝ) → ℕ → (Ω → ℝ) → ℝ)

#check (cesaroDirichletEnergy_zero :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π_prob : Ω → ℝ) (f : Ω → ℝ),
    cesaroDirichletEnergy S π_prob 0 f = 0)

#check (cesaroDirichletEnergy_eq_stationaryInner_sub_right :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π_prob : Ω → ℝ) (t : ℕ) (f : Ω → ℝ),
    cesaroDirichletEnergy S π_prob t f =
      stationaryInner π_prob f (fun x => f x - cesaroKernelAct S t f x))

#check (cesaroDirichletEnergy_eq_cesaro_iterDirichletEnergy :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π_prob : Ω → ℝ) (t : ℕ) (f : Ω → ℝ),
    cesaroDirichletEnergy S π_prob t f =
      (t + 1 : ℝ)⁻¹ * ∑ s ∈ Finset.range (t + 1), iterDirichletEnergy S π_prob s f)

#check (cesaroDirichletEnergy_shift_const :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (t : ℕ) (f : Ω → ℝ) (c : ℝ),
    cesaroDirichletEnergy S π.prob t (fun x => f x - c) =
      cesaroDirichletEnergy S π.prob t f)

#check (general_reversible_even_power_positivity_and_dirichlet_synthesis :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S),
    S.DetailedBalanced π.prob → ∀ {s t : ℕ}, s ≤ t → ∀ (f : Ω → ℝ),
    0 ≤ stationaryInner π.prob f (iterKernelAct S (2 * t) f) ∧
      stationaryInner π.prob f (iterKernelAct S (2 * t) f) ≤ stationaryInner π.prob f f ∧
      stationaryInner π.prob f (iterKernelAct S (2 * t) f) ≤
        stationaryInner π.prob f (iterKernelAct S (2 * s) f) ∧
      iterDirichletEnergy S π.prob (2 * t) f =
        stationaryVariance π.prob f - stationaryVariance π.prob (iterKernelAct S t f) ∧
      0 ≤ iterDirichletEnergy S π.prob (2 * t) f ∧
      iterDirichletEnergy S π.prob (2 * t) f ≤ stationaryVariance π.prob f ∧
      iterDirichletEnergy S π.prob (2 * s) f ≤ iterDirichletEnergy S π.prob (2 * t) f ∧
      cesaroDirichletEnergy S π.prob t f =
        (t + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (t + 1), iterDirichletEnergy S π.prob k f)

/-- Concrete `Fin 3` regression theorem on `swapSource3` and `swapLaw3` exercising
even-power positivity, $2t$-step iterated Dirichlet energy variance-drop identity,
monotonicity, and Cesàro Dirichlet energy decomposition. -/
theorem even_power_swap3_example
    {s t : ℕ} (hst : s ≤ t) (f : Fin 3 → ℝ) :
    0 ≤ stationaryInner swapLaw3.prob f (iterKernelAct swapSource3 (2 * t) f) ∧
      stationaryInner swapLaw3.prob f (iterKernelAct swapSource3 (2 * t) f) ≤
        stationaryInner swapLaw3.prob f f ∧
      stationaryInner swapLaw3.prob f (iterKernelAct swapSource3 (2 * t) f) ≤
        stationaryInner swapLaw3.prob f (iterKernelAct swapSource3 (2 * s) f) ∧
      iterDirichletEnergy swapSource3 swapLaw3.prob (2 * t) f =
        stationaryVariance swapLaw3.prob f -
          stationaryVariance swapLaw3.prob (iterKernelAct swapSource3 t f) ∧
      0 ≤ iterDirichletEnergy swapSource3 swapLaw3.prob (2 * t) f ∧
      iterDirichletEnergy swapSource3 swapLaw3.prob (2 * t) f ≤
        stationaryVariance swapLaw3.prob f ∧
      iterDirichletEnergy swapSource3 swapLaw3.prob (2 * s) f ≤
        iterDirichletEnergy swapSource3 swapLaw3.prob (2 * t) f ∧
      cesaroDirichletEnergy swapSource3 swapLaw3.prob t f =
        (t + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (t + 1),
          iterDirichletEnergy swapSource3 swapLaw3.prob k f :=
  general_reversible_even_power_positivity_and_dirichlet_synthesis
    swapSource3 swapLaw3 detailedBalanced_swapSource3 hst f

/-- Concrete `Fin 3` regression theorem on `refreshSource swapSource3 swapLaw3`:
deduces the quantitative geometric lower bound on $2t$-step iterated Dirichlet energy. -/
theorem even_power_refresh_swap3_example
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (t : ℕ) (f : Fin 3 → ℝ) :
    (1 - (1 - α) ^ (2 * t)) * stationaryVariance swapLaw3.prob f ≤
      iterDirichletEnergy (refreshSource swapSource3 swapLaw3 α hα0 hα1)
        swapLaw3.prob (2 * t) f :=
  iterDirichletEnergy_two_mul_refreshSource_ge
    swapSource3 swapLaw3 α hα0 hα1 detailedBalanced_swapSource3 t f

#print axioms stationaryInner_iterKernelAct_two_mul_nonneg
#print axioms stationaryVariance_iterKernelAct_eq_stationaryInner_two_mul
#print axioms sq_stationaryExpectation_le_stationaryInner_iterKernelAct_two_mul
#print axioms stationaryInner_iterKernelAct_two_mul_le_self
#print axioms stationaryInner_iterKernelAct_two_mul_anti
#print axioms iterKernelAct_sub
#print axioms iterDirichletEnergy
#print axioms iterDirichletEnergy_zero
#print axioms iterDirichletEnergy_one
#print axioms iterDirichletEnergy_eq_stationaryInner_sub_right
#print axioms iterDirichletEnergy_shift_const
#print axioms iterDirichletEnergy_eq_stationaryVariance_sub_cov
#print axioms iterDirichletEnergy_two_mul_eq_variance_diff
#print axioms iterDirichletEnergy_two_mul_nonneg
#print axioms iterDirichletEnergy_two_mul_le_stationaryVariance
#print axioms iterDirichletEnergy_two_mul_mono
#print axioms iterDirichletEnergy_two_mul_refreshSource_ge
#print axioms iterDirichletEnergy_two_mul_lazyRefreshSource_ge
#print axioms cesaroDirichletEnergy
#print axioms cesaroDirichletEnergy_zero
#print axioms cesaroDirichletEnergy_eq_stationaryInner_sub_right
#print axioms cesaroDirichletEnergy_eq_cesaro_iterDirichletEnergy
#print axioms cesaroDirichletEnergy_shift_const
#print axioms general_reversible_even_power_positivity_and_dirichlet_synthesis
#print axioms even_power_swap3_example
#print axioms even_power_refresh_swap3_example

end QuantumAlgorithmResearchTests.CouplingCPEvenPowerPositivityDirichletRegression
