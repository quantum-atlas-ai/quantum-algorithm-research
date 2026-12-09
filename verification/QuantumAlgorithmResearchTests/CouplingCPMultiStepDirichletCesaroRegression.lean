import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralMultiStepDirichletAndCesaroVarianceBridge
set_option backward.isDefEq.respectTransparency false
/-! # Regression tests for classical Cesàro time-average operator, multi-step variance monotonicity, and quantum–classical Cesàro intertwining bridge -/

namespace QuantumAlgorithmResearchTests.CouplingCPMultiStepDirichletCesaroRegression

set_option autoImplicit false
set_option warningAsError true


open QuantumAlgorithmResearch.CouplingCPCharacterization
open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralMultiStepDirichletAndCesaroVarianceBridge
open Matrix
open scoped BigOperators ComplexOrder

#check (iterKernelAct_kernelAct_eq_succ :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (s : ℕ) (f : Ω → ℝ) (x : Ω),
    iterKernelAct S s (kernelAct S f) x = iterKernelAct S (s + 1) f x)

#check (kernelAct_iterKernelAct_comm :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (s : ℕ) (f : Ω → ℝ) (x : Ω),
    kernelAct S (iterKernelAct S s f) x = iterKernelAct S s (kernelAct S f) x)

#check (cesaroKernelAct :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω],
    CouplingSource Ω → ℕ → (Ω → ℝ) → Ω → ℝ)

#check (cesaroKernelAct_zero :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (f : Ω → ℝ) (x : Ω),
    cesaroKernelAct S 0 f x = f x)

#check (iterKernelAct_add :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (s : ℕ) (f g : Ω → ℝ) (x : Ω),
    iterKernelAct S s (fun y => f y + g y) x =
      iterKernelAct S s f x + iterKernelAct S s g x)

#check (iterKernelAct_smul :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (s : ℕ) (c : ℝ) (f : Ω → ℝ) (x : Ω),
    iterKernelAct S s (fun y => c * f y) x = c * iterKernelAct S s f x)

#check (iterKernelAct_const :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (s : ℕ) (c : ℝ) (x : Ω),
    iterKernelAct S s (fun _ => c) x = c)

#check (cesaroKernelAct_add :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (t : ℕ) (f g : Ω → ℝ) (x : Ω),
    cesaroKernelAct S t (fun y => f y + g y) x =
      cesaroKernelAct S t f x + cesaroKernelAct S t g x)

#check (cesaroKernelAct_smul :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (t : ℕ) (c : ℝ) (f : Ω → ℝ) (x : Ω),
    cesaroKernelAct S t (fun y => c * f y) x = c * cesaroKernelAct S t f x)

#check (cesaroKernelAct_sub :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (t : ℕ) (f g : Ω → ℝ) (x : Ω),
    cesaroKernelAct S t (fun y => f y - g y) x =
      cesaroKernelAct S t f x - cesaroKernelAct S t g x)

#check (cesaroKernelAct_const :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (t : ℕ) (c : ℝ) (x : Ω),
    cesaroKernelAct S t (fun _ => c) x = c)

#check (stationaryExpectation_cesaroKernelAct :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (t : ℕ) (f : Ω → ℝ),
    stationaryExpectation π.prob (cesaroKernelAct S t f) =
      stationaryExpectation π.prob f)

#check (kernelAct_cesaroKernelAct :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (t : ℕ) (f : Ω → ℝ) (x : Ω),
    kernelAct S (cesaroKernelAct S t f) x = cesaroKernelAct S t (kernelAct S f) x)

#check (sum_range_iterKernelAct_sub_succ :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (t : ℕ) (f : Ω → ℝ) (x : Ω),
    (∑ s ∈ Finset.range (t + 1), iterKernelAct S s f x) -
        (∑ s ∈ Finset.range (t + 1), iterKernelAct S (s + 1) f x) =
      f x - iterKernelAct S (t + 1) f x)

#check (cesaroKernelAct_sub_cesaroKernelAct_kernelAct :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (t : ℕ) (f : Ω → ℝ) (x : Ω),
    cesaroKernelAct S t f x - cesaroKernelAct S t (kernelAct S f) x =
      (t + 1 : ℝ)⁻¹ * (f x - iterKernelAct S (t + 1) f x))

#check (cesaroKernelAct_sub_kernelAct_cesaroKernelAct :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (t : ℕ) (f : Ω → ℝ) (x : Ω),
    cesaroKernelAct S t f x - kernelAct S (cesaroKernelAct S t f) x =
      (t + 1 : ℝ)⁻¹ * (f x - iterKernelAct S (t + 1) f x))

#check (kernelAct_coalescingSource :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (π_prob : Ω → ℝ) (hpos : ∀ x : Ω, 0 < π_prob x) (hsum : ∑ x : Ω, π_prob x = 1)
    (f : Ω → ℝ) (x : Ω),
    kernelAct (coalescingSource π_prob hpos hsum) f x = stationaryExpectation π_prob f)

#check (iterKernelAct_succ_coalescingSource :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (π_prob : Ω → ℝ) (hpos : ∀ x : Ω, 0 < π_prob x) (hsum : ∑ x : Ω, π_prob x = 1)
    (s : ℕ) (f : Ω → ℝ) (x : Ω),
    iterKernelAct (coalescingSource π_prob hpos hsum) (s + 1) f x =
      stationaryExpectation π_prob f)

#check (cesaroKernelAct_coalescingSource :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (π_prob : Ω → ℝ) (hpos : ∀ x : Ω, 0 < π_prob x) (hsum : ∑ x : Ω, π_prob x = 1)
    (t : ℕ) (f : Ω → ℝ) (x : Ω),
    cesaroKernelAct (coalescingSource π_prob hpos hsum) t f x =
      (t + 1 : ℝ)⁻¹ * (f x + (t : ℝ) * stationaryExpectation π_prob f))

#check (cesaroLift_diagonal_classical_observable :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π₀ : StationaryLaw S) (t : ℕ) (f : Ω → ℝ) (a : Ω),
    cesaroLift S π₀ t (Matrix.diagonal (fun y => (π₀.prob y : ℂ) * (f y : ℂ))) a a =
      ((π₀.prob a * cesaroKernelAct S t f a : ℝ) : ℂ))

#check (diagPart_cesaroLift_diagonal_classical_observable :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π₀ : StationaryLaw S) (t : ℕ) (f : Ω → ℝ),
    diagPart (cesaroLift S π₀ t (Matrix.diagonal (fun y => (π₀.prob y : ℂ) * (f y : ℂ)))) =
      Matrix.diagonal (fun a => ((π₀.prob a * cesaroKernelAct S t f a : ℝ) : ℂ)))

#check (cesaroLift_diagonal_classical_observable_offDiag :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π₀ : StationaryLaw S) (t : ℕ) (f : Ω → ℝ) {a b : Ω},
    a ≠ b →
    diagPart (cesaroLift S π₀ t (Matrix.diagonal (fun y => (π₀.prob y : ℂ) * (f y : ℂ)))) a b = 0)

#check (stationaryVariance_iterKernelAct_succ_le :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π₀ : StationaryLaw S) (t : ℕ) (f : Ω → ℝ),
    stationaryVariance π₀.prob (iterKernelAct S (t + 1) f) ≤
      stationaryVariance π₀.prob (iterKernelAct S t f))

#check (stationaryVariance_iterKernelAct_mono :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π₀ : StationaryLaw S) {s t : ℕ},
    s ≤ t → ∀ f : Ω → ℝ,
    stationaryVariance π₀.prob (iterKernelAct S t f) ≤
      stationaryVariance π₀.prob (iterKernelAct S s f))

#check (stationaryVariance_iterKernelAct_le :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π₀ : StationaryLaw S) (t : ℕ) (f : Ω → ℝ),
    stationaryVariance π₀.prob (iterKernelAct S t f) ≤
      stationaryVariance π₀.prob f)

#check (cesaro_range_sq_le_sum_sq :
  ∀ (t : ℕ) (g : ℕ → ℝ),
    ((t + 1 : ℝ)⁻¹ * ∑ s ∈ Finset.range (t + 1), g s) ^ 2 ≤
      (t + 1 : ℝ)⁻¹ * ∑ s ∈ Finset.range (t + 1), (g s) ^ 2)

#check (stationaryVariance_cesaroKernelAct_le_sum :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π₀ : StationaryLaw S) (t : ℕ) (f : Ω → ℝ),
    stationaryVariance π₀.prob (cesaroKernelAct S t f) ≤
      (t + 1 : ℝ)⁻¹ *
        ∑ s ∈ Finset.range (t + 1), stationaryVariance π₀.prob (iterKernelAct S s f))

#check (stationaryVariance_cesaroKernelAct_le :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π₀ : StationaryLaw S) (t : ℕ) (f : Ω → ℝ),
    stationaryVariance π₀.prob (cesaroKernelAct S t f) ≤
      stationaryVariance π₀.prob f)

#check (stationaryVariance_cesaroKernelAct_refreshSource_le :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π₀ : StationaryLaw S) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (t : ℕ) (f : Ω → ℝ),
    stationaryVariance π₀.prob
        (cesaroKernelAct (refreshSource S π₀ α hα0 hα1) t f) ≤
      ((t + 1 : ℝ)⁻¹ * ∑ s ∈ Finset.range (t + 1), (1 - α) ^ (2 * s)) *
        stationaryVariance π₀.prob f)

#check (stationaryVariance_cesaroKernelAct_lazyRefreshSource_le :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π₀ : StationaryLaw S) (α_lazy α_ref : ℝ)
    (hl0 : 0 ≤ α_lazy) (hl1 : α_lazy ≤ 1) (hr0 : 0 ≤ α_ref) (hr1 : α_ref ≤ 1)
    (t : ℕ) (f : Ω → ℝ),
    stationaryVariance π₀.prob
        (cesaroKernelAct (lazyRefreshSource S π₀ α_lazy α_ref hl0 hl1 hr0 hr1) t f) ≤
      ((t + 1 : ℝ)⁻¹ * ∑ s ∈ Finset.range (t + 1), (1 - α_ref) ^ (2 * s)) *
        stationaryVariance π₀.prob f)

#check (general_multiStep_cesaro_variance_and_intertwining_synthesis :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π₀ : StationaryLaw S) (α_lazy α_ref : ℝ)
    (hl0 : 0 ≤ α_lazy) (hl1 : α_lazy ≤ 1) (hr0 : 0 ≤ α_ref) (hr1 : α_ref ≤ 1)
    (t : ℕ) (f : Ω → ℝ),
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
         stationaryVariance π₀.prob f))

/-- Concrete `Fin 3` regression theorem on `swapSource3` and `swapLaw3` exercising
classical Cesàro ergodic telescoping, quantum–classical diagonal Cesàro intertwining,
and Cesàro variance non-expansion. -/
theorem cesaro_swap3_intertwining_example
    (t : ℕ) (f : Fin 3 → ℝ) (a : Fin 3) :
    cesaroKernelAct swapSource3 t f a - kernelAct swapSource3 (cesaroKernelAct swapSource3 t f) a =
      (t + 1 : ℝ)⁻¹ * (f a - iterKernelAct swapSource3 (t + 1) f a) ∧
    cesaroLift swapSource3 swapLaw3 t
        (Matrix.diagonal (fun y : Fin 3 => (swapLaw3.prob y : ℂ) * (f y : ℂ))) a a =
      ((swapLaw3.prob a * cesaroKernelAct swapSource3 t f a : ℝ) : ℂ) ∧
    stationaryVariance swapLaw3.prob (cesaroKernelAct swapSource3 t f) ≤
      stationaryVariance swapLaw3.prob f :=
  ⟨cesaroKernelAct_sub_kernelAct_cesaroKernelAct swapSource3 t f a,
   cesaroLift_diagonal_classical_observable swapSource3 swapLaw3 t f a,
   stationaryVariance_cesaroKernelAct_le swapSource3 swapLaw3 t f⟩

/-- Concrete `Fin 3` regression theorem on `lazyRefreshSource swapSource3 swapLaw3`
exercising quantitative Cesàro variance contraction. -/
theorem cesaro_lazyRefresh_swap3_variance_example
    (α_lazy α_ref : ℝ) (hl0 : 0 ≤ α_lazy) (hl1 : α_lazy ≤ 1)
    (hr0 : 0 ≤ α_ref) (hr1 : α_ref ≤ 1) (t : ℕ) (f : Fin 3 → ℝ) :
    stationaryVariance swapLaw3.prob
        (cesaroKernelAct (lazyRefreshSource swapSource3 swapLaw3 α_lazy α_ref hl0 hl1 hr0 hr1) t f) ≤
      ((t + 1 : ℝ)⁻¹ * ∑ s ∈ Finset.range (t + 1), (1 - α_ref) ^ (2 * s)) *
        stationaryVariance swapLaw3.prob f :=
  stationaryVariance_cesaroKernelAct_lazyRefreshSource_le
    swapSource3 swapLaw3 α_lazy α_ref hl0 hl1 hr0 hr1 t f

#print axioms iterKernelAct_kernelAct_eq_succ
#print axioms kernelAct_iterKernelAct_comm
#print axioms cesaroKernelAct
#print axioms cesaroKernelAct_zero
#print axioms iterKernelAct_add
#print axioms iterKernelAct_smul
#print axioms iterKernelAct_const
#print axioms cesaroKernelAct_add
#print axioms cesaroKernelAct_smul
#print axioms cesaroKernelAct_sub
#print axioms cesaroKernelAct_const
#print axioms stationaryExpectation_cesaroKernelAct
#print axioms kernelAct_cesaroKernelAct
#print axioms sum_range_iterKernelAct_sub_succ
#print axioms cesaroKernelAct_sub_cesaroKernelAct_kernelAct
#print axioms cesaroKernelAct_sub_kernelAct_cesaroKernelAct
#print axioms kernelAct_coalescingSource
#print axioms iterKernelAct_succ_coalescingSource
#print axioms cesaroKernelAct_coalescingSource
#print axioms cesaroLift_diagonal_classical_observable
#print axioms diagPart_cesaroLift_diagonal_classical_observable
#print axioms cesaroLift_diagonal_classical_observable_offDiag
#print axioms stationaryVariance_iterKernelAct_succ_le
#print axioms stationaryVariance_iterKernelAct_mono
#print axioms stationaryVariance_iterKernelAct_le
#print axioms cesaro_range_sq_le_sum_sq
#print axioms stationaryVariance_cesaroKernelAct_le_sum
#print axioms stationaryVariance_cesaroKernelAct_le
#print axioms stationaryVariance_cesaroKernelAct_refreshSource_le
#print axioms stationaryVariance_cesaroKernelAct_lazyRefreshSource_le
#print axioms general_multiStep_cesaro_variance_and_intertwining_synthesis
#print axioms cesaro_swap3_intertwining_example
#print axioms cesaro_lazyRefresh_swap3_variance_example

end QuantumAlgorithmResearchTests.CouplingCPMultiStepDirichletCesaroRegression
