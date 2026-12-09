import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralSpectralContractionAndVarianceBridge
import Qatlib.Foundations.PureStateMath.MixedState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdaptiveCP.BranchTrace

/-! # Regression tests for spectral contraction, $L^2(\pi)$ variance decay, Poincaré inequalities, and observable bridges -/

namespace QuantumAlgorithmResearchTests.CouplingCPSpectralContractionAndVarianceRegression

set_option autoImplicit false
set_option warningAsError true


open QuantumAlgorithmResearch.CouplingCPCharacterization
open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralSpectralContractionAndVarianceBridge
open Matrix
open scoped BigOperators ComplexOrder

#check (stationaryExpectation :
  ∀ {Ω : Type*} [Fintype Ω], (Ω → ℝ) → (Ω → ℝ) → ℝ)

#check (stationaryVariance :
  ∀ {Ω : Type*} [Fintype Ω], (Ω → ℝ) → (Ω → ℝ) → ℝ)

#check (kernelAct :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω],
    CouplingSource Ω → (Ω → ℝ) → Ω → ℝ)

#check (iterKernelAct :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω],
    CouplingSource Ω → ℕ → (Ω → ℝ) → Ω → ℝ)

#check (stationaryExpectation_const :
  ∀ {Ω : Type*} [Fintype Ω] {π_prob : Ω → ℝ},
    ∑ x : Ω, π_prob x = 1 →
    ∀ c : ℝ, stationaryExpectation π_prob (fun _ => c) = c)

#check (stationaryExpectation_add :
  ∀ {Ω : Type*} [Fintype Ω] (π_prob : Ω → ℝ) (f g : Ω → ℝ),
    stationaryExpectation π_prob (fun x => f x + g x) =
      stationaryExpectation π_prob f + stationaryExpectation π_prob g)

#check (stationaryExpectation_smul :
  ∀ {Ω : Type*} [Fintype Ω] (π_prob : Ω → ℝ) (c : ℝ) (f : Ω → ℝ),
    stationaryExpectation π_prob (fun x => c * f x) =
      c * stationaryExpectation π_prob f)

#check (stationaryExpectation_sub :
  ∀ {Ω : Type*} [Fintype Ω] (π_prob : Ω → ℝ) (f g : Ω → ℝ),
    stationaryExpectation π_prob (fun x => f x - g x) =
      stationaryExpectation π_prob f - stationaryExpectation π_prob g)

#check (stationaryVariance_nonneg :
  ∀ {Ω : Type*} [Fintype Ω] {π_prob : Ω → ℝ},
    (∀ x : Ω, 0 ≤ π_prob x) →
    ∀ f : Ω → ℝ, 0 ≤ stationaryVariance π_prob f)

#check (stationaryVariance_const_eq_zero :
  ∀ {Ω : Type*} [Fintype Ω] {π_prob : Ω → ℝ},
    ∑ x : Ω, π_prob x = 1 →
    ∀ c : ℝ, stationaryVariance π_prob (fun _ => c) = 0)

#check (stationaryVariance_add_const :
  ∀ {Ω : Type*} [Fintype Ω] {π_prob : Ω → ℝ},
    ∑ x : Ω, π_prob x = 1 →
    ∀ (f : Ω → ℝ) (c : ℝ),
      stationaryVariance π_prob (fun x => f x + c) = stationaryVariance π_prob f)

#check (stationaryVariance_smul :
  ∀ {Ω : Type*} [Fintype Ω] (π_prob : Ω → ℝ) (c : ℝ) (f : Ω → ℝ),
    stationaryVariance π_prob (fun x => c * f x) = c ^ 2 * stationaryVariance π_prob f)

#check (stationaryVariance_eq_expectation_sq_sub_sq_expectation :
  ∀ {Ω : Type*} [Fintype Ω] {π_prob : Ω → ℝ},
    ∑ x : Ω, π_prob x = 1 →
    ∀ f : Ω → ℝ,
      stationaryVariance π_prob f =
        stationaryExpectation π_prob (fun x => (f x) ^ 2) -
          (stationaryExpectation π_prob f) ^ 2)

#check (kernelAct_const :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω) (c : ℝ) (x : Ω),
    kernelAct S (fun _ => c) x = c)

#check (iterKernelAct_zero :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω) (f : Ω → ℝ) (x : Ω),
    iterKernelAct S 0 f x = f x)

#check (iterKernelAct_one :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω) (f : Ω → ℝ) (x : Ω),
    iterKernelAct S 1 f x = kernelAct S f x)

#check (iterKernelAct_succ_apply :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (t : ℕ) (f : Ω → ℝ) (x : Ω),
    iterKernelAct S (t + 1) f x = kernelAct S (iterKernelAct S t f) x)

#check (stationaryExpectation_kernelAct :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (f : Ω → ℝ),
    stationaryExpectation π.prob (kernelAct S f) = stationaryExpectation π.prob f)

#check (stationaryExpectation_iterKernelAct :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (t : ℕ) (f : Ω → ℝ),
    stationaryExpectation π.prob (iterKernelAct S t f) = stationaryExpectation π.prob f)

#check (weightedLift_iter_diagonal_classical_observable :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (t : ℕ) (f : Ω → ℝ) (x : Ω),
    ((weightedLift S π)^[t]) (Matrix.diagonal (fun a => (π.prob a : ℂ) * (f a : ℂ))) x x =
      (π.prob x : ℂ) * (iterKernelAct S t f x : ℂ))

#check (kernelAct_sq_le_kernelAct_sq :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω) (g : Ω → ℝ) (x : Ω),
    (kernelAct S g x) ^ 2 ≤ kernelAct S (fun a => (g a) ^ 2) x)

#check (stationaryVariance_kernelAct_le :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (f : Ω → ℝ),
    stationaryVariance π.prob (kernelAct S f) ≤ stationaryVariance π.prob f)

#check (kernelAct_refreshSource :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (f : Ω → ℝ) (x : Ω),
    kernelAct (refreshSource S π α hα0 hα1) f x =
      (1 - α) * kernelAct S f x + α * stationaryExpectation π.prob f)

#check (stationaryVariance_kernelAct_refreshSource_eq :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (f : Ω → ℝ),
    stationaryVariance π.prob (kernelAct (refreshSource S π α hα0 hα1) f) =
      (1 - α) ^ 2 * stationaryVariance π.prob (kernelAct S f))

#check (stationaryVariance_kernelAct_refreshSource_le :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (f : Ω → ℝ),
    stationaryVariance π.prob (kernelAct (refreshSource S π α hα0 hα1) f) ≤
      (1 - α) ^ 2 * stationaryVariance π.prob f)

#check (stationaryVariance_iterKernelAct_refreshSource_le :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (t : ℕ) (f : Ω → ℝ),
    stationaryVariance π.prob (iterKernelAct (refreshSource S π α hα0 hα1) t f) ≤
      (1 - α) ^ (2 * t) * stationaryVariance π.prob f)

#check (dirichletForm_coalescingSource_eq_stationaryVariance :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (π_prob : Ω → ℝ)
    (hpos : ∀ x : Ω, 0 < π_prob x) (hnorm : ∑ x : Ω, π_prob x = 1) (f : Ω → ℝ),
    dirichletForm (coalescingSource π_prob hpos hnorm) π_prob f =
      stationaryVariance π_prob f)

#check (dirichletForm_independentSource_eq_stationaryVariance :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (π_prob : Ω → ℝ)
    (hpos : ∀ x : Ω, 0 < π_prob x) (hnorm : ∑ x : Ω, π_prob x = 1) (f : Ω → ℝ),
    dirichletForm (independentSource π_prob hpos hnorm) π_prob f =
      stationaryVariance π_prob f)

#check (dirichletForm_refreshSource :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (f : Ω → ℝ),
    dirichletForm (refreshSource S π α hα0 hα1) π.prob f =
      (1 - α) * dirichletForm S π.prob f + α * stationaryVariance π.prob f)

#check (poincare_inequality_refreshSource :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (f : Ω → ℝ),
    α * stationaryVariance π.prob f ≤
      dirichletForm (refreshSource S π α hα0 hα1) π.prob f)

#check (poincare_inequality_refreshSource_of_poincare :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {gap : ℝ},
    (∀ g : Ω → ℝ, gap * stationaryVariance π.prob g ≤ dirichletForm S π.prob g) →
    ∀ f : Ω → ℝ,
      ((1 - α) * gap + α) * stationaryVariance π.prob f ≤
        dirichletForm (refreshSource S π α hα0 hα1) π.prob f)

#check (poincare_inequality_lazySource :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π_prob : Ω → ℝ) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {gap : ℝ},
    (∀ g : Ω → ℝ, gap * stationaryVariance π_prob g ≤ dirichletForm S π_prob g) →
    ∀ f : Ω → ℝ,
      (α * gap) * stationaryVariance π_prob f ≤
        dirichletForm (lazySource S α hα0 hα1) π_prob f)

#check (weightedLift_coalescingSource_eq_trace_smul_sourceTarget :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (π_prob : Ω → ℝ)
    (hpos : ∀ x : Ω, 0 < π_prob x) (hsum : ∑ x : Ω, π_prob x = 1)
    (A : Matrix Ω Ω ℂ),
    weightedLift (coalescingSource π_prob hpos hsum) (coalescingLaw π_prob hpos hsum) A =
      (Matrix.trace A) • sourceTarget (coalescingLaw π_prob hpos hsum))

#check (weightedLift_coalescingSource_phaseProjector :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (π : Ω → ℝ)
    (hpos : ∀ x, 0 < π x) (hsum : ∑ x, π x = 1)
    (πLaw : StationaryLaw (coalescingSource π hpos hsum))
    {z : Ω → ℂ},
    UnitPhases z →
    weightedLift (coalescingSource π hpos hsum) πLaw (phaseProjector πLaw z) =
      sourceTarget πLaw)

#check (weightedLift_refreshSource :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (A : Matrix Ω Ω ℂ),
    weightedLift (refreshSource S π α hα0 hα1) (refreshLaw S π α hα0 hα1) A =
      ((1 - α : ℝ) : ℂ) • weightedLift S π A +
        (α : ℂ) • ((Matrix.trace A) • sourceTarget π))

#check (weightedLift_refreshSource_phaseDeviation :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {z : Ω → ℂ},
    UnitPhases z →
    weightedLift S π (phaseProjector π z) = phaseProjector π z →
    weightedLift (refreshSource S π α hα0 hα1) (refreshLaw S π α hα0 hα1)
        (phaseProjector π z - sourceTarget π) =
      ((1 - α : ℝ) : ℂ) • (phaseProjector π z - sourceTarget π))

#check (iterated_weightedLift_refreshSource_phaseDeviation :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {z : Ω → ℂ},
    UnitPhases z →
    weightedLift S π (phaseProjector π z) = phaseProjector π z →
    ∀ m : ℕ,
      ((weightedLift (refreshSource S π α hα0 hα1) (refreshLaw S π α hα0 hα1))^[m])
          (phaseProjector π z) - sourceTarget π =
        (((1 - α) ^ m : ℝ) : ℂ) • (phaseProjector π z - sourceTarget π))

#check (refreshSource_phase_iterate_frobenius_sq_re :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {z : Ω → ℂ},
    UnitPhases z →
    weightedLift S π (phaseProjector π z) = phaseProjector π z →
    ∀ m : ℕ,
      let S_ref := refreshSource S π α hα0 hα1
      let π_ref := refreshLaw S π α hα0 hα1
      (Matrix.trace
        ((((weightedLift S_ref π_ref)^[m]) (phaseProjector π z) - sourceTarget π_ref).conjTranspose *
          (((weightedLift S_ref π_ref)^[m]) (phaseProjector π z) - sourceTarget π_ref))).re =
        2 * (1 - Complex.normSq (∑ x : Ω, (π.prob x : ℂ) * z x)) * (1 - α) ^ (2 * m))

#check (refreshSource_phase_iterate_frobenius_sq_re_of_sum_zero :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {z : Ω → ℂ},
    UnitPhases z →
    ∑ x : Ω, (π.prob x : ℂ) * z x = 0 →
    weightedLift S π (phaseProjector π z) = phaseProjector π z →
    ∀ m : ℕ,
      let S_ref := refreshSource S π α hα0 hα1
      let π_ref := refreshLaw S π α hα0 hα1
      (Matrix.trace
        ((((weightedLift S_ref π_ref)^[m]) (phaseProjector π z) - sourceTarget π_ref).conjTranspose *
          (((weightedLift S_ref π_ref)^[m]) (phaseProjector π z) - sourceTarget π_ref))).re =
        2 * (1 - α) ^ (2 * m))

#check (general_spectral_contraction_and_variance_master_synthesis :
  ∀ {n : ℕ} (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1),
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
           (1 / 2 : ℝ) ^ K))

/-- Concrete `Fin 3` regression example on `swapSource3` and `swapLaw3` exercising
the Dirichlet-variance decomposition, unconditional Poincaré inequality,
$t$-step geometric $L^2(\pi)$ variance contraction, and quantum-to-classical
diagonal observable bridge under `refreshSource`. -/
theorem spectral_contraction_and_variance_swap3_example
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (t : ℕ) (f : Fin 3 → ℝ) (x : Fin 3) :
    let S_ref := refreshSource swapSource3 swapLaw3 α hα0 hα1
    let π_ref := refreshLaw swapSource3 swapLaw3 α hα0 hα1
    dirichletForm S_ref swapLaw3.prob f =
      (1 - α) * dirichletForm swapSource3 swapLaw3.prob f +
        α * stationaryVariance swapLaw3.prob f ∧
    α * stationaryVariance swapLaw3.prob f ≤ dirichletForm S_ref swapLaw3.prob f ∧
    stationaryVariance swapLaw3.prob (iterKernelAct S_ref t f) ≤
      (1 - α) ^ (2 * t) * stationaryVariance swapLaw3.prob f ∧
    ((weightedLift S_ref π_ref)^[t])
        (Matrix.diagonal (fun a => (swapLaw3.prob a : ℂ) * (f a : ℂ))) x x =
      (swapLaw3.prob x : ℂ) * (iterKernelAct S_ref t f x : ℂ) :=
  ⟨dirichletForm_refreshSource swapSource3 swapLaw3 α hα0 hα1 f,
    poincare_inequality_refreshSource swapSource3 swapLaw3 α hα0 hα1 f,
    stationaryVariance_iterKernelAct_refreshSource_le swapSource3 swapLaw3 α hα0 hα1 t f,
    weightedLift_iter_diagonal_classical_observable
      (refreshSource swapSource3 swapLaw3 α hα0 hα1)
      (refreshLaw swapSource3 swapLaw3 α hα0 hα1) t f x⟩

#print axioms stationaryExpectation
#print axioms stationaryVariance
#print axioms kernelAct
#print axioms iterKernelAct
#print axioms stationaryExpectation_const
#print axioms stationaryExpectation_add
#print axioms stationaryExpectation_smul
#print axioms stationaryExpectation_sub
#print axioms stationaryVariance_nonneg
#print axioms stationaryVariance_const_eq_zero
#print axioms stationaryVariance_add_const
#print axioms stationaryVariance_smul
#print axioms stationaryVariance_eq_expectation_sq_sub_sq_expectation
#print axioms kernelAct_const
#print axioms iterKernelAct_zero
#print axioms iterKernelAct_one
#print axioms iterKernelAct_succ_apply
#print axioms stationaryExpectation_kernelAct
#print axioms stationaryExpectation_iterKernelAct
#print axioms weightedLift_iter_diagonal_classical_observable
#print axioms kernelAct_sq_le_kernelAct_sq
#print axioms stationaryVariance_kernelAct_le
#print axioms kernelAct_refreshSource
#print axioms stationaryVariance_kernelAct_refreshSource_eq
#print axioms stationaryVariance_kernelAct_refreshSource_le
#print axioms stationaryVariance_iterKernelAct_refreshSource_le
#print axioms dirichletForm_coalescingSource_eq_stationaryVariance
#print axioms dirichletForm_independentSource_eq_stationaryVariance
#print axioms dirichletForm_refreshSource
#print axioms poincare_inequality_refreshSource
#print axioms poincare_inequality_refreshSource_of_poincare
#print axioms poincare_inequality_lazySource
#print axioms weightedLift_coalescingSource_eq_trace_smul_sourceTarget
#print axioms weightedLift_coalescingSource_phaseProjector
#print axioms weightedLift_refreshSource
#print axioms weightedLift_refreshSource_phaseDeviation
#print axioms iterated_weightedLift_refreshSource_phaseDeviation
#print axioms refreshSource_phase_iterate_frobenius_sq_re
#print axioms refreshSource_phase_iterate_frobenius_sq_re_of_sum_zero
#print axioms general_spectral_contraction_and_variance_master_synthesis
#print axioms spectral_contraction_and_variance_swap3_example

end QuantumAlgorithmResearchTests.CouplingCPSpectralContractionAndVarianceRegression
