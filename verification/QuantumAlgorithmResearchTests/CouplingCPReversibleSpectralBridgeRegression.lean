import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralReversibleSpectralAndLazyRefreshBridge
import Qatlib.Foundations.PureStateMath.MixedState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdaptiveCP.BranchTrace

/-! # Regression tests for two-parameter lazy-refresh couplings, simultaneous aperiodicity and Doeblin minorization, sharpened Poincaré inequalities, and Cesàro phase contraction -/

namespace QuantumAlgorithmResearchTests.CouplingCPReversibleSpectralBridgeRegression

set_option autoImplicit false
set_option warningAsError true


open QuantumAlgorithmResearch.CouplingCPCharacterization
open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralReversibleSpectralAndLazyRefreshBridge
open Matrix
open scoped BigOperators ComplexOrder

#check (lazyRefreshSource :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : RandomMappingSource Ω),
    StationaryLaw S → (α_lazy α_ref : ℝ) →
    0 ≤ α_lazy → α_lazy ≤ 1 → 0 ≤ α_ref → α_ref ≤ 1 → RandomMappingSource Ω)

#check (lazyRefreshLaw :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : RandomMappingSource Ω)
    (π : StationaryLaw S) (α_lazy α_ref : ℝ)
    (hl0 : 0 ≤ α_lazy) (hl1 : α_lazy ≤ 1) (hr0 : 0 ≤ α_ref) (hr1 : α_ref ≤ 1),
    StationaryLaw (lazyRefreshSource S π α_lazy α_ref hl0 hl1 hr0 hr1))

#check (lazyRefreshLaw_prob :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (α_lazy α_ref : ℝ)
    (hl0 : 0 ≤ α_lazy) (hl1 : α_lazy ≤ 1) (hr0 : 0 ≤ α_ref) (hr1 : α_ref ≤ 1),
    (lazyRefreshLaw S π α_lazy α_ref hl0 hl1 hr0 hr1).prob = π.prob)

#check (lazyRefreshLaw_sourceTarget :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (α_lazy α_ref : ℝ)
    (hl0 : 0 ≤ α_lazy) (hl1 : α_lazy ≤ 1) (hr0 : 0 ≤ α_ref) (hr1 : α_ref ≤ 1),
    sourceTarget (lazyRefreshLaw S π α_lazy α_ref hl0 hl1 hr0 hr1) = sourceTarget π)

#check (lazyRefreshLaw_diagonalTarget :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (α_lazy α_ref : ℝ)
    (hl0 : 0 ≤ α_lazy) (hl1 : α_lazy ≤ 1) (hr0 : 0 ≤ α_ref) (hr1 : α_ref ≤ 1),
    diagonalTarget (lazyRefreshLaw S π α_lazy α_ref hl0 hl1 hr0 hr1) = diagonalTarget π)

#check (lazyRefreshLaw_stationaryProjector :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (α_lazy α_ref : ℝ)
    (hl0 : 0 ≤ α_lazy) (hl1 : α_lazy ≤ 1) (hr0 : 0 ≤ α_ref) (hr1 : α_ref ≤ 1)
    (A : Matrix Ω Ω ℂ),
    stationaryProjector (lazyRefreshLaw S π α_lazy α_ref hl0 hl1 hr0 hr1) A =
      stationaryProjector π A)

#check (lazyRefreshSource_kernel :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (α_lazy α_ref : ℝ)
    (hl0 : 0 ≤ α_lazy) (hl1 : α_lazy ≤ 1) (hr0 : 0 ≤ α_ref) (hr1 : α_ref ≤ 1)
    (a x : Ω),
    (lazyRefreshSource S π α_lazy α_ref hl0 hl1 hr0 hr1).kernel a x =
      (1 - α_ref) * (α_lazy * (if a = x then 1 else 0) + (1 - α_lazy) * S.kernel a x) +
        α_ref * π.prob a)

#check (lazyRefreshSource_diag_ge :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (α_lazy α_ref : ℝ)
    (hl0 : 0 ≤ α_lazy) (hl1 : α_lazy ≤ 1) (hr0 : 0 ≤ α_ref) (hr1 : α_ref ≤ 1)
    (x : Ω),
    (1 - α_ref) * α_lazy + α_ref * π.prob x ≤
      (lazyRefreshSource S π α_lazy α_ref hl0 hl1 hr0 hr1).kernel x x)

#check (completelyPositive_lazyRefreshSource :
  ∀ {n : ℕ} (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (α_lazy α_ref : ℝ) (hl0 : 0 ≤ α_lazy) (hl1 : α_lazy ≤ 1)
    (hr0 : 0 ≤ α_ref) (hr1 : α_ref ≤ 1),
    CompletelyPositive (weightedMap S π) →
    CompletelyPositive
      (weightedMap (lazyRefreshSource S π α_lazy α_ref hl0 hl1 hr0 hr1)
        (lazyRefreshLaw S π α_lazy α_ref hl0 hl1 hr0 hr1)))

#check (detailedBalanced_lazyRefreshSource :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (α_lazy α_ref : ℝ)
    (hl0 : 0 ≤ α_lazy) (hl1 : α_lazy ≤ 1) (hr0 : 0 ≤ α_ref) (hr1 : α_ref ≤ 1),
    S.DetailedBalanced π.prob →
    (lazyRefreshSource S π α_lazy α_ref hl0 hl1 hr0 hr1).DetailedBalanced π.prob)

#check (weightedLift_lazyRefreshSource :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (α_lazy α_ref : ℝ)
    (hl0 : 0 ≤ α_lazy) (hl1 : α_lazy ≤ 1) (hr0 : 0 ≤ α_ref) (hr1 : α_ref ≤ 1)
    (A : Matrix Ω Ω ℂ),
    weightedLift (lazyRefreshSource S π α_lazy α_ref hl0 hl1 hr0 hr1)
        (lazyRefreshLaw S π α_lazy α_ref hl0 hl1 hr0 hr1) A =
      ((1 - α_ref : ℝ) : ℂ) • ((α_lazy : ℂ) • A) +
        ((1 - α_ref : ℝ) : ℂ) • (((1 - α_lazy : ℝ) : ℂ) • weightedLift S π A) +
        (α_ref : ℂ) • stationaryProjector π A)

#check (dirichletForm_lazyRefreshSource :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (α_lazy α_ref : ℝ)
    (hl0 : 0 ≤ α_lazy) (hl1 : α_lazy ≤ 1) (hr0 : 0 ≤ α_ref) (hr1 : α_ref ≤ 1)
    (f : Ω → ℝ),
    dirichletForm (lazyRefreshSource S π α_lazy α_ref hl0 hl1 hr0 hr1) π.prob f =
      (1 - α_ref) * (1 - α_lazy) * dirichletForm S π.prob f +
        α_ref * stationaryVariance π.prob f)

#check (poincare_inequality_lazyRefreshSource :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (α_lazy α_ref : ℝ)
    (hl0 : 0 ≤ α_lazy) (hl1 : α_lazy ≤ 1) (hr0 : 0 ≤ α_ref) (hr1 : α_ref ≤ 1)
    (f : Ω → ℝ),
    α_ref * stationaryVariance π.prob f ≤
      dirichletForm (lazyRefreshSource S π α_lazy α_ref hl0 hl1 hr0 hr1) π.prob f)

#check (poincare_inequality_lazyRefreshSource_sharpened :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (α_lazy α_ref : ℝ)
    (hl0 : 0 ≤ α_lazy) (hl1 : α_lazy ≤ 1) (hr0 : 0 ≤ α_ref) (hr1 : α_ref ≤ 1)
    {γ : ℝ},
    (∀ g : Ω → ℝ, γ * stationaryVariance π.prob g ≤ dirichletForm S π.prob g) →
    ∀ f : Ω → ℝ,
      ((1 - α_ref) * (1 - α_lazy) * γ + α_ref) * stationaryVariance π.prob f ≤
        dirichletForm (lazyRefreshSource S π α_lazy α_ref hl0 hl1 hr0 hr1) π.prob f)

#check (stationaryVariance_iterKernelAct_lazyRefreshSource_le :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (α_lazy α_ref : ℝ)
    (hl0 : 0 ≤ α_lazy) (hl1 : α_lazy ≤ 1) (hr0 : 0 ≤ α_ref) (hr1 : α_ref ≤ 1)
    (t : ℕ) (f : Ω → ℝ),
    stationaryVariance π.prob
        (iterKernelAct (lazyRefreshSource S π α_lazy α_ref hl0 hl1 hr0 hr1) t f) ≤
      (1 - α_ref) ^ (2 * t) * stationaryVariance π.prob f)

#check (survival_one_lazyRefreshSource_le :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (α_lazy α_ref : ℝ)
    (hl0 : 0 ≤ α_lazy) (hl1 : α_lazy ≤ 1) (hr0 : 0 ≤ α_ref) (hr1 : α_ref ≤ 1)
    (x y : Ω),
    SourcePair.survival (lazyRefreshSource S π α_lazy α_ref hl0 hl1 hr0 hr1) 1 x y ≤
      1 - α_ref)

#check (survival_lazyRefreshSource_le_pow :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (α_lazy α_ref : ℝ)
    (hl0 : 0 ≤ α_lazy) (hl1 : α_lazy ≤ 1) (hr0 : 0 ≤ α_ref) (hr1 : α_ref ≤ 1)
    (t : ℕ) (x y : Ω),
    SourcePair.survival (lazyRefreshSource S π α_lazy α_ref hl0 hl1 hr0 hr1) t x y ≤
      if x = y then 0 else (1 - α_ref) ^ t)

#check (lazyRefreshSource_quantitative_step_complexity :
  ∀ {n : ℕ} (S : CouplingSource (Fin n)) (π : StationaryLaw S),
    CompletelyPositive (weightedMap S π) →
    ∀ (α_lazy α_ref : ℝ) (hl0 : 0 ≤ α_lazy) (hl1 : α_lazy ≤ 1)
      (hr0 : 0 ≤ α_ref) (hr1 : α_ref ≤ 1)
      {C_dom : ℝ} {N_ε B_c : ℕ},
      (1 : ℝ) ≤ (N_ε : ℝ) * α_ref →
      0 ≤ C_dom → C_dom ≤ (2 : ℝ) ^ B_c →
      (∀ x : Fin n, 1 ≤ C_dom * π.prob x) →
      let S_lr := lazyRefreshSource S π α_lazy α_ref hl0 hl1 hr0 hr1
      let π_lr := lazyRefreshLaw S π α_lazy α_ref hl0 hl1 hr0 hr1
      CompletelyPositive (weightedMap S_lr π_lr) ∧
      (∀ x y : Fin n, x ≠ y → SourcePair.survival S_lr 1 x y ≤ 1 - α_ref) ∧
      (∀ (K : ℕ) (A : Operator n), A.PosSemidef → Matrix.trace A = 1 →
        Matrix.traceNorm
            (((weightedLift S_lr π_lr)^[quantitativeMixingSteps N_ε B_c K]) A -
              sourceTarget π) / 2 ≤
          (1 / 2 : ℝ) ^ K ∧
        Matrix.traceNorm
            (((weightedLift S_lr π_lr)^[quantitativeMixingSteps N_ε B_c (K + 1)]) A -
              sourceTarget π) / 2 ≤
          (1 / 2 : ℝ) ^ (K + 1)))

#check (weightedLift_lazySource_of_fixed :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {M : Matrix Ω Ω ℂ},
    weightedLift S π M = M →
    weightedLift (lazySource S α hα0 hα1) (lazyLaw S α hα0 hα1 π) M = M)

#check (weightedLift_lazyRefreshSource_phaseDeviation :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (α_lazy α_ref : ℝ)
    (hl0 : 0 ≤ α_lazy) (hl1 : α_lazy ≤ 1) (hr0 : 0 ≤ α_ref) (hr1 : α_ref ≤ 1)
    {z : Ω → ℂ},
    UnitPhases z →
    weightedLift S π (phaseProjector π z) = phaseProjector π z →
    weightedLift (lazyRefreshSource S π α_lazy α_ref hl0 hl1 hr0 hr1)
        (lazyRefreshLaw S π α_lazy α_ref hl0 hl1 hr0 hr1)
        (phaseProjector π z - sourceTarget π) =
      ((1 - α_ref : ℝ) : ℂ) • (phaseProjector π z - sourceTarget π))

#check (iterated_weightedLift_lazyRefreshSource_phaseDeviation :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (α_lazy α_ref : ℝ)
    (hl0 : 0 ≤ α_lazy) (hl1 : α_lazy ≤ 1) (hr0 : 0 ≤ α_ref) (hr1 : α_ref ≤ 1)
    {z : Ω → ℂ},
    UnitPhases z →
    weightedLift S π (phaseProjector π z) = phaseProjector π z →
    ∀ m : ℕ,
      ((weightedLift (lazyRefreshSource S π α_lazy α_ref hl0 hl1 hr0 hr1)
          (lazyRefreshLaw S π α_lazy α_ref hl0 hl1 hr0 hr1))^[m])
          (phaseProjector π z) - sourceTarget π =
        (((1 - α_ref) ^ m : ℝ) : ℂ) • (phaseProjector π z - sourceTarget π))

#check (lazyRefreshSource_phase_iterate_frobenius_sq_re_of_sum_zero :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (α_lazy α_ref : ℝ)
    (hl0 : 0 ≤ α_lazy) (hl1 : α_lazy ≤ 1) (hr0 : 0 ≤ α_ref) (hr1 : α_ref ≤ 1)
    {z : Ω → ℂ},
    UnitPhases z →
    ∑ x : Ω, (π.prob x : ℂ) * z x = 0 →
    weightedLift S π (phaseProjector π z) = phaseProjector π z →
    ∀ m : ℕ,
      let S_lr := lazyRefreshSource S π α_lazy α_ref hl0 hl1 hr0 hr1
      let π_lr := lazyRefreshLaw S π α_lazy α_ref hl0 hl1 hr0 hr1
      (Matrix.trace
        ((((weightedLift S_lr π_lr)^[m]) (phaseProjector π z) - sourceTarget π_lr).conjTranspose *
          (((weightedLift S_lr π_lr)^[m]) (phaseProjector π z) - sourceTarget π_lr))).re =
        2 * (1 - α_ref) ^ (2 * m))

#check (cesaroLift_lazyRefreshSource_phaseDeviation :
  ∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (S : CouplingSource Ω)
    (π : StationaryLaw S) (α_lazy α_ref : ℝ)
    (hl0 : 0 ≤ α_lazy) (hl1 : α_lazy ≤ 1) (hr0 : 0 ≤ α_ref) (hr1 : α_ref ≤ 1)
    {z : Ω → ℂ},
    UnitPhases z →
    weightedLift S π (phaseProjector π z) = phaseProjector π z →
    ∀ t : ℕ,
      cesaroLift (lazyRefreshSource S π α_lazy α_ref hl0 hl1 hr0 hr1)
          (lazyRefreshLaw S π α_lazy α_ref hl0 hl1 hr0 hr1) t
          (phaseProjector π z - sourceTarget π) =
        ((((t + 1 : ℝ)⁻¹ * ∑ s ∈ Finset.range (t + 1), (1 - α_ref) ^ s : ℝ)) : ℂ) •
          (phaseProjector π z - sourceTarget π))

#check (general_reversible_lazyRefresh_master_synthesis :
  ∀ {n : ℕ} (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (α_lazy α_ref : ℝ) (hl0 : 0 ≤ α_lazy) (hl1 : α_lazy ≤ 1)
    (hr0 : 0 ≤ α_ref) (hr1 : α_ref ≤ 1),
    let S_lr := lazyRefreshSource S π α_lazy α_ref hl0 hl1 hr0 hr1
    let π_lr := lazyRefreshLaw S π α_lazy α_ref hl0 hl1 hr0 hr1
    (π_lr.prob = π.prob ∧
     ∀ x : Fin n, (1 - α_ref) * α_lazy + α_ref * π.prob x ≤ S_lr.kernel x x) ∧
    (S.DetailedBalanced π.prob → S_lr.DetailedBalanced π.prob) ∧
    (∀ A : Matrix (Fin n) (Fin n) ℂ,
      weightedLift S_lr π_lr A =
        ((1 - α_ref : ℝ) : ℂ) • ((α_lazy : ℂ) • A) +
          ((1 - α_ref : ℝ) : ℂ) • (((1 - α_lazy : ℝ) : ℂ) • weightedLift S π A) +
          (α_ref : ℂ) • stationaryProjector π A) ∧
    (∀ f : Fin n → ℝ,
      dirichletForm S_lr π.prob f =
        (1 - α_ref) * (1 - α_lazy) * dirichletForm S π.prob f +
          α_ref * stationaryVariance π.prob f ∧
      α_ref * stationaryVariance π.prob f ≤ dirichletForm S_lr π.prob f) ∧
    (∀ {γ : ℝ},
      (∀ g : Fin n → ℝ, γ * stationaryVariance π.prob g ≤ dirichletForm S π.prob g) →
      ∀ f : Fin n → ℝ,
        ((1 - α_ref) * (1 - α_lazy) * γ + α_ref) * stationaryVariance π.prob f ≤
          dirichletForm S_lr π.prob f) ∧
    (∀ (t : ℕ) (f : Fin n → ℝ),
      stationaryVariance π.prob (iterKernelAct S_lr t f) ≤
        (1 - α_ref) ^ (2 * t) * stationaryVariance π.prob f) ∧
    (∀ (z : Fin n → ℂ), UnitPhases z →
      weightedLift S π (phaseProjector π z) = phaseProjector π z →
      ∀ t : ℕ,
        cesaroLift S_lr π_lr t (phaseProjector π z - sourceTarget π) =
          ((((t + 1 : ℝ)⁻¹ * ∑ s ∈ Finset.range (t + 1), (1 - α_ref) ^ s : ℝ)) : ℂ) •
            (phaseProjector π z - sourceTarget π)) ∧
    (∀ (_hCP : CompletelyPositive (weightedMap S π))
       {C_dom : ℝ} {N_ε B_c : ℕ}
       (_hN : (1 : ℝ) ≤ (N_ε : ℝ) * α_ref)
       (_hC0 : 0 ≤ C_dom) (_hCB : C_dom ≤ (2 : ℝ) ^ B_c)
       (_hmass : ∀ x : Fin n, 1 ≤ C_dom * π.prob x) (K : ℕ),
       CompletelyPositive (weightedMap S_lr π_lr) ∧
       ∀ A : Operator n, A.PosSemidef → Matrix.trace A = 1 →
         Matrix.traceNorm
             (((weightedLift S_lr π_lr)^[quantitativeMixingSteps N_ε B_c K]) A -
               sourceTarget π) / 2 ≤
           (1 / 2 : ℝ) ^ K))

/-- Concrete `Fin 3` regression example on `swapSource3` and `swapLaw3` exercising
the simultaneous diagonal aperiodicity/minorization bound, detailed balance preservation,
Dirichlet-variance decomposition, and $L^2(\pi)$ variance contraction of `lazyRefreshSource`. -/
theorem lazyRefreshSource_swap3_example
    (α_lazy α_ref : ℝ) (hl0 : 0 ≤ α_lazy) (hl1 : α_lazy ≤ 1)
    (hr0 : 0 ≤ α_ref) (hr1 : α_ref ≤ 1) (t : ℕ) (f : Fin 3 → ℝ) (x : Fin 3) :
    let S_lr := lazyRefreshSource swapSource3 swapLaw3 α_lazy α_ref hl0 hl1 hr0 hr1
    (1 - α_ref) * α_lazy + α_ref * swapLaw3.prob x ≤ S_lr.kernel x x ∧
    S_lr.DetailedBalanced swapLaw3.prob ∧
    dirichletForm S_lr swapLaw3.prob f =
      (1 - α_ref) * (1 - α_lazy) * dirichletForm swapSource3 swapLaw3.prob f +
        α_ref * stationaryVariance swapLaw3.prob f ∧
    stationaryVariance swapLaw3.prob (iterKernelAct S_lr t f) ≤
      (1 - α_ref) ^ (2 * t) * stationaryVariance swapLaw3.prob f :=
  ⟨lazyRefreshSource_diag_ge swapSource3 swapLaw3 α_lazy α_ref hl0 hl1 hr0 hr1 x,
   detailedBalanced_lazyRefreshSource swapSource3 swapLaw3 α_lazy α_ref hl0 hl1 hr0 hr1
     detailedBalanced_swapSource3,
   dirichletForm_lazyRefreshSource swapSource3 swapLaw3 α_lazy α_ref hl0 hl1 hr0 hr1 f,
   stationaryVariance_iterKernelAct_lazyRefreshSource_le swapSource3 swapLaw3
     α_lazy α_ref hl0 hl1 hr0 hr1 t f⟩

#print axioms lazyRefreshSource
#print axioms lazyRefreshLaw
#print axioms lazyRefreshLaw_prob
#print axioms lazyRefreshLaw_sourceTarget
#print axioms lazyRefreshLaw_diagonalTarget
#print axioms lazyRefreshLaw_stationaryProjector
#print axioms lazyRefreshSource_kernel
#print axioms lazyRefreshSource_diag_ge
#print axioms completelyPositive_lazyRefreshSource
#print axioms detailedBalanced_lazyRefreshSource
#print axioms weightedLift_lazyRefreshSource
#print axioms dirichletForm_lazyRefreshSource
#print axioms poincare_inequality_lazyRefreshSource
#print axioms poincare_inequality_lazyRefreshSource_sharpened
#print axioms stationaryVariance_iterKernelAct_lazyRefreshSource_le
#print axioms survival_one_lazyRefreshSource_le
#print axioms survival_lazyRefreshSource_le_pow
#print axioms lazyRefreshSource_quantitative_step_complexity
#print axioms weightedLift_lazySource_of_fixed
#print axioms weightedLift_lazyRefreshSource_phaseDeviation
#print axioms iterated_weightedLift_lazyRefreshSource_phaseDeviation
#print axioms lazyRefreshSource_phase_iterate_frobenius_sq_re
#print axioms lazyRefreshSource_phase_iterate_frobenius_sq_re_of_sum_zero
#print axioms cesaroLift_lazyRefreshSource_phaseDeviation
#print axioms general_reversible_lazyRefresh_master_synthesis
#print axioms lazyRefreshSource_swap3_example

end QuantumAlgorithmResearchTests.CouplingCPReversibleSpectralBridgeRegression
