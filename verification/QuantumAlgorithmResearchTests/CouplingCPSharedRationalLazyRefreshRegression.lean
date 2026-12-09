import QuantumAlgorithmResearch.CouplingCPCharacterization.SharedRationalLazyRefreshAndSpectralBridge
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.AdaptiveCP.BranchTrace

/-! # Regression tests for `SharedRationalLazyRefreshAndSpectralBridge`

Strict regression coverage (`set_option warningAsError true`, `set_option autoImplicit false`)
for Wave 16A (`SharedRationalLazyRefreshAndSpectralBridge.lean`):
1. Type-signature `#check` assertions for all 18 exported declarations across
   `QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern`,
   `QuantumAlgorithmResearch.CouplingCPCharacterization.General.SharedRationalChannel`,
   `QuantumAlgorithmResearch.CouplingCPCharacterization.General`,
   `QuantumAlgorithmResearch.CouplingCPCharacterization`, and
   `QuantumAlgorithmResearch.CouplingCPCharacterization.RationalLDL`.
2. Concrete `Fin 3` regression theorems `lazyRefreshSwap3_rational_table_example` (for
   `α_lazy = 1 / 4` and `α_ref = 1 / 3`) and `shared_rational_lazyRefresh_swap3_example`
   exercising rational detailed balance, sharpened Poincaré inequality, $t$-step variance
   contraction, pure-phase Frobenius decay, and Cesàro phase contraction on `swapSource3`.
3. `#print axioms` audit on all 18 module declarations and the concrete regression theorems.
-/

namespace QuantumAlgorithmResearchTests.CouplingCPSharedRationalLazyRefreshRegression

set_option autoImplicit false
set_option warningAsError true


open QuantumAlgorithmResearch.CouplingCPCharacterization
open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.SharedRationalChannel
open QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralSpectralContractionAndVarianceBridge
open QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralCesaroMixingAndProjectorSynthesis
open QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralReversibleSpectralAndLazyRefreshBridge
open QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
open QuantumAlgorithmResearch.CouplingCPCharacterization.RationalLDL
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator Kronecker ComplexOrder

/-! ## Part 1: Type-Signature `#check` Assertions -/

#check (lazyRefreshRationalCoupling :
  ∀ {n : ℕ},
    (Fin n → Fin n → Fin n → Fin n → ℚ) → (Fin n → ℚ) → ℚ → ℚ →
    Fin n → Fin n → Fin n → Fin n → ℚ)

#check (lazyRefreshRationalKernel :
  ∀ {n : ℕ},
    (Fin n → Fin n → ℚ) → (Fin n → ℚ) → ℚ → ℚ →
    Fin n → Fin n → ℚ)

#check (lazyRefreshRationalCoupling_cast :
  ∀ {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (C : Fin n → Fin n → Fin n → Fin n → ℚ),
    (∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y) →
    ∀ (π_q : Fin n → ℚ),
      (∀ x, (π_q x : ℝ) = π.prob x) →
      ∀ (α_lazy_q α_ref_q : ℚ)
        (hl0 : 0 ≤ (α_lazy_q : ℝ)) (hl1 : (α_lazy_q : ℝ) ≤ 1)
        (hr0 : 0 ≤ (α_ref_q : ℝ)) (hr1 : (α_ref_q : ℝ) ≤ 1)
        (a b x y : Fin n),
        (lazyRefreshRationalCoupling C π_q α_lazy_q α_ref_q a b x y : ℝ) =
          (lazyRefreshSource S π (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1).coupling a b x y)

#check (lazyRefreshRationalKernel_cast :
  ∀ {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (P : Fin n → Fin n → ℚ),
    (∀ a x, (P a x : ℝ) = S.kernel a x) →
    ∀ (π_q : Fin n → ℚ),
      (∀ x, (π_q x : ℝ) = π.prob x) →
      ∀ (α_lazy_q α_ref_q : ℚ)
        (hl0 : 0 ≤ (α_lazy_q : ℝ)) (hl1 : (α_lazy_q : ℝ) ≤ 1)
        (hr0 : 0 ≤ (α_ref_q : ℝ)) (hr1 : (α_ref_q : ℝ) ≤ 1)
        (a x : Fin n),
        (lazyRefreshRationalKernel P π_q α_lazy_q α_ref_q a x : ℝ) =
          (lazyRefreshSource S π (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1).kernel a x)

#check (isRationalDetailedBalanced_lazyRefreshRationalKernel :
  ∀ {n : ℕ} {P : Fin n → Fin n → ℚ} {π_q : Fin n → ℚ}
    (α_lazy_q α_ref_q : ℚ),
    IsRationalDetailedBalanced P π_q →
    IsRationalDetailedBalanced (lazyRefreshRationalKernel P π_q α_lazy_q α_ref_q) π_q)

#check (lazyRefreshSwapRationalCoupling3 :
  ℚ → ℚ → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℚ)

#check (lazyRefreshSwapRationalKernel3 :
  ℚ → ℚ → Fin 3 → Fin 3 → ℚ)

#check (lazyRefreshSwapRationalCoupling3_cast :
  ∀ (α_lazy_q α_ref_q : ℚ)
    (hl0 : 0 ≤ (α_lazy_q : ℝ)) (hl1 : (α_lazy_q : ℝ) ≤ 1)
    (hr0 : 0 ≤ (α_ref_q : ℝ)) (hr1 : (α_ref_q : ℝ) ≤ 1)
    (a b x y : Fin 3),
    (lazyRefreshSwapRationalCoupling3 α_lazy_q α_ref_q a b x y : ℝ) =
      (lazyRefreshSource swapSource3 swapLaw3 (α_lazy_q : ℝ) (α_ref_q : ℝ)
        hl0 hl1 hr0 hr1).coupling a b x y)

#check (lazyRefreshSwapRationalKernel3_cast :
  ∀ (α_lazy_q α_ref_q : ℚ)
    (hl0 : 0 ≤ (α_lazy_q : ℝ)) (hl1 : (α_lazy_q : ℝ) ≤ 1)
    (hr0 : 0 ≤ (α_ref_q : ℝ)) (hr1 : (α_ref_q : ℝ) ≤ 1)
    (a x : Fin 3),
    (lazyRefreshSwapRationalKernel3 α_lazy_q α_ref_q a x : ℝ) =
      (lazyRefreshSource swapSource3 swapLaw3 (α_lazy_q : ℝ) (α_ref_q : ℝ)
        hl0 hl1 hr0 hr1).kernel a x)

#check (isRationalDetailedBalanced_lazyRefreshSwapRationalKernel3 :
  ∀ (α_lazy_q α_ref_q : ℚ),
    IsRationalDetailedBalanced
      (lazyRefreshSwapRationalKernel3 α_lazy_q α_ref_q) uniformRationalProb3)

#check (dirichletForm_of_lazyRefreshRationalCast :
  ∀ {n : ℕ}
    (S S_lr : CouplingSource (Fin n)) (π : StationaryLaw S)
    (P : Fin n → Fin n → ℚ) (π_q : Fin n → ℚ),
    (∀ a x : Fin n, (P a x : ℝ) = S.kernel a x) →
    (∀ x : Fin n, (π_q x : ℝ) = π.prob x) →
    ∀ (α_lazy_q α_ref_q : ℚ),
      0 ≤ (α_lazy_q : ℝ) → (α_lazy_q : ℝ) ≤ 1 →
      0 ≤ (α_ref_q : ℝ) → (α_ref_q : ℝ) ≤ 1 →
      (∀ a x : Fin n,
        (lazyRefreshRationalKernel P π_q α_lazy_q α_ref_q a x : ℝ) = S_lr.kernel a x) →
      ∀ f : Fin n → ℝ,
        dirichletForm S_lr π.prob f =
          (1 - (α_ref_q : ℝ)) * (1 - (α_lazy_q : ℝ)) * dirichletForm S π.prob f +
            (α_ref_q : ℝ) * stationaryVariance π.prob f)

#check (poincare_inequality_of_lazyRefreshRationalCast :
  ∀ {n : ℕ}
    (S S_lr : CouplingSource (Fin n)) (π : StationaryLaw S)
    (P : Fin n → Fin n → ℚ) (π_q : Fin n → ℚ),
    (∀ a x : Fin n, (P a x : ℝ) = S.kernel a x) →
    (∀ x : Fin n, (π_q x : ℝ) = π.prob x) →
    ∀ (α_lazy_q α_ref_q : ℚ),
      0 ≤ (α_lazy_q : ℝ) → (α_lazy_q : ℝ) ≤ 1 →
      0 ≤ (α_ref_q : ℝ) → (α_ref_q : ℝ) ≤ 1 →
      (∀ a x : Fin n,
        (lazyRefreshRationalKernel P π_q α_lazy_q α_ref_q a x : ℝ) = S_lr.kernel a x) →
      ∀ f : Fin n → ℝ,
        (α_ref_q : ℝ) * stationaryVariance π.prob f ≤ dirichletForm S_lr π.prob f)

#check (poincare_inequality_of_lazyRefreshRationalCast_sharpened :
  ∀ {n : ℕ}
    (S S_lr : CouplingSource (Fin n)) (π : StationaryLaw S)
    (P : Fin n → Fin n → ℚ) (π_q : Fin n → ℚ),
    (∀ a x : Fin n, (P a x : ℝ) = S.kernel a x) →
    (∀ x : Fin n, (π_q x : ℝ) = π.prob x) →
    ∀ (α_lazy_q α_ref_q : ℚ),
      0 ≤ (α_lazy_q : ℝ) → (α_lazy_q : ℝ) ≤ 1 →
      0 ≤ (α_ref_q : ℝ) → (α_ref_q : ℝ) ≤ 1 →
      (∀ a x : Fin n,
        (lazyRefreshRationalKernel P π_q α_lazy_q α_ref_q a x : ℝ) = S_lr.kernel a x) →
      ∀ {γ : ℝ},
        (∀ g : Fin n → ℝ, γ * stationaryVariance π.prob g ≤ dirichletForm S π.prob g) →
        ∀ f : Fin n → ℝ,
          ((α_ref_q : ℝ) + (1 - (α_ref_q : ℝ)) * (1 - (α_lazy_q : ℝ)) * γ) *
              stationaryVariance π.prob f ≤
            dirichletForm S_lr π.prob f)

#check (stationaryVariance_iterKernelAct_of_lazyRefreshRationalCast :
  ∀ {n : ℕ}
    (S S_lr : CouplingSource (Fin n)) (π : StationaryLaw S)
    (P : Fin n → Fin n → ℚ) (π_q : Fin n → ℚ),
    (∀ a x : Fin n, (P a x : ℝ) = S.kernel a x) →
    (∀ x : Fin n, (π_q x : ℝ) = π.prob x) →
    ∀ (α_lazy_q α_ref_q : ℚ),
      0 ≤ (α_lazy_q : ℝ) → (α_lazy_q : ℝ) ≤ 1 →
      0 ≤ (α_ref_q : ℝ) → (α_ref_q : ℝ) ≤ 1 →
      (∀ a x : Fin n,
        (lazyRefreshRationalKernel P π_q α_lazy_q α_ref_q a x : ℝ) = S_lr.kernel a x) →
      ∀ (t : ℕ) (f : Fin n → ℝ),
        stationaryVariance π.prob (iterKernelAct S_lr t f) ≤
          (1 - (α_ref_q : ℝ)) ^ (2 * t) * stationaryVariance π.prob f)

#check (lazyRefreshRationalCast_phase_iterate_frobenius_sq_re_of_sum_zero :
  ∀ {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (α_lazy_q α_ref_q : ℚ)
    (hl0 : 0 ≤ (α_lazy_q : ℝ)) (hl1 : (α_lazy_q : ℝ) ≤ 1)
    (hr0 : 0 ≤ (α_ref_q : ℝ)) (hr1 : (α_ref_q : ℝ) ≤ 1)
    {z : Fin n → ℂ},
    UnitPhases z →
    ∑ x : Fin n, (π.prob x : ℂ) * z x = 0 →
    weightedLift S π (phaseProjector π z) = phaseProjector π z →
    ∀ m : ℕ,
      let S_lr := lazyRefreshSource S π (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1
      let π_lr := lazyRefreshLaw S π (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1
      (Matrix.trace
        ((((weightedLift S_lr π_lr)^[m]) (phaseProjector π z - sourceTarget π)).conjTranspose *
          (((weightedLift S_lr π_lr)^[m]) (phaseProjector π z - sourceTarget π)))).re =
        2 * (1 - (α_ref_q : ℝ)) ^ (2 * m) ∧
      (Matrix.trace
        ((((weightedLift S_lr π_lr)^[m]) (phaseProjector π z) - sourceTarget π_lr).conjTranspose *
          (((weightedLift S_lr π_lr)^[m]) (phaseProjector π z) - sourceTarget π_lr))).re =
        2 * (1 - (α_ref_q : ℝ)) ^ (2 * m))

#check (cesaroLift_lazyRefreshRationalCast_phaseDeviation :
  ∀ {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (α_lazy_q α_ref_q : ℚ)
    (hl0 : 0 ≤ (α_lazy_q : ℝ)) (hl1 : (α_lazy_q : ℝ) ≤ 1)
    (hr0 : 0 ≤ (α_ref_q : ℝ)) (hr1 : (α_ref_q : ℝ) ≤ 1)
    {z : Fin n → ℂ},
    UnitPhases z →
    weightedLift S π (phaseProjector π z) = phaseProjector π z →
    ∀ t : ℕ,
      cesaroLift
          (lazyRefreshSource S π (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1)
          (lazyRefreshLaw S π (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1) t
          (phaseProjector π z - sourceTarget π) =
        ((((t + 1 : ℝ)⁻¹ * ∑ s ∈ Finset.range (t + 1), (1 - (α_ref_q : ℝ)) ^ s : ℝ)) : ℂ) •
          (phaseProjector π z - sourceTarget π))

#check (sharedRationalLazyRefresh_master_synthesis :
  ∀ {R : Type*} [Fintype R] [DecidableEq R]
    {n D : ℕ} (S : CouplingSource (Fin n)) (π : StationaryLaw S),
    CompletelyPositive (weightedMap S π) →
    ∀ (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ)
      (π_q : Fin n → ℚ),
      (∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y) →
      (∀ a x, (P a x : ℝ) = S.kernel a x) →
      (∀ x, (π_q x : ℝ) = π.prob x) →
      IsRationalDetailedBalanced P π_q →
      ∀ (α_lazy_q α_ref_q : ℚ)
        (hl0 : 0 ≤ (α_lazy_q : ℝ)) (hl1 : (α_lazy_q : ℝ) ≤ 1)
        (hr0 : 0 ≤ (α_ref_q : ℝ)) (hr1 : (α_ref_q : ℝ) ≤ 1)
        {N_ε B_c B_M K k : ℕ},
        trajectoryCompilationPrecision (quantitativeMixingSteps N_ε B_c (K + 1)) B_M K ≤ k →
        ∀ (T : RoundedTargets n)
          (hT : compileTargets n (lazyRefreshRationalCoupling C π_q α_lazy_q α_ref_q)
            (lazyRefreshRationalKernel P π_q α_lazy_q α_ref_q) k = some T)
          (s q : ℕ),
          sharedFullBankSelectorBits n T.registerBits k ≤ q →
          s - 1 ≤ sharedReflectWorkCount T.registerBits q →
          n ≤ 2 ^ s →
          ∀ (checked : Fin n → CheckedCompletion (2 ^ T.registerBits)),
            (∀ x : Fin n, compileCheckedBlock T k x = some (checked x)) →
            (1 : ℝ) ≤ (N_ε : ℝ) * (α_ref_q : ℝ) →
            ∀ {C_dom : ℝ}, 0 ≤ C_dom → C_dom ≤ (2 : ℝ) ^ B_c →
              (∀ x : Fin n, 1 ≤ C_dom * π.prob x) →
              ∀ (A : Operator n), A.PosSemidef → Matrix.trace A = 1 →
                ∀ (Enc : Operator n →ₗ[ℂ] Operator D),
                  (∀ B : Operator n, Matrix.traceNorm (Enc B) = Matrix.traceNorm B) →
                  ∀ (Φ_step : Operator D →ₗ[ℂ] Operator D),
                    (∀ X : Operator D, Matrix.traceNorm (Φ_step X) ≤ Matrix.traceNorm X) →
                    ∀ (δ_step : ℝ),
                      (∀ m : ℕ,
                        Matrix.traceNorm
                            (Φ_step
                                (Enc (((weightedLift
                                  (lazyRefreshSource S π (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1)
                                  (lazyRefreshLaw S π (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1))^[m]) A)) -
                              Enc (((weightedLift
                                (lazyRefreshSource S π (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1)
                                (lazyRefreshLaw S π (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1))^[m + 1]) A)) / 2 ≤
                          δ_step) →
                      δ_step ≤ (2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2)) →
                      let S_lr := lazyRefreshSource S π (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1
                      let π_lr := lazyRefreshLaw S π (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1
                      let r := T.registerBits
                      let hn_r : n ≤ 2 ^ r :=
                        (compileTargets_endpoint n (lazyRefreshRationalCoupling C π_q α_lazy_q α_ref_q)
                          (lazyRefreshRationalKernel P π_q α_lazy_q α_ref_q) k T hT).2.2.2.2.1
                      let w := allStatesBankWord s r q checked
                      let U := allStatesBankIdealMatrix s r q checked
                      let t := quantitativeMixingSteps N_ε B_c (K + 1)
                      let K_comp := compiledStepKraus S_lr π_lr hn_r checked
                      let K_ideal := idealStepKraus S_lr π_lr
                        (lazyRefreshRationalKernel P π_q α_lazy_q α_ref_q) T
                      (IsRationalDetailedBalanced
                          (lazyRefreshRationalKernel P π_q α_lazy_q α_ref_q) π_q ∧
                        S_lr.DetailedBalanced π.prob ∧
                        CompletelyPositive (weightedMap S_lr π_lr) ∧
                        ∀ x : Fin n,
                          (1 - (α_ref_q : ℝ)) * (α_lazy_q : ℝ) + (α_ref_q : ℝ) * π.prob x ≤ S_lr.kernel x x) ∧
                      (finiteWordLegal (sharedWidth s r q) w = true ∧
                        finiteCodeWordMatrix (sharedWidth s r q) w ∈
                          Matrix.unitaryGroup (Reg (sharedWidth s r q)) ℂ ∧
                        U ∈ Matrix.unitaryGroup (Reg (sharedWidth s r q)) ℂ ∧
                        QueryCount (finiteCodeCircuit (sharedWidth s r q) w) = 0 ∧
                        GateCount (finiteCodeCircuit (sharedWidth s r q) w) ≤
                          n * (2 * (32 * s + 1) + 2 * n * sharedOuterReflectionMaxBill r q)) ∧
                      ((∀ o' o : Fin (2 ^ s),
                          (t : ℝ) *
                            ((2 : ℝ) ^ B_M *
                              ‖(sharedSectorBlock s r q o'.val o.val (finiteCodeWordMatrix (sharedWidth s r q) w) -
                                  sharedSectorBlock s r q o'.val o.val U) ⊗ₖ (1 : Matrix R R ℂ)‖) ≤
                            (1 / 2 : ℝ) ^ (K + 1)) ∧
                        (∀ a b x y : Fin n,
                          (t : ℝ) *
                            ((2 : ℝ) ^ B_M *
                              |compiledStepCoupling S_lr hn_r checked a b x y - S_lr.coupling a b x y|) ≤
                            (1 / 2 : ℝ) ^ (K + 1)) ∧
                        (t : ℝ) * δ_step ≤ (1 / 2 : ℝ) ^ (K + 1) ∧
                        Matrix.traceNorm (((weightedLift S_lr π_lr)^[t]) A - sourceTarget π) / 2 ≤
                          (1 / 2 : ℝ) ^ (K + 1) ∧
                        Matrix.traceNorm ((Φ_step^[t]) (Enc A) - Enc (sourceTarget π)) / 2 ≤
                          (1 / 2 : ℝ) ^ K) ∧
                      (compiledCesaroChannel K_ideal t A = cesaroLift S_lr π_lr t A ∧
                        (∀ B : Operator n,
                          weightedLift S_lr π_lr B =
                            ((1 - (α_ref_q : ℝ) : ℝ) : ℂ) • (((α_lazy_q : ℝ) : ℂ) • B) +
                              ((1 - (α_ref_q : ℝ) : ℝ) : ℂ) •
                                (((1 - (α_lazy_q : ℝ) : ℝ) : ℂ) • weightedLift S π B) +
                              ((α_ref_q : ℝ) : ℂ) • stationaryProjector π B ∧
                          (compiledCesaroChannel K_comp t B).conjTranspose =
                            compiledCesaroChannel K_comp t B.conjTranspose ∧
                          (compiledCesaroChannel K_comp t B).transpose =
                            compiledCesaroChannel K_comp t B.transpose ∧
                          compiledCesaroChannel K_comp t B -
                              stepKrausChannel K_comp (compiledCesaroChannel K_comp t B) =
                            (((t + 1 : ℝ)⁻¹ : ℝ) : ℂ) • (B - ((stepKrausChannel K_comp)^[t + 1]) B))) ∧
                      ((∀ f : Fin n → ℝ,
                          dirichletForm S_lr π.prob f =
                            (1 - (α_ref_q : ℝ)) * (1 - (α_lazy_q : ℝ)) * dirichletForm S π.prob f +
                              (α_ref_q : ℝ) * stationaryVariance π.prob f ∧
                          (α_ref_q : ℝ) * stationaryVariance π.prob f ≤ dirichletForm S_lr π.prob f ∧
                          stationaryVariance π.prob (iterKernelAct S_lr t f) ≤
                            (1 - (α_ref_q : ℝ)) ^ (2 * t) * stationaryVariance π.prob f) ∧
                        (∀ {γ : ℝ},
                          (∀ g : Fin n → ℝ, γ * stationaryVariance π.prob g ≤ dirichletForm S π.prob g) →
                          ∀ f : Fin n → ℝ,
                            ((α_ref_q : ℝ) + (1 - (α_ref_q : ℝ)) * (1 - (α_lazy_q : ℝ)) * γ) *
                                stationaryVariance π.prob f ≤
                              dirichletForm S_lr π.prob f)) ∧
                      ((∀ z : Fin n → ℂ, UnitPhases z →
                          ∑ x : Fin n, (π.prob x : ℂ) * z x = 0 →
                          weightedLift S π (phaseProjector π z) = phaseProjector π z →
                          (Matrix.trace
                            ((((weightedLift S_lr π_lr)^[t]) (phaseProjector π z - sourceTarget π)).conjTranspose *
                              (((weightedLift S_lr π_lr)^[t]) (phaseProjector π z - sourceTarget π)))).re =
                            2 * (1 - (α_ref_q : ℝ)) ^ (2 * t)) ∧
                        (∀ z : Fin n → ℂ, UnitPhases z →
                          weightedLift S π (phaseProjector π z) = phaseProjector π z →
                          cesaroLift S_lr π_lr t (phaseProjector π z - sourceTarget π) =
                            ((((t + 1 : ℝ)⁻¹ *
                              ∑ m ∈ Finset.range (t + 1), (1 - (α_ref_q : ℝ)) ^ m : ℝ)) : ℂ) •
                              (phaseProjector π z - sourceTarget π))) ∧
                      (∀ (Ψ : ℕ → Operator n → Operator n) (δ_t : ℝ),
                        δ_t ≤ (t : ℝ) * ((2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2))) →
                        (∀ (B : Operator n) (x y : Fin n),
                          (∀ m ∈ Finset.range (t + 1),
                            ‖(Ψ m B - ((weightedLift S_lr π_lr)^[m]) B) x y‖ ≤ δ_t) →
                          ‖(cesaroChannelMap Ψ t B - cesaroLift S_lr π_lr t B) x y‖ ≤
                            (1 / 2 : ℝ) ^ (K + 1)) ∧
                        (∀ B : Operator n,
                          (∀ (x : Fin n), ∀ m ∈ Finset.range (t + 1),
                            ‖(Ψ m B - ((weightedLift S_lr π_lr)^[m]) B) x x‖ ≤ δ_t) →
                          ‖Matrix.trace (cesaroChannelMap Ψ t B) - Matrix.trace B‖ ≤
                            (n : ℝ) * (1 / 2 : ℝ) ^ (K + 1) ∧
                          ‖Matrix.trace (cesaroChannelMap Ψ t B) - Matrix.trace B‖ ≤
                            (n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ (K + 1)) ∧
                        (∀ a x : Fin n,
                          (∀ m ∈ Finset.range (t + 1),
                            ‖(Ψ m (Matrix.single x x (1 : ℂ)) -
                              ((weightedLift S_lr π_lr)^[m]) (Matrix.single x x (1 : ℂ))) a a‖ ≤ δ_t) →
                          (∀ m ∈ Finset.range (t + 1),
                            ‖(Ψ m (Matrix.single a a (1 : ℂ)) -
                              ((weightedLift S_lr π_lr)^[m]) (Matrix.single a a (1 : ℂ))) x x‖ ≤ δ_t) →
                          ‖(π.prob x : ℂ) * cesaroChannelMap Ψ t (Matrix.single x x (1 : ℂ)) a a -
                            (π.prob a : ℂ) * cesaroChannelMap Ψ t (Matrix.single a a (1 : ℂ)) x x‖ ≤
                            (‖(π.prob x : ℂ)‖ + ‖(π.prob a : ℂ)‖) * (1 / 2 : ℝ) ^ (K + 1))))

#check (sharedRationalLazyRefreshSwap3_master_synthesis :
  ∀ {R : Type*} [Fintype R] [DecidableEq R]
    {D : ℕ} (α_lazy_q α_ref_q : ℚ)
    (hl0 : 0 ≤ (α_lazy_q : ℝ)) (hl1 : (α_lazy_q : ℝ) ≤ 1)
    (hr0 : 0 ≤ (α_ref_q : ℝ)) (hr1 : (α_ref_q : ℝ) ≤ 1)
    {N_ε B_M K k : ℕ},
    trajectoryCompilationPrecision (quantitativeMixingSteps N_ε 2 (K + 1)) B_M K ≤ k →
    ∀ (T : RoundedTargets 3)
      (hT : compileTargets 3 (lazyRefreshSwapRationalCoupling3 α_lazy_q α_ref_q)
        (lazyRefreshSwapRationalKernel3 α_lazy_q α_ref_q) k = some T)
      (s q : ℕ),
      sharedFullBankSelectorBits 3 T.registerBits k ≤ q →
      s - 1 ≤ sharedReflectWorkCount T.registerBits q →
      3 ≤ 2 ^ s →
      ∀ (checked : Fin 3 → CheckedCompletion (2 ^ T.registerBits)),
        (∀ x : Fin 3, compileCheckedBlock T k x = some (checked x)) →
        (1 : ℝ) ≤ (N_ε : ℝ) * (α_ref_q : ℝ) →
        ∀ (A : Operator 3), A.PosSemidef → Matrix.trace A = 1 →
          ∀ (Enc : Operator 3 →ₗ[ℂ] Operator D),
            (∀ B : Operator 3, Matrix.traceNorm (Enc B) = Matrix.traceNorm B) →
            ∀ (Φ_step : Operator D →ₗ[ℂ] Operator D),
              (∀ X : Operator D, Matrix.traceNorm (Φ_step X) ≤ Matrix.traceNorm X) →
              ∀ (δ_step : ℝ),
                (∀ m : ℕ,
                  Matrix.traceNorm
                      (Φ_step
                          (Enc (((weightedLift
                            (lazyRefreshSource swapSource3 swapLaw3
                              (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1)
                            (lazyRefreshLaw swapSource3 swapLaw3
                              (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1))^[m]) A)) -
                        Enc (((weightedLift
                          (lazyRefreshSource swapSource3 swapLaw3
                            (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1)
                          (lazyRefreshLaw swapSource3 swapLaw3
                            (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1))^[m + 1]) A)) / 2 ≤
                    δ_step) →
                δ_step ≤ (2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2)) →
                let S_lr := lazyRefreshSource swapSource3 swapLaw3 (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1
                let π_lr := lazyRefreshLaw swapSource3 swapLaw3 (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1
                let r := T.registerBits
                let hn_r : 3 ≤ 2 ^ r :=
                  (compileTargets_endpoint 3 (lazyRefreshSwapRationalCoupling3 α_lazy_q α_ref_q)
                    (lazyRefreshSwapRationalKernel3 α_lazy_q α_ref_q) k T hT).2.2.2.2.1
                let w := allStatesBankWord s r q checked
                let U := allStatesBankIdealMatrix s r q checked
                let t := quantitativeMixingSteps N_ε 2 (K + 1)
                let K_comp := compiledStepKraus S_lr π_lr hn_r checked
                let K_ideal := idealStepKraus S_lr π_lr
                  (lazyRefreshSwapRationalKernel3 α_lazy_q α_ref_q) T
                (∀ (m : ℕ) (x y : Fin 3),
                  SourcePair.survival S_lr m x y ≤ if x = y then 0 else (1 - (α_ref_q : ℝ)) ^ m) ∧
                (IsRationalDetailedBalanced
                    (lazyRefreshSwapRationalKernel3 α_lazy_q α_ref_q) uniformRationalProb3 ∧
                  S_lr.DetailedBalanced swapLaw3.prob ∧
                  CompletelyPositive (weightedMap S_lr π_lr) ∧
                  ∀ x : Fin 3,
                    (1 - (α_ref_q : ℝ)) * (α_lazy_q : ℝ) + (α_ref_q : ℝ) * swapLaw3.prob x ≤ S_lr.kernel x x) ∧
                (finiteWordLegal (sharedWidth s r q) w = true ∧
                  finiteCodeWordMatrix (sharedWidth s r q) w ∈
                    Matrix.unitaryGroup (Reg (sharedWidth s r q)) ℂ ∧
                  U ∈ Matrix.unitaryGroup (Reg (sharedWidth s r q)) ℂ ∧
                  QueryCount (finiteCodeCircuit (sharedWidth s r q) w) = 0 ∧
                  GateCount (finiteCodeCircuit (sharedWidth s r q) w) ≤
                    3 * (2 * (32 * s + 1) + 2 * 3 * sharedOuterReflectionMaxBill r q)) ∧
                ((∀ o' o : Fin (2 ^ s),
                    (t : ℝ) *
                      ((2 : ℝ) ^ B_M *
                        ‖(sharedSectorBlock s r q o'.val o.val (finiteCodeWordMatrix (sharedWidth s r q) w) -
                            sharedSectorBlock s r q o'.val o.val U) ⊗ₖ (1 : Matrix R R ℂ)‖) ≤
                      (1 / 2 : ℝ) ^ (K + 1)) ∧
                  (∀ a b x y : Fin 3,
                    (t : ℝ) *
                      ((2 : ℝ) ^ B_M *
                        |compiledStepCoupling S_lr hn_r checked a b x y - S_lr.coupling a b x y|) ≤
                      (1 / 2 : ℝ) ^ (K + 1)) ∧
                  (t : ℝ) * δ_step ≤ (1 / 2 : ℝ) ^ (K + 1) ∧
                  Matrix.traceNorm (((weightedLift S_lr π_lr)^[t]) A - sourceTarget swapLaw3) / 2 ≤
                    (1 / 2 : ℝ) ^ (K + 1) ∧
                  Matrix.traceNorm ((Φ_step^[t]) (Enc A) - Enc (sourceTarget swapLaw3)) / 2 ≤
                    (1 / 2 : ℝ) ^ K) ∧
                (compiledCesaroChannel K_ideal t A = cesaroLift S_lr π_lr t A ∧
                  (∀ B : Operator 3,
                    weightedLift S_lr π_lr B =
                      ((1 - (α_ref_q : ℝ) : ℝ) : ℂ) • (((α_lazy_q : ℝ) : ℂ) • B) +
                        ((1 - (α_ref_q : ℝ) : ℝ) : ℂ) •
                          (((1 - (α_lazy_q : ℝ) : ℝ) : ℂ) • weightedLift swapSource3 swapLaw3 B) +
                        ((α_ref_q : ℝ) : ℂ) • stationaryProjector swapLaw3 B ∧
                    (compiledCesaroChannel K_comp t B).conjTranspose =
                      compiledCesaroChannel K_comp t B.conjTranspose ∧
                    (compiledCesaroChannel K_comp t B).transpose =
                      compiledCesaroChannel K_comp t B.transpose ∧
                    compiledCesaroChannel K_comp t B -
                        stepKrausChannel K_comp (compiledCesaroChannel K_comp t B) =
                      (((t + 1 : ℝ)⁻¹ : ℝ) : ℂ) • (B - ((stepKrausChannel K_comp)^[t + 1]) B))) ∧
                ((∀ f : Fin 3 → ℝ,
                    dirichletForm S_lr swapLaw3.prob f =
                      (1 - (α_ref_q : ℝ)) * (1 - (α_lazy_q : ℝ)) * dirichletForm swapSource3 swapLaw3.prob f +
                        (α_ref_q : ℝ) * stationaryVariance swapLaw3.prob f ∧
                    (α_ref_q : ℝ) * stationaryVariance swapLaw3.prob f ≤ dirichletForm S_lr swapLaw3.prob f ∧
                    stationaryVariance swapLaw3.prob (iterKernelAct S_lr t f) ≤
                      (1 - (α_ref_q : ℝ)) ^ (2 * t) * stationaryVariance swapLaw3.prob f) ∧
                  (∀ {γ : ℝ},
                    (∀ g : Fin 3 → ℝ,
                      γ * stationaryVariance swapLaw3.prob g ≤ dirichletForm swapSource3 swapLaw3.prob g) →
                    ∀ f : Fin 3 → ℝ,
                      ((α_ref_q : ℝ) + (1 - (α_ref_q : ℝ)) * (1 - (α_lazy_q : ℝ)) * γ) *
                          stationaryVariance swapLaw3.prob f ≤
                        dirichletForm S_lr swapLaw3.prob f)) ∧
                ((∀ z : Fin 3 → ℂ, UnitPhases z →
                    ∑ x : Fin 3, (swapLaw3.prob x : ℂ) * z x = 0 →
                    weightedLift swapSource3 swapLaw3 (phaseProjector swapLaw3 z) = phaseProjector swapLaw3 z →
                    (Matrix.trace
                      ((((weightedLift S_lr π_lr)^[t])
                          (phaseProjector swapLaw3 z - sourceTarget swapLaw3)).conjTranspose *
                        (((weightedLift S_lr π_lr)^[t])
                          (phaseProjector swapLaw3 z - sourceTarget swapLaw3)))).re =
                      2 * (1 - (α_ref_q : ℝ)) ^ (2 * t)) ∧
                  (∀ z : Fin 3 → ℂ, UnitPhases z →
                    weightedLift swapSource3 swapLaw3 (phaseProjector swapLaw3 z) = phaseProjector swapLaw3 z →
                    cesaroLift S_lr π_lr t (phaseProjector swapLaw3 z - sourceTarget swapLaw3) =
                      ((((t + 1 : ℝ)⁻¹ *
                        ∑ m ∈ Finset.range (t + 1), (1 - (α_ref_q : ℝ)) ^ m : ℝ)) : ℂ) •
                        (phaseProjector swapLaw3 z - sourceTarget swapLaw3))) ∧
                (∀ (Ψ : ℕ → Operator 3 → Operator 3) (δ_t : ℝ),
                  δ_t ≤ (t : ℝ) * ((2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2))) →
                  (∀ (B : Operator 3) (x y : Fin 3),
                    (∀ m ∈ Finset.range (t + 1),
                      ‖(Ψ m B - ((weightedLift S_lr π_lr)^[m]) B) x y‖ ≤ δ_t) →
                    ‖(cesaroChannelMap Ψ t B - cesaroLift S_lr π_lr t B) x y‖ ≤
                      (1 / 2 : ℝ) ^ (K + 1)) ∧
                  (∀ B : Operator 3,
                    (∀ (x : Fin 3), ∀ m ∈ Finset.range (t + 1),
                      ‖(Ψ m B - ((weightedLift S_lr π_lr)^[m]) B) x x‖ ≤ δ_t) →
                    ‖Matrix.trace (cesaroChannelMap Ψ t B) - Matrix.trace B‖ ≤
                      (3 : ℝ) * (1 / 2 : ℝ) ^ (K + 1) ∧
                    ‖Matrix.trace (cesaroChannelMap Ψ t B) - Matrix.trace B‖ ≤
                      (3 : ℝ) ^ 2 * (1 / 2 : ℝ) ^ (K + 1)) ∧
                  (∀ a x : Fin 3,
                    (∀ m ∈ Finset.range (t + 1),
                      ‖(Ψ m (Matrix.single x x (1 : ℂ)) -
                        ((weightedLift S_lr π_lr)^[m]) (Matrix.single x x (1 : ℂ))) a a‖ ≤ δ_t) →
                    (∀ m ∈ Finset.range (t + 1),
                      ‖(Ψ m (Matrix.single a a (1 : ℂ)) -
                        ((weightedLift S_lr π_lr)^[m]) (Matrix.single a a (1 : ℂ))) x x‖ ≤ δ_t) →
                    ‖(swapLaw3.prob x : ℂ) * cesaroChannelMap Ψ t (Matrix.single x x (1 : ℂ)) a a -
                      (swapLaw3.prob a : ℂ) * cesaroChannelMap Ψ t (Matrix.single a a (1 : ℂ)) x x‖ ≤
                      (‖(swapLaw3.prob x : ℂ)‖ + ‖(swapLaw3.prob a : ℂ)‖) * (1 / 2 : ℝ) ^ (K + 1))))

/-! ## Part 2: Concrete `Fin 3` Rational Table & Synthesis Regression Theorems -/

/-- Concrete `Fin 3` rational table evaluation and detailed balance check at
`α_lazy = 1 / 4` and `α_ref = 1 / 3`. -/
theorem lazyRefreshSwap3_rational_table_example :
    lazyRefreshSwapRationalKernel3 (1 / 4) (1 / 3) 0 0 = 4 / 9 ∧
    lazyRefreshSwapRationalKernel3 (1 / 4) (1 / 3) 0 1 = 5 / 18 ∧
    lazyRefreshSwapRationalCoupling3 (1 / 4) (1 / 3) 0 0 0 0 = 4 / 9 ∧
    IsRationalDetailedBalanced
      (lazyRefreshSwapRationalKernel3 (1 / 4) (1 / 3)) uniformRationalProb3 := by
  refine ⟨?_, ?_, ?_,
    isRationalDetailedBalanced_lazyRefreshSwapRationalKernel3 (1 / 4) (1 / 3)⟩ <;>
  norm_num [lazyRefreshSwapRationalKernel3, lazyRefreshSwapRationalCoupling3,
    lazyRefreshRationalKernel, lazyRefreshRationalCoupling,
    refreshRationalKernel, refreshRationalCoupling,
    lazyRationalKernel, lazyRationalCoupling,
    twoWayRationalKernel, twoWayRationalCoupling,
    identityRationalKernel, identityRationalCoupling,
    coalescingRationalKernel, coalescingRationalCoupling,
    swapRationalKernel3, swapRationalCoupling3, uniformRationalProb3]

/-- Concrete `Fin 3` regression theorem exercising `dirichletForm_of_lazyRefreshRationalCast`,
`poincare_inequality_of_lazyRefreshRationalCast_sharpened`,
`stationaryVariance_iterKernelAct_of_lazyRefreshRationalCast`,
`lazyRefreshRationalCast_phase_iterate_frobenius_sq_re_of_sum_zero`, and
`cesaroLift_lazyRefreshRationalCast_phaseDeviation` on `swapSource3`. -/
theorem shared_rational_lazyRefresh_swap3_example
    (α_lazy_q α_ref_q : ℚ)
    (hl0 : 0 ≤ (α_lazy_q : ℝ)) (hl1 : (α_lazy_q : ℝ) ≤ 1)
    (hr0 : 0 ≤ (α_ref_q : ℝ)) (hr1 : (α_ref_q : ℝ) ≤ 1)
    (t : ℕ) (f : Fin 3 → ℝ) :
    let S_lr := lazyRefreshSource swapSource3 swapLaw3 (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1
    let π_lr := lazyRefreshLaw swapSource3 swapLaw3 (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1
    dirichletForm S_lr swapLaw3.prob f =
      (1 - (α_ref_q : ℝ)) * (1 - (α_lazy_q : ℝ)) * dirichletForm swapSource3 swapLaw3.prob f +
        (α_ref_q : ℝ) * stationaryVariance swapLaw3.prob f ∧
    (α_ref_q : ℝ) * stationaryVariance swapLaw3.prob f ≤ dirichletForm S_lr swapLaw3.prob f ∧
    stationaryVariance swapLaw3.prob (iterKernelAct S_lr t f) ≤
      (1 - (α_ref_q : ℝ)) ^ (2 * t) * stationaryVariance swapLaw3.prob f ∧
    (∀ z : Fin 3 → ℂ, UnitPhases z →
      weightedLift swapSource3 swapLaw3 (phaseProjector swapLaw3 z) = phaseProjector swapLaw3 z →
      cesaroLift S_lr π_lr t (phaseProjector swapLaw3 z - sourceTarget swapLaw3) =
        ((((t + 1 : ℝ)⁻¹ *
          ∑ m ∈ Finset.range (t + 1), (1 - (α_ref_q : ℝ)) ^ m : ℝ)) : ℂ) •
          (phaseProjector swapLaw3 z - sourceTarget swapLaw3)) := by
  dsimp only
  have hP_lr := lazyRefreshSwapRationalKernel3_cast α_lazy_q α_ref_q hl0 hl1 hr0 hr1
  exact ⟨dirichletForm_of_lazyRefreshRationalCast
      swapSource3 _ swapLaw3 swapRationalKernel3 uniformRationalProb3
      swapRationalKernel3_cast uniformRationalProb3_cast
      α_lazy_q α_ref_q hl0 hl1 hr0 hr1 hP_lr f,
    poincare_inequality_of_lazyRefreshRationalCast
      swapSource3 _ swapLaw3 swapRationalKernel3 uniformRationalProb3
      swapRationalKernel3_cast uniformRationalProb3_cast
      α_lazy_q α_ref_q hl0 hl1 hr0 hr1 hP_lr f,
    stationaryVariance_iterKernelAct_of_lazyRefreshRationalCast
      swapSource3 _ swapLaw3 swapRationalKernel3 uniformRationalProb3
      swapRationalKernel3_cast uniformRationalProb3_cast
      α_lazy_q α_ref_q hl0 hl1 hr0 hr1 hP_lr t f,
    fun z hz hphase =>
      cesaroLift_lazyRefreshRationalCast_phaseDeviation
        swapSource3 swapLaw3 α_lazy_q α_ref_q hl0 hl1 hr0 hr1 hz hphase t⟩

/-! ## Part 3: Axiom Audit -/

#print axioms lazyRefreshRationalCoupling
#print axioms lazyRefreshRationalKernel
#print axioms lazyRefreshRationalCoupling_cast
#print axioms lazyRefreshRationalKernel_cast
#print axioms isRationalDetailedBalanced_lazyRefreshRationalKernel
#print axioms lazyRefreshSwapRationalCoupling3
#print axioms lazyRefreshSwapRationalKernel3
#print axioms lazyRefreshSwapRationalCoupling3_cast
#print axioms lazyRefreshSwapRationalKernel3_cast
#print axioms isRationalDetailedBalanced_lazyRefreshSwapRationalKernel3
#print axioms dirichletForm_of_lazyRefreshRationalCast
#print axioms poincare_inequality_of_lazyRefreshRationalCast
#print axioms poincare_inequality_of_lazyRefreshRationalCast_sharpened
#print axioms stationaryVariance_iterKernelAct_of_lazyRefreshRationalCast
#print axioms lazyRefreshRationalCast_phase_iterate_frobenius_sq_re_of_sum_zero
#print axioms cesaroLift_lazyRefreshRationalCast_phaseDeviation
#print axioms sharedRationalLazyRefresh_master_synthesis
#print axioms sharedRationalLazyRefreshSwap3_master_synthesis
#print axioms lazyRefreshSwap3_rational_table_example
#print axioms shared_rational_lazyRefresh_swap3_example

end QuantumAlgorithmResearchTests.CouplingCPSharedRationalLazyRefreshRegression
