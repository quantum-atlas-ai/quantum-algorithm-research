import QuantumAlgorithmResearch.CouplingCPCharacterization.SharedRationalCesaroObservableAndVarianceBridge
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.AdaptiveCP.BranchTrace

/-! # Regression tests for `SharedRationalCesaroObservableAndVarianceBridge`

Strict regression coverage (`set_option warningAsError true`, `set_option autoImplicit false`)
for Wave 19A (`SharedRationalCesaroObservableAndVarianceBridge.lean`):
1. Type-signature `#check` assertions for all 17 exported declarations across
   `QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern`,
   `QuantumAlgorithmResearch.CouplingCPCharacterization.General.SharedRationalChannel`,
   `QuantumAlgorithmResearch.CouplingCPCharacterization.General`,
   `QuantumAlgorithmResearch.CouplingCPCharacterization`, and
   `QuantumAlgorithmResearch.CouplingCPCharacterization.RationalLDL`.
2. Concrete `Fin 3` regression theorem `shared_rational_cesaro_observable_swap3_example`
   exercising `stationaryExpectation_cesaroKernelAct_of_rationalCast`,
   `cesaroKernelAct_sub_kernelAct_cesaroKernelAct_of_rationalCast`,
   `cesaroKernelAct_sub_cesaroKernelAct_kernelAct_of_rationalCast`,
   `cesaroKernelAct_of_coalescingRationalCast`,
   `stationaryVariance_cesaroKernelAct_of_rationalCast_le_sum`,
   `stationaryVariance_cesaroKernelAct_of_rationalCast_le`,
   `stationaryVariance_cesaroKernelAct_of_refreshRationalCast_le`,
   `stationaryVariance_cesaroKernelAct_of_lazyRefreshRationalCast_le`,
   `compiled_cesaro_diagonal_observable_entry_approx`, and
   `compiled_cesaro_diagonal_observable_diag_approx` on `swapSource3`.
3. `#print axioms` audit on all 17 module declarations and the concrete regression theorem.
-/

namespace QuantumAlgorithmResearchTests.CouplingCPSharedRationalCesaroObservableRegression

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000


open QuantumAlgorithmResearch.CouplingCPCharacterization
open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.SharedRationalChannel
open QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralSpectralContractionAndVarianceBridge
open QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralCesaroMixingAndProjectorSynthesis
open QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralReversibleSpectralAndLazyRefreshBridge
open QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralQuantumCoherenceDecayAndSpectralProjector
open QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralConvexMixturePoincareAndErgodicSynthesis
open QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralMultiStepDirichletAndCesaroVarianceBridge
open QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
open QuantumAlgorithmResearch.CouplingCPCharacterization.RationalLDL
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator Kronecker ComplexOrder

/-! ## Part 1: Type-Signature `#check` Assertions -/

#check (iterKernelAct_eq_of_kernel_eq :
  ∀ {n : ℕ} {S S' : CouplingSource (Fin n)},
    S.kernel = S'.kernel →
    ∀ (s : ℕ) (f : Fin n → ℝ),
      iterKernelAct S s f = iterKernelAct S' s f)

#check (cesaroKernelAct_eq_of_kernel_eq :
  ∀ {n : ℕ} {S S' : CouplingSource (Fin n)},
    S.kernel = S'.kernel →
    ∀ (t : ℕ) (f : Fin n → ℝ),
      cesaroKernelAct S t f = cesaroKernelAct S' t f)

#check (stationaryExpectation_cesaroKernelAct_of_rationalCast :
  ∀ {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (π_q : Fin n → ℚ),
    (∀ x : Fin n, (π_q x : ℝ) = π.prob x) →
    ∀ (t : ℕ) (f : Fin n → ℝ),
      stationaryExpectation π.prob (cesaroKernelAct S t f) =
        ∑ x : Fin n, (π_q x : ℝ) * f x)

#check (cesaroKernelAct_sub_kernelAct_cesaroKernelAct_of_rationalCast :
  ∀ {n : ℕ}
    (S : CouplingSource (Fin n))
    (P : Fin n → Fin n → ℚ),
    (∀ a x : Fin n, (P a x : ℝ) = S.kernel a x) →
    ∀ (t : ℕ) (f : Fin n → ℝ) (x : Fin n),
      cesaroKernelAct S t f x - ∑ a : Fin n, (P a x : ℝ) * cesaroKernelAct S t f a =
        (t + 1 : ℝ)⁻¹ * (f x - iterKernelAct S (t + 1) f x))

#check (cesaroKernelAct_sub_cesaroKernelAct_kernelAct_of_rationalCast :
  ∀ {n : ℕ}
    (S : CouplingSource (Fin n))
    (P : Fin n → Fin n → ℚ),
    (∀ a x : Fin n, (P a x : ℝ) = S.kernel a x) →
    ∀ (t : ℕ) (f : Fin n → ℝ) (x : Fin n),
      cesaroKernelAct S t f x -
          cesaroKernelAct S t (fun y => ∑ a : Fin n, (P a y : ℝ) * f a) x =
        (t + 1 : ℝ)⁻¹ * (f x - iterKernelAct S (t + 1) f x))

#check (cesaroKernelAct_of_coalescingRationalCast :
  ∀ {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (π_q : Fin n → ℚ),
    (∀ x : Fin n, (π_q x : ℝ) = π.prob x) →
    (∀ a x : Fin n, (coalescingRationalKernel π_q a x : ℝ) = S.kernel a x) →
    ∀ (t : ℕ) (f : Fin n → ℝ) (x : Fin n),
      cesaroKernelAct S t f x =
        (t + 1 : ℝ)⁻¹ * f x +
          ((t : ℝ) / (t + 1 : ℝ)) * (∑ y : Fin n, (π_q y : ℝ) * f y))

#check (stationaryVariance_cesaroKernelAct_of_rationalCast_le_sum :
  ∀ {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (π_q : Fin n → ℚ),
    (∀ x : Fin n, (π_q x : ℝ) = π.prob x) →
    ∀ (t : ℕ) (f : Fin n → ℝ),
      stationaryVariance (fun x => (π_q x : ℝ)) (cesaroKernelAct S t f) ≤
        (t + 1 : ℝ)⁻¹ *
          ∑ s ∈ Finset.range (t + 1),
            stationaryVariance (fun x => (π_q x : ℝ)) (iterKernelAct S s f))

#check (stationaryVariance_cesaroKernelAct_of_rationalCast_le :
  ∀ {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (π_q : Fin n → ℚ),
    (∀ x : Fin n, (π_q x : ℝ) = π.prob x) →
    ∀ (t : ℕ) (f : Fin n → ℝ),
      stationaryVariance (fun x => (π_q x : ℝ)) (cesaroKernelAct S t f) ≤
        stationaryVariance (fun x => (π_q x : ℝ)) f)

#check (stationaryVariance_cesaroKernelAct_of_refreshRationalCast_le :
  ∀ {n : ℕ}
    (S S_ref : CouplingSource (Fin n)) (π : StationaryLaw S)
    (P : Fin n → Fin n → ℚ) (π_q : Fin n → ℚ),
    (∀ a x : Fin n, (P a x : ℝ) = S.kernel a x) →
    (∀ x : Fin n, (π_q x : ℝ) = π.prob x) →
    ∀ (α_q : ℚ),
      0 ≤ (α_q : ℝ) →
      (α_q : ℝ) ≤ 1 →
      (∀ a x : Fin n, (refreshRationalKernel P π_q α_q a x : ℝ) = S_ref.kernel a x) →
      ∀ (t : ℕ) (f : Fin n → ℝ),
        stationaryVariance π.prob (cesaroKernelAct S_ref t f) ≤
          ((t + 1 : ℝ)⁻¹ * ∑ s ∈ Finset.range (t + 1), (1 - (α_q : ℝ)) ^ (2 * s)) *
            stationaryVariance π.prob f)

#check (stationaryVariance_cesaroKernelAct_of_lazyRefreshRationalCast_le :
  ∀ {n : ℕ}
    (S S_lr : CouplingSource (Fin n)) (π : StationaryLaw S)
    (P : Fin n → Fin n → ℚ) (π_q : Fin n → ℚ),
    (∀ a x : Fin n, (P a x : ℝ) = S.kernel a x) →
    (∀ x : Fin n, (π_q x : ℝ) = π.prob x) →
    ∀ (α_lazy_q α_ref_q : ℚ),
      0 ≤ (α_lazy_q : ℝ) →
      (α_lazy_q : ℝ) ≤ 1 →
      0 ≤ (α_ref_q : ℝ) →
      (α_ref_q : ℝ) ≤ 1 →
      (∀ a x : Fin n,
        (lazyRefreshRationalKernel P π_q α_lazy_q α_ref_q a x : ℝ) = S_lr.kernel a x) →
      ∀ (t : ℕ) (f : Fin n → ℝ),
        stationaryVariance π.prob (cesaroKernelAct S_lr t f) ≤
          ((t + 1 : ℝ)⁻¹ * ∑ s ∈ Finset.range (t + 1), (1 - (α_ref_q : ℝ)) ^ (2 * s)) *
            stationaryVariance π.prob f)

#check (diagPart_compiledCesaroChannel_idealStepKraus_diagonal_observable :
  ∀ {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ),
    (∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y) →
    (∀ a x, (P a x : ℝ) = S.kernel a x) →
    ∀ (k : ℕ) (T : RoundedTargets n),
      compileTargets n C P k = some T →
      ∀ (t : ℕ) (f : Fin n → ℝ),
        diagPart
            (compiledCesaroChannel (idealStepKraus S π P T) t
              (Matrix.diagonal (fun y => (π.prob y : ℂ) * (f y : ℂ)))) =
          Matrix.diagonal (fun a => ((π.prob a * cesaroKernelAct S t f a : ℝ) : ℂ)))

#check (compiled_cesaro_diagonal_observable_entry_approx :
  ∀ {n r : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (K : Fin (2 ^ r) → Matrix (Fin n) (Fin n) ℂ)
    (t : ℕ) (f : Fin n → ℝ) (x y : Fin n),
    ‖(diagPart
        (compiledCesaroChannel K t
          (Matrix.diagonal (fun z => (π.prob z : ℂ) * (f z : ℂ))))) x y -
      (Matrix.diagonal
        (fun a => ((π.prob a * cesaroKernelAct S t f a : ℝ) : ℂ))) x y‖ ≤
      ‖(compiledCesaroChannel K t
          (Matrix.diagonal (fun z => (π.prob z : ℂ) * (f z : ℂ)))) x y -
        (cesaroLift S π t
          (Matrix.diagonal (fun z => (π.prob z : ℂ) * (f z : ℂ)))) x y‖)

#check (compiled_cesaro_diagonal_observable_diag_approx :
  ∀ {n r : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (K : Fin (2 ^ r) → Matrix (Fin n) (Fin n) ℂ)
    (t : ℕ) (f : Fin n → ℝ) (x : Fin n),
    ‖(compiledCesaroChannel K t
        (Matrix.diagonal (fun z => (π.prob z : ℂ) * (f z : ℂ)))) x x -
      ((π.prob x * cesaroKernelAct S t f x : ℝ) : ℂ)‖ =
      ‖(compiledCesaroChannel K t
          (Matrix.diagonal (fun z => (π.prob z : ℂ) * (f z : ℂ)))) x x -
        (cesaroLift S π t
          (Matrix.diagonal (fun z => (π.prob z : ℂ) * (f z : ℂ)))) x x‖)

#check (compiled_cesaro_diagonal_observable_offDiag_approx :
  ∀ {n r : ℕ}
    (π_prob : Fin n → ℝ)
    (K : Fin (2 ^ r) → Matrix (Fin n) (Fin n) ℂ)
    (t : ℕ) (f : Fin n → ℝ) {x y : Fin n},
    x ≠ y →
    ‖(diagPart
        (compiledCesaroChannel K t
          (Matrix.diagonal (fun z => (π_prob z : ℂ) * (f z : ℂ))))) x y‖ = 0)

#check (compiled_cesaro_diagonal_observable_precision_budget :
  ∀ {n r : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (K_comp : Fin (2 ^ r) → Matrix (Fin n) (Fin n) ℂ)
    {t B_M K k : ℕ},
    trajectoryCompilationPrecision t B_M K ≤ k →
    ∀ (δ_t : ℝ),
      δ_t ≤ (t : ℝ) * ((2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2))) →
      ∀ (f : Fin n → ℝ) (x y : Fin n),
        (∀ s ∈ Finset.range (t + 1),
          ‖(((stepKrausChannel K_comp)^[s])
              (Matrix.diagonal (fun z => (π.prob z : ℂ) * (f z : ℂ))) -
            ((weightedLift S π)^[s])
              (Matrix.diagonal (fun z => (π.prob z : ℂ) * (f z : ℂ)))) x y‖ ≤ δ_t) →
        ‖(diagPart
            (compiledCesaroChannel K_comp t
              (Matrix.diagonal (fun z => (π.prob z : ℂ) * (f z : ℂ))))) x y -
          (Matrix.diagonal
            (fun a => ((π.prob a * cesaroKernelAct S t f a : ℝ) : ℂ))) x y‖ ≤
          (1 / 2 : ℝ) ^ (K + 1) ∧
        ‖(compiledCesaroChannel K_comp t
            (Matrix.diagonal (fun z => (π.prob z : ℂ) * (f z : ℂ))) -
          cesaroLift S π t
            (Matrix.diagonal (fun z => (π.prob z : ℂ) * (f z : ℂ)))) x y‖ ≤
          (1 / 2 : ℝ) ^ (K + 1))

#check (sharedRationalCesaroObservableAndVariance_master_synthesis :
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
            ∀ {C_dom : ℝ},
              0 ≤ C_dom →
              C_dom ≤ (2 : ℝ) ^ B_c →
              (∀ x : Fin n, 1 ≤ C_dom * π.prob x) →
              ∀ (A : Operator n),
                A.PosSemidef →
                Matrix.trace A = 1 →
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
                      let P_lr := lazyRefreshRationalKernel P π_q α_lazy_q α_ref_q
                      let r := T.registerBits
                      let hn_r : n ≤ 2 ^ r :=
                        (compileTargets_endpoint n (lazyRefreshRationalCoupling C π_q α_lazy_q α_ref_q)
                          P_lr k T hT).2.2.2.2.1
                      let w := allStatesBankWord s r q checked
                      let U := allStatesBankIdealMatrix s r q checked
                      let t := quantitativeMixingSteps N_ε B_c (K + 1)
                      let K_comp := compiledStepKraus S_lr π_lr hn_r checked
                      let K_ideal := idealStepKraus S_lr π_lr P_lr T
                      (IsRationalDetailedBalanced P_lr π_q ∧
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
                      (∀ f : Fin n → ℝ,
                        stationaryExpectation π.prob (cesaroKernelAct S_lr t f) =
                          ∑ x : Fin n, (π_q x : ℝ) * f x ∧
                        (∀ x : Fin n,
                          cesaroKernelAct S_lr t f x - ∑ a : Fin n, (P_lr a x : ℝ) * cesaroKernelAct S_lr t f a =
                            (t + 1 : ℝ)⁻¹ * (f x - iterKernelAct S_lr (t + 1) f x)) ∧
                        (∀ {m : ℕ}, m ≤ t →
                          stationaryVariance π.prob (iterKernelAct S_lr t f) ≤
                            stationaryVariance π.prob (iterKernelAct S_lr m f)) ∧
                        stationaryVariance (fun x => (π_q x : ℝ)) (cesaroKernelAct S_lr t f) ≤
                          (t + 1 : ℝ)⁻¹ *
                            ∑ m ∈ Finset.range (t + 1),
                              stationaryVariance (fun x => (π_q x : ℝ)) (iterKernelAct S_lr m f) ∧
                        stationaryVariance (fun x => (π_q x : ℝ)) (cesaroKernelAct S_lr t f) ≤
                          stationaryVariance (fun x => (π_q x : ℝ)) f ∧
                        stationaryVariance π.prob (cesaroKernelAct S_lr t f) ≤
                          ((t + 1 : ℝ)⁻¹ * ∑ m ∈ Finset.range (t + 1), (1 - (α_ref_q : ℝ)) ^ (2 * m)) *
                            stationaryVariance π.prob f) ∧
                      ((∀ f : Fin n → ℝ,
                          diagPart
                              (compiledCesaroChannel K_ideal t
                                (Matrix.diagonal (fun y => (π.prob y : ℂ) * (f y : ℂ)))) =
                            Matrix.diagonal (fun a => ((π.prob a * cesaroKernelAct S_lr t f a : ℝ) : ℂ))) ∧
                        (∀ B : Operator n,
                          diagPart (compiledCesaroChannel K_ideal t (offDiagPart B)) = 0 ∧
                          diagPart (compiledCesaroChannel K_ideal t B) =
                            diagPart (compiledCesaroChannel K_ideal t (diagPart B)))) ∧
                      (∀ (f : Fin n → ℝ) (x y : Fin n),
                        ‖(diagPart
                            (compiledCesaroChannel K_comp t
                              (Matrix.diagonal (fun z => (π.prob z : ℂ) * (f z : ℂ))))) x y -
                          (Matrix.diagonal
                            (fun a => ((π.prob a * cesaroKernelAct S_lr t f a : ℝ) : ℂ))) x y‖ ≤
                          ‖(compiledCesaroChannel K_comp t
                              (Matrix.diagonal (fun z => (π.prob z : ℂ) * (f z : ℂ)))) x y -
                            (cesaroLift S_lr π_lr t
                              (Matrix.diagonal (fun z => (π.prob z : ℂ) * (f z : ℂ)))) x y‖ ∧
                        ‖(compiledCesaroChannel K_comp t
                            (Matrix.diagonal (fun z => (π.prob z : ℂ) * (f z : ℂ)))) x x -
                          ((π.prob x * cesaroKernelAct S_lr t f x : ℝ) : ℂ)‖ =
                          ‖(compiledCesaroChannel K_comp t
                              (Matrix.diagonal (fun z => (π.prob z : ℂ) * (f z : ℂ)))) x x -
                            (cesaroLift S_lr π_lr t
                              (Matrix.diagonal (fun z => (π.prob z : ℂ) * (f z : ℂ)))) x x‖) ∧
                      (∀ (δ_t : ℝ),
                        δ_t ≤ (t : ℝ) * ((2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2))) →
                        (∀ (f : Fin n → ℝ) (x y : Fin n),
                          (∀ m ∈ Finset.range (t + 1),
                            ‖(((stepKrausChannel K_comp)^[m])
                                (Matrix.diagonal (fun z => (π.prob z : ℂ) * (f z : ℂ))) -
                              ((weightedLift S_lr π_lr)^[m])
                                (Matrix.diagonal (fun z => (π.prob z : ℂ) * (f z : ℂ)))) x y‖ ≤ δ_t) →
                          ‖(diagPart
                              (compiledCesaroChannel K_comp t
                                (Matrix.diagonal (fun z => (π.prob z : ℂ) * (f z : ℂ))))) x y -
                            (Matrix.diagonal
                              (fun a => ((π.prob a * cesaroKernelAct S_lr t f a : ℝ) : ℂ))) x y‖ ≤
                            (1 / 2 : ℝ) ^ (K + 1) ∧
                          ‖(compiledCesaroChannel K_comp t
                              (Matrix.diagonal (fun z => (π.prob z : ℂ) * (f z : ℂ))) -
                            cesaroLift S_lr π_lr t
                              (Matrix.diagonal (fun z => (π.prob z : ℂ) * (f z : ℂ)))) x y‖ ≤
                            (1 / 2 : ℝ) ^ (K + 1)) ∧
                        (∀ (B : Operator n) (x y : Fin n),
                          (∀ m ∈ Finset.range (t + 1),
                            ‖(((stepKrausChannel K_comp)^[m]) (offDiagPart B) -
                              ((weightedLift S_lr π_lr)^[m]) (offDiagPart B)) x y‖ ≤ δ_t) →
                          ‖(diagPart (compiledCesaroChannel K_comp t (offDiagPart B))) x y‖ ≤
                            (1 / 2 : ℝ) ^ (K + 1))))

#check (sharedRationalRefreshSwap3_cesaroObservable_synthesis :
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
        ∀ (A : Operator 3),
          A.PosSemidef →
          Matrix.trace A = 1 →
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
                let P_lr := lazyRefreshSwapRationalKernel3 α_lazy_q α_ref_q
                let r := T.registerBits
                let hn_r : 3 ≤ 2 ^ r :=
                  (compileTargets_endpoint 3 (lazyRefreshSwapRationalCoupling3 α_lazy_q α_ref_q)
                    P_lr k T hT).2.2.2.2.1
                let w := allStatesBankWord s r q checked
                let U := allStatesBankIdealMatrix s r q checked
                let t := quantitativeMixingSteps N_ε 2 (K + 1)
                let K_comp := compiledStepKraus S_lr π_lr hn_r checked
                let K_ideal := idealStepKraus S_lr π_lr P_lr T
                (∀ (m : ℕ) (x y : Fin 3),
                  SourcePair.survival S_lr m x y ≤ if x = y then 0 else (1 - (α_ref_q : ℝ)) ^ m) ∧
                (IsRationalDetailedBalanced P_lr uniformRationalProb3 ∧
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
                (∀ f : Fin 3 → ℝ,
                  stationaryExpectation swapLaw3.prob (cesaroKernelAct S_lr t f) =
                    ∑ x : Fin 3, (uniformRationalProb3 x : ℝ) * f x ∧
                  (∀ x : Fin 3,
                    cesaroKernelAct S_lr t f x - ∑ a : Fin 3, (P_lr a x : ℝ) * cesaroKernelAct S_lr t f a =
                      (t + 1 : ℝ)⁻¹ * (f x - iterKernelAct S_lr (t + 1) f x)) ∧
                  (∀ {m : ℕ}, m ≤ t →
                    stationaryVariance swapLaw3.prob (iterKernelAct S_lr t f) ≤
                      stationaryVariance swapLaw3.prob (iterKernelAct S_lr m f)) ∧
                  stationaryVariance (fun x => (uniformRationalProb3 x : ℝ)) (cesaroKernelAct S_lr t f) ≤
                    (t + 1 : ℝ)⁻¹ *
                      ∑ m ∈ Finset.range (t + 1),
                        stationaryVariance (fun x => (uniformRationalProb3 x : ℝ)) (iterKernelAct S_lr m f) ∧
                  stationaryVariance (fun x => (uniformRationalProb3 x : ℝ)) (cesaroKernelAct S_lr t f) ≤
                    stationaryVariance (fun x => (uniformRationalProb3 x : ℝ)) f ∧
                  stationaryVariance swapLaw3.prob (cesaroKernelAct S_lr t f) ≤
                    ((t + 1 : ℝ)⁻¹ * ∑ m ∈ Finset.range (t + 1), (1 - (α_ref_q : ℝ)) ^ (2 * m)) *
                      stationaryVariance swapLaw3.prob f) ∧
                ((∀ f : Fin 3 → ℝ,
                    diagPart
                        (compiledCesaroChannel K_ideal t
                          (Matrix.diagonal (fun y => (swapLaw3.prob y : ℂ) * (f y : ℂ)))) =
                      Matrix.diagonal (fun a => ((swapLaw3.prob a * cesaroKernelAct S_lr t f a : ℝ) : ℂ))) ∧
                  (∀ B : Operator 3,
                    diagPart (compiledCesaroChannel K_ideal t (offDiagPart B)) = 0 ∧
                    diagPart (compiledCesaroChannel K_ideal t B) =
                      diagPart (compiledCesaroChannel K_ideal t (diagPart B)))) ∧
                (∀ (f : Fin 3 → ℝ) (x y : Fin 3),
                  ‖(diagPart
                      (compiledCesaroChannel K_comp t
                        (Matrix.diagonal (fun z => (swapLaw3.prob z : ℂ) * (f z : ℂ))))) x y -
                    (Matrix.diagonal
                      (fun a => ((swapLaw3.prob a * cesaroKernelAct S_lr t f a : ℝ) : ℂ))) x y‖ ≤
                    ‖(compiledCesaroChannel K_comp t
                        (Matrix.diagonal (fun z => (swapLaw3.prob z : ℂ) * (f z : ℂ)))) x y -
                      (cesaroLift S_lr π_lr t
                        (Matrix.diagonal (fun z => (swapLaw3.prob z : ℂ) * (f z : ℂ)))) x y‖ ∧
                  ‖(compiledCesaroChannel K_comp t
                      (Matrix.diagonal (fun z => (swapLaw3.prob z : ℂ) * (f z : ℂ)))) x x -
                    ((swapLaw3.prob x * cesaroKernelAct S_lr t f x : ℝ) : ℂ)‖ =
                    ‖(compiledCesaroChannel K_comp t
                        (Matrix.diagonal (fun z => (swapLaw3.prob z : ℂ) * (f z : ℂ)))) x x -
                      (cesaroLift S_lr π_lr t
                        (Matrix.diagonal (fun z => (swapLaw3.prob z : ℂ) * (f z : ℂ)))) x x‖) ∧
                (∀ (δ_t : ℝ),
                  δ_t ≤ (t : ℝ) * ((2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2))) →
                  (∀ (f : Fin 3 → ℝ) (x y : Fin 3),
                    (∀ m ∈ Finset.range (t + 1),
                      ‖(((stepKrausChannel K_comp)^[m])
                          (Matrix.diagonal (fun z => (swapLaw3.prob z : ℂ) * (f z : ℂ))) -
                        ((weightedLift S_lr π_lr)^[m])
                          (Matrix.diagonal (fun z => (swapLaw3.prob z : ℂ) * (f z : ℂ)))) x y‖ ≤ δ_t) →
                    ‖(diagPart
                        (compiledCesaroChannel K_comp t
                          (Matrix.diagonal (fun z => (swapLaw3.prob z : ℂ) * (f z : ℂ))))) x y -
                      (Matrix.diagonal
                        (fun a => ((swapLaw3.prob a * cesaroKernelAct S_lr t f a : ℝ) : ℂ))) x y‖ ≤
                      (1 / 2 : ℝ) ^ (K + 1) ∧
                    ‖(compiledCesaroChannel K_comp t
                        (Matrix.diagonal (fun z => (swapLaw3.prob z : ℂ) * (f z : ℂ))) -
                      cesaroLift S_lr π_lr t
                        (Matrix.diagonal (fun z => (swapLaw3.prob z : ℂ) * (f z : ℂ)))) x y‖ ≤
                      (1 / 2 : ℝ) ^ (K + 1)) ∧
                  (∀ (B : Operator 3) (x y : Fin 3),
                    (∀ m ∈ Finset.range (t + 1),
                      ‖(((stepKrausChannel K_comp)^[m]) (offDiagPart B) -
                        ((weightedLift S_lr π_lr)^[m]) (offDiagPart B)) x y‖ ≤ δ_t) →
                    ‖(diagPart (compiledCesaroChannel K_comp t (offDiagPart B))) x y‖ ≤
                      (1 / 2 : ℝ) ^ (K + 1))))

/-! ## Part 2: Namespace Export Verification & Concrete `Fin 3` Regression Theorem -/

#check QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.sharedRationalCesaroObservableAndVariance_master_synthesis
#check QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.sharedRationalCesaroObservableAndVariance_master_synthesis
#check QuantumAlgorithmResearch.CouplingCPCharacterization.sharedRationalCesaroObservableAndVariance_master_synthesis
#check QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.sharedRationalCesaroObservableAndVariance_master_synthesis

/-- Concrete `Fin 3` regression theorem exercising
`stationaryExpectation_cesaroKernelAct_of_rationalCast`,
`cesaroKernelAct_sub_kernelAct_cesaroKernelAct_of_rationalCast`,
`cesaroKernelAct_sub_cesaroKernelAct_kernelAct_of_rationalCast`,
`cesaroKernelAct_of_coalescingRationalCast`,
`stationaryVariance_cesaroKernelAct_of_rationalCast_le_sum`,
`stationaryVariance_cesaroKernelAct_of_rationalCast_le`,
`stationaryVariance_cesaroKernelAct_of_refreshRationalCast_le`,
`stationaryVariance_cesaroKernelAct_of_lazyRefreshRationalCast_le`,
`compiled_cesaro_diagonal_observable_entry_approx`, and
`compiled_cesaro_diagonal_observable_diag_approx` on `swapSource3`
with `(α_lazy_q, α_ref_q) = (1/4, 1/2)`. -/
theorem shared_rational_cesaro_observable_swap3_example
    {r : ℕ} (K : Fin (2 ^ r) → Matrix (Fin 3) (Fin 3) ℂ)
    (t : ℕ) (f : Fin 3 → ℝ) (x y : Fin 3) :
    let hl0 : 0 ≤ ((1 / 4 : ℚ) : ℝ) := by norm_num
    let hl1 : ((1 / 4 : ℚ) : ℝ) ≤ 1 := by norm_num
    let hr0 : 0 ≤ ((1 / 2 : ℚ) : ℝ) := by norm_num
    let hr1 : ((1 / 2 : ℚ) : ℝ) ≤ 1 := by norm_num
    let S_coal := coalescingSource swapLaw3.prob swapLaw3.positive swapLaw3.normalized
    let S_ref := refreshSource swapSource3 swapLaw3 ((1 / 2 : ℚ) : ℝ) hr0 hr1
    let S_lr := lazyRefreshSource swapSource3 swapLaw3
      ((1 / 4 : ℚ) : ℝ) ((1 / 2 : ℚ) : ℝ) hl0 hl1 hr0 hr1
    let π_lr := lazyRefreshLaw swapSource3 swapLaw3
      ((1 / 4 : ℚ) : ℝ) ((1 / 2 : ℚ) : ℝ) hl0 hl1 hr0 hr1
    stationaryExpectation swapLaw3.prob (cesaroKernelAct S_lr t f) =
      ∑ z : Fin 3, (uniformRationalProb3 z : ℝ) * f z ∧
    cesaroKernelAct swapSource3 t f x -
        ∑ a : Fin 3, (swapRationalKernel3 a x : ℝ) * cesaroKernelAct swapSource3 t f a =
      (t + 1 : ℝ)⁻¹ * (f x - iterKernelAct swapSource3 (t + 1) f x) ∧
    cesaroKernelAct swapSource3 t f x -
        cesaroKernelAct swapSource3 t (fun z => ∑ a : Fin 3, (swapRationalKernel3 a z : ℝ) * f a) x =
      (t + 1 : ℝ)⁻¹ * (f x - iterKernelAct swapSource3 (t + 1) f x) ∧
    cesaroKernelAct S_coal t f x =
      (t + 1 : ℝ)⁻¹ * f x +
        ((t : ℝ) / (t + 1 : ℝ)) * (∑ z : Fin 3, (uniformRationalProb3 z : ℝ) * f z) ∧
    stationaryVariance (fun z => (uniformRationalProb3 z : ℝ)) (cesaroKernelAct S_lr t f) ≤
      (t + 1 : ℝ)⁻¹ *
        ∑ s ∈ Finset.range (t + 1),
          stationaryVariance (fun z => (uniformRationalProb3 z : ℝ)) (iterKernelAct S_lr s f) ∧
    stationaryVariance (fun z => (uniformRationalProb3 z : ℝ)) (cesaroKernelAct S_lr t f) ≤
      stationaryVariance (fun z => (uniformRationalProb3 z : ℝ)) f ∧
    stationaryVariance swapLaw3.prob (cesaroKernelAct S_ref t f) ≤
      ((t + 1 : ℝ)⁻¹ * ∑ s ∈ Finset.range (t + 1), (1 - ((1 / 2 : ℚ) : ℝ)) ^ (2 * s)) *
        stationaryVariance swapLaw3.prob f ∧
    stationaryVariance swapLaw3.prob (cesaroKernelAct S_lr t f) ≤
      ((t + 1 : ℝ)⁻¹ * ∑ s ∈ Finset.range (t + 1), (1 - ((1 / 2 : ℚ) : ℝ)) ^ (2 * s)) *
        stationaryVariance swapLaw3.prob f ∧
    ‖(diagPart
        (compiledCesaroChannel K t
          (Matrix.diagonal (fun z => (swapLaw3.prob z : ℂ) * (f z : ℂ))))) x y -
      (Matrix.diagonal
        (fun a => ((swapLaw3.prob a * cesaroKernelAct S_lr t f a : ℝ) : ℂ))) x y‖ ≤
      ‖(compiledCesaroChannel K t
          (Matrix.diagonal (fun z => (swapLaw3.prob z : ℂ) * (f z : ℂ)))) x y -
        (cesaroLift S_lr π_lr t
          (Matrix.diagonal (fun z => (swapLaw3.prob z : ℂ) * (f z : ℂ)))) x y‖ ∧
    ‖(compiledCesaroChannel K t
        (Matrix.diagonal (fun z => (swapLaw3.prob z : ℂ) * (f z : ℂ)))) x x -
      ((swapLaw3.prob x * cesaroKernelAct S_lr t f x : ℝ) : ℂ)‖ =
      ‖(compiledCesaroChannel K t
          (Matrix.diagonal (fun z => (swapLaw3.prob z : ℂ) * (f z : ℂ)))) x x -
        (cesaroLift S_lr π_lr t
          (Matrix.diagonal (fun z => (swapLaw3.prob z : ℂ) * (f z : ℂ)))) x x‖ := by
  intro hl0 hl1 hr0 hr1 S_coal S_ref S_lr π_lr
  refine ⟨stationaryExpectation_cesaroKernelAct_of_rationalCast
      S_lr π_lr uniformRationalProb3 uniformRationalProb3_cast t f,
    cesaroKernelAct_sub_kernelAct_cesaroKernelAct_of_rationalCast
      swapSource3 swapRationalKernel3 swapRationalKernel3_cast t f x,
    cesaroKernelAct_sub_cesaroKernelAct_kernelAct_of_rationalCast
      swapSource3 swapRationalKernel3 swapRationalKernel3_cast t f x,
    cesaroKernelAct_of_coalescingRationalCast
      S_coal (coalescingLaw swapLaw3.prob swapLaw3.positive swapLaw3.normalized)
      uniformRationalProb3 uniformRationalProb3_cast
      (coalescingRationalKernel_cast swapLaw3.prob swapLaw3.positive swapLaw3.normalized
        uniformRationalProb3 uniformRationalProb3_cast) t f x,
    stationaryVariance_cesaroKernelAct_of_rationalCast_le_sum
      S_lr π_lr uniformRationalProb3 uniformRationalProb3_cast t f,
    stationaryVariance_cesaroKernelAct_of_rationalCast_le
      S_lr π_lr uniformRationalProb3 uniformRationalProb3_cast t f,
    stationaryVariance_cesaroKernelAct_of_refreshRationalCast_le
      swapSource3 S_ref swapLaw3 swapRationalKernel3 uniformRationalProb3
      swapRationalKernel3_cast uniformRationalProb3_cast (1 / 2) hr0 hr1
      (refreshSwapRationalKernel3_cast (1 / 2) hr0 hr1) t f,
    stationaryVariance_cesaroKernelAct_of_lazyRefreshRationalCast_le
      swapSource3 S_lr swapLaw3 swapRationalKernel3 uniformRationalProb3
      swapRationalKernel3_cast uniformRationalProb3_cast (1 / 4) (1 / 2) hl0 hl1 hr0 hr1
      (lazyRefreshSwapRationalKernel3_cast (1 / 4) (1 / 2) hl0 hl1 hr0 hr1) t f,
    compiled_cesaro_diagonal_observable_entry_approx S_lr π_lr K t f x y,
    compiled_cesaro_diagonal_observable_diag_approx S_lr π_lr K t f x⟩

/-! ## Part 3: Axiom Audit -/

#print axioms iterKernelAct_eq_of_kernel_eq
#print axioms cesaroKernelAct_eq_of_kernel_eq
#print axioms stationaryExpectation_cesaroKernelAct_of_rationalCast
#print axioms cesaroKernelAct_sub_kernelAct_cesaroKernelAct_of_rationalCast
#print axioms cesaroKernelAct_sub_cesaroKernelAct_kernelAct_of_rationalCast
#print axioms cesaroKernelAct_of_coalescingRationalCast
#print axioms stationaryVariance_cesaroKernelAct_of_rationalCast_le_sum
#print axioms stationaryVariance_cesaroKernelAct_of_rationalCast_le
#print axioms stationaryVariance_cesaroKernelAct_of_refreshRationalCast_le
#print axioms stationaryVariance_cesaroKernelAct_of_lazyRefreshRationalCast_le
#print axioms diagPart_compiledCesaroChannel_idealStepKraus_diagonal_observable
#print axioms compiled_cesaro_diagonal_observable_entry_approx
#print axioms compiled_cesaro_diagonal_observable_diag_approx
#print axioms compiled_cesaro_diagonal_observable_offDiag_approx
#print axioms compiled_cesaro_diagonal_observable_precision_budget
#print axioms sharedRationalCesaroObservableAndVariance_master_synthesis
#print axioms sharedRationalRefreshSwap3_cesaroObservable_synthesis
#print axioms shared_rational_cesaro_observable_swap3_example

end QuantumAlgorithmResearchTests.CouplingCPSharedRationalCesaroObservableRegression
