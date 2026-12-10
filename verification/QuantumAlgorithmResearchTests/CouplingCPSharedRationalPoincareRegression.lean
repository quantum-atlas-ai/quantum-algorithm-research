import QuantumAlgorithmResearch.CouplingCPCharacterization.SharedRationalPoincareAndErgodicBridge
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.AdaptiveCP.BranchTrace

/-! # Regression tests for shared-register rational detailed balance, Poincaré inequality, variance contraction, and KMS synthesis -/

namespace QuantumAlgorithmResearchTests.CouplingCPSharedRationalPoincareRegression

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000


open QuantumAlgorithmResearch.CouplingCPCharacterization
open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.SharedRationalChannel
open QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralSpectralContractionAndVarianceBridge
open QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
open QuantumAlgorithmResearch.CouplingCPCharacterization.RationalLDL
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator Kronecker ComplexOrder

#check (IsRationalDetailedBalanced :
  ∀ {n : ℕ}, (Fin n → Fin n → ℚ) → (Fin n → ℚ) → Prop)

#check (detailedBalanced_of_isRationalDetailedBalanced :
  ∀ {n : ℕ} (S : CouplingSource (Fin n)) (π_prob : Fin n → ℝ)
    (P : Fin n → Fin n → ℚ) (π_q : Fin n → ℚ),
    (∀ a x : Fin n, (P a x : ℝ) = S.kernel a x) →
    (∀ x : Fin n, (π_q x : ℝ) = π_prob x) →
    IsRationalDetailedBalanced P π_q →
    S.DetailedBalanced π_prob)

#check (isRationalDetailedBalanced_iff_detailedBalanced :
  ∀ {n : ℕ} (S : CouplingSource (Fin n)) (π_prob : Fin n → ℝ)
    (P : Fin n → Fin n → ℚ) (π_q : Fin n → ℚ),
    (∀ a x : Fin n, (P a x : ℝ) = S.kernel a x) →
    (∀ x : Fin n, (π_q x : ℝ) = π_prob x) →
    (IsRationalDetailedBalanced P π_q ↔ S.DetailedBalanced π_prob))

#check (isRationalDetailedBalanced_identityRationalKernel :
  ∀ {n : ℕ} (π_q : Fin n → ℚ),
    IsRationalDetailedBalanced (identityRationalKernel (n := n)) π_q)

#check (isRationalDetailedBalanced_coalescingRationalKernel :
  ∀ {n : ℕ} (π_q : Fin n → ℚ),
    IsRationalDetailedBalanced (coalescingRationalKernel π_q) π_q)

#check (isRationalDetailedBalanced_swapRationalKernel3 :
  IsRationalDetailedBalanced swapRationalKernel3 uniformRationalProb3)

#check (isRationalDetailedBalanced_twoWayRationalKernel :
  ∀ {n : ℕ} {P₀ P₁ : Fin n → Fin n → ℚ} {π_q : Fin n → ℚ} (α_q : ℚ),
    IsRationalDetailedBalanced P₀ π_q →
    IsRationalDetailedBalanced P₁ π_q →
    IsRationalDetailedBalanced (twoWayRationalKernel P₀ P₁ α_q) π_q)

#check (isRationalDetailedBalanced_lazyRationalKernel :
  ∀ {n : ℕ} {P : Fin n → Fin n → ℚ} {π_q : Fin n → ℚ} (α_q : ℚ),
    IsRationalDetailedBalanced P π_q →
    IsRationalDetailedBalanced (lazyRationalKernel P α_q) π_q)

#check (isRationalDetailedBalanced_refreshRationalKernel :
  ∀ {n : ℕ} {P : Fin n → Fin n → ℚ} {π_q : Fin n → ℚ} (α_q : ℚ),
    IsRationalDetailedBalanced P π_q →
    IsRationalDetailedBalanced (refreshRationalKernel P π_q α_q) π_q)

#check (iterated_channel_trace_norm_approx :
  ∀ {n : ℕ} (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (t : ℕ) (Ψ_t : Operator n → Operator n) (δ_t : ℝ) (A : Operator n),
    (∀ x : Fin n, ‖(Ψ_t A - ((weightedLift S π)^[t]) A) x x‖ ≤ δ_t) →
    ‖Matrix.trace (Ψ_t A) - Matrix.trace A‖ ≤ (n : ℝ) * δ_t)

#check (iterated_channel_trace_precision_budget :
  ∀ {n : ℕ} (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    {t B_M K k : ℕ},
    trajectoryCompilationPrecision t B_M K ≤ k →
    ∀ (Ψ_t : Operator n → Operator n) (δ_t : ℝ),
      δ_t ≤ (t : ℝ) * ((2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2))) →
      ∀ (A : Operator n),
        (∀ x : Fin n, ‖(Ψ_t A - ((weightedLift S π)^[t]) A) x x‖ ≤ δ_t) →
        ‖Matrix.trace (Ψ_t A) - Matrix.trace A‖ ≤ (n : ℝ) * (1 / 2 : ℝ) ^ (K + 1) ∧
        ‖Matrix.trace (Ψ_t A) - Matrix.trace A‖ ≤ (n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ (K + 1))

#check (poincare_inequality_of_refreshRationalCast :
  ∀ {n : ℕ} (S S_ref : CouplingSource (Fin n)) (π : StationaryLaw S)
    (P : Fin n → Fin n → ℚ) (π_q : Fin n → ℚ),
    (∀ a x : Fin n, (P a x : ℝ) = S.kernel a x) →
    (∀ x : Fin n, (π_q x : ℝ) = π.prob x) →
    ∀ (α_q : ℚ), 0 ≤ (α_q : ℝ) → (α_q : ℝ) ≤ 1 →
      (∀ a x : Fin n, (refreshRationalKernel P π_q α_q a x : ℝ) = S_ref.kernel a x) →
      ∀ f : Fin n → ℝ,
        (α_q : ℝ) * stationaryVariance π.prob f ≤ dirichletForm S_ref π.prob f)

#check (stationaryVariance_iterKernelAct_of_refreshRationalCast :
  ∀ {n : ℕ} (S S_ref : CouplingSource (Fin n)) (π : StationaryLaw S)
    (P : Fin n → Fin n → ℚ) (π_q : Fin n → ℚ),
    (∀ a x : Fin n, (P a x : ℝ) = S.kernel a x) →
    (∀ x : Fin n, (π_q x : ℝ) = π.prob x) →
    ∀ (α_q : ℚ), 0 ≤ (α_q : ℝ) → (α_q : ℝ) ≤ 1 →
      (∀ a x : Fin n, (refreshRationalKernel P π_q α_q a x : ℝ) = S_ref.kernel a x) →
      ∀ (t : ℕ) (f : Fin n → ℝ),
        stationaryVariance π.prob (iterKernelAct S_ref t f) ≤
          (1 - (α_q : ℝ)) ^ (2 * t) * stationaryVariance π.prob f)

#check (refreshRationalCast_phase_iterate_frobenius_sq_re_of_sum_zero :
  ∀ {n : ℕ} (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (α_q : ℚ) (hα0 : 0 ≤ (α_q : ℝ)) (hα1 : (α_q : ℝ) ≤ 1)
    {z : Fin n → ℂ},
    UnitPhases z →
    ∑ x : Fin n, (π.prob x : ℂ) * z x = 0 →
    weightedLift S π (phaseProjector π z) = phaseProjector π z →
    ∀ t : ℕ,
      let S_ref := refreshSource S π (α_q : ℝ) hα0 hα1
      let π_ref := refreshLaw S π (α_q : ℝ) hα0 hα1
      (Matrix.trace
        ((((weightedLift S_ref π_ref)^[t]) (phaseProjector π z - sourceTarget π)).conjTranspose *
          (((weightedLift S_ref π_ref)^[t]) (phaseProjector π z - sourceTarget π)))).re =
        2 * (1 - (α_q : ℝ)) ^ (2 * t) ∧
      (Matrix.trace
        ((((weightedLift S_ref π_ref)^[t]) (phaseProjector π z) - sourceTarget π_ref).conjTranspose *
          (((weightedLift S_ref π_ref)^[t]) (phaseProjector π z) - sourceTarget π_ref))).re =
        2 * (1 - (α_q : ℝ)) ^ (2 * t))

#check (sharedRationalRefreshPoincareAndKMS_master_synthesis :
  ∀ {R : Type*} [Fintype R] [DecidableEq R]
    {n D : ℕ} (S : CouplingSource (Fin n)) (π : StationaryLaw S),
    CompletelyPositive (weightedMap S π) →
    ∀ (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ)
      (π_q : Fin n → ℚ),
      (∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y) →
      (∀ a x, (P a x : ℝ) = S.kernel a x) →
      (∀ x, (π_q x : ℝ) = π.prob x) →
      IsRationalDetailedBalanced P π_q →
      ∀ (α_q : ℚ) (hα0 : 0 ≤ (α_q : ℝ)) (hα1 : (α_q : ℝ) ≤ 1)
        {N_ε B_c B_M K k : ℕ},
        trajectoryCompilationPrecision (quantitativeMixingSteps N_ε B_c (K + 1)) B_M K ≤ k →
        ∀ (T : RoundedTargets n)
          (hT : compileTargets n (refreshRationalCoupling C π_q α_q)
            (refreshRationalKernel P π_q α_q) k = some T)
          (s q : ℕ),
          sharedFullBankSelectorBits n T.registerBits k ≤ q →
          s - 1 ≤ sharedReflectWorkCount T.registerBits q →
          n ≤ 2 ^ s →
          ∀ (checked : Fin n → CheckedCompletion (2 ^ T.registerBits)),
            (∀ x : Fin n, compileCheckedBlock T k x = some (checked x)) →
            (1 : ℝ) ≤ (N_ε : ℝ) * (α_q : ℝ) →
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
                                (Enc (((weightedLift (refreshSource S π (α_q : ℝ) hα0 hα1)
                                  (refreshLaw S π (α_q : ℝ) hα0 hα1))^[m]) A)) -
                              Enc (((weightedLift (refreshSource S π (α_q : ℝ) hα0 hα1)
                                (refreshLaw S π (α_q : ℝ) hα0 hα1))^[m + 1]) A)) / 2 ≤
                          δ_step) →
                      δ_step ≤ (2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2)) →
                      let S_ref := refreshSource S π (α_q : ℝ) hα0 hα1
                      let π_ref := refreshLaw S π (α_q : ℝ) hα0 hα1
                      let r := T.registerBits
                      let hn_r : n ≤ 2 ^ r :=
                        (compileTargets_endpoint n (refreshRationalCoupling C π_q α_q)
                          (refreshRationalKernel P π_q α_q) k T hT).2.2.2.2.1
                      let w := allStatesBankWord s r q checked
                      let U := allStatesBankIdealMatrix s r q checked
                      let t := quantitativeMixingSteps N_ε B_c (K + 1)
                      (IsRationalDetailedBalanced (refreshRationalKernel P π_q α_q) π_q ∧
                        S_ref.DetailedBalanced π.prob ∧
                        CompletelyPositive (weightedMap S_ref π_ref)) ∧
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
                              |compiledStepCoupling S_ref hn_r checked a b x y - S_ref.coupling a b x y|) ≤
                            (1 / 2 : ℝ) ^ (K + 1))) ∧
                      ((t : ℝ) * δ_step ≤ (1 / 2 : ℝ) ^ (K + 1) ∧
                        Matrix.traceNorm (((weightedLift S_ref π_ref)^[t]) A - sourceTarget π) / 2 ≤
                          (1 / 2 : ℝ) ^ (K + 1) ∧
                        Matrix.traceNorm ((Φ_step^[t]) (Enc A) - Enc (sourceTarget π)) / 2 ≤
                          (1 / 2 : ℝ) ^ K) ∧
                      (∀ (Ψ_t : Operator n → Operator n) (δ_t : ℝ),
                        δ_t ≤ (t : ℝ) * ((2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2))) →
                        (∀ a x : Fin n,
                          ‖(Ψ_t (Matrix.single x x (1 : ℂ)) -
                              ((weightedLift S_ref π_ref)^[t]) (Matrix.single x x (1 : ℂ))) a a‖ ≤ δ_t →
                          ‖(Ψ_t (Matrix.single a a (1 : ℂ)) -
                              ((weightedLift S_ref π_ref)^[t]) (Matrix.single a a (1 : ℂ))) x x‖ ≤ δ_t →
                          ‖(π.prob x : ℂ) * Ψ_t (Matrix.single x x (1 : ℂ)) a a -
                            (π.prob a : ℂ) * Ψ_t (Matrix.single a a (1 : ℂ)) x x‖ ≤
                            (‖(π.prob x : ℂ)‖ + ‖(π.prob a : ℂ)‖) * (1 / 2 : ℝ) ^ (K + 1)) ∧
                        (∀ B : Operator n,
                          (∀ x : Fin n, ‖(Ψ_t B - ((weightedLift S_ref π_ref)^[t]) B) x x‖ ≤ δ_t) →
                          ‖Matrix.trace (Ψ_t B) - Matrix.trace B‖ ≤
                            (n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ (K + 1))) ∧
                      (∀ f : Fin n → ℝ,
                        dirichletForm S_ref π.prob f =
                          (1 - (α_q : ℝ)) * dirichletForm S π.prob f +
                            (α_q : ℝ) * stationaryVariance π.prob f ∧
                        (α_q : ℝ) * stationaryVariance π.prob f ≤ dirichletForm S_ref π.prob f ∧
                        stationaryVariance π.prob (iterKernelAct S_ref t f) ≤
                          (1 - (α_q : ℝ)) ^ (2 * t) * stationaryVariance π.prob f ∧
                        ∀ x : Fin n,
                          ((weightedLift S_ref π_ref)^[t])
                              (Matrix.diagonal (fun a => (π.prob a : ℂ) * (f a : ℂ))) x x =
                            (π.prob x : ℂ) * (iterKernelAct S_ref t f x : ℂ)) ∧
                      (∀ z : Fin n → ℂ, UnitPhases z →
                        ∑ x : Fin n, (π.prob x : ℂ) * z x = 0 →
                        weightedLift S π (phaseProjector π z) = phaseProjector π z →
                        (Matrix.trace
                          ((((weightedLift S_ref π_ref)^[t]) (phaseProjector π z - sourceTarget π)).conjTranspose *
                            (((weightedLift S_ref π_ref)^[t]) (phaseProjector π z - sourceTarget π)))).re =
                          2 * (1 - (α_q : ℝ)) ^ (2 * t)))

#check (sharedRationalRefreshSwap3_poincare_and_kms_synthesis :
  ∀ {R : Type*} [Fintype R] [DecidableEq R]
    {D : ℕ} (α_q : ℚ) (hα0 : 0 ≤ (α_q : ℝ)) (hα1 : (α_q : ℝ) ≤ 1)
    {N_ε B_M K k : ℕ},
    trajectoryCompilationPrecision (quantitativeMixingSteps N_ε 2 (K + 1)) B_M K ≤ k →
    ∀ (T : RoundedTargets 3)
      (hT : compileTargets 3 (refreshSwapRationalCoupling3 α_q)
        (refreshSwapRationalKernel3 α_q) k = some T)
      (s q : ℕ),
      sharedFullBankSelectorBits 3 T.registerBits k ≤ q →
      s - 1 ≤ sharedReflectWorkCount T.registerBits q →
      3 ≤ 2 ^ s →
      ∀ (checked : Fin 3 → CheckedCompletion (2 ^ T.registerBits)),
        (∀ x : Fin 3, compileCheckedBlock T k x = some (checked x)) →
        (1 : ℝ) ≤ (N_ε : ℝ) * (α_q : ℝ) →
        ∀ (A : Operator 3), A.PosSemidef → Matrix.trace A = 1 →
          ∀ (Enc : Operator 3 →ₗ[ℂ] Operator D),
            (∀ B : Operator 3, Matrix.traceNorm (Enc B) = Matrix.traceNorm B) →
            ∀ (Φ_step : Operator D →ₗ[ℂ] Operator D),
              (∀ X : Operator D, Matrix.traceNorm (Φ_step X) ≤ Matrix.traceNorm X) →
              ∀ (δ_step : ℝ),
                (∀ m : ℕ,
                  Matrix.traceNorm
                      (Φ_step
                          (Enc (((weightedLift (refreshSource swapSource3 swapLaw3 (α_q : ℝ) hα0 hα1)
                            (refreshLaw swapSource3 swapLaw3 (α_q : ℝ) hα0 hα1))^[m]) A)) -
                        Enc (((weightedLift (refreshSource swapSource3 swapLaw3 (α_q : ℝ) hα0 hα1)
                          (refreshLaw swapSource3 swapLaw3 (α_q : ℝ) hα0 hα1))^[m + 1]) A)) / 2 ≤
                    δ_step) →
                δ_step ≤ (2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2)) →
                let S_ref := refreshSource swapSource3 swapLaw3 (α_q : ℝ) hα0 hα1
                let π_ref := refreshLaw swapSource3 swapLaw3 (α_q : ℝ) hα0 hα1
                let r := T.registerBits
                let hn_r : 3 ≤ 2 ^ r :=
                  (compileTargets_endpoint 3 (refreshSwapRationalCoupling3 α_q)
                    (refreshSwapRationalKernel3 α_q) k T hT).2.2.2.2.1
                let w := allStatesBankWord s r q checked
                let U := allStatesBankIdealMatrix s r q checked
                let t := quantitativeMixingSteps N_ε 2 (K + 1)
                (∀ (m : ℕ) (x y : Fin 3),
                  SourcePair.survival S_ref m x y = if x = y then 0 else (1 - (α_q : ℝ)) ^ m) ∧
                (IsRationalDetailedBalanced (refreshSwapRationalKernel3 α_q) uniformRationalProb3 ∧
                  S_ref.DetailedBalanced swapLaw3.prob ∧
                  CompletelyPositive (weightedMap S_ref π_ref)) ∧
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
                        |compiledStepCoupling S_ref hn_r checked a b x y - S_ref.coupling a b x y|) ≤
                      (1 / 2 : ℝ) ^ (K + 1))) ∧
                ((t : ℝ) * δ_step ≤ (1 / 2 : ℝ) ^ (K + 1) ∧
                  Matrix.traceNorm (((weightedLift S_ref π_ref)^[t]) A - sourceTarget swapLaw3) / 2 ≤
                    (1 / 2 : ℝ) ^ (K + 1) ∧
                  Matrix.traceNorm ((Φ_step^[t]) (Enc A) - Enc (sourceTarget swapLaw3)) / 2 ≤
                    (1 / 2 : ℝ) ^ K) ∧
                (∀ (Ψ_t : Operator 3 → Operator 3) (δ_t : ℝ),
                  δ_t ≤ (t : ℝ) * ((2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2))) →
                  (∀ a x : Fin 3,
                    ‖(Ψ_t (Matrix.single x x (1 : ℂ)) -
                        ((weightedLift S_ref π_ref)^[t]) (Matrix.single x x (1 : ℂ))) a a‖ ≤ δ_t →
                    ‖(Ψ_t (Matrix.single a a (1 : ℂ)) -
                        ((weightedLift S_ref π_ref)^[t]) (Matrix.single a a (1 : ℂ))) x x‖ ≤ δ_t →
                    ‖(swapLaw3.prob x : ℂ) * Ψ_t (Matrix.single x x (1 : ℂ)) a a -
                      (swapLaw3.prob a : ℂ) * Ψ_t (Matrix.single a a (1 : ℂ)) x x‖ ≤
                      (‖(swapLaw3.prob x : ℂ)‖ + ‖(swapLaw3.prob a : ℂ)‖) * (1 / 2 : ℝ) ^ (K + 1)) ∧
                  (∀ B : Operator 3,
                    (∀ x : Fin 3, ‖(Ψ_t B - ((weightedLift S_ref π_ref)^[t]) B) x x‖ ≤ δ_t) →
                    ‖Matrix.trace (Ψ_t B) - Matrix.trace B‖ ≤
                      (3 : ℝ) ^ 2 * (1 / 2 : ℝ) ^ (K + 1))) ∧
                (∀ f : Fin 3 → ℝ,
                  dirichletForm S_ref swapLaw3.prob f =
                    (1 - (α_q : ℝ)) * dirichletForm swapSource3 swapLaw3.prob f +
                      (α_q : ℝ) * stationaryVariance swapLaw3.prob f ∧
                  (α_q : ℝ) * stationaryVariance swapLaw3.prob f ≤ dirichletForm S_ref swapLaw3.prob f ∧
                  stationaryVariance swapLaw3.prob (iterKernelAct S_ref t f) ≤
                    (1 - (α_q : ℝ)) ^ (2 * t) * stationaryVariance swapLaw3.prob f ∧
                  ∀ x : Fin 3,
                    ((weightedLift S_ref π_ref)^[t])
                        (Matrix.diagonal (fun a => (swapLaw3.prob a : ℂ) * (f a : ℂ))) x x =
                      (swapLaw3.prob x : ℂ) * (iterKernelAct S_ref t f x : ℂ)) ∧
                (∀ z : Fin 3 → ℂ, UnitPhases z →
                  ∑ x : Fin 3, (swapLaw3.prob x : ℂ) * z x = 0 →
                  weightedLift swapSource3 swapLaw3 (phaseProjector swapLaw3 z) = phaseProjector swapLaw3 z →
                  (Matrix.trace
                    ((((weightedLift S_ref π_ref)^[t])
                        (phaseProjector swapLaw3 z - sourceTarget swapLaw3)).conjTranspose *
                      (((weightedLift S_ref π_ref)^[t])
                        (phaseProjector swapLaw3 z - sourceTarget swapLaw3)))).re =
                    2 * (1 - (α_q : ℝ)) ^ (2 * t)))

/-- Concrete `Fin 3` regression example exercising `IsRationalDetailedBalanced`,
`poincare_inequality_of_refreshRationalCast`, and `stationaryVariance_iterKernelAct_of_refreshRationalCast`
on `refreshSwapRationalKernel3 α_q` (`swapSource3`, `swapLaw3`). -/
theorem shared_rational_poincare_and_kms_swap3_example
    (α_q : ℚ) (hα0 : 0 ≤ (α_q : ℝ)) (hα1 : (α_q : ℝ) ≤ 1)
    (t : ℕ) (f : Fin 3 → ℝ) :
    let S_ref := refreshSource swapSource3 swapLaw3 (α_q : ℝ) hα0 hα1
    IsRationalDetailedBalanced (refreshSwapRationalKernel3 α_q) uniformRationalProb3 ∧
    S_ref.DetailedBalanced swapLaw3.prob ∧
    (α_q : ℝ) * stationaryVariance swapLaw3.prob f ≤ dirichletForm S_ref swapLaw3.prob f ∧
    stationaryVariance swapLaw3.prob (iterKernelAct S_ref t f) ≤
      (1 - (α_q : ℝ)) ^ (2 * t) * stationaryVariance swapLaw3.prob f := by
  dsimp only
  have hDB_q : IsRationalDetailedBalanced (refreshSwapRationalKernel3 α_q) uniformRationalProb3 :=
    isRationalDetailedBalanced_refreshRationalKernel α_q isRationalDetailedBalanced_swapRationalKernel3
  refine ⟨hDB_q,
    detailedBalanced_of_isRationalDetailedBalanced
      (refreshSource swapSource3 swapLaw3 (α_q : ℝ) hα0 hα1) swapLaw3.prob
      (refreshSwapRationalKernel3 α_q) uniformRationalProb3
      (refreshSwapRationalKernel3_cast α_q hα0 hα1) uniformRationalProb3_cast hDB_q,
    poincare_inequality_of_refreshRationalCast
      swapSource3 (refreshSource swapSource3 swapLaw3 (α_q : ℝ) hα0 hα1) swapLaw3
      swapRationalKernel3 uniformRationalProb3
      swapRationalKernel3_cast uniformRationalProb3_cast α_q hα0 hα1
      (refreshSwapRationalKernel3_cast α_q hα0 hα1) f,
    stationaryVariance_iterKernelAct_of_refreshRationalCast
      swapSource3 (refreshSource swapSource3 swapLaw3 (α_q : ℝ) hα0 hα1) swapLaw3
      swapRationalKernel3 uniformRationalProb3
      swapRationalKernel3_cast uniformRationalProb3_cast α_q hα0 hα1
      (refreshSwapRationalKernel3_cast α_q hα0 hα1) t f⟩

#print axioms IsRationalDetailedBalanced
#print axioms detailedBalanced_of_isRationalDetailedBalanced
#print axioms isRationalDetailedBalanced_iff_detailedBalanced
#print axioms isRationalDetailedBalanced_identityRationalKernel
#print axioms isRationalDetailedBalanced_coalescingRationalKernel
#print axioms isRationalDetailedBalanced_swapRationalKernel3
#print axioms isRationalDetailedBalanced_twoWayRationalKernel
#print axioms isRationalDetailedBalanced_lazyRationalKernel
#print axioms isRationalDetailedBalanced_refreshRationalKernel
#print axioms iterated_channel_trace_norm_approx
#print axioms iterated_channel_trace_precision_budget
#print axioms poincare_inequality_of_refreshRationalCast
#print axioms stationaryVariance_iterKernelAct_of_refreshRationalCast
#print axioms refreshRationalCast_phase_iterate_frobenius_sq_re_of_sum_zero
#print axioms sharedRationalRefreshPoincareAndKMS_master_synthesis
#print axioms sharedRationalRefreshSwap3_poincare_and_kms_synthesis
#print axioms shared_rational_poincare_and_kms_swap3_example

end QuantumAlgorithmResearchTests.CouplingCPSharedRationalPoincareRegression
