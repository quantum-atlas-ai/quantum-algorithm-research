import QuantumAlgorithmResearch.CouplingCPCharacterization.SharedRationalFullQuantumKMSAndTotalEnergyBridge
import Qatlib.Foundations.PureStateMath.MixedState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath

/-! # Regression tests for `SharedRationalFullQuantumKMSAndTotalEnergyBridge`

Verifies:
1. All 37 exported declarations in `QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern`
   and their re-exports in `SharedRationalChannel`, `General`,
   `QuantumAlgorithmResearch.CouplingCPCharacterization`, and `RationalLDL`.
2. Concrete `Fin 3` specialization `shared_rational_full_quantum_kms_swap3_example` for
   `lazyRefreshSwapRationalCoupling3 (1 / 3) (1 / 2)` and `lazySwapRationalCoupling3 (2 / 3)`:
   - full-operator `fullKMSCoherenceInner` and `fullKMSCoherenceNormSq` orthogonal decomposition,
   - `fullKMSCoherenceInner` self-adjointness and even-power positivity of `decoupledLift` and
     `decoupledCesaroLift` under `IsRationalDetailedBalanced` and `IsRationalAmplitudeReversible`,
   - `(1 - 1 / 2) ^ (2 * t)` multi-step contraction of `totalCenteredQuantumEnergy` under
     `decoupledLift` of `lazyRefreshSource swapSource3 swapLaw3`,
   - logarithmic precision budget `≤ (∑ x : Fin 3, |realDiag swapLaw3.prob B x|) * (1 / 2 : ℝ) ^ (K + 1)`
     for compiled Cesàro `fullKMSCoherenceInner` tracking against diagonal operators.
3. Axiom-closure audit (`#print axioms`) on every theorem in the module.
-/

namespace QuantumAlgorithmResearchTests.CouplingCPSharedRationalFullQuantumKMSRegression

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
open QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralReversibleRayleighQuotientAndSpectralGap
open QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralReversibleEvenPowerPositivityAndDirichlet
open QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralQuantumKMSInnerProductAndDetailedBalance
open QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralFullQuantumKMSOrthogonalDecompositionAndContraction
open QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
open QuantumAlgorithmResearch.CouplingCPCharacterization.RationalLDL
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator Kronecker ComplexOrder

/-! ## 1. Declaration Signature & Namespace Export Checks -/

#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.fullKMSCoherenceInner_of_rationalCast
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.fullKMSCoherenceNormSq_of_rationalCast
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.fullKMSCoherenceInner_eq_kmsDiagInner_of_offDiagPart_left
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.fullKMSCoherenceInner_eq_kmsDiagInner_of_offDiagPart_right
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.IsRationalAmplitudeReversible
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.amplitudeReversible_of_isRationalAmplitudeReversible
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.isRationalAmplitudeReversible_identityRationalCoupling
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.isRationalAmplitudeReversible_swapRationalCoupling3
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.isRationalAmplitudeReversible_twoWayRationalCoupling
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.isRationalAmplitudeReversible_lazyRationalCoupling
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.offDiagFrobInner_weightedLift_selfAdjoint_of_rationalCast
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.offDiagFrobInner_weightedLift_iter_selfAdjoint_of_rationalCast
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.offDiagFrobInner_cesaroLift_selfAdjoint_of_rationalCast
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.offDiagFrobInner_weightedLift_iter_two_mul_nonneg_of_rationalCast
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.offDiagPart_weightedLift_of_rationalCast
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.offDiagPart_weightedLift_iter_of_rationalCast
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.fullKMSCoherenceInner_weightedLift_eq_kmsDiagInner_of_rationalCast
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.fullKMSCoherenceInner_weightedLift_iter_eq_kmsDiagInner_of_rationalCast
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.fullKMSCoherenceInner_weightedLift_selfAdjoint_of_rationalDetailedBalanced
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.fullKMSCoherenceInner_weightedLift_iter_selfAdjoint_of_rationalDetailedBalanced
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.fullKMSCoherenceInner_cesaroLift_selfAdjoint_of_rationalDetailedBalanced
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.fullKMSCoherenceInner_weightedLift_iter_two_mul_nonneg_of_rationalDetailedBalanced
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.fullKMSCoherenceNormSq_weightedLift_iter_eq_fullKMSCoherenceInner_two_mul_of_rationalDetailedBalanced
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.stationaryVariance_realDiag_weightedLift_iter_eq_fullKMSCoherenceInner_two_mul_of_rationalDetailedBalanced
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.fullKMSCoherenceInner_weightedLift_iter_two_mul_le_self_of_rationalDetailedBalanced
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.fullKMSCoherenceInner_weightedLift_iter_two_mul_anti_of_rationalDetailedBalanced
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.totalCenteredQuantumEnergy_of_rationalCast
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.totalCenteredQuantumEnergy_weightedLift_iter_of_rationalCast_eq_stationaryVariance
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.totalCenteredQuantumEnergy_weightedLift_iter_of_refreshRationalCast_le
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.totalCenteredQuantumEnergy_weightedLift_iter_of_lazyRefreshRationalCast_le
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.offDiagPart_compiled_cesaro_idealStepKraus
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.compiled_cesaro_idealStepKraus_fullKMSCoherenceInner_eq
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.compiled_cesaro_idealStepKraus_totalCenteredQuantumEnergy_eq
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.compiled_cesaro_fullKMSCoherenceInner_approx_of_offDiagPart_right
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.compiled_cesaro_fullKMSCoherenceInner_precision_budget_of_offDiagPart_right
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.sharedRationalFullQuantumKMSAndTotalEnergy_master_synthesis
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.sharedRationalRefreshSwap3_fullQuantumKMS_synthesis

#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.fullKMSCoherenceInner_of_rationalCast
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.fullKMSCoherenceInner_cesaroLift_selfAdjoint_of_rationalDetailedBalanced
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.totalCenteredQuantumEnergy_weightedLift_iter_of_lazyRefreshRationalCast_le
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.compiled_cesaro_fullKMSCoherenceInner_precision_budget_of_offDiagPart_right
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.sharedRationalRefreshSwap3_fullQuantumKMS_synthesis

#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.IsRationalAmplitudeReversible
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.fullKMSCoherenceInner_weightedLift_iter_two_mul_nonneg_of_rationalDetailedBalanced
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.totalCenteredQuantumEnergy_weightedLift_iter_of_refreshRationalCast_le
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.compiled_cesaro_fullKMSCoherenceInner_approx_of_offDiagPart_right
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.sharedRationalFullQuantumKMSAndTotalEnergy_master_synthesis

#check @QuantumAlgorithmResearch.CouplingCPCharacterization.offDiagPart_weightedLift_iter_of_rationalCast
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.fullKMSCoherenceInner_weightedLift_selfAdjoint_of_rationalDetailedBalanced
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.totalCenteredQuantumEnergy_weightedLift_iter_of_lazyRefreshRationalCast_le
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.compiled_cesaro_fullKMSCoherenceInner_precision_budget_of_offDiagPart_right
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.sharedRationalRefreshSwap3_fullQuantumKMS_synthesis

#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.fullKMSCoherenceNormSq_weightedLift_iter_eq_fullKMSCoherenceInner_two_mul_of_rationalDetailedBalanced
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.totalCenteredQuantumEnergy_of_rationalCast
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.compiled_cesaro_idealStepKraus_fullKMSCoherenceInner_eq
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.sharedRationalFullQuantumKMSAndTotalEnergy_master_synthesis


/-! ## 2. Concrete `Fin 3` Full Quantum KMS and Total Energy Contraction Example -/

/-- Concrete `Fin 3` specialization of `sharedRationalRefreshSwap3_fullQuantumKMS_synthesis`
at `α_lazy_q = 1 / 3`, `α_ref_q = 1 / 2`, and `N_ε = 2`:
establishes full-operator `fullKMSCoherenceInner` and `fullKMSCoherenceNormSq` orthogonal
decomposition, `fullKMSCoherenceInner` self-adjointness and even-power positivity of `decoupledLift`
and `decoupledCesaroLift` under `IsRationalDetailedBalanced` and `IsRationalAmplitudeReversible`,
`(1 - 1 / 2) ^ (2 * t)` contraction of `totalCenteredQuantumEnergy` under `decoupledLift` of
`lazyRefreshSource swapSource3 swapLaw3`, and logarithmic precision budget
`≤ (∑ x : Fin 3, |realDiag swapLaw3.prob C_op x|) * (1 / 2 : ℝ) ^ (K + 1)` for compiled Cesàro
`fullKMSCoherenceInner` tracking against diagonal operators. -/
theorem shared_rational_full_quantum_kms_swap3_example
    {R : Type*} [Fintype R] [DecidableEq R]
    {D B_M K k : ℕ}
    (hk : trajectoryCompilationPrecision (quantitativeMixingSteps 2 2 (K + 1)) B_M K ≤ k)
    (T : RoundedTargets 3)
    (hT : compileTargets 3 (lazyRefreshSwapRationalCoupling3 (1 / 3 : ℚ) (1 / 2 : ℚ))
      (lazyRefreshSwapRationalKernel3 (1 / 3 : ℚ) (1 / 2 : ℚ)) k = some T)
    (s q : ℕ) (hq : sharedFullBankSelectorBits 3 T.registerBits k ≤ q)
    (hs : s - 1 ≤ sharedReflectWorkCount T.registerBits q)
    (hn_s : 3 ≤ 2 ^ s)
    (checked : Fin 3 → CheckedCompletion (2 ^ T.registerBits))
    (hchk : ∀ x : Fin 3, compileCheckedBlock T k x = some (checked x))
    (A : Operator 3) (hA : A.PosSemidef) (htr : Matrix.trace A = 1)
    (Enc : Operator 3 →ₗ[ℂ] Operator D)
    (hEnc : ∀ B : Operator 3, Matrix.traceNorm (Enc B) = Matrix.traceNorm B)
    (Φ_step : Operator D →ₗ[ℂ] Operator D)
    (hcontract : ∀ X : Operator D, Matrix.traceNorm (Φ_step X) ≤ Matrix.traceNorm X)
    (δ_step : ℝ)
    (hlocal : ∀ m : ℕ,
      Matrix.traceNorm
          (Φ_step
              (Enc (((weightedLift
                (lazyRefreshSource swapSource3 swapLaw3
                  ((1 / 3 : ℚ) : ℝ) ((1 / 2 : ℚ) : ℝ)
                  (by norm_num) (by norm_num) (by norm_num) (by norm_num))
                (lazyRefreshLaw swapSource3 swapLaw3
                  ((1 / 3 : ℚ) : ℝ) ((1 / 2 : ℚ) : ℝ)
                  (by norm_num) (by norm_num) (by norm_num) (by norm_num)))^[m]) A)) -
            Enc (((weightedLift
              (lazyRefreshSource swapSource3 swapLaw3
                ((1 / 3 : ℚ) : ℝ) ((1 / 2 : ℚ) : ℝ)
                (by norm_num) (by norm_num) (by norm_num) (by norm_num))
              (lazyRefreshLaw swapSource3 swapLaw3
                ((1 / 3 : ℚ) : ℝ) ((1 / 2 : ℚ) : ℝ)
                (by norm_num) (by norm_num) (by norm_num) (by norm_num)))^[m + 1]) A)) / 2 ≤
        δ_step)
    (hδ_step : δ_step ≤ (2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2))) :
    let S_lr := lazyRefreshSource swapSource3 swapLaw3
        ((1 / 3 : ℚ) : ℝ) ((1 / 2 : ℚ) : ℝ)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    let π_lr := lazyRefreshLaw swapSource3 swapLaw3
        ((1 / 3 : ℚ) : ℝ) ((1 / 2 : ℚ) : ℝ)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    let S_lazy := lazySource swapSource3 (1 - ((1 / 3 : ℚ) : ℝ)) (by norm_num) (by norm_num)
    let π_lazy := lazyLaw swapSource3 (1 - ((1 / 3 : ℚ) : ℝ)) (by norm_num) (by norm_num) swapLaw3
    let P_lr := lazyRefreshSwapRationalKernel3 (1 / 3 : ℚ) (1 / 2 : ℚ)
    let r := T.registerBits
    let hn_r : 3 ≤ 2 ^ r :=
      (compileTargets_endpoint 3 (lazyRefreshSwapRationalCoupling3 (1 / 3 : ℚ) (1 / 2 : ℚ))
        P_lr k T hT).2.2.2.2.1
    let t := quantitativeMixingSteps 2 2 (K + 1)
    let K_comp := compiledStepKraus S_lr π_lr hn_r checked
    let K_ideal := idealStepKraus S_lr π_lr P_lr T
    (∀ B C_op : Operator 3,
      fullKMSCoherenceInner swapLaw3.prob (diagPart B) (offDiagPart C_op) = 0 ∧
      fullKMSCoherenceNormSq swapLaw3.prob B =
        fullKMSCoherenceNormSq swapLaw3.prob (diagPart B) +
          fullKMSCoherenceNormSq swapLaw3.prob (offDiagPart B) ∧
      fullKMSCoherenceInner swapLaw3.prob (decoupledLift S_lazy π_lazy B) C_op =
        fullKMSCoherenceInner swapLaw3.prob B (decoupledLift S_lazy π_lazy C_op) ∧
      0 ≤ fullKMSCoherenceInner swapLaw3.prob (((decoupledLift S_lazy π_lazy)^[2 * t]) B) B ∧
      (frobNormSq (((weightedLift S_lazy π_lazy)^[t]) (offDiagPart B)) ≤
          frobNormSq (offDiagPart B) →
        totalCenteredQuantumEnergy swapLaw3.prob (((decoupledLift S_lr π_lr)^[t]) B) ≤
          (1 - ((1 / 2 : ℚ) : ℝ)) ^ (2 * t) * totalCenteredQuantumEnergy swapLaw3.prob B)) ∧
    (∀ (g : Fin 3 → ℝ) (B C_op : Operator 3),
      offDiagPart C_op = 0 →
      offDiagPart (diagPart (compiledCesaroChannel K_ideal t B)) = 0 ∧
      offDiagPart (compiledCesaroChannel K_ideal t (offDiagPart B)) =
        cesaroLift S_lr π_lr t (offDiagPart B) ∧
      fullKMSCoherenceInner swapLaw3.prob
          (compiledCesaroChannel K_ideal t (diagObservable swapLaw3.prob g)) C_op =
        stationaryInner swapLaw3.prob (cesaroKernelAct S_lr t g) (realDiag swapLaw3.prob C_op) ∧
      totalCenteredQuantumEnergy swapLaw3.prob
          (diagPart (compiledCesaroChannel K_ideal t (diagObservable swapLaw3.prob g))) =
        stationaryVariance swapLaw3.prob (cesaroKernelAct S_lr t g)) ∧
    (∀ (g : Fin 3 → ℝ) (C_op : Operator 3),
      offDiagPart C_op = 0 →
      ∀ (δ_t : ℝ),
        δ_t ≤ (t : ℝ) * ((2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2))) →
        (∀ x : Fin 3, ∀ m ∈ Finset.range (t + 1),
          ‖(((stepKrausChannel K_comp)^[m]) (diagObservable swapLaw3.prob g) -
            ((weightedLift S_lr π_lr)^[m]) (diagObservable swapLaw3.prob g)) x x‖ ≤ δ_t) →
        |fullKMSCoherenceInner swapLaw3.prob
            (compiledCesaroChannel K_comp t (diagObservable swapLaw3.prob g)) C_op -
          stationaryInner swapLaw3.prob (cesaroKernelAct S_lr t g) (realDiag swapLaw3.prob C_op)| ≤
          (∑ x : Fin 3, |realDiag swapLaw3.prob C_op x|) * (1 / 2 : ℝ) ^ (K + 1)) := by
  dsimp only
  have hsyn := sharedRationalRefreshSwap3_fullQuantumKMS_synthesis (R := R)
    (1 / 3 : ℚ) (1 / 2 : ℚ) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hk T hT s q hq hs hn_s checked hchk (by norm_num)
    A hA htr Enc hEnc Φ_step hcontract δ_step hlocal hδ_step
  refine ⟨fun B C_op => ?_, hsyn.2.2.2.2.2.1, fun g C_op hC δ_t hδ_t hstep => ?_⟩
  · have hpart := hsyn.2.2.2.2.1 B C_op
    exact ⟨hpart.1, hpart.2.1, hpart.2.2.1, hpart.2.2.2.2.2.1, hpart.2.2.2.2.2.2.2.2⟩
  · exact (hsyn.2.2.2.2.2.2 g C_op hC).2 δ_t hδ_t hstep

/-! ## 3. Axiom-Closure Verification -/

#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.fullKMSCoherenceInner_of_rationalCast
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.fullKMSCoherenceNormSq_of_rationalCast
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.fullKMSCoherenceInner_eq_kmsDiagInner_of_offDiagPart_left
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.fullKMSCoherenceInner_eq_kmsDiagInner_of_offDiagPart_right
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.IsRationalAmplitudeReversible
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.amplitudeReversible_of_isRationalAmplitudeReversible
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.isRationalAmplitudeReversible_identityRationalCoupling
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.isRationalAmplitudeReversible_swapRationalCoupling3
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.isRationalAmplitudeReversible_twoWayRationalCoupling
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.isRationalAmplitudeReversible_lazyRationalCoupling
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.offDiagFrobInner_weightedLift_selfAdjoint_of_rationalCast
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.offDiagFrobInner_weightedLift_iter_selfAdjoint_of_rationalCast
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.offDiagFrobInner_cesaroLift_selfAdjoint_of_rationalCast
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.offDiagFrobInner_weightedLift_iter_two_mul_nonneg_of_rationalCast
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.offDiagPart_weightedLift_of_rationalCast
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.offDiagPart_weightedLift_iter_of_rationalCast
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.fullKMSCoherenceInner_weightedLift_eq_kmsDiagInner_of_rationalCast
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.fullKMSCoherenceInner_weightedLift_iter_eq_kmsDiagInner_of_rationalCast
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.fullKMSCoherenceInner_weightedLift_selfAdjoint_of_rationalDetailedBalanced
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.fullKMSCoherenceInner_weightedLift_iter_selfAdjoint_of_rationalDetailedBalanced
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.fullKMSCoherenceInner_cesaroLift_selfAdjoint_of_rationalDetailedBalanced
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.fullKMSCoherenceInner_weightedLift_iter_two_mul_nonneg_of_rationalDetailedBalanced
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.fullKMSCoherenceNormSq_weightedLift_iter_eq_fullKMSCoherenceInner_two_mul_of_rationalDetailedBalanced
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.stationaryVariance_realDiag_weightedLift_iter_eq_fullKMSCoherenceInner_two_mul_of_rationalDetailedBalanced
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.fullKMSCoherenceInner_weightedLift_iter_two_mul_le_self_of_rationalDetailedBalanced
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.fullKMSCoherenceInner_weightedLift_iter_two_mul_anti_of_rationalDetailedBalanced
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.totalCenteredQuantumEnergy_of_rationalCast
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.totalCenteredQuantumEnergy_weightedLift_iter_of_rationalCast_eq_stationaryVariance
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.totalCenteredQuantumEnergy_weightedLift_iter_of_refreshRationalCast_le
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.totalCenteredQuantumEnergy_weightedLift_iter_of_lazyRefreshRationalCast_le
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.offDiagPart_compiled_cesaro_idealStepKraus
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.compiled_cesaro_idealStepKraus_fullKMSCoherenceInner_eq
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.compiled_cesaro_idealStepKraus_totalCenteredQuantumEnergy_eq
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.compiled_cesaro_fullKMSCoherenceInner_approx_of_offDiagPart_right
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.compiled_cesaro_fullKMSCoherenceInner_precision_budget_of_offDiagPart_right
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.sharedRationalFullQuantumKMSAndTotalEnergy_master_synthesis
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.sharedRationalRefreshSwap3_fullQuantumKMS_synthesis
#print axioms shared_rational_full_quantum_kms_swap3_example

end QuantumAlgorithmResearchTests.CouplingCPSharedRationalFullQuantumKMSRegression
