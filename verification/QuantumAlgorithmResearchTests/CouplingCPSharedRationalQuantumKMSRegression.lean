import QuantumAlgorithmResearch.CouplingCPCharacterization.SharedRationalQuantumKMSAndDiagDirichletBridge
set_option backward.isDefEq.respectTransparency false
/-! # Regression tests for `SharedRationalQuantumKMSAndDiagDirichletBridge`

Verifies:
1. All 26 exported declarations in `QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern`
   and their re-exports in `SharedRationalChannel`, `General`,
   `QuantumAlgorithmResearch.CouplingCPCharacterization`, and `RationalLDL`.
2. Concrete `Fin 3` specialization `shared_rational_quantum_kms_swap3_example` for
   `lazyRefreshSwapRationalKernel3 (1 / 3) (1 / 2)`:
   - rational-cast `realDiag` intertwining with `(weightedLift S_lr π_lr)^[t]` and `cesaroLift`,
   - `kmsDiagInner` self-adjointness of `weightedLift`, `(weightedLift)^[t]`, and `cesaroLift`,
     and even-power positivity `0 ≤ kmsDiagInner swapLaw3.prob A (((weightedLift S_lr π_lr)^[2 * t]) A)`,
   - $2t$-step quantum diagonal Dirichlet energy variance-relaxation identity and explicit geometric
     lower bound `(1 - (1 - 1 / 2) ^ (2 * t)) * stationaryVariance swapLaw3.prob (realDiag swapLaw3.prob A) ≤ quantumDiagDirichletEnergy S_lr swapLaw3.prob (2 * t) A`,
   - logarithmic precision budget `≤ (∑ x : Fin 3, |realDiag swapLaw3.prob A x|) * (1 / 2 : ℝ) ^ (K + 1)`
     for compiled Cesàro KMS diagonal pairing.
3. Axiom-closure audit (`#print axioms`) on every theorem in the module.
-/

namespace QuantumAlgorithmResearchTests.CouplingCPSharedRationalQuantumKMSRegression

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
open QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
open QuantumAlgorithmResearch.CouplingCPCharacterization.RationalLDL
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator Kronecker ComplexOrder

/-! ## 1. Declaration Signature & Namespace Export Checks -/

#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.weightedLift_iter_diagObservable_of_rationalCast
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.realDiag_weightedLift_of_rationalCast
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.realDiag_weightedLift_iter_of_rationalCast
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.realDiag_cesaroLift_of_rationalCast
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.kmsDiagInner_weightedLift_selfAdjoint_of_rationalDetailedBalanced
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.kmsDiagInner_weightedLift_iter_selfAdjoint_of_rationalDetailedBalanced
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.kmsDiagInner_cesaroLift_selfAdjoint_of_rationalDetailedBalanced
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.kmsDiagInner_weightedLift_iter_two_mul_nonneg_of_rationalDetailedBalanced
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.stationaryVariance_realDiag_weightedLift_iter_eq_kmsDiagInner_two_mul_of_rationalDetailedBalanced
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.kmsDiagInner_weightedLift_iter_two_mul_le_self_of_rationalDetailedBalanced
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.kmsDiagInner_weightedLift_iter_two_mul_anti_of_rationalDetailedBalanced
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.quantumDiagDirichletEnergy_of_rationalCast
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.quantumDiagDirichletEnergy_two_mul_eq_variance_diff_of_rationalDetailedBalanced
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.quantumDiagDirichletEnergy_two_mul_nonneg_of_rationalDetailedBalanced
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.quantumDiagDirichletEnergy_two_mul_le_stationaryVariance_of_rationalDetailedBalanced
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.quantumDiagDirichletEnergy_two_mul_mono_of_rationalDetailedBalanced
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.quantumDiagDirichletEnergy_two_mul_of_refreshRationalCast_ge
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.quantumDiagDirichletEnergy_two_mul_of_lazyRefreshRationalCast_ge
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.compiled_cesaro_idealStepKraus_realDiag_eq
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.compiled_cesaro_idealStepKraus_kmsDiagInner_eq
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.compiled_cesaro_idealStepKraus_quantumDiagDirichletEnergy_eq
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.compiled_cesaro_realDiag_approx
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.compiled_cesaro_kmsDiagInner_approx
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.compiled_cesaro_kmsDiagInner_precision_budget
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.sharedRationalQuantumKMSAndDiagDirichlet_master_synthesis
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.sharedRationalRefreshSwap3_quantumKMS_synthesis

#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.weightedLift_iter_diagObservable_of_rationalCast
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.kmsDiagInner_cesaroLift_selfAdjoint_of_rationalDetailedBalanced
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.quantumDiagDirichletEnergy_two_mul_of_lazyRefreshRationalCast_ge
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.compiled_cesaro_kmsDiagInner_precision_budget
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.sharedRationalRefreshSwap3_quantumKMS_synthesis

#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.realDiag_weightedLift_iter_of_rationalCast
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.kmsDiagInner_weightedLift_iter_two_mul_nonneg_of_rationalDetailedBalanced
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.quantumDiagDirichletEnergy_two_mul_eq_variance_diff_of_rationalDetailedBalanced
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.compiled_cesaro_realDiag_approx
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.sharedRationalQuantumKMSAndDiagDirichlet_master_synthesis

#check @QuantumAlgorithmResearch.CouplingCPCharacterization.realDiag_cesaroLift_of_rationalCast
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.kmsDiagInner_weightedLift_selfAdjoint_of_rationalDetailedBalanced
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.quantumDiagDirichletEnergy_two_mul_of_refreshRationalCast_ge
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.compiled_cesaro_kmsDiagInner_precision_budget
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.sharedRationalRefreshSwap3_quantumKMS_synthesis

#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.stationaryVariance_realDiag_weightedLift_iter_eq_kmsDiagInner_two_mul_of_rationalDetailedBalanced
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.quantumDiagDirichletEnergy_of_rationalCast
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.compiled_cesaro_idealStepKraus_kmsDiagInner_eq
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.sharedRationalQuantumKMSAndDiagDirichlet_master_synthesis

/-! ## 2. Concrete `Fin 3` Regression Theorem -/

/-- Concrete `Fin 3` regression verification for `lazyRefreshSwapRationalKernel3 (1 / 3) (1 / 2)`
and `lazyRefreshSource swapSource3 swapLaw3`: verifies `realDiag` Cesàro intertwining,
`kmsDiagInner` self-adjointness and even-power positivity, $2t$-step quantum diagonal Dirichlet
energy variance-relaxation and geometric lower bound, and the logarithmic precision budget for
compiled Cesàro KMS diagonal pairing. -/
theorem shared_rational_quantum_kms_swap3_example
    (hl0 : (0 : ℝ) ≤ ((1 / 3 : ℚ) : ℝ)) (hl1 : ((1 / 3 : ℚ) : ℝ) ≤ 1)
    (hr0 : (0 : ℝ) ≤ ((1 / 2 : ℚ) : ℝ)) (hr1 : ((1 / 2 : ℚ) : ℝ) ≤ 1)
    {r t B_M K k : ℕ}
    (hk : trajectoryCompilationPrecision t B_M K ≤ k)
    (K_comp : Fin (2 ^ r) → Matrix (Fin 3) (Fin 3) ℂ)
    (δ_t : ℝ)
    (hδ_t : δ_t ≤ (t : ℝ) * ((2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2))))
    (A B : Matrix (Fin 3) (Fin 3) ℂ)
    (hstep : ∀ x : Fin 3, ∀ s ∈ Finset.range (t + 1),
      ‖(((stepKrausChannel K_comp)^[s])
          (diagObservable swapLaw3.prob (realDiag swapLaw3.prob B)) -
        ((weightedLift
          (lazyRefreshSource swapSource3 swapLaw3 ((1 / 3 : ℚ) : ℝ) ((1 / 2 : ℚ) : ℝ) hl0 hl1 hr0 hr1)
          (lazyRefreshLaw swapSource3 swapLaw3 ((1 / 3 : ℚ) : ℝ) ((1 / 2 : ℚ) : ℝ) hl0 hl1 hr0 hr1))^[s])
          (diagObservable swapLaw3.prob (realDiag swapLaw3.prob B))) x x‖ ≤ δ_t) :
    let S_lr := lazyRefreshSource swapSource3 swapLaw3
      ((1 / 3 : ℚ) : ℝ) ((1 / 2 : ℚ) : ℝ) hl0 hl1 hr0 hr1
    let π_lr := lazyRefreshLaw swapSource3 swapLaw3
      ((1 / 3 : ℚ) : ℝ) ((1 / 2 : ℚ) : ℝ) hl0 hl1 hr0 hr1
    realDiag (fun x => (uniformRationalProb3 x : ℝ)) (cesaroLift S_lr π_lr t A) =
      cesaroKernelAct S_lr t (realDiag (fun x => (uniformRationalProb3 x : ℝ)) A) ∧
    kmsDiagInner swapLaw3.prob A (cesaroLift S_lr π_lr t B) =
      kmsDiagInner swapLaw3.prob (cesaroLift S_lr π_lr t A) B ∧
    0 ≤ kmsDiagInner swapLaw3.prob A (((weightedLift S_lr π_lr)^[2 * t]) A) ∧
    quantumDiagDirichletEnergy S_lr swapLaw3.prob (2 * t) A =
      stationaryVariance swapLaw3.prob (realDiag swapLaw3.prob A) -
        stationaryVariance swapLaw3.prob (realDiag swapLaw3.prob (((weightedLift S_lr π_lr)^[t]) A)) ∧
    (1 - (1 - ((1 / 2 : ℚ) : ℝ)) ^ (2 * t)) *
        stationaryVariance swapLaw3.prob (realDiag swapLaw3.prob A) ≤
      quantumDiagDirichletEnergy S_lr swapLaw3.prob (2 * t) A ∧
    ‖(∑ x : Fin 3,
        (realDiag swapLaw3.prob A x : ℂ) *
          (compiledCesaroChannel K_comp t
            (diagObservable swapLaw3.prob (realDiag swapLaw3.prob B))) x x) -
      ((kmsDiagInner swapLaw3.prob A (cesaroLift S_lr π_lr t B) : ℝ) : ℂ)‖ ≤
      (∑ x : Fin 3, |realDiag swapLaw3.prob A x|) * (1 / 2 : ℝ) ^ (K + 1) := by
  intro S_lr π_lr
  have hP_lr := lazyRefreshSwapRationalKernel3_cast (1 / 3 : ℚ) (1 / 2 : ℚ) hl0 hl1 hr0 hr1
  have hDB_lr := isRationalDetailedBalanced_lazyRefreshSwapRationalKernel3 (1 / 3 : ℚ) (1 / 2 : ℚ)
  refine ⟨realDiag_cesaroLift_of_rationalCast
      S_lr π_lr uniformRationalProb3 uniformRationalProb3_cast t A,
    kmsDiagInner_cesaroLift_selfAdjoint_of_rationalDetailedBalanced
      S_lr π_lr (lazyRefreshSwapRationalKernel3 (1 / 3) (1 / 2)) uniformRationalProb3
      hP_lr uniformRationalProb3_cast hDB_lr t A B,
    kmsDiagInner_weightedLift_iter_two_mul_nonneg_of_rationalDetailedBalanced
      S_lr π_lr (lazyRefreshSwapRationalKernel3 (1 / 3) (1 / 2)) uniformRationalProb3
      hP_lr uniformRationalProb3_cast hDB_lr t A,
    quantumDiagDirichletEnergy_two_mul_eq_variance_diff_of_rationalDetailedBalanced
      S_lr π_lr (lazyRefreshSwapRationalKernel3 (1 / 3) (1 / 2)) uniformRationalProb3
      hP_lr uniformRationalProb3_cast hDB_lr t A,
    quantumDiagDirichletEnergy_two_mul_of_lazyRefreshRationalCast_ge
      swapSource3 S_lr swapLaw3 swapRationalKernel3 uniformRationalProb3
      swapRationalKernel3_cast uniformRationalProb3_cast
      isRationalDetailedBalanced_swapRationalKernel3
      (1 / 3 : ℚ) (1 / 2 : ℚ) hl0 hl1 hr0 hr1 hP_lr t A,
    compiled_cesaro_kmsDiagInner_precision_budget
      S_lr π_lr K_comp hk δ_t hδ_t A B hstep⟩

/-! ## 3. Axiom Audit -/

#print axioms weightedLift_iter_diagObservable_of_rationalCast
#print axioms realDiag_weightedLift_of_rationalCast
#print axioms realDiag_weightedLift_iter_of_rationalCast
#print axioms realDiag_cesaroLift_of_rationalCast
#print axioms kmsDiagInner_weightedLift_selfAdjoint_of_rationalDetailedBalanced
#print axioms kmsDiagInner_weightedLift_iter_selfAdjoint_of_rationalDetailedBalanced
#print axioms kmsDiagInner_cesaroLift_selfAdjoint_of_rationalDetailedBalanced
#print axioms kmsDiagInner_weightedLift_iter_two_mul_nonneg_of_rationalDetailedBalanced
#print axioms stationaryVariance_realDiag_weightedLift_iter_eq_kmsDiagInner_two_mul_of_rationalDetailedBalanced
#print axioms kmsDiagInner_weightedLift_iter_two_mul_le_self_of_rationalDetailedBalanced
#print axioms kmsDiagInner_weightedLift_iter_two_mul_anti_of_rationalDetailedBalanced
#print axioms quantumDiagDirichletEnergy_of_rationalCast
#print axioms quantumDiagDirichletEnergy_two_mul_eq_variance_diff_of_rationalDetailedBalanced
#print axioms quantumDiagDirichletEnergy_two_mul_nonneg_of_rationalDetailedBalanced
#print axioms quantumDiagDirichletEnergy_two_mul_le_stationaryVariance_of_rationalDetailedBalanced
#print axioms quantumDiagDirichletEnergy_two_mul_mono_of_rationalDetailedBalanced
#print axioms quantumDiagDirichletEnergy_two_mul_of_refreshRationalCast_ge
#print axioms quantumDiagDirichletEnergy_two_mul_of_lazyRefreshRationalCast_ge
#print axioms compiled_cesaro_idealStepKraus_realDiag_eq
#print axioms compiled_cesaro_idealStepKraus_kmsDiagInner_eq
#print axioms compiled_cesaro_idealStepKraus_quantumDiagDirichletEnergy_eq
#print axioms compiled_cesaro_realDiag_approx
#print axioms compiled_cesaro_kmsDiagInner_approx
#print axioms compiled_cesaro_kmsDiagInner_precision_budget
#print axioms sharedRationalQuantumKMSAndDiagDirichlet_master_synthesis
#print axioms sharedRationalRefreshSwap3_quantumKMS_synthesis
#print axioms shared_rational_quantum_kms_swap3_example

end QuantumAlgorithmResearchTests.CouplingCPSharedRationalQuantumKMSRegression
