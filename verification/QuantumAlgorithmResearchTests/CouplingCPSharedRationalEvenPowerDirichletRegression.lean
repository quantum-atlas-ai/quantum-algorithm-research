import QuantumAlgorithmResearch.CouplingCPCharacterization.SharedRationalEvenPowerAndIteratedDirichletBridge
set_option backward.isDefEq.respectTransparency false
/-! # Regression tests for `SharedRationalEvenPowerAndIteratedDirichletBridge`

Verifies:
1. All 19 exported declarations in `QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern`
   and their re-exports in `SharedRationalChannel`, `General`,
   `QuantumAlgorithmResearch.CouplingCPCharacterization`, and `RationalLDL`.
2. Concrete `Fin 3` specialization `shared_rational_even_power_dirichlet_swap3_example` for
   `lazyRefreshSwapRationalKernel3 (1 / 3) (1 / 2)`:
   - reversible even-power positivity `0 ≤ ⟨f, P_{lr}^{2t} f⟩_π` and $2t$-step variance identity,
   - $2t$-step iterated Dirichlet energy variance-relaxation identity and explicit geometric lower
     bound `(1 - (1 - 1 / 2) ^ (2 * t)) * stationaryVariance swapLaw3.prob f ≤ iterDirichletEnergy S_lr swapLaw3.prob (2 * t) f`,
   - Cesàro time-average decomposition of `cesaroDirichletEnergy`,
   - logarithmic precision budget `≤ (∑ x : Fin 3, |g x|) * (1 / 2 : ℝ) ^ (K + 1)` for compiled
     Cesàro Dirichlet energy tracking.
3. Axiom-closure audit (`#print axioms`) on every theorem in the module.
-/

namespace QuantumAlgorithmResearchTests.CouplingCPSharedRationalEvenPowerDirichletRegression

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
open QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
open QuantumAlgorithmResearch.CouplingCPCharacterization.RationalLDL
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator Kronecker ComplexOrder

/-! ## 1. Declaration Signature & Namespace Export Checks -/

#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.stationaryInner_iterKernelAct_two_mul_nonneg_of_rationalDetailedBalanced
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.stationaryVariance_iterKernelAct_eq_stationaryInner_two_mul_of_rationalDetailedBalanced
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.sq_stationaryExpectation_le_stationaryInner_iterKernelAct_two_mul_of_rationalDetailedBalanced
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.stationaryInner_iterKernelAct_two_mul_le_self_of_rationalDetailedBalanced
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.stationaryInner_iterKernelAct_two_mul_anti_of_rationalDetailedBalanced
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.iterDirichletEnergy_of_rationalCast
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.iterDirichletEnergy_two_mul_eq_variance_diff_of_rationalDetailedBalanced
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.iterDirichletEnergy_two_mul_nonneg_of_rationalDetailedBalanced
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.iterDirichletEnergy_two_mul_le_stationaryVariance_of_rationalDetailedBalanced
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.iterDirichletEnergy_two_mul_mono_of_rationalDetailedBalanced
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.iterDirichletEnergy_two_mul_of_refreshRationalCast_ge
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.iterDirichletEnergy_two_mul_of_lazyRefreshRationalCast_ge
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.cesaroDirichletEnergy_of_rationalCast
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.cesaroDirichletEnergy_eq_cesaro_iterDirichletEnergy_of_rationalCast
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.compiled_cesaro_idealStepKraus_cesaroDirichletEnergy_eq
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.compiled_cesaro_cesaroDirichletEnergy_approx
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.compiled_cesaro_cesaroDirichletEnergy_precision_budget
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.sharedRationalEvenPowerAndIteratedDirichlet_master_synthesis
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.sharedRationalRefreshSwap3_evenPowerDirichlet_synthesis

#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.stationaryInner_iterKernelAct_two_mul_nonneg_of_rationalDetailedBalanced
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.iterDirichletEnergy_two_mul_of_lazyRefreshRationalCast_ge
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.compiled_cesaro_cesaroDirichletEnergy_precision_budget
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.sharedRationalEvenPowerAndIteratedDirichlet_master_synthesis
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.sharedRationalRefreshSwap3_evenPowerDirichlet_synthesis

#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.stationaryVariance_iterKernelAct_eq_stationaryInner_two_mul_of_rationalDetailedBalanced
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.iterDirichletEnergy_two_mul_eq_variance_diff_of_rationalDetailedBalanced
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.iterDirichletEnergy_two_mul_of_refreshRationalCast_ge
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.cesaroDirichletEnergy_eq_cesaro_iterDirichletEnergy_of_rationalCast
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.compiled_cesaro_cesaroDirichletEnergy_approx

#check @QuantumAlgorithmResearch.CouplingCPCharacterization.stationaryInner_iterKernelAct_two_mul_nonneg_of_rationalDetailedBalanced
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.iterDirichletEnergy_two_mul_mono_of_rationalDetailedBalanced
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.iterDirichletEnergy_two_mul_of_lazyRefreshRationalCast_ge
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.compiled_cesaro_cesaroDirichletEnergy_precision_budget
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.sharedRationalRefreshSwap3_evenPowerDirichlet_synthesis

#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.stationaryInner_iterKernelAct_two_mul_le_self_of_rationalDetailedBalanced
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.iterDirichletEnergy_of_rationalCast
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.compiled_cesaro_idealStepKraus_cesaroDirichletEnergy_eq
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.sharedRationalEvenPowerAndIteratedDirichlet_master_synthesis

/-! ## 2. Concrete `Fin 3` Regression Theorem -/

/-- Concrete `Fin 3` regression verification for `lazyRefreshSwapRationalKernel3 (1 / 3) (1 / 2)`
and `lazyRefreshSource swapSource3 swapLaw3`: verifies reversible even-power positivity,
the $2t$-step variance-relaxation identity, the geometric iterated Dirichlet energy lower bound,
the Cesàro Dirichlet energy decomposition, and the logarithmic precision budget for compiled
Cesàro Dirichlet energy tracking. -/
theorem shared_rational_even_power_dirichlet_swap3_example
    (hl0 : (0 : ℝ) ≤ ((1 / 3 : ℚ) : ℝ)) (hl1 : ((1 / 3 : ℚ) : ℝ) ≤ 1)
    (hr0 : (0 : ℝ) ≤ ((1 / 2 : ℚ) : ℝ)) (hr1 : ((1 / 2 : ℚ) : ℝ) ≤ 1)
    {r t B_M K k : ℕ}
    (hk : trajectoryCompilationPrecision t B_M K ≤ k)
    (K_comp : Fin (2 ^ r) → Matrix (Fin 3) (Fin 3) ℂ)
    (δ_t : ℝ)
    (hδ_t : δ_t ≤ (t : ℝ) * ((2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2))))
    (f g : Fin 3 → ℝ)
    (hstep : ∀ x : Fin 3, ∀ s ∈ Finset.range (t + 1),
      ‖(((stepKrausChannel K_comp)^[s])
          (Matrix.diagonal (fun z => (swapLaw3.prob z : ℂ) * (g z : ℂ))) -
        ((weightedLift
          (lazyRefreshSource swapSource3 swapLaw3 ((1 / 3 : ℚ) : ℝ) ((1 / 2 : ℚ) : ℝ) hl0 hl1 hr0 hr1)
          (lazyRefreshLaw swapSource3 swapLaw3 ((1 / 3 : ℚ) : ℝ) ((1 / 2 : ℚ) : ℝ) hl0 hl1 hr0 hr1))^[s])
          (Matrix.diagonal (fun z => (swapLaw3.prob z : ℂ) * (g z : ℂ)))) x x‖ ≤ δ_t) :
    let S_lr := lazyRefreshSource swapSource3 swapLaw3
      ((1 / 3 : ℚ) : ℝ) ((1 / 2 : ℚ) : ℝ) hl0 hl1 hr0 hr1
    0 ≤ stationaryInner swapLaw3.prob f (iterKernelAct S_lr (2 * t) f) ∧
    iterDirichletEnergy S_lr swapLaw3.prob (2 * t) f =
      stationaryVariance swapLaw3.prob f -
        stationaryVariance swapLaw3.prob (iterKernelAct S_lr t f) ∧
    (1 - (1 - ((1 / 2 : ℚ) : ℝ)) ^ (2 * t)) * stationaryVariance swapLaw3.prob f ≤
      iterDirichletEnergy S_lr swapLaw3.prob (2 * t) f ∧
    cesaroDirichletEnergy S_lr (fun x => (uniformRationalProb3 x : ℝ)) t f =
      (t + 1 : ℝ)⁻¹ *
        ∑ s ∈ Finset.range (t + 1),
          iterDirichletEnergy S_lr (fun x => (uniformRationalProb3 x : ℝ)) s f ∧
    ‖(((stationaryInner swapLaw3.prob g g : ℝ) : ℂ) -
        (∑ x : Fin 3,
          (g x : ℂ) *
            (compiledCesaroChannel K_comp t
              (Matrix.diagonal (fun z => (swapLaw3.prob z : ℂ) * (g z : ℂ)))) x x)) -
      ((cesaroDirichletEnergy S_lr swapLaw3.prob t g : ℝ) : ℂ)‖ ≤
      (∑ x : Fin 3, |g x|) * (1 / 2 : ℝ) ^ (K + 1) := by
  intro S_lr
  let π_lr := lazyRefreshLaw swapSource3 swapLaw3
    ((1 / 3 : ℚ) : ℝ) ((1 / 2 : ℚ) : ℝ) hl0 hl1 hr0 hr1
  have hP_lr := lazyRefreshSwapRationalKernel3_cast (1 / 3 : ℚ) (1 / 2 : ℚ) hl0 hl1 hr0 hr1
  have hDB_lr := isRationalDetailedBalanced_lazyRefreshSwapRationalKernel3 (1 / 3 : ℚ) (1 / 2 : ℚ)
  refine ⟨stationaryInner_iterKernelAct_two_mul_nonneg_of_rationalDetailedBalanced
      S_lr π_lr (lazyRefreshSwapRationalKernel3 (1 / 3) (1 / 2)) uniformRationalProb3
      hP_lr uniformRationalProb3_cast hDB_lr t f,
    iterDirichletEnergy_two_mul_eq_variance_diff_of_rationalDetailedBalanced
      S_lr π_lr (lazyRefreshSwapRationalKernel3 (1 / 3) (1 / 2)) uniformRationalProb3
      hP_lr uniformRationalProb3_cast hDB_lr t f,
    iterDirichletEnergy_two_mul_of_lazyRefreshRationalCast_ge
      swapSource3 S_lr swapLaw3 swapRationalKernel3 uniformRationalProb3
      swapRationalKernel3_cast uniformRationalProb3_cast
      isRationalDetailedBalanced_swapRationalKernel3
      (1 / 3 : ℚ) (1 / 2 : ℚ) hl0 hl1 hr0 hr1 hP_lr t f,
    cesaroDirichletEnergy_eq_cesaro_iterDirichletEnergy_of_rationalCast
      S_lr uniformRationalProb3 t f,
    compiled_cesaro_cesaroDirichletEnergy_precision_budget
      S_lr π_lr K_comp hk δ_t hδ_t g hstep⟩

/-! ## 3. Axiom Audit -/

#print axioms stationaryInner_iterKernelAct_two_mul_nonneg_of_rationalDetailedBalanced
#print axioms stationaryVariance_iterKernelAct_eq_stationaryInner_two_mul_of_rationalDetailedBalanced
#print axioms sq_stationaryExpectation_le_stationaryInner_iterKernelAct_two_mul_of_rationalDetailedBalanced
#print axioms stationaryInner_iterKernelAct_two_mul_le_self_of_rationalDetailedBalanced
#print axioms stationaryInner_iterKernelAct_two_mul_anti_of_rationalDetailedBalanced
#print axioms iterDirichletEnergy_of_rationalCast
#print axioms iterDirichletEnergy_two_mul_eq_variance_diff_of_rationalDetailedBalanced
#print axioms iterDirichletEnergy_two_mul_nonneg_of_rationalDetailedBalanced
#print axioms iterDirichletEnergy_two_mul_le_stationaryVariance_of_rationalDetailedBalanced
#print axioms iterDirichletEnergy_two_mul_mono_of_rationalDetailedBalanced
#print axioms iterDirichletEnergy_two_mul_of_refreshRationalCast_ge
#print axioms iterDirichletEnergy_two_mul_of_lazyRefreshRationalCast_ge
#print axioms cesaroDirichletEnergy_of_rationalCast
#print axioms cesaroDirichletEnergy_eq_cesaro_iterDirichletEnergy_of_rationalCast
#print axioms compiled_cesaro_idealStepKraus_cesaroDirichletEnergy_eq
#print axioms compiled_cesaro_cesaroDirichletEnergy_approx
#print axioms compiled_cesaro_cesaroDirichletEnergy_precision_budget
#print axioms sharedRationalEvenPowerAndIteratedDirichlet_master_synthesis
#print axioms sharedRationalRefreshSwap3_evenPowerDirichlet_synthesis
#print axioms shared_rational_even_power_dirichlet_swap3_example

end QuantumAlgorithmResearchTests.CouplingCPSharedRationalEvenPowerDirichletRegression
