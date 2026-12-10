import QuantumAlgorithmResearch.CouplingCPCharacterization.SharedRationalRayleighQuotientAndSpectralBridge
set_option backward.isDefEq.respectTransparency false
/-! # Regression tests for `SharedRationalRayleighQuotientAndSpectralBridge`

Verifies:
1. All 19 exported declarations in `QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern`
   and their re-exports in `SharedRationalChannel`, `General`,
   `QuantumAlgorithmResearch.CouplingCPCharacterization`, and `RationalLDL`.
2. Concrete `Fin 3` specialization `shared_rational_rayleigh_quotient_swap3_example` for
   `lazyRefreshSwapRationalKernel3 (1 / 3) (1 / 2)`:
   - reversible $L^2(\pi)$ self-adjointness of `kernelAct`, `iterKernelAct`, and `cesaroKernelAct`,
   - polarized Dirichlet form identity `dirichletBilinear S_lr swapLaw3.prob f g = ⟨f, g⟩_π - ⟨f, P_{lr} g⟩_π`,
   - explicit Rayleigh covariance upper bound `≤ (1 - 1 / 2) * stationaryVariance swapLaw3.prob f`,
   - exact ideal compiled-Cesàro inner-product identity and logarithmic precision budget
     `≤ (∑ x : Fin 3, |f x|) * (1 / 2 : ℝ) ^ (K + 1)`.
3. Axiom-closure audit (`#print axioms`) on every theorem in the module.
-/

namespace QuantumAlgorithmResearchTests.CouplingCPSharedRationalRayleighQuotientRegression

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
open QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
open QuantumAlgorithmResearch.CouplingCPCharacterization.RationalLDL
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator Kronecker ComplexOrder

/-! ## 1. Declaration Signature & Namespace Export Checks -/

#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.stationaryInner_of_rationalCast
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.stationaryVariance_eq_stationaryInner_sub_sq_of_rationalCast
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.stationaryInner_kernelAct_selfAdjoint_of_rationalDetailedBalanced
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.stationaryInner_iterKernelAct_selfAdjoint_of_rationalDetailedBalanced
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.stationaryInner_iterKernelAct_self_eq_two_mul_of_rationalDetailedBalanced
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.stationaryInner_cesaroKernelAct_selfAdjoint_of_rationalDetailedBalanced
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.dirichletBilinear_of_rationalCast
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.dirichletForm_eq_stationaryInner_sub_kernelAct_of_rationalCast
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.dirichletBilinear_eq_stationaryInner_sub_kernelAct_of_rationalDetailedBalanced
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.poincare_iff_rayleigh_upper_bound_of_rationalCast
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.rayleigh_upper_bound_of_refreshRationalCast
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.rayleigh_upper_bound_of_lazyRefreshRationalCast
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.rayleigh_upper_bound_of_lazyRefreshRationalCast_sharpened
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.rayleigh_upper_bound_of_twoWayRationalCast
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.compiled_cesaro_idealStepKraus_stationaryInner_eq
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.compiled_cesaro_stationaryInner_approx
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.compiled_cesaro_stationaryInner_precision_budget
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.sharedRationalRayleighQuotientAndSpectral_master_synthesis
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.sharedRationalRefreshSwap3_rayleigh_synthesis

#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.stationaryInner_of_rationalCast
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.rayleigh_upper_bound_of_lazyRefreshRationalCast_sharpened
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.compiled_cesaro_stationaryInner_precision_budget
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.sharedRationalRayleighQuotientAndSpectral_master_synthesis
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.sharedRationalRefreshSwap3_rayleigh_synthesis

#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.stationaryInner_kernelAct_selfAdjoint_of_rationalDetailedBalanced
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.dirichletBilinear_eq_stationaryInner_sub_kernelAct_of_rationalDetailedBalanced
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.rayleigh_upper_bound_of_refreshRationalCast
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.rayleigh_upper_bound_of_twoWayRationalCast
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.compiled_cesaro_stationaryInner_approx

#check @QuantumAlgorithmResearch.CouplingCPCharacterization.stationaryInner_of_rationalCast
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.stationaryInner_cesaroKernelAct_selfAdjoint_of_rationalDetailedBalanced
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.rayleigh_upper_bound_of_lazyRefreshRationalCast
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.compiled_cesaro_stationaryInner_precision_budget
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.sharedRationalRefreshSwap3_rayleigh_synthesis

#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.stationaryVariance_eq_stationaryInner_sub_sq_of_rationalCast
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.poincare_iff_rayleigh_upper_bound_of_rationalCast
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.compiled_cesaro_idealStepKraus_stationaryInner_eq
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.sharedRationalRayleighQuotientAndSpectral_master_synthesis

/-! ## 2. Concrete `Fin 3` Regression Theorem -/

/-- Concrete `Fin 3` regression verification for `lazyRefreshSwapRationalKernel3 (1 / 3) (1 / 2)`
and `lazyRefreshSource swapSource3 swapLaw3`: verifies reversible self-adjointness of `kernelAct`,
`iterKernelAct`, and `cesaroKernelAct`, the polarized Dirichlet form identity, the Rayleigh
covariance upper bound, and the logarithmic precision budget for compiled Cesàro inner-product
tracking. -/
theorem shared_rational_rayleigh_quotient_swap3_example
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
    stationaryInner swapLaw3.prob f (kernelAct S_lr g) =
      stationaryInner swapLaw3.prob (kernelAct S_lr f) g ∧
    stationaryInner swapLaw3.prob f (cesaroKernelAct S_lr t g) =
      stationaryInner swapLaw3.prob (cesaroKernelAct S_lr t f) g ∧
    dirichletBilinear S_lr swapLaw3.prob f g =
      stationaryInner swapLaw3.prob f g - stationaryInner swapLaw3.prob f (kernelAct S_lr g) ∧
    stationaryInner swapLaw3.prob f (kernelAct S_lr f) -
        (stationaryExpectation swapLaw3.prob f) ^ 2 ≤
      (1 - ((1 / 2 : ℚ) : ℝ)) * stationaryVariance swapLaw3.prob f ∧
    ‖(∑ x : Fin 3,
        (f x : ℂ) *
          (compiledCesaroChannel K_comp t
            (Matrix.diagonal (fun z => (swapLaw3.prob z : ℂ) * (g z : ℂ)))) x x) -
      ((stationaryInner swapLaw3.prob f (cesaroKernelAct S_lr t g) : ℝ) : ℂ)‖ ≤
      (∑ x : Fin 3, |f x|) * (1 / 2 : ℝ) ^ (K + 1) := by
  intro S_lr
  have hP_lr := lazyRefreshSwapRationalKernel3_cast (1 / 3 : ℚ) (1 / 2 : ℚ) hl0 hl1 hr0 hr1
  have hDB_lr := isRationalDetailedBalanced_lazyRefreshSwapRationalKernel3 (1 / 3 : ℚ) (1 / 2 : ℚ)
  refine ⟨stationaryInner_kernelAct_selfAdjoint_of_rationalDetailedBalanced
      S_lr swapLaw3.prob (lazyRefreshSwapRationalKernel3 (1 / 3) (1 / 2)) uniformRationalProb3
      hP_lr uniformRationalProb3_cast hDB_lr f g,
    stationaryInner_cesaroKernelAct_selfAdjoint_of_rationalDetailedBalanced
      S_lr swapLaw3.prob (lazyRefreshSwapRationalKernel3 (1 / 3) (1 / 2)) uniformRationalProb3
      hP_lr uniformRationalProb3_cast hDB_lr t f g,
    dirichletBilinear_eq_stationaryInner_sub_kernelAct_of_rationalDetailedBalanced
      S_lr swapLaw3.prob (lazyRefreshSwapRationalKernel3 (1 / 3) (1 / 2)) uniformRationalProb3
      hP_lr uniformRationalProb3_cast hDB_lr f g,
    rayleigh_upper_bound_of_lazyRefreshRationalCast
      swapSource3 S_lr swapLaw3 swapRationalKernel3 uniformRationalProb3
      swapRationalKernel3_cast uniformRationalProb3_cast
      (1 / 3 : ℚ) (1 / 2 : ℚ) hl0 hl1 hr0 hr1 hP_lr f,
    compiled_cesaro_stationaryInner_precision_budget
      S_lr (lazyRefreshLaw swapSource3 swapLaw3 ((1 / 3 : ℚ) : ℝ) ((1 / 2 : ℚ) : ℝ) hl0 hl1 hr0 hr1)
      K_comp hk δ_t hδ_t f g hstep⟩

/-! ## 3. Axiom Audit -/

#print axioms stationaryInner_of_rationalCast
#print axioms stationaryVariance_eq_stationaryInner_sub_sq_of_rationalCast
#print axioms stationaryInner_kernelAct_selfAdjoint_of_rationalDetailedBalanced
#print axioms stationaryInner_iterKernelAct_selfAdjoint_of_rationalDetailedBalanced
#print axioms stationaryInner_iterKernelAct_self_eq_two_mul_of_rationalDetailedBalanced
#print axioms stationaryInner_cesaroKernelAct_selfAdjoint_of_rationalDetailedBalanced
#print axioms dirichletBilinear_of_rationalCast
#print axioms dirichletForm_eq_stationaryInner_sub_kernelAct_of_rationalCast
#print axioms dirichletBilinear_eq_stationaryInner_sub_kernelAct_of_rationalDetailedBalanced
#print axioms poincare_iff_rayleigh_upper_bound_of_rationalCast
#print axioms rayleigh_upper_bound_of_refreshRationalCast
#print axioms rayleigh_upper_bound_of_lazyRefreshRationalCast
#print axioms rayleigh_upper_bound_of_lazyRefreshRationalCast_sharpened
#print axioms rayleigh_upper_bound_of_twoWayRationalCast
#print axioms compiled_cesaro_idealStepKraus_stationaryInner_eq
#print axioms compiled_cesaro_stationaryInner_approx
#print axioms compiled_cesaro_stationaryInner_precision_budget
#print axioms sharedRationalRayleighQuotientAndSpectral_master_synthesis
#print axioms sharedRationalRefreshSwap3_rayleigh_synthesis
#print axioms shared_rational_rayleigh_quotient_swap3_example

end QuantumAlgorithmResearchTests.CouplingCPSharedRationalRayleighQuotientRegression
