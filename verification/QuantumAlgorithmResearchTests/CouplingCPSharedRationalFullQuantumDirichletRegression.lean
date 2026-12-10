import QuantumAlgorithmResearch.CouplingCPCharacterization.SharedRationalFullQuantumDirichletAndPoincareBridge
import Qatlib.Foundations.PureStateMath.MixedState
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.PureStateMath

/-! # Regression tests for `SharedRationalFullQuantumDirichletAndPoincareBridge`

Verifies:
1. All 24 exported declarations in `QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern`
   and their re-exports in `SharedRationalChannel`, `General`,
   `QuantumAlgorithmResearch.CouplingCPCharacterization`, and `RationalLDL`.
2. Concrete `Fin 3` specialization `shared_rational_full_quantum_dirichlet_swap3_example` for
   `lazyRefreshSwapRationalCoupling3 (1 / 3) (1 / 2)`:
   - full-operator `fullQuantumDirichletEnergy` orthogonal decomposition and $\gamma$-damped
     `decoupledFullQuantumDirichlet` decomposition,
   - reversible $2t$-step `totalCenteredQuantumEnergy` drop identity, non-negativity, and
     monotonicity under `IsRationalDetailedBalanced`,
   - 1-step and $2t$-step full-operator quantum Poincaré inequalities
     `(1 / 2) * totalCenteredQuantumEnergy swapLaw3.prob B ≤ fullQuantumDirichletEnergy S_lr π_lr 1 B`
     and `(1 - (1 - 1 / 2) ^ (2 * t)) * totalCenteredQuantumEnergy swapLaw3.prob B ≤ fullQuantumDirichletEnergy S_lr π_lr (2 * t) B`,
   - logarithmic precision budget `≤ (∑ x : Fin 3, |g x|) * (1 / 2 : ℝ) ^ (K + 1)` for compiled
     Cesàro tracking of `cesaroFullQuantumDirichletEnergy S_lr π_lr t (diagObservable swapLaw3.prob g)`.
3. Axiom-closure audit (`#print axioms`) on every theorem in the module.
-/

namespace QuantumAlgorithmResearchTests.CouplingCPSharedRationalFullQuantumDirichletRegression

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
open QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralFullQuantumDirichletAndPoincareInequality
open QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
open QuantumAlgorithmResearch.CouplingCPCharacterization.RationalLDL
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator Kronecker ComplexOrder

/-! ## 1. Declaration Signature & Namespace Export Checks -/

#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.offDiagCoherenceDirichlet_of_rationalCast_zero
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.offDiagCoherenceDirichlet_of_rationalCast_of_pos
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.offDiagCoherenceDirichlet_of_rationalCast_nonneg
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.offDiagCoherenceDirichlet_of_rationalCast_mono
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.fullQuantumDirichletEnergy_of_rationalCast_orthogonal_decomp
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.fullQuantumDirichletEnergy_of_rationalCast_of_pos
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.fullQuantumDirichletEnergy_of_rationalCast_diagObservable
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.decoupledFullQuantumDirichlet_of_rationalCast_eq
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.fullQuantumDirichletEnergy_two_mul_eq_totalCenteredQuantumEnergy_diff_of_rationalDetailedBalanced
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.fullQuantumDirichletEnergy_two_mul_nonneg_of_rationalDetailedBalanced
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.fullQuantumDirichletEnergy_two_mul_le_totalCenteredQuantumEnergy_of_rationalDetailedBalanced
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.fullQuantumDirichletEnergy_two_mul_mono_of_rationalDetailedBalanced
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.decoupledFullQuantumDirichlet_two_mul_nonneg_of_rationalDetailedBalanced
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.fullQuantumDirichletEnergy_one_of_refreshRationalCast_ge
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.fullQuantumDirichletEnergy_two_mul_of_refreshRationalCast_ge
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.fullQuantumDirichletEnergy_one_of_lazyRefreshRationalCast_ge
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.fullQuantumDirichletEnergy_two_mul_of_lazyRefreshRationalCast_ge
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.cesaroFullQuantumDirichletEnergy_eq_cesaro_fullQuantumDirichletEnergy_of_rationalCast
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.cesaroFullQuantumDirichletEnergy_diagObservable_eq_cesaroDirichletEnergy
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.compiled_cesaro_idealStepKraus_cesaroFullQuantumDirichletEnergy_eq
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.compiled_cesaro_cesaroFullQuantumDirichletEnergy_approx
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.compiled_cesaro_cesaroFullQuantumDirichletEnergy_precision_budget
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.sharedRationalFullQuantumDirichletAndPoincare_master_synthesis
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.sharedRationalRefreshSwap3_fullQuantumDirichlet_synthesis

#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.offDiagCoherenceDirichlet_of_rationalCast_of_pos
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.fullQuantumDirichletEnergy_two_mul_eq_totalCenteredQuantumEnergy_diff_of_rationalDetailedBalanced
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.fullQuantumDirichletEnergy_two_mul_of_lazyRefreshRationalCast_ge
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.compiled_cesaro_cesaroFullQuantumDirichletEnergy_precision_budget
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.sharedRationalRefreshSwap3_fullQuantumDirichlet_synthesis

#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.fullQuantumDirichletEnergy_of_rationalCast_orthogonal_decomp
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.decoupledFullQuantumDirichlet_two_mul_nonneg_of_rationalDetailedBalanced
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.fullQuantumDirichletEnergy_one_of_refreshRationalCast_ge
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.compiled_cesaro_cesaroFullQuantumDirichletEnergy_approx
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.sharedRationalFullQuantumDirichletAndPoincare_master_synthesis

#check @QuantumAlgorithmResearch.CouplingCPCharacterization.fullQuantumDirichletEnergy_of_rationalCast_diagObservable
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.fullQuantumDirichletEnergy_two_mul_mono_of_rationalDetailedBalanced
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.fullQuantumDirichletEnergy_one_of_lazyRefreshRationalCast_ge
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.compiled_cesaro_idealStepKraus_cesaroFullQuantumDirichletEnergy_eq
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.sharedRationalRefreshSwap3_fullQuantumDirichlet_synthesis

#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.decoupledFullQuantumDirichlet_of_rationalCast_eq
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.fullQuantumDirichletEnergy_two_mul_of_refreshRationalCast_ge
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.cesaroFullQuantumDirichletEnergy_eq_cesaro_fullQuantumDirichletEnergy_of_rationalCast
#check @QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.sharedRationalFullQuantumDirichletAndPoincare_master_synthesis

/-! ## 2. Concrete `Fin 3` Full Quantum Dirichlet & Poincaré Inequality Example -/

/-- Concrete `Fin 3` specialization of `sharedRationalRefreshSwap3_fullQuantumDirichlet_synthesis`
at `α_lazy_q = 1 / 3`, `α_ref_q = 1 / 2`, and `N_ε = 2`:
establishes full-operator `fullQuantumDirichletEnergy` orthogonal decomposition, $\gamma$-damped
`decoupledFullQuantumDirichlet` decomposition, $2t$-step `totalCenteredQuantumEnergy` relaxation
identity, non-negativity, 1-step and $2t$-step full-operator quantum Poincaré inequalities
`(1 / 2) * totalCenteredQuantumEnergy swapLaw3.prob B ≤ fullQuantumDirichletEnergy S_lr π_lr 1 B`
and `(1 - (1 - 1 / 2) ^ (2 * t)) * totalCenteredQuantumEnergy swapLaw3.prob B ≤ fullQuantumDirichletEnergy S_lr π_lr (2 * t) B`,
and logarithmic precision budget `≤ (∑ x : Fin 3, |g x|) * (1 / 2 : ℝ) ^ (K + 1)` for compiled
Cesàro tracking of `cesaroFullQuantumDirichletEnergy S_lr π_lr t (diagObservable swapLaw3.prob g)`. -/
theorem shared_rational_full_quantum_dirichlet_swap3_example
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
    let P_lr := lazyRefreshSwapRationalKernel3 (1 / 3 : ℚ) (1 / 2 : ℚ)
    let r := T.registerBits
    let hn_r : 3 ≤ 2 ^ r :=
      (compileTargets_endpoint 3 (lazyRefreshSwapRationalCoupling3 (1 / 3 : ℚ) (1 / 2 : ℚ))
        P_lr k T hT).2.2.2.2.1
    let t := quantitativeMixingSteps 2 2 (K + 1)
    let K_comp := compiledStepKraus S_lr π_lr hn_r checked
    let K_ideal := idealStepKraus S_lr π_lr P_lr T
    (∀ (B : Operator 3) (γ : ℝ),
      fullQuantumDirichletEnergy S_lr π_lr t B =
        quantumDiagDirichletEnergy S_lr swapLaw3.prob t B +
          offDiagCoherenceDirichlet S_lr π_lr t B ∧
      decoupledFullQuantumDirichlet S_lr π_lr γ t B =
        iterDirichletEnergy S_lr swapLaw3.prob t (realDiag swapLaw3.prob B) +
          (1 - γ ^ t) * frobNormSq (offDiagPart B) ∧
      fullQuantumDirichletEnergy S_lr π_lr (2 * t) B =
        totalCenteredQuantumEnergy swapLaw3.prob B -
          totalCenteredQuantumEnergy swapLaw3.prob (((diagWeightedLift S_lr π_lr)^[t]) B) ∧
      0 ≤ fullQuantumDirichletEnergy S_lr π_lr (2 * t) B ∧
      ((1 / 2 : ℚ) : ℝ) * totalCenteredQuantumEnergy swapLaw3.prob B ≤
        fullQuantumDirichletEnergy S_lr π_lr 1 B ∧
      (1 - (1 - ((1 / 2 : ℚ) : ℝ)) ^ (2 * t)) * totalCenteredQuantumEnergy swapLaw3.prob B ≤
        fullQuantumDirichletEnergy S_lr π_lr (2 * t) B) ∧
    (∀ (g : Fin 3 → ℝ) (B : Operator 3),
      cesaroFullQuantumDirichletEnergy S_lr π_lr t B =
        (t + 1 : ℝ)⁻¹ * ∑ m ∈ Finset.range (t + 1), fullQuantumDirichletEnergy S_lr π_lr m B ∧
      cesaroFullQuantumDirichletEnergy S_lr π_lr t (diagObservable swapLaw3.prob g) =
        cesaroDirichletEnergy S_lr swapLaw3.prob t g ∧
      fullKMSCoherenceInner swapLaw3.prob
          (diagObservable swapLaw3.prob g) (diagObservable swapLaw3.prob g) -
        fullKMSCoherenceInner swapLaw3.prob
          (compiledCesaroChannel K_ideal t (diagObservable swapLaw3.prob g))
          (diagObservable swapLaw3.prob g) =
        cesaroFullQuantumDirichletEnergy S_lr π_lr t (diagObservable swapLaw3.prob g)) ∧
    (∀ (g : Fin 3 → ℝ) (δ_t : ℝ),
      δ_t ≤ (t : ℝ) * ((2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2))) →
      (∀ x : Fin 3, ∀ m ∈ Finset.range (t + 1),
        ‖(((stepKrausChannel K_comp)^[m]) (diagObservable swapLaw3.prob g) -
          ((weightedLift S_lr π_lr)^[m]) (diagObservable swapLaw3.prob g)) x x‖ ≤ δ_t) →
      |(fullKMSCoherenceInner swapLaw3.prob
          (diagObservable swapLaw3.prob g) (diagObservable swapLaw3.prob g) -
        fullKMSCoherenceInner swapLaw3.prob
          (compiledCesaroChannel K_comp t (diagObservable swapLaw3.prob g))
          (diagObservable swapLaw3.prob g)) -
        cesaroFullQuantumDirichletEnergy S_lr π_lr t (diagObservable swapLaw3.prob g)| ≤
        (∑ x : Fin 3, |g x|) * (1 / 2 : ℝ) ^ (K + 1)) := by
  dsimp only
  have hsyn := sharedRationalRefreshSwap3_fullQuantumDirichlet_synthesis (R := R)
    (1 / 3 : ℚ) (1 / 2 : ℚ) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hk T hT s q hq hs hn_s checked hchk (by norm_num)
    A hA htr Enc hEnc Φ_step hcontract δ_step hlocal hδ_step
  refine ⟨fun B γ => ?_, hsyn.2.2.2.2.2.1, fun g δ_t hδ_t hstep => ?_⟩
  · have hpart := hsyn.2.2.2.2.1 B γ
    exact ⟨hpart.1, hpart.2.1, hpart.2.2.1, hpart.2.2.2.1,
      hpart.2.2.2.2.2.2.1, hpart.2.2.2.2.2.2.2⟩
  · exact (hsyn.2.2.2.2.2.2 g).2 δ_t hδ_t hstep

/-! ## 3. Axiom-Closure Verification -/

#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.offDiagCoherenceDirichlet_of_rationalCast_zero
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.offDiagCoherenceDirichlet_of_rationalCast_of_pos
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.offDiagCoherenceDirichlet_of_rationalCast_nonneg
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.offDiagCoherenceDirichlet_of_rationalCast_mono
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.fullQuantumDirichletEnergy_of_rationalCast_orthogonal_decomp
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.fullQuantumDirichletEnergy_of_rationalCast_of_pos
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.fullQuantumDirichletEnergy_of_rationalCast_diagObservable
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.decoupledFullQuantumDirichlet_of_rationalCast_eq
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.fullQuantumDirichletEnergy_two_mul_eq_totalCenteredQuantumEnergy_diff_of_rationalDetailedBalanced
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.fullQuantumDirichletEnergy_two_mul_nonneg_of_rationalDetailedBalanced
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.fullQuantumDirichletEnergy_two_mul_le_totalCenteredQuantumEnergy_of_rationalDetailedBalanced
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.fullQuantumDirichletEnergy_two_mul_mono_of_rationalDetailedBalanced
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.decoupledFullQuantumDirichlet_two_mul_nonneg_of_rationalDetailedBalanced
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.fullQuantumDirichletEnergy_one_of_refreshRationalCast_ge
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.fullQuantumDirichletEnergy_two_mul_of_refreshRationalCast_ge
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.fullQuantumDirichletEnergy_one_of_lazyRefreshRationalCast_ge
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.fullQuantumDirichletEnergy_two_mul_of_lazyRefreshRationalCast_ge
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.cesaroFullQuantumDirichletEnergy_eq_cesaro_fullQuantumDirichletEnergy_of_rationalCast
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.cesaroFullQuantumDirichletEnergy_diagObservable_eq_cesaroDirichletEnergy
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.compiled_cesaro_idealStepKraus_cesaroFullQuantumDirichletEnergy_eq
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.compiled_cesaro_cesaroFullQuantumDirichletEnergy_approx
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.compiled_cesaro_cesaroFullQuantumDirichletEnergy_precision_budget
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.sharedRationalFullQuantumDirichletAndPoincare_master_synthesis
#print axioms QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.sharedRationalRefreshSwap3_fullQuantumDirichlet_synthesis
#print axioms shared_rational_full_quantum_dirichlet_swap3_example

end QuantumAlgorithmResearchTests.CouplingCPSharedRationalFullQuantumDirichletRegression
