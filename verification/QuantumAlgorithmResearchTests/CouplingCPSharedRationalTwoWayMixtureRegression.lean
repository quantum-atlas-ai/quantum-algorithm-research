import QuantumAlgorithmResearch.CouplingCPCharacterization.SharedRationalTwoWayMixtureAndCesaroBridge
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.AdaptiveCP.BranchTrace

/-! # Regression tests for `SharedRationalTwoWayMixtureAndCesaroBridge`

Strict regression coverage (`set_option warningAsError true`, `set_option autoImplicit false`)
for Wave 18A (`SharedRationalTwoWayMixtureAndCesaroBridge.lean`):
1. Type-signature `#check` assertions for all 17 exported declarations across
   `QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern`,
   `QuantumAlgorithmResearch.CouplingCPCharacterization.General.SharedRationalChannel`,
   `QuantumAlgorithmResearch.CouplingCPCharacterization.General`,
   `QuantumAlgorithmResearch.CouplingCPCharacterization`, and
   `QuantumAlgorithmResearch.CouplingCPCharacterization.RationalLDL`.
2. Concrete `Fin 3` regression theorem `shared_rational_twoWay_swap_coalescing3_example`
   exercising `kernelAct_of_twoWayRationalCast`,
   `stationaryExpectation_kernelAct_of_twoWayRationalCast`,
   `stationaryVariance_kernelAct_of_twoWayRationalCast_diff_eq`,
   `stationaryVariance_kernelAct_of_twoWayRationalCast_le`,
   `dirichletForm_of_twoWayRationalCast`,
   `diagPart_weightedLift_of_twoWayRationalCast`,
   `offDiagPart_weightedLift_of_twoWayRationalCast`,
   `frobeniusNormSq_offDiagPart_weightedLift_of_twoWayRationalCast_le`,
   `compiled_stepKraus_twoWay_diagPart_approx`, and
   `compiled_stepKraus_twoWay_offDiagPart_approx` on `swapSource3` and `coalescingSource`.
3. `#print axioms` audit on all 17 module declarations and the concrete regression theorem.
-/

namespace QuantumAlgorithmResearchTests.CouplingCPSharedRationalTwoWayMixtureRegression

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
open QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
open QuantumAlgorithmResearch.CouplingCPCharacterization.RationalLDL
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator Kronecker ComplexOrder

/-! ## Part 1: Type-Signature `#check` Assertions -/

#check (kernelAct_of_twoWayRationalCast :
  ∀ {n : ℕ}
    (S₀ S₁ : CouplingSource (Fin n))
    (α_q : ℚ) (hα0 : 0 ≤ (α_q : ℝ)) (hα1 : (α_q : ℝ) ≤ 1)
    (f : Fin n → ℝ) (x : Fin n),
    kernelAct (twoWaySource S₀ S₁ (α_q : ℝ) hα0 hα1) f x =
      (1 - (α_q : ℝ)) * kernelAct S₀ f x + (α_q : ℝ) * kernelAct S₁ f x)

#check (stationaryExpectation_kernelAct_of_twoWayRationalCast :
  ∀ {n : ℕ}
    (S₀ S₁ : CouplingSource (Fin n))
    (α_q : ℚ) (hα0 : 0 ≤ (α_q : ℝ)) (hα1 : (α_q : ℝ) ≤ 1)
    (π₀ : StationaryLaw S₀) (π₁ : StationaryLaw S₁),
    π₀.prob = π₁.prob →
    ∀ f : Fin n → ℝ,
      stationaryExpectation π₀.prob (kernelAct (twoWaySource S₀ S₁ (α_q : ℝ) hα0 hα1) f) =
        stationaryExpectation π₀.prob f)

#check (stationaryVariance_kernelAct_of_twoWayRationalCast_diff_eq :
  ∀ {n : ℕ}
    (S₀ S₁ : CouplingSource (Fin n))
    (α_q : ℚ) (hα0 : 0 ≤ (α_q : ℝ)) (hα1 : (α_q : ℝ) ≤ 1)
    (π₀ : StationaryLaw S₀) (π₁ : StationaryLaw S₁),
    π₀.prob = π₁.prob →
    ∀ f : Fin n → ℝ,
      (1 - (α_q : ℝ)) * stationaryVariance π₀.prob (kernelAct S₀ f) +
          (α_q : ℝ) * stationaryVariance π₀.prob (kernelAct S₁ f) -
          stationaryVariance π₀.prob (kernelAct (twoWaySource S₀ S₁ (α_q : ℝ) hα0 hα1) f) =
        (α_q : ℝ) * (1 - (α_q : ℝ)) *
          ∑ x : Fin n, π₀.prob x * (kernelAct S₀ f x - kernelAct S₁ f x) ^ 2)

#check (stationaryVariance_kernelAct_of_twoWayRationalCast_le :
  ∀ {n : ℕ}
    (S₀ S₁ : CouplingSource (Fin n))
    (α_q : ℚ) (hα0 : 0 ≤ (α_q : ℝ)) (hα1 : (α_q : ℝ) ≤ 1)
    (π₀ : StationaryLaw S₀) (π₁ : StationaryLaw S₁),
    π₀.prob = π₁.prob →
    ∀ f : Fin n → ℝ,
      stationaryVariance π₀.prob (kernelAct (twoWaySource S₀ S₁ (α_q : ℝ) hα0 hα1) f) ≤
        (1 - (α_q : ℝ)) * stationaryVariance π₀.prob (kernelAct S₀ f) +
          (α_q : ℝ) * stationaryVariance π₀.prob (kernelAct S₁ f))

#check (stationaryVariance_kernelAct_of_twoWayRationalCast_le_of_contraction :
  ∀ {n : ℕ}
    (S₀ S₁ : CouplingSource (Fin n))
    (α_q : ℚ) (hα0 : 0 ≤ (α_q : ℝ)) (hα1 : (α_q : ℝ) ≤ 1)
    (π₀ : StationaryLaw S₀) (π₁ : StationaryLaw S₁),
    π₀.prob = π₁.prob →
    ∀ {c₀ c₁ : ℝ} {f : Fin n → ℝ},
      stationaryVariance π₀.prob (kernelAct S₀ f) ≤ c₀ * stationaryVariance π₀.prob f →
      stationaryVariance π₀.prob (kernelAct S₁ f) ≤ c₁ * stationaryVariance π₀.prob f →
      stationaryVariance π₀.prob (kernelAct (twoWaySource S₀ S₁ (α_q : ℝ) hα0 hα1) f) ≤
        ((1 - (α_q : ℝ)) * c₀ + (α_q : ℝ) * c₁) * stationaryVariance π₀.prob f)

#check (dirichletForm_of_twoWayRationalCast :
  ∀ {n : ℕ}
    (S₀ S₁ : CouplingSource (Fin n))
    (α_q : ℚ) (hα0 : 0 ≤ (α_q : ℝ)) (hα1 : (α_q : ℝ) ≤ 1)
    (π_q : Fin n → ℚ) (f : Fin n → ℝ),
    dirichletForm (twoWaySource S₀ S₁ (α_q : ℝ) hα0 hα1) (fun x => (π_q x : ℝ)) f =
      (1 - (α_q : ℝ)) * dirichletForm S₀ (fun x => (π_q x : ℝ)) f +
        (α_q : ℝ) * dirichletForm S₁ (fun x => (π_q x : ℝ)) f)

#check (poincare_inequality_of_twoWayRationalCast :
  ∀ {n : ℕ}
    (S₀ S₁ : CouplingSource (Fin n))
    (α_q : ℚ) (hα0 : 0 ≤ (α_q : ℝ)) (hα1 : (α_q : ℝ) ≤ 1)
    (π_q : Fin n → ℚ) {γ₀ γ₁ : ℝ} {f : Fin n → ℝ},
    γ₀ * stationaryVariance (fun x => (π_q x : ℝ)) f ≤
      dirichletForm S₀ (fun x => (π_q x : ℝ)) f →
    γ₁ * stationaryVariance (fun x => (π_q x : ℝ)) f ≤
      dirichletForm S₁ (fun x => (π_q x : ℝ)) f →
    ((1 - (α_q : ℝ)) * γ₀ + (α_q : ℝ) * γ₁) *
        stationaryVariance (fun x => (π_q x : ℝ)) f ≤
      dirichletForm (twoWaySource S₀ S₁ (α_q : ℝ) hα0 hα1) (fun x => (π_q x : ℝ)) f)

#check (poincare_inequality_of_twoWayRationalCast_left :
  ∀ {n : ℕ}
    (S₀ S₁ : CouplingSource (Fin n))
    (α_q : ℚ) (hα0 : 0 ≤ (α_q : ℝ)) (hα1 : (α_q : ℝ) ≤ 1)
    {π_q : Fin n → ℚ},
    (∀ x : Fin n, 0 ≤ (π_q x : ℝ)) →
    ∀ {γ₀ : ℝ} {f : Fin n → ℝ},
      γ₀ * stationaryVariance (fun x => (π_q x : ℝ)) f ≤
        dirichletForm S₀ (fun x => (π_q x : ℝ)) f →
      ((1 - (α_q : ℝ)) * γ₀) * stationaryVariance (fun x => (π_q x : ℝ)) f ≤
        dirichletForm (twoWaySource S₀ S₁ (α_q : ℝ) hα0 hα1) (fun x => (π_q x : ℝ)) f)

#check (poincare_inequality_of_twoWayRationalCast_right :
  ∀ {n : ℕ}
    (S₀ S₁ : CouplingSource (Fin n))
    (α_q : ℚ) (hα0 : 0 ≤ (α_q : ℝ)) (hα1 : (α_q : ℝ) ≤ 1)
    {π_q : Fin n → ℚ},
    (∀ x : Fin n, 0 ≤ (π_q x : ℝ)) →
    ∀ {γ₁ : ℝ} {f : Fin n → ℝ},
      γ₁ * stationaryVariance (fun x => (π_q x : ℝ)) f ≤
        dirichletForm S₁ (fun x => (π_q x : ℝ)) f →
      ((α_q : ℝ) * γ₁) * stationaryVariance (fun x => (π_q x : ℝ)) f ≤
        dirichletForm (twoWaySource S₀ S₁ (α_q : ℝ) hα0 hα1) (fun x => (π_q x : ℝ)) f)

#check (diagPart_weightedLift_of_twoWayRationalCast :
  ∀ {n : ℕ}
    (S₀ S₁ : CouplingSource (Fin n))
    (α_q : ℚ) (hα0 : 0 ≤ (α_q : ℝ)) (hα1 : (α_q : ℝ) ≤ 1)
    (π₀ : StationaryLaw S₀) (π₁ : StationaryLaw S₁) (hprob : π₀.prob = π₁.prob)
    (A : Matrix (Fin n) (Fin n) ℂ),
    diagPart (weightedLift (twoWaySource S₀ S₁ (α_q : ℝ) hα0 hα1)
        (twoWayLaw S₀ S₁ (α_q : ℝ) hα0 hα1 π₀ π₁ hprob) A) =
      (((1 - (α_q : ℝ)) : ℝ) : ℂ) • diagPart (weightedLift S₀ π₀ A) +
        ((α_q : ℝ) : ℂ) • diagPart (weightedLift S₁ π₁ A))

#check (offDiagPart_weightedLift_of_twoWayRationalCast :
  ∀ {n : ℕ}
    (S₀ S₁ : CouplingSource (Fin n))
    (α_q : ℚ) (hα0 : 0 ≤ (α_q : ℝ)) (hα1 : (α_q : ℝ) ≤ 1)
    (π₀ : StationaryLaw S₀) (π₁ : StationaryLaw S₁) (hprob : π₀.prob = π₁.prob)
    (A : Matrix (Fin n) (Fin n) ℂ),
    offDiagPart (weightedLift (twoWaySource S₀ S₁ (α_q : ℝ) hα0 hα1)
        (twoWayLaw S₀ S₁ (α_q : ℝ) hα0 hα1 π₀ π₁ hprob) A) =
      (((1 - (α_q : ℝ)) : ℝ) : ℂ) • offDiagPart (weightedLift S₀ π₀ A) +
        ((α_q : ℝ) : ℂ) • offDiagPart (weightedLift S₁ π₁ A))

#check (frobeniusNormSq_offDiagPart_weightedLift_of_twoWayRationalCast_le :
  ∀ {n : ℕ}
    (S₀ S₁ : CouplingSource (Fin n))
    (α_q : ℚ) (hα0 : 0 ≤ (α_q : ℝ)) (hα1 : (α_q : ℝ) ≤ 1)
    (π₀ : StationaryLaw S₀) (π₁ : StationaryLaw S₁) (hprob : π₀.prob = π₁.prob)
    (A : Matrix (Fin n) (Fin n) ℂ),
    frobeniusNormSq
        (offDiagPart (weightedLift (twoWaySource S₀ S₁ (α_q : ℝ) hα0 hα1)
          (twoWayLaw S₀ S₁ (α_q : ℝ) hα0 hα1 π₀ π₁ hprob) A)) ≤
      (1 - (α_q : ℝ)) * frobeniusNormSq (offDiagPart (weightedLift S₀ π₀ A)) +
        (α_q : ℝ) * frobeniusNormSq (offDiagPart (weightedLift S₁ π₁ A)))

#check (frobeniusNormSq_offDiagPart_weightedLift_of_twoWayRationalCast_of_survival :
  ∀ {n : ℕ}
    (S₀ S₁ : CouplingSource (Fin n))
    (α_q : ℚ) (hα0 : 0 ≤ (α_q : ℝ)) (hα1 : (α_q : ℝ) ≤ 1)
    (π₀ : StationaryLaw S₀) (π₁ : StationaryLaw S₁) (hprob : π₀.prob = π₁.prob)
    {c₀ c₁ : ℝ} {A : Matrix (Fin n) (Fin n) ℂ},
    frobeniusNormSq (offDiagPart (weightedLift S₀ π₀ A)) ≤
      c₀ * frobeniusNormSq (offDiagPart A) →
    frobeniusNormSq (offDiagPart (weightedLift S₁ π₁ A)) ≤
      c₁ * frobeniusNormSq (offDiagPart A) →
    frobeniusNormSq
        (offDiagPart (weightedLift (twoWaySource S₀ S₁ (α_q : ℝ) hα0 hα1)
          (twoWayLaw S₀ S₁ (α_q : ℝ) hα0 hα1 π₀ π₁ hprob) A)) ≤
      ((1 - (α_q : ℝ)) * c₀ + (α_q : ℝ) * c₁) * frobeniusNormSq (offDiagPart A))

#check (compiled_stepKraus_twoWay_diagPart_approx :
  ∀ {n r : ℕ}
    (S₀ S₁ : CouplingSource (Fin n))
    (α_q : ℚ) (hα0 : 0 ≤ (α_q : ℝ)) (hα1 : (α_q : ℝ) ≤ 1)
    (π₀ : StationaryLaw S₀) (π₁ : StationaryLaw S₁) (hprob : π₀.prob = π₁.prob)
    (K : Fin (2 ^ r) → Matrix (Fin n) (Fin n) ℂ)
    (A : Matrix (Fin n) (Fin n) ℂ) (x y : Fin n),
    let S_α := twoWaySource S₀ S₁ (α_q : ℝ) hα0 hα1
    let π_α := twoWayLaw S₀ S₁ (α_q : ℝ) hα0 hα1 π₀ π₁ hprob
    ‖diagPart (stepKrausChannel K A) x y -
        ((((1 - (α_q : ℝ)) : ℝ) : ℂ) * (diagPart (weightedLift S₀ π₀ A) x y) +
          ((α_q : ℝ) : ℂ) * (diagPart (weightedLift S₁ π₁ A) x y))‖ ≤
      ‖(stepKrausChannel K A) x y - (weightedLift S_α π_α A) x y‖)

#check (compiled_stepKraus_twoWay_offDiagPart_approx :
  ∀ {n r : ℕ}
    (S₀ S₁ : CouplingSource (Fin n))
    (α_q : ℚ) (hα0 : 0 ≤ (α_q : ℝ)) (hα1 : (α_q : ℝ) ≤ 1)
    (π₀ : StationaryLaw S₀) (π₁ : StationaryLaw S₁) (hprob : π₀.prob = π₁.prob)
    (K : Fin (2 ^ r) → Matrix (Fin n) (Fin n) ℂ)
    (A : Matrix (Fin n) (Fin n) ℂ) (x y : Fin n),
    let S_α := twoWaySource S₀ S₁ (α_q : ℝ) hα0 hα1
    let π_α := twoWayLaw S₀ S₁ (α_q : ℝ) hα0 hα1 π₀ π₁ hprob
    ‖offDiagPart (stepKrausChannel K A) x y -
        ((((1 - (α_q : ℝ)) : ℝ) : ℂ) * (offDiagPart (weightedLift S₀ π₀ A) x y) +
          ((α_q : ℝ) : ℂ) * (offDiagPart (weightedLift S₁ π₁ A) x y))‖ ≤
      ‖(stepKrausChannel K A) x y - (weightedLift S_α π_α A) x y‖)

#check (sharedRationalTwoWayMixtureAndCesaro_master_synthesis :
  ∀ {R : Type*} [Fintype R] [DecidableEq R]
    {n D : ℕ} (S₀ S₁ : CouplingSource (Fin n))
    (π₀ : StationaryLaw S₀) (π₁ : StationaryLaw S₁) (hprob : π₀.prob = π₁.prob),
    CompletelyPositive (weightedMap S₀ π₀) →
    CompletelyPositive (weightedMap S₁ π₁) →
    ∀ (C₀ C₁ : Fin n → Fin n → Fin n → Fin n → ℚ)
      (P₀ P₁ : Fin n → Fin n → ℚ) (π_q : Fin n → ℚ),
      (∀ a b x y, (C₀ a b x y : ℝ) = S₀.coupling a b x y) →
      (∀ a b x y, (C₁ a b x y : ℝ) = S₁.coupling a b x y) →
      (∀ a x, (P₀ a x : ℝ) = S₀.kernel a x) →
      (∀ a x, (P₁ a x : ℝ) = S₁.kernel a x) →
      (∀ x, (π_q x : ℝ) = π₀.prob x) →
      IsRationalDetailedBalanced P₀ π_q →
      IsRationalDetailedBalanced P₁ π_q →
      ∀ (α_q : ℚ) (hα0 : 0 ≤ (α_q : ℝ)) (hα1 : (α_q : ℝ) ≤ 1)
        {N_ε B_c B_M K k : ℕ},
        trajectoryCompilationPrecision (quantitativeMixingSteps N_ε B_c (K + 1)) B_M K ≤ k →
        ∀ (T : RoundedTargets n)
          (hT : compileTargets n (twoWayRationalCoupling C₀ C₁ α_q)
            (twoWayRationalKernel P₀ P₁ α_q) k = some T)
          (s q : ℕ),
          sharedFullBankSelectorBits n T.registerBits k ≤ q →
          s - 1 ≤ sharedReflectWorkCount T.registerBits q →
          n ≤ 2 ^ s →
          ∀ (checked : Fin n → CheckedCompletion (2 ^ T.registerBits)),
            (∀ x : Fin n, compileCheckedBlock T k x = some (checked x)) →
            ∀ {γ C_dom : ℝ},
              0 ≤ γ →
              γ ≤ 1 →
              (∀ x y : Fin n, x ≠ y → SourcePair.survival S₁ 1 x y ≤ 1 - γ) →
              (1 : ℝ) ≤ (N_ε : ℝ) * ((α_q : ℝ) * γ) →
              0 ≤ C_dom →
              C_dom ≤ (2 : ℝ) ^ B_c →
              (∀ x : Fin n, 1 ≤ C_dom * π₀.prob x) →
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
                                (Enc (((weightedLift (twoWaySource S₀ S₁ (α_q : ℝ) hα0 hα1)
                                  (twoWayLaw S₀ S₁ (α_q : ℝ) hα0 hα1 π₀ π₁ hprob))^[m]) A)) -
                              Enc (((weightedLift (twoWaySource S₀ S₁ (α_q : ℝ) hα0 hα1)
                                (twoWayLaw S₀ S₁ (α_q : ℝ) hα0 hα1 π₀ π₁ hprob))^[m + 1]) A)) / 2 ≤
                          δ_step) →
                      δ_step ≤ (2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2)) →
                      let S_α := twoWaySource S₀ S₁ (α_q : ℝ) hα0 hα1
                      let π_α := twoWayLaw S₀ S₁ (α_q : ℝ) hα0 hα1 π₀ π₁ hprob
                      let r := T.registerBits
                      let hn_r : n ≤ 2 ^ r :=
                        (compileTargets_endpoint n (twoWayRationalCoupling C₀ C₁ α_q)
                          (twoWayRationalKernel P₀ P₁ α_q) k T hT).2.2.2.2.1
                      let w := allStatesBankWord s r q checked
                      let U := allStatesBankIdealMatrix s r q checked
                      let t := quantitativeMixingSteps N_ε B_c (K + 1)
                      let K_comp := compiledStepKraus S_α π_α hn_r checked
                      let K_ideal := idealStepKraus S_α π_α (twoWayRationalKernel P₀ P₁ α_q) T
                      (IsRationalDetailedBalanced (twoWayRationalKernel P₀ P₁ α_q) π_q ∧
                        S_α.DetailedBalanced π₀.prob ∧
                        CompletelyPositive (weightedMap S_α π_α) ∧
                        ∀ x y : Fin n, x ≠ y → SourcePair.survival S_α 1 x y ≤ 1 - (α_q : ℝ) * γ) ∧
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
                              |compiledStepCoupling S_α hn_r checked a b x y - S_α.coupling a b x y|) ≤
                            (1 / 2 : ℝ) ^ (K + 1)) ∧
                        (t : ℝ) * δ_step ≤ (1 / 2 : ℝ) ^ (K + 1) ∧
                        Matrix.traceNorm (((weightedLift S_α π_α)^[t]) A - sourceTarget π₀) / 2 ≤
                          (1 / 2 : ℝ) ^ (K + 1) ∧
                        Matrix.traceNorm ((Φ_step^[t]) (Enc A) - Enc (sourceTarget π₀)) / 2 ≤
                          (1 / 2 : ℝ) ^ K) ∧
                      (∀ f : Fin n → ℝ,
                        stationaryExpectation π₀.prob (kernelAct S_α f) = stationaryExpectation π₀.prob f ∧
                        (1 - (α_q : ℝ)) * stationaryVariance π₀.prob (kernelAct S₀ f) +
                            (α_q : ℝ) * stationaryVariance π₀.prob (kernelAct S₁ f) -
                            stationaryVariance π₀.prob (kernelAct S_α f) =
                          (α_q : ℝ) * (1 - (α_q : ℝ)) *
                            ∑ x : Fin n, π₀.prob x * (kernelAct S₀ f x - kernelAct S₁ f x) ^ 2 ∧
                        stationaryVariance π₀.prob (kernelAct S_α f) ≤
                          (1 - (α_q : ℝ)) * stationaryVariance π₀.prob (kernelAct S₀ f) +
                            (α_q : ℝ) * stationaryVariance π₀.prob (kernelAct S₁ f)) ∧
                      ((∀ f : Fin n → ℝ,
                          dirichletForm S_α π₀.prob f =
                            (1 - (α_q : ℝ)) * dirichletForm S₀ π₀.prob f +
                              (α_q : ℝ) * dirichletForm S₁ π₀.prob f) ∧
                        (∀ {γ₀ γ₁ : ℝ} (f : Fin n → ℝ),
                          γ₀ * stationaryVariance π₀.prob f ≤ dirichletForm S₀ π₀.prob f →
                          γ₁ * stationaryVariance π₀.prob f ≤ dirichletForm S₁ π₀.prob f →
                          ((1 - (α_q : ℝ)) * γ₀ + (α_q : ℝ) * γ₁) * stationaryVariance π₀.prob f ≤
                            dirichletForm S_α π₀.prob f) ∧
                        (∀ {γ₀ : ℝ} (f : Fin n → ℝ),
                          γ₀ * stationaryVariance π₀.prob f ≤ dirichletForm S₀ π₀.prob f →
                          ((1 - (α_q : ℝ)) * γ₀) * stationaryVariance π₀.prob f ≤
                            dirichletForm S_α π₀.prob f) ∧
                        (∀ {γ₁ : ℝ} (f : Fin n → ℝ),
                          γ₁ * stationaryVariance π₀.prob f ≤ dirichletForm S₁ π₀.prob f →
                          ((α_q : ℝ) * γ₁) * stationaryVariance π₀.prob f ≤
                            dirichletForm S_α π₀.prob f)) ∧
                      ((∀ B : Operator n,
                          diagPart (weightedLift S_α π_α B) =
                            (((1 - (α_q : ℝ)) : ℝ) : ℂ) • diagPart (weightedLift S₀ π₀ B) +
                              ((α_q : ℝ) : ℂ) • diagPart (weightedLift S₁ π₁ B) ∧
                          offDiagPart (weightedLift S_α π_α B) =
                            (((1 - (α_q : ℝ)) : ℝ) : ℂ) • offDiagPart (weightedLift S₀ π₀ B) +
                              ((α_q : ℝ) : ℂ) • offDiagPart (weightedLift S₁ π₁ B) ∧
                          frobeniusNormSq (offDiagPart (weightedLift S_α π_α B)) ≤
                            (1 - (α_q : ℝ)) * frobeniusNormSq (offDiagPart (weightedLift S₀ π₀ B)) +
                              (α_q : ℝ) * frobeniusNormSq (offDiagPart (weightedLift S₁ π₁ B))) ∧
                        (∀ (B : Operator n) (x y : Fin n),
                          ‖diagPart (stepKrausChannel K_comp B) x y -
                              ((((1 - (α_q : ℝ)) : ℝ) : ℂ) * (diagPart (weightedLift S₀ π₀ B) x y) +
                                ((α_q : ℝ) : ℂ) * (diagPart (weightedLift S₁ π₁ B) x y))‖ ≤
                            ‖(stepKrausChannel K_comp B) x y - (weightedLift S_α π_α B) x y‖ ∧
                          ‖offDiagPart (stepKrausChannel K_comp B) x y -
                              ((((1 - (α_q : ℝ)) : ℝ) : ℂ) * (offDiagPart (weightedLift S₀ π₀ B) x y) +
                                ((α_q : ℝ) : ℂ) * (offDiagPart (weightedLift S₁ π₁ B) x y))‖ ≤
                            ‖(stepKrausChannel K_comp B) x y - (weightedLift S_α π_α B) x y‖)) ∧
                      ((∀ B : Operator n,
                          diagPart (((stepKrausChannel K_ideal)^[t]) (offDiagPart B)) = 0 ∧
                          diagPart (((stepKrausChannel K_ideal)^[t]) B) =
                            diagPart (((stepKrausChannel K_ideal)^[t]) (diagPart B)) ∧
                          diagPart (compiledCesaroChannel K_ideal t (offDiagPart B)) = 0 ∧
                          diagPart (compiledCesaroChannel K_ideal t B) =
                            diagPart (compiledCesaroChannel K_ideal t (diagPart B))) ∧
                        (∀ (δ_t : ℝ),
                          δ_t ≤ (t : ℝ) * ((2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2))) →
                          (∀ (B : Operator n) (x y : Fin n),
                            (∀ m ∈ Finset.range (t + 1),
                              ‖(((stepKrausChannel K_comp)^[m]) (offDiagPart B) -
                                ((weightedLift S_α π_α)^[m]) (offDiagPart B)) x y‖ ≤ δ_t) →
                            ‖(diagPart (compiledCesaroChannel K_comp t (offDiagPart B))) x y‖ ≤
                              (1 / 2 : ℝ) ^ (K + 1)) ∧
                          (∀ (B : Operator n) (x y : Fin n),
                            (∀ m ∈ Finset.range (t + 1),
                              ‖(((stepKrausChannel K_comp)^[m]) B -
                                ((weightedLift S_α π_α)^[m]) B) x y‖ ≤ δ_t) →
                            ‖(diagPart (compiledCesaroChannel K_comp t B)) x y -
                                (diagPart (cesaroLift S_α π_α t (diagPart B))) x y‖ ≤
                              (1 / 2 : ℝ) ^ (K + 1)))))

#check (sharedRationalTwoWaySwapCoalescing3_synthesis :
  ∀ {R : Type*} [Fintype R] [DecidableEq R]
    {D : ℕ} (α_q : ℚ) (hα0 : 0 ≤ (α_q : ℝ)) (hα1 : (α_q : ℝ) ≤ 1)
    {N_ε B_M K k : ℕ},
    trajectoryCompilationPrecision (quantitativeMixingSteps N_ε 2 (K + 1)) B_M K ≤ k →
    ∀ (T : RoundedTargets 3)
      (hT : compileTargets 3
        (twoWayRationalCoupling swapRationalCoupling3
          (coalescingRationalCoupling uniformRationalProb3) α_q)
        (twoWayRationalKernel swapRationalKernel3
          (coalescingRationalKernel uniformRationalProb3) α_q) k = some T)
      (s q : ℕ),
      sharedFullBankSelectorBits 3 T.registerBits k ≤ q →
      s - 1 ≤ sharedReflectWorkCount T.registerBits q →
      3 ≤ 2 ^ s →
      ∀ (checked : Fin 3 → CheckedCompletion (2 ^ T.registerBits)),
        (∀ x : Fin 3, compileCheckedBlock T k x = some (checked x)) →
        (1 : ℝ) ≤ (N_ε : ℝ) * (α_q : ℝ) →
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
                            (twoWaySource swapSource3
                              (coalescingSource swapLaw3.prob swapLaw3.positive swapLaw3.normalized)
                              (α_q : ℝ) hα0 hα1)
                            (twoWayLaw swapSource3
                              (coalescingSource swapLaw3.prob swapLaw3.positive swapLaw3.normalized)
                              (α_q : ℝ) hα0 hα1 swapLaw3
                              (coalescingLaw swapLaw3.prob swapLaw3.positive swapLaw3.normalized) rfl))^[m]) A)) -
                        Enc (((weightedLift
                          (twoWaySource swapSource3
                            (coalescingSource swapLaw3.prob swapLaw3.positive swapLaw3.normalized)
                            (α_q : ℝ) hα0 hα1)
                          (twoWayLaw swapSource3
                            (coalescingSource swapLaw3.prob swapLaw3.positive swapLaw3.normalized)
                            (α_q : ℝ) hα0 hα1 swapLaw3
                            (coalescingLaw swapLaw3.prob swapLaw3.positive swapLaw3.normalized) rfl))^[m + 1]) A)) / 2 ≤
                    δ_step) →
                δ_step ≤ (2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2)) →
                let S₁ := coalescingSource swapLaw3.prob swapLaw3.positive swapLaw3.normalized
                let π₁ := coalescingLaw swapLaw3.prob swapLaw3.positive swapLaw3.normalized
                let S_α := twoWaySource swapSource3 S₁ (α_q : ℝ) hα0 hα1
                let π_α := twoWayLaw swapSource3 S₁ (α_q : ℝ) hα0 hα1 swapLaw3 π₁ rfl
                let r := T.registerBits
                let hn_r : 3 ≤ 2 ^ r :=
                  (compileTargets_endpoint 3
                    (twoWayRationalCoupling swapRationalCoupling3
                      (coalescingRationalCoupling uniformRationalProb3) α_q)
                    (twoWayRationalKernel swapRationalKernel3
                      (coalescingRationalKernel uniformRationalProb3) α_q) k T hT).2.2.2.2.1
                let w := allStatesBankWord s r q checked
                let U := allStatesBankIdealMatrix s r q checked
                let t := quantitativeMixingSteps N_ε 2 (K + 1)
                let K_comp := compiledStepKraus S_α π_α hn_r checked
                let K_ideal := idealStepKraus S_α π_α
                  (twoWayRationalKernel swapRationalKernel3
                    (coalescingRationalKernel uniformRationalProb3) α_q) T
                (IsRationalDetailedBalanced
                    (twoWayRationalKernel swapRationalKernel3
                      (coalescingRationalKernel uniformRationalProb3) α_q) uniformRationalProb3 ∧
                  S_α.DetailedBalanced swapLaw3.prob ∧
                  CompletelyPositive (weightedMap S_α π_α) ∧
                  ∀ x y : Fin 3, x ≠ y → SourcePair.survival S_α 1 x y ≤ 1 - (α_q : ℝ) * 1) ∧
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
                        |compiledStepCoupling S_α hn_r checked a b x y - S_α.coupling a b x y|) ≤
                      (1 / 2 : ℝ) ^ (K + 1)) ∧
                  (t : ℝ) * δ_step ≤ (1 / 2 : ℝ) ^ (K + 1) ∧
                  Matrix.traceNorm (((weightedLift S_α π_α)^[t]) A - sourceTarget swapLaw3) / 2 ≤
                    (1 / 2 : ℝ) ^ (K + 1) ∧
                  Matrix.traceNorm ((Φ_step^[t]) (Enc A) - Enc (sourceTarget swapLaw3)) / 2 ≤
                    (1 / 2 : ℝ) ^ K) ∧
                (∀ f : Fin 3 → ℝ,
                  stationaryExpectation swapLaw3.prob (kernelAct S_α f) = stationaryExpectation swapLaw3.prob f ∧
                  (1 - (α_q : ℝ)) * stationaryVariance swapLaw3.prob (kernelAct swapSource3 f) +
                      (α_q : ℝ) * stationaryVariance swapLaw3.prob (kernelAct S₁ f) -
                      stationaryVariance swapLaw3.prob (kernelAct S_α f) =
                    (α_q : ℝ) * (1 - (α_q : ℝ)) *
                      ∑ x : Fin 3, swapLaw3.prob x * (kernelAct swapSource3 f x - kernelAct S₁ f x) ^ 2 ∧
                  stationaryVariance swapLaw3.prob (kernelAct S_α f) ≤
                    (1 - (α_q : ℝ)) * stationaryVariance swapLaw3.prob (kernelAct swapSource3 f) +
                      (α_q : ℝ) * stationaryVariance swapLaw3.prob (kernelAct S₁ f)) ∧
                ((∀ f : Fin 3 → ℝ,
                    dirichletForm S_α swapLaw3.prob f =
                      (1 - (α_q : ℝ)) * dirichletForm swapSource3 swapLaw3.prob f +
                        (α_q : ℝ) * dirichletForm S₁ swapLaw3.prob f) ∧
                  (∀ {γ₀ γ₁ : ℝ} (f : Fin 3 → ℝ),
                    γ₀ * stationaryVariance swapLaw3.prob f ≤ dirichletForm swapSource3 swapLaw3.prob f →
                    γ₁ * stationaryVariance swapLaw3.prob f ≤ dirichletForm S₁ swapLaw3.prob f →
                    ((1 - (α_q : ℝ)) * γ₀ + (α_q : ℝ) * γ₁) * stationaryVariance swapLaw3.prob f ≤
                      dirichletForm S_α swapLaw3.prob f) ∧
                  (∀ {γ₀ : ℝ} (f : Fin 3 → ℝ),
                    γ₀ * stationaryVariance swapLaw3.prob f ≤ dirichletForm swapSource3 swapLaw3.prob f →
                    ((1 - (α_q : ℝ)) * γ₀) * stationaryVariance swapLaw3.prob f ≤
                      dirichletForm S_α swapLaw3.prob f) ∧
                  (∀ {γ₁ : ℝ} (f : Fin 3 → ℝ),
                    γ₁ * stationaryVariance swapLaw3.prob f ≤ dirichletForm S₁ swapLaw3.prob f →
                    ((α_q : ℝ) * γ₁) * stationaryVariance swapLaw3.prob f ≤
                      dirichletForm S_α swapLaw3.prob f)) ∧
                ((∀ B : Operator 3,
                    diagPart (weightedLift S_α π_α B) =
                      (((1 - (α_q : ℝ)) : ℝ) : ℂ) • diagPart (weightedLift swapSource3 swapLaw3 B) +
                        ((α_q : ℝ) : ℂ) • diagPart (weightedLift S₁ π₁ B) ∧
                    offDiagPart (weightedLift S_α π_α B) =
                      (((1 - (α_q : ℝ)) : ℝ) : ℂ) • offDiagPart (weightedLift swapSource3 swapLaw3 B) +
                        ((α_q : ℝ) : ℂ) • offDiagPart (weightedLift S₁ π₁ B) ∧
                    frobeniusNormSq (offDiagPart (weightedLift S_α π_α B)) ≤
                      (1 - (α_q : ℝ)) * frobeniusNormSq (offDiagPart (weightedLift swapSource3 swapLaw3 B)) +
                        (α_q : ℝ) * frobeniusNormSq (offDiagPart (weightedLift S₁ π₁ B))) ∧
                  (∀ (B : Operator 3) (x y : Fin 3),
                    ‖diagPart (stepKrausChannel K_comp B) x y -
                        ((((1 - (α_q : ℝ)) : ℝ) : ℂ) * (diagPart (weightedLift swapSource3 swapLaw3 B) x y) +
                          ((α_q : ℝ) : ℂ) * (diagPart (weightedLift S₁ π₁ B) x y))‖ ≤
                      ‖(stepKrausChannel K_comp B) x y - (weightedLift S_α π_α B) x y‖ ∧
                    ‖offDiagPart (stepKrausChannel K_comp B) x y -
                        ((((1 - (α_q : ℝ)) : ℝ) : ℂ) * (offDiagPart (weightedLift swapSource3 swapLaw3 B) x y) +
                          ((α_q : ℝ) : ℂ) * (offDiagPart (weightedLift S₁ π₁ B) x y))‖ ≤
                      ‖(stepKrausChannel K_comp B) x y - (weightedLift S_α π_α B) x y‖)) ∧
                ((∀ B : Operator 3,
                    diagPart (((stepKrausChannel K_ideal)^[t]) (offDiagPart B)) = 0 ∧
                    diagPart (((stepKrausChannel K_ideal)^[t]) B) =
                      diagPart (((stepKrausChannel K_ideal)^[t]) (diagPart B)) ∧
                    diagPart (compiledCesaroChannel K_ideal t (offDiagPart B)) = 0 ∧
                    diagPart (compiledCesaroChannel K_ideal t B) =
                      diagPart (compiledCesaroChannel K_ideal t (diagPart B))) ∧
                  (∀ (δ_t : ℝ),
                    δ_t ≤ (t : ℝ) * ((2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2))) →
                    (∀ (B : Operator 3) (x y : Fin 3),
                      (∀ m ∈ Finset.range (t + 1),
                        ‖(((stepKrausChannel K_comp)^[m]) (offDiagPart B) -
                          ((weightedLift S_α π_α)^[m]) (offDiagPart B)) x y‖ ≤ δ_t) →
                      ‖(diagPart (compiledCesaroChannel K_comp t (offDiagPart B))) x y‖ ≤
                        (1 / 2 : ℝ) ^ (K + 1)) ∧
                    (∀ (B : Operator 3) (x y : Fin 3),
                      (∀ m ∈ Finset.range (t + 1),
                        ‖(((stepKrausChannel K_comp)^[m]) B -
                          ((weightedLift S_α π_α)^[m]) B) x y‖ ≤ δ_t) →
                      ‖(diagPart (compiledCesaroChannel K_comp t B)) x y -
                          (diagPart (cesaroLift S_α π_α t (diagPart B))) x y‖ ≤
                        (1 / 2 : ℝ) ^ (K + 1)))))

/-! ## Part 2: Namespace Export Verification & Concrete `Fin 3` Regression Theorem -/

#check QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.sharedRationalTwoWayMixtureAndCesaro_master_synthesis
#check QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.sharedRationalTwoWayMixtureAndCesaro_master_synthesis
#check QuantumAlgorithmResearch.CouplingCPCharacterization.sharedRationalTwoWayMixtureAndCesaro_master_synthesis
#check QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.sharedRationalTwoWayMixtureAndCesaro_master_synthesis

/-- Concrete `Fin 3` regression theorem exercising `kernelAct_of_twoWayRationalCast`,
`stationaryExpectation_kernelAct_of_twoWayRationalCast`,
`stationaryVariance_kernelAct_of_twoWayRationalCast_diff_eq`,
`stationaryVariance_kernelAct_of_twoWayRationalCast_le`,
`dirichletForm_of_twoWayRationalCast`,
`diagPart_weightedLift_of_twoWayRationalCast`,
`offDiagPart_weightedLift_of_twoWayRationalCast`,
`frobeniusNormSq_offDiagPart_weightedLift_of_twoWayRationalCast_le`,
`compiled_stepKraus_twoWay_diagPart_approx`, and
`compiled_stepKraus_twoWay_offDiagPart_approx` on `swapSource3` and
`coalescingSource swapLaw3.prob swapLaw3.positive swapLaw3.normalized` with `α_q = 1 / 3`. -/
theorem shared_rational_twoWay_swap_coalescing3_example
    {r : ℕ} (K : Fin (2 ^ r) → Matrix (Fin 3) (Fin 3) ℂ)
    (f : Fin 3 → ℝ) (A : Matrix (Fin 3) (Fin 3) ℂ) (x y : Fin 3) :
    let hα0 : 0 ≤ ((1 / 3 : ℚ) : ℝ) := by norm_num
    let hα1 : ((1 / 3 : ℚ) : ℝ) ≤ 1 := by norm_num
    let S₁ := coalescingSource swapLaw3.prob swapLaw3.positive swapLaw3.normalized
    let π₁ := coalescingLaw swapLaw3.prob swapLaw3.positive swapLaw3.normalized
    let S_α := twoWaySource swapSource3 S₁ ((1 / 3 : ℚ) : ℝ) hα0 hα1
    let π_α := twoWayLaw swapSource3 S₁ ((1 / 3 : ℚ) : ℝ) hα0 hα1 swapLaw3 π₁ rfl
    kernelAct S_α f x =
      (1 - ((1 / 3 : ℚ) : ℝ)) * kernelAct swapSource3 f x +
        ((1 / 3 : ℚ) : ℝ) * kernelAct S₁ f x ∧
    stationaryExpectation swapLaw3.prob (kernelAct S_α f) =
      stationaryExpectation swapLaw3.prob f ∧
    (1 - ((1 / 3 : ℚ) : ℝ)) * stationaryVariance swapLaw3.prob (kernelAct swapSource3 f) +
        ((1 / 3 : ℚ) : ℝ) * stationaryVariance swapLaw3.prob (kernelAct S₁ f) -
        stationaryVariance swapLaw3.prob (kernelAct S_α f) =
      ((1 / 3 : ℚ) : ℝ) * (1 - ((1 / 3 : ℚ) : ℝ)) *
        ∑ z : Fin 3, swapLaw3.prob z * (kernelAct swapSource3 f z - kernelAct S₁ f z) ^ 2 ∧
    stationaryVariance swapLaw3.prob (kernelAct S_α f) ≤
      (1 - ((1 / 3 : ℚ) : ℝ)) * stationaryVariance swapLaw3.prob (kernelAct swapSource3 f) +
        ((1 / 3 : ℚ) : ℝ) * stationaryVariance swapLaw3.prob (kernelAct S₁ f) ∧
    dirichletForm S_α (fun z => (uniformRationalProb3 z : ℝ)) f =
      (1 - ((1 / 3 : ℚ) : ℝ)) * dirichletForm swapSource3 (fun z => (uniformRationalProb3 z : ℝ)) f +
        ((1 / 3 : ℚ) : ℝ) * dirichletForm S₁ (fun z => (uniformRationalProb3 z : ℝ)) f ∧
    diagPart (weightedLift S_α π_α A) =
      (((1 - ((1 / 3 : ℚ) : ℝ)) : ℝ) : ℂ) • diagPart (weightedLift swapSource3 swapLaw3 A) +
        (((1 / 3 : ℚ) : ℝ) : ℂ) • diagPart (weightedLift S₁ π₁ A) ∧
    offDiagPart (weightedLift S_α π_α A) =
      (((1 - ((1 / 3 : ℚ) : ℝ)) : ℝ) : ℂ) • offDiagPart (weightedLift swapSource3 swapLaw3 A) +
        (((1 / 3 : ℚ) : ℝ) : ℂ) • offDiagPart (weightedLift S₁ π₁ A) ∧
    frobeniusNormSq (offDiagPart (weightedLift S_α π_α A)) ≤
      (1 - ((1 / 3 : ℚ) : ℝ)) * frobeniusNormSq (offDiagPart (weightedLift swapSource3 swapLaw3 A)) +
        ((1 / 3 : ℚ) : ℝ) * frobeniusNormSq (offDiagPart (weightedLift S₁ π₁ A)) ∧
    ‖diagPart (stepKrausChannel K A) x y -
        ((((1 - ((1 / 3 : ℚ) : ℝ)) : ℝ) : ℂ) * (diagPart (weightedLift swapSource3 swapLaw3 A) x y) +
          (((1 / 3 : ℚ) : ℝ) : ℂ) * (diagPart (weightedLift S₁ π₁ A) x y))‖ ≤
      ‖(stepKrausChannel K A) x y - (weightedLift S_α π_α A) x y‖ ∧
    ‖offDiagPart (stepKrausChannel K A) x y -
        ((((1 - ((1 / 3 : ℚ) : ℝ)) : ℝ) : ℂ) * (offDiagPart (weightedLift swapSource3 swapLaw3 A) x y) +
          (((1 / 3 : ℚ) : ℝ) : ℂ) * (offDiagPart (weightedLift S₁ π₁ A) x y))‖ ≤
      ‖(stepKrausChannel K A) x y - (weightedLift S_α π_α A) x y‖ := by
  intro hα0 hα1 S₁ π₁ S_α π_α
  refine ⟨kernelAct_of_twoWayRationalCast swapSource3 S₁ (1 / 3) hα0 hα1 f x,
    stationaryExpectation_kernelAct_of_twoWayRationalCast
      swapSource3 S₁ (1 / 3) hα0 hα1 swapLaw3 π₁ rfl f,
    stationaryVariance_kernelAct_of_twoWayRationalCast_diff_eq
      swapSource3 S₁ (1 / 3) hα0 hα1 swapLaw3 π₁ rfl f,
    stationaryVariance_kernelAct_of_twoWayRationalCast_le
      swapSource3 S₁ (1 / 3) hα0 hα1 swapLaw3 π₁ rfl f,
    dirichletForm_of_twoWayRationalCast swapSource3 S₁ (1 / 3) hα0 hα1 uniformRationalProb3 f,
    diagPart_weightedLift_of_twoWayRationalCast
      swapSource3 S₁ (1 / 3) hα0 hα1 swapLaw3 π₁ rfl A,
    offDiagPart_weightedLift_of_twoWayRationalCast
      swapSource3 S₁ (1 / 3) hα0 hα1 swapLaw3 π₁ rfl A,
    frobeniusNormSq_offDiagPart_weightedLift_of_twoWayRationalCast_le
      swapSource3 S₁ (1 / 3) hα0 hα1 swapLaw3 π₁ rfl A,
    compiled_stepKraus_twoWay_diagPart_approx
      swapSource3 S₁ (1 / 3) hα0 hα1 swapLaw3 π₁ rfl K A x y,
    compiled_stepKraus_twoWay_offDiagPart_approx
      swapSource3 S₁ (1 / 3) hα0 hα1 swapLaw3 π₁ rfl K A x y⟩

/-! ## Part 3: Axiom Audit -/

#print axioms kernelAct_of_twoWayRationalCast
#print axioms stationaryExpectation_kernelAct_of_twoWayRationalCast
#print axioms stationaryVariance_kernelAct_of_twoWayRationalCast_diff_eq
#print axioms stationaryVariance_kernelAct_of_twoWayRationalCast_le
#print axioms stationaryVariance_kernelAct_of_twoWayRationalCast_le_of_contraction
#print axioms dirichletForm_of_twoWayRationalCast
#print axioms poincare_inequality_of_twoWayRationalCast
#print axioms poincare_inequality_of_twoWayRationalCast_left
#print axioms poincare_inequality_of_twoWayRationalCast_right
#print axioms diagPart_weightedLift_of_twoWayRationalCast
#print axioms offDiagPart_weightedLift_of_twoWayRationalCast
#print axioms frobeniusNormSq_offDiagPart_weightedLift_of_twoWayRationalCast_le
#print axioms frobeniusNormSq_offDiagPart_weightedLift_of_twoWayRationalCast_of_survival
#print axioms compiled_stepKraus_twoWay_diagPart_approx
#print axioms compiled_stepKraus_twoWay_offDiagPart_approx
#print axioms sharedRationalTwoWayMixtureAndCesaro_master_synthesis
#print axioms sharedRationalTwoWaySwapCoalescing3_synthesis
#print axioms shared_rational_twoWay_swap_coalescing3_example

end QuantumAlgorithmResearchTests.CouplingCPSharedRationalTwoWayMixtureRegression
