import QuantumAlgorithmResearch.CouplingCPCharacterization.SharedRationalDiagonalOffDiagonalDecoupling
import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralConvexMixturePoincareAndErgodicSynthesis
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.AdaptiveCP.BranchTrace

/-! # Shared-register rational two-way convex mixtures, exact variance reduction, additive Poincaré gaps, and compiled Cesàro synthesis

This module connects the general two-way convex coupling mixture theory, exact 1-step variance
reduction identity, additive/one-sided Poincaré spectral gaps, and squared Frobenius off-diagonal
coherence convexity (`GeneralConvexMixturePoincareAndErgodicSynthesis`) with the shared-register
rational LDL compilation pipeline, compiled Cesàro channels, and diagonal/off-diagonal coherence
decoupling (`SharedRationalDiagonalOffDiagonalDecoupling`):

1. **Rational-Cast Two-Way Convex Mixture Kernel Action & Exact 1-Step Variance Reduction Identity**:
   - Proves `kernelAct_of_twoWayRationalCast`,
     `stationaryExpectation_kernelAct_of_twoWayRationalCast`,
     `stationaryVariance_kernelAct_of_twoWayRationalCast_diff_eq`,
     `stationaryVariance_kernelAct_of_twoWayRationalCast_le`, and
     `stationaryVariance_kernelAct_of_twoWayRationalCast_le_of_contraction` for rational weight
     `α_q : ℚ` (`0 ≤ (α_q : ℝ) ≤ 1`).
2. **Rational-Cast Two-Way Dirichlet Form & Additive / One-Sided Poincaré Spectral Gaps**:
   - Proves `dirichletForm_of_twoWayRationalCast`,
     `poincare_inequality_of_twoWayRationalCast` (combining spectral gaps `γ₀` and `γ₁` into
     `(1 - α_q) * γ₀ + α_q * γ₁`),
     `poincare_inequality_of_twoWayRationalCast_left`, and
     `poincare_inequality_of_twoWayRationalCast_right` with respect to rational stationary
     distributions `fun x => (π_q x : ℝ)`.
3. **Rational-Cast Two-Way `diagPart` / `offDiagPart` Convex Linearity, Frobenius Coherence Contraction, and Compiled Step-Kraus Approximation**:
   - Proves `diagPart_weightedLift_of_twoWayRationalCast`,
     `offDiagPart_weightedLift_of_twoWayRationalCast`,
     `frobeniusNormSq_offDiagPart_weightedLift_of_twoWayRationalCast_le`,
     `frobeniusNormSq_offDiagPart_weightedLift_of_twoWayRationalCast_of_survival`,
     `compiled_stepKraus_twoWay_diagPart_approx`, and
     `compiled_stepKraus_twoWay_offDiagPart_approx`.
4. **Master Shared-Register Two-Way Convex Mixture & Cesàro Synthesis + Canonical `Fin 3` Specialization**:
   - Proves `sharedRationalTwoWayMixtureAndCesaro_master_synthesis` and its concrete `Fin 3`
     instantiation `sharedRationalTwoWaySwapCoalescing3_synthesis`.
-/

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern

set_option autoImplicit false
set_option maxHeartbeats 3000000


open QuantumAlgorithmResearch.CouplingCPCharacterization
open QuantumAlgorithmResearch.CouplingCPCharacterization.General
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

/-! ## Section 1: Rational-Cast Two-Way Convex Mixture Kernel Action & Exact 1-Step Variance Reduction Identity -/

/-- Convex linearity of `kernelAct` under `twoWaySource S₀ S₁ (α_q : ℝ) hα0 hα1` for rational
weight `α_q : ℚ`. -/
theorem kernelAct_of_twoWayRationalCast {n : ℕ}
    (S₀ S₁ : CouplingSource (Fin n))
    (α_q : ℚ) (hα0 : 0 ≤ (α_q : ℝ)) (hα1 : (α_q : ℝ) ≤ 1)
    (f : Fin n → ℝ) (x : Fin n) :
    kernelAct (twoWaySource S₀ S₁ (α_q : ℝ) hα0 hα1) f x =
      (1 - (α_q : ℝ)) * kernelAct S₀ f x + (α_q : ℝ) * kernelAct S₁ f x :=
  kernelAct_twoWaySource S₀ S₁ (α_q : ℝ) hα0 hα1 f x

/-- Preservation of `stationaryExpectation` under `kernelAct (twoWaySource S₀ S₁ (α_q : ℝ) hα0 hα1)`
for rational weight `α_q : ℚ` when `π₀ : StationaryLaw S₀` and `π₁ : StationaryLaw S₁` share
`π₀.prob = π₁.prob`. -/
theorem stationaryExpectation_kernelAct_of_twoWayRationalCast {n : ℕ}
    (S₀ S₁ : CouplingSource (Fin n))
    (α_q : ℚ) (hα0 : 0 ≤ (α_q : ℝ)) (hα1 : (α_q : ℝ) ≤ 1)
    (π₀ : StationaryLaw S₀) (π₁ : StationaryLaw S₁) (hprob : π₀.prob = π₁.prob)
    (f : Fin n → ℝ) :
    stationaryExpectation π₀.prob (kernelAct (twoWaySource S₀ S₁ (α_q : ℝ) hα0 hα1) f) =
      stationaryExpectation π₀.prob f :=
  stationaryExpectation_kernelAct_twoWaySource S₀ S₁ (α_q : ℝ) hα0 hα1 π₀ π₁ hprob f

/-- Exact 1-step convex variance reduction identity for `twoWaySource S₀ S₁ (α_q : ℝ) hα0 hα1`
with rational weight `α_q : ℚ`:
`(1 - α_q) Var_π(P₀ f) + α_q Var_π(P₁ f) - Var_π(P_{α_q} f) = α_q (1 - α_q) ∑ x, π(x) (P₀ f(x) - P₁ f(x))^2`. -/
theorem stationaryVariance_kernelAct_of_twoWayRationalCast_diff_eq {n : ℕ}
    (S₀ S₁ : CouplingSource (Fin n))
    (α_q : ℚ) (hα0 : 0 ≤ (α_q : ℝ)) (hα1 : (α_q : ℝ) ≤ 1)
    (π₀ : StationaryLaw S₀) (π₁ : StationaryLaw S₁) (hprob : π₀.prob = π₁.prob)
    (f : Fin n → ℝ) :
    (1 - (α_q : ℝ)) * stationaryVariance π₀.prob (kernelAct S₀ f) +
        (α_q : ℝ) * stationaryVariance π₀.prob (kernelAct S₁ f) -
        stationaryVariance π₀.prob (kernelAct (twoWaySource S₀ S₁ (α_q : ℝ) hα0 hα1) f) =
      (α_q : ℝ) * (1 - (α_q : ℝ)) *
        ∑ x : Fin n, π₀.prob x * (kernelAct S₀ f x - kernelAct S₁ f x) ^ 2 :=
  stationaryVariance_kernelAct_twoWaySource_diff_eq S₀ S₁ (α_q : ℝ) hα0 hα1 π₀ π₁ hprob f

/-- Convexity of 1-step output variance under `twoWaySource S₀ S₁ (α_q : ℝ) hα0 hα1` for rational
weight `α_q : ℚ`. -/
theorem stationaryVariance_kernelAct_of_twoWayRationalCast_le {n : ℕ}
    (S₀ S₁ : CouplingSource (Fin n))
    (α_q : ℚ) (hα0 : 0 ≤ (α_q : ℝ)) (hα1 : (α_q : ℝ) ≤ 1)
    (π₀ : StationaryLaw S₀) (π₁ : StationaryLaw S₁) (hprob : π₀.prob = π₁.prob)
    (f : Fin n → ℝ) :
    stationaryVariance π₀.prob (kernelAct (twoWaySource S₀ S₁ (α_q : ℝ) hα0 hα1) f) ≤
      (1 - (α_q : ℝ)) * stationaryVariance π₀.prob (kernelAct S₀ f) +
        (α_q : ℝ) * stationaryVariance π₀.prob (kernelAct S₁ f) :=
  stationaryVariance_kernelAct_twoWaySource_le S₀ S₁ (α_q : ℝ) hα0 hα1 π₀ π₁ hprob f

/-- Convex combination of 1-step variance contraction rates under
`twoWaySource S₀ S₁ (α_q : ℝ) hα0 hα1` for rational weight `α_q : ℚ`. -/
theorem stationaryVariance_kernelAct_of_twoWayRationalCast_le_of_contraction {n : ℕ}
    (S₀ S₁ : CouplingSource (Fin n))
    (α_q : ℚ) (hα0 : 0 ≤ (α_q : ℝ)) (hα1 : (α_q : ℝ) ≤ 1)
    (π₀ : StationaryLaw S₀) (π₁ : StationaryLaw S₁) (hprob : π₀.prob = π₁.prob)
    {c₀ c₁ : ℝ} {f : Fin n → ℝ}
    (hc₀ : stationaryVariance π₀.prob (kernelAct S₀ f) ≤ c₀ * stationaryVariance π₀.prob f)
    (hc₁ : stationaryVariance π₀.prob (kernelAct S₁ f) ≤ c₁ * stationaryVariance π₀.prob f) :
    stationaryVariance π₀.prob (kernelAct (twoWaySource S₀ S₁ (α_q : ℝ) hα0 hα1) f) ≤
      ((1 - (α_q : ℝ)) * c₀ + (α_q : ℝ) * c₁) * stationaryVariance π₀.prob f :=
  stationaryVariance_kernelAct_twoWaySource_le_of_contraction
    S₀ S₁ (α_q : ℝ) hα0 hα1 π₀ π₁ hprob hc₀ hc₁

/-! ## Section 2: Rational-Cast Two-Way Dirichlet Form & Additive / One-Sided Poincaré Spectral Gaps -/

/-- Exact Dirichlet-form convex linearity for `twoWaySource S₀ S₁ (α_q : ℝ) hα0 hα1` with respect
to a rational stationary distribution `fun x => (π_q x : ℝ)`. -/
theorem dirichletForm_of_twoWayRationalCast {n : ℕ}
    (S₀ S₁ : CouplingSource (Fin n))
    (α_q : ℚ) (hα0 : 0 ≤ (α_q : ℝ)) (hα1 : (α_q : ℝ) ≤ 1)
    (π_q : Fin n → ℚ) (f : Fin n → ℝ) :
    dirichletForm (twoWaySource S₀ S₁ (α_q : ℝ) hα0 hα1) (fun x => (π_q x : ℝ)) f =
      (1 - (α_q : ℝ)) * dirichletForm S₀ (fun x => (π_q x : ℝ)) f +
        (α_q : ℝ) * dirichletForm S₁ (fun x => (π_q x : ℝ)) f :=
  dirichletForm_twoWaySource S₀ S₁ (α_q : ℝ) hα0 hα1 (fun x => (π_q x : ℝ)) f

/-- Two-sided additive Poincaré inequality for `twoWaySource S₀ S₁ (α_q : ℝ) hα0 hα1` with respect
to a rational stationary distribution `fun x => (π_q x : ℝ)`. -/
theorem poincare_inequality_of_twoWayRationalCast {n : ℕ}
    (S₀ S₁ : CouplingSource (Fin n))
    (α_q : ℚ) (hα0 : 0 ≤ (α_q : ℝ)) (hα1 : (α_q : ℝ) ≤ 1)
    (π_q : Fin n → ℚ) {γ₀ γ₁ : ℝ} {f : Fin n → ℝ}
    (h₀ : γ₀ * stationaryVariance (fun x => (π_q x : ℝ)) f ≤
      dirichletForm S₀ (fun x => (π_q x : ℝ)) f)
    (h₁ : γ₁ * stationaryVariance (fun x => (π_q x : ℝ)) f ≤
      dirichletForm S₁ (fun x => (π_q x : ℝ)) f) :
    ((1 - (α_q : ℝ)) * γ₀ + (α_q : ℝ) * γ₁) *
        stationaryVariance (fun x => (π_q x : ℝ)) f ≤
      dirichletForm (twoWaySource S₀ S₁ (α_q : ℝ) hα0 hα1) (fun x => (π_q x : ℝ)) f :=
  poincare_inequality_twoWaySource S₀ S₁ (α_q : ℝ) hα0 hα1 (fun x => (π_q x : ℝ)) h₀ h₁

/-- Left one-sided Poincaré inequality for `twoWaySource S₀ S₁ (α_q : ℝ) hα0 hα1` with respect to
a non-negative rational stationary distribution `fun x => (π_q x : ℝ)`. -/
theorem poincare_inequality_of_twoWayRationalCast_left {n : ℕ}
    (S₀ S₁ : CouplingSource (Fin n))
    (α_q : ℚ) (hα0 : 0 ≤ (α_q : ℝ)) (hα1 : (α_q : ℝ) ≤ 1)
    {π_q : Fin n → ℚ} (hpos : ∀ x : Fin n, 0 ≤ (π_q x : ℝ))
    {γ₀ : ℝ} {f : Fin n → ℝ}
    (h₀ : γ₀ * stationaryVariance (fun x => (π_q x : ℝ)) f ≤
      dirichletForm S₀ (fun x => (π_q x : ℝ)) f) :
    ((1 - (α_q : ℝ)) * γ₀) * stationaryVariance (fun x => (π_q x : ℝ)) f ≤
      dirichletForm (twoWaySource S₀ S₁ (α_q : ℝ) hα0 hα1) (fun x => (π_q x : ℝ)) f :=
  poincare_inequality_twoWaySource_left S₀ S₁ (α_q : ℝ) hα0 hα1 hpos h₀

/-- Right one-sided Poincaré inequality for `twoWaySource S₀ S₁ (α_q : ℝ) hα0 hα1` with respect to
a non-negative rational stationary distribution `fun x => (π_q x : ℝ)`. -/
theorem poincare_inequality_of_twoWayRationalCast_right {n : ℕ}
    (S₀ S₁ : CouplingSource (Fin n))
    (α_q : ℚ) (hα0 : 0 ≤ (α_q : ℝ)) (hα1 : (α_q : ℝ) ≤ 1)
    {π_q : Fin n → ℚ} (hpos : ∀ x : Fin n, 0 ≤ (π_q x : ℝ))
    {γ₁ : ℝ} {f : Fin n → ℝ}
    (h₁ : γ₁ * stationaryVariance (fun x => (π_q x : ℝ)) f ≤
      dirichletForm S₁ (fun x => (π_q x : ℝ)) f) :
    ((α_q : ℝ) * γ₁) * stationaryVariance (fun x => (π_q x : ℝ)) f ≤
      dirichletForm (twoWaySource S₀ S₁ (α_q : ℝ) hα0 hα1) (fun x => (π_q x : ℝ)) f :=
  poincare_inequality_twoWaySource_right S₀ S₁ (α_q : ℝ) hα0 hα1 hpos h₁

/-! ## Section 3: Rational-Cast Two-Way `diagPart` / `offDiagPart` Convex Linearity, Frobenius Coherence Contraction, and Compiled Step-Kraus Approximation -/

/-- Convex linearity of `diagPart ∘ weightedLift` across `twoWaySource S₀ S₁ (α_q : ℝ) hα0 hα1`
for rational weight `α_q : ℚ`. -/
theorem diagPart_weightedLift_of_twoWayRationalCast {n : ℕ}
    (S₀ S₁ : CouplingSource (Fin n))
    (α_q : ℚ) (hα0 : 0 ≤ (α_q : ℝ)) (hα1 : (α_q : ℝ) ≤ 1)
    (π₀ : StationaryLaw S₀) (π₁ : StationaryLaw S₁) (hprob : π₀.prob = π₁.prob)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    diagPart (weightedLift (twoWaySource S₀ S₁ (α_q : ℝ) hα0 hα1)
        (twoWayLaw S₀ S₁ (α_q : ℝ) hα0 hα1 π₀ π₁ hprob) A) =
      (((1 - (α_q : ℝ)) : ℝ) : ℂ) • diagPart (weightedLift S₀ π₀ A) +
        ((α_q : ℝ) : ℂ) • diagPart (weightedLift S₁ π₁ A) :=
  diagPart_weightedLift_twoWaySource S₀ S₁ (α_q : ℝ) hα0 hα1 π₀ π₁ hprob A

/-- Convex linearity of `offDiagPart ∘ weightedLift` across `twoWaySource S₀ S₁ (α_q : ℝ) hα0 hα1`
for rational weight `α_q : ℚ`. -/
theorem offDiagPart_weightedLift_of_twoWayRationalCast {n : ℕ}
    (S₀ S₁ : CouplingSource (Fin n))
    (α_q : ℚ) (hα0 : 0 ≤ (α_q : ℝ)) (hα1 : (α_q : ℝ) ≤ 1)
    (π₀ : StationaryLaw S₀) (π₁ : StationaryLaw S₁) (hprob : π₀.prob = π₁.prob)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    offDiagPart (weightedLift (twoWaySource S₀ S₁ (α_q : ℝ) hα0 hα1)
        (twoWayLaw S₀ S₁ (α_q : ℝ) hα0 hα1 π₀ π₁ hprob) A) =
      (((1 - (α_q : ℝ)) : ℝ) : ℂ) • offDiagPart (weightedLift S₀ π₀ A) +
        ((α_q : ℝ) : ℂ) • offDiagPart (weightedLift S₁ π₁ A) :=
  offDiagPart_weightedLift_twoWaySource S₀ S₁ (α_q : ℝ) hα0 hα1 π₀ π₁ hprob A

/-- Convexity of the squared Frobenius norm of the off-diagonal coherence part under
`twoWaySource S₀ S₁ (α_q : ℝ) hα0 hα1` for rational weight `α_q : ℚ`. -/
theorem frobeniusNormSq_offDiagPart_weightedLift_of_twoWayRationalCast_le {n : ℕ}
    (S₀ S₁ : CouplingSource (Fin n))
    (α_q : ℚ) (hα0 : 0 ≤ (α_q : ℝ)) (hα1 : (α_q : ℝ) ≤ 1)
    (π₀ : StationaryLaw S₀) (π₁ : StationaryLaw S₁) (hprob : π₀.prob = π₁.prob)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    frobeniusNormSq
        (offDiagPart (weightedLift (twoWaySource S₀ S₁ (α_q : ℝ) hα0 hα1)
          (twoWayLaw S₀ S₁ (α_q : ℝ) hα0 hα1 π₀ π₁ hprob) A)) ≤
      (1 - (α_q : ℝ)) * frobeniusNormSq (offDiagPart (weightedLift S₀ π₀ A)) +
        (α_q : ℝ) * frobeniusNormSq (offDiagPart (weightedLift S₁ π₁ A)) :=
  frobeniusNormSq_offDiagPart_weightedLift_twoWaySource_le
    S₀ S₁ (α_q : ℝ) hα0 hα1 π₀ π₁ hprob A

/-- Convex combination of off-diagonal squared Frobenius contraction bounds under
`twoWaySource S₀ S₁ (α_q : ℝ) hα0 hα1` for rational weight `α_q : ℚ`. -/
theorem frobeniusNormSq_offDiagPart_weightedLift_of_twoWayRationalCast_of_survival {n : ℕ}
    (S₀ S₁ : CouplingSource (Fin n))
    (α_q : ℚ) (hα0 : 0 ≤ (α_q : ℝ)) (hα1 : (α_q : ℝ) ≤ 1)
    (π₀ : StationaryLaw S₀) (π₁ : StationaryLaw S₁) (hprob : π₀.prob = π₁.prob)
    {c₀ c₁ : ℝ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hc₀ : frobeniusNormSq (offDiagPart (weightedLift S₀ π₀ A)) ≤
      c₀ * frobeniusNormSq (offDiagPart A))
    (hc₁ : frobeniusNormSq (offDiagPart (weightedLift S₁ π₁ A)) ≤
      c₁ * frobeniusNormSq (offDiagPart A)) :
    frobeniusNormSq
        (offDiagPart (weightedLift (twoWaySource S₀ S₁ (α_q : ℝ) hα0 hα1)
          (twoWayLaw S₀ S₁ (α_q : ℝ) hα0 hα1 π₀ π₁ hprob) A)) ≤
      ((1 - (α_q : ℝ)) * c₀ + (α_q : ℝ) * c₁) * frobeniusNormSq (offDiagPart A) :=
  frobeniusNormSq_offDiagPart_weightedLift_twoWaySource_of_survival
    S₀ S₁ (α_q : ℝ) hα0 hα1 π₀ π₁ hprob hc₀ hc₁

/-- Entrywise bound between `diagPart (stepKrausChannel K A) x y` and the ideal two-way convex
combination `((1 - α_q) : ℂ) * diagPart (weightedLift S₀ π₀ A) x y + (α_q : ℂ) * diagPart (weightedLift S₁ π₁ A) x y`,
bounded by the single-step channel deviation from `weightedLift S_α π_α A`. -/
theorem compiled_stepKraus_twoWay_diagPart_approx {n r : ℕ}
    (S₀ S₁ : CouplingSource (Fin n))
    (α_q : ℚ) (hα0 : 0 ≤ (α_q : ℝ)) (hα1 : (α_q : ℝ) ≤ 1)
    (π₀ : StationaryLaw S₀) (π₁ : StationaryLaw S₁) (hprob : π₀.prob = π₁.prob)
    (K : Fin (2 ^ r) → Matrix (Fin n) (Fin n) ℂ)
    (A : Matrix (Fin n) (Fin n) ℂ) (x y : Fin n) :
    let S_α := twoWaySource S₀ S₁ (α_q : ℝ) hα0 hα1
    let π_α := twoWayLaw S₀ S₁ (α_q : ℝ) hα0 hα1 π₀ π₁ hprob
    ‖diagPart (stepKrausChannel K A) x y -
        ((((1 - (α_q : ℝ)) : ℝ) : ℂ) * (diagPart (weightedLift S₀ π₀ A) x y) +
          ((α_q : ℝ) : ℂ) * (diagPart (weightedLift S₁ π₁ A) x y))‖ ≤
      ‖(stepKrausChannel K A) x y - (weightedLift S_α π_α A) x y‖ := by
  dsimp only
  have hconv :
      (((1 - (α_q : ℝ)) : ℝ) : ℂ) * (diagPart (weightedLift S₀ π₀ A) x y) +
          ((α_q : ℝ) : ℂ) * (diagPart (weightedLift S₁ π₁ A) x y) =
        diagPart (weightedLift (twoWaySource S₀ S₁ (α_q : ℝ) hα0 hα1)
          (twoWayLaw S₀ S₁ (α_q : ℝ) hα0 hα1 π₀ π₁ hprob) A) x y := by
    rw [diagPart_weightedLift_of_twoWayRationalCast, Matrix.add_apply,
      Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
  rw [hconv]
  exact norm_diagPart_sub_le _ _ x y

/-- Entrywise bound between `offDiagPart (stepKrausChannel K A) x y` and the ideal two-way convex
combination `((1 - α_q) : ℂ) * offDiagPart (weightedLift S₀ π₀ A) x y + (α_q : ℂ) * offDiagPart (weightedLift S₁ π₁ A) x y`,
bounded by the single-step channel deviation from `weightedLift S_α π_α A`. -/
theorem compiled_stepKraus_twoWay_offDiagPart_approx {n r : ℕ}
    (S₀ S₁ : CouplingSource (Fin n))
    (α_q : ℚ) (hα0 : 0 ≤ (α_q : ℝ)) (hα1 : (α_q : ℝ) ≤ 1)
    (π₀ : StationaryLaw S₀) (π₁ : StationaryLaw S₁) (hprob : π₀.prob = π₁.prob)
    (K : Fin (2 ^ r) → Matrix (Fin n) (Fin n) ℂ)
    (A : Matrix (Fin n) (Fin n) ℂ) (x y : Fin n) :
    let S_α := twoWaySource S₀ S₁ (α_q : ℝ) hα0 hα1
    let π_α := twoWayLaw S₀ S₁ (α_q : ℝ) hα0 hα1 π₀ π₁ hprob
    ‖offDiagPart (stepKrausChannel K A) x y -
        ((((1 - (α_q : ℝ)) : ℝ) : ℂ) * (offDiagPart (weightedLift S₀ π₀ A) x y) +
          ((α_q : ℝ) : ℂ) * (offDiagPart (weightedLift S₁ π₁ A) x y))‖ ≤
      ‖(stepKrausChannel K A) x y - (weightedLift S_α π_α A) x y‖ := by
  dsimp only
  have hconv :
      (((1 - (α_q : ℝ)) : ℝ) : ℂ) * (offDiagPart (weightedLift S₀ π₀ A) x y) +
          ((α_q : ℝ) : ℂ) * (offDiagPart (weightedLift S₁ π₁ A) x y) =
        offDiagPart (weightedLift (twoWaySource S₀ S₁ (α_q : ℝ) hα0 hα1)
          (twoWayLaw S₀ S₁ (α_q : ℝ) hα0 hα1 π₀ π₁ hprob) A) x y := by
    rw [offDiagPart_weightedLift_of_twoWayRationalCast, Matrix.add_apply,
      Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
  rw [hconv]
  exact norm_offDiagPart_sub_le _ _ x y

/-! ## Section 4: Master Shared-Register Two-Way Convex Mixture & Cesàro Synthesis + Canonical `Fin 3` Specialization -/

/-- Flagship Wave 18A master synthesis for a general two-way convex mixture
`twoWaySource S₀ S₁ (α_q : ℝ) hα0 hα1` compiled on the shared physical register from
`twoWayRationalCoupling C₀ C₁ α_q` and `twoWayRationalKernel P₀ P₁ α_q`:
at `t := quantitativeMixingSteps N_ε B_c (K + 1)` under
`trajectoryCompilationPrecision t B_M K ≤ k`, unifies:
1. Rational and real detailed balance preservation (`IsRationalDetailedBalanced` and
   `S_α.DetailedBalanced π₀.prob`), complete positivity (`CompletelyPositive (weightedMap S_α π_α)`),
   and 1-step Doeblin survival `SourcePair.survival S_α 1 x y ≤ 1 - (α_q : ℝ) * γ` (`x ≠ y`),
2. Zero quantum queries, legality, unitarity, and explicit gate bill for `allStatesBankWord`,
3. Cumulative sector-block and effective-coupling precision `≤ (1 / 2) ^ (K + 1)` + ideal and
   physical trajectory half-trace convergence `≤ (1 / 2) ^ (K + 1)` and `≤ (1 / 2) ^ K`,
4. Exact 1-step expectation preservation, exact 1-step convex variance reduction identity, and
   1-step variance convexity,
5. Exact Dirichlet-form convex linearity and two-sided / one-sided Poincaré spectral gaps
   (`(1 - α_q) * γ₀ + α_q * γ₁`, `(1 - α_q) * γ₀`, `α_q * γ₁`),
6. `diagPart` / `offDiagPart` convex linearity, squared Frobenius off-diagonal coherence
   convexity, and single-step compiled Kraus `diagPart` / `offDiagPart` convex-combination
   approximation bounds,
7. Exact ideal step-Kraus / compiled-Cesàro diagonal-coherence decoupling and precision-budgeted
   compiled Cesàro coherence leakage & diagonal decoupling `≤ (1 / 2) ^ (K + 1)`. -/
theorem sharedRationalTwoWayMixtureAndCesaro_master_synthesis
    {R : Type*} [Fintype R] [DecidableEq R]
    {n D : ℕ} (S₀ S₁ : CouplingSource (Fin n))
    (π₀ : StationaryLaw S₀) (π₁ : StationaryLaw S₁) (hprob : π₀.prob = π₁.prob)
    (hCP₀ : CompletelyPositive (weightedMap S₀ π₀))
    (hCP₁ : CompletelyPositive (weightedMap S₁ π₁))
    (C₀ C₁ : Fin n → Fin n → Fin n → Fin n → ℚ)
    (P₀ P₁ : Fin n → Fin n → ℚ) (π_q : Fin n → ℚ)
    (hC₀ : ∀ a b x y, (C₀ a b x y : ℝ) = S₀.coupling a b x y)
    (hC₁ : ∀ a b x y, (C₁ a b x y : ℝ) = S₁.coupling a b x y)
    (hP₀ : ∀ a x, (P₀ a x : ℝ) = S₀.kernel a x)
    (hP₁ : ∀ a x, (P₁ a x : ℝ) = S₁.kernel a x)
    (hπ : ∀ x, (π_q x : ℝ) = π₀.prob x)
    (hDB₀_q : IsRationalDetailedBalanced P₀ π_q)
    (hDB₁_q : IsRationalDetailedBalanced P₁ π_q)
    (α_q : ℚ) (hα0 : 0 ≤ (α_q : ℝ)) (hα1 : (α_q : ℝ) ≤ 1)
    {N_ε B_c B_M K k : ℕ}
    (hk : trajectoryCompilationPrecision (quantitativeMixingSteps N_ε B_c (K + 1)) B_M K ≤ k)
    (T : RoundedTargets n)
    (hT : compileTargets n (twoWayRationalCoupling C₀ C₁ α_q)
      (twoWayRationalKernel P₀ P₁ α_q) k = some T)
    (s q : ℕ) (hq : sharedFullBankSelectorBits n T.registerBits k ≤ q)
    (hs : s - 1 ≤ sharedReflectWorkCount T.registerBits q)
    (hn_s : n ≤ 2 ^ s)
    (checked : Fin n → CheckedCompletion (2 ^ T.registerBits))
    (hchk : ∀ x : Fin n, compileCheckedBlock T k x = some (checked x))
    {γ C_dom : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hstep₁ : ∀ x y : Fin n, x ≠ y → SourcePair.survival S₁ 1 x y ≤ 1 - γ)
    (hN : (1 : ℝ) ≤ (N_ε : ℝ) * ((α_q : ℝ) * γ))
    (hC0 : 0 ≤ C_dom) (hCB : C_dom ≤ (2 : ℝ) ^ B_c)
    (hmass : ∀ x : Fin n, 1 ≤ C_dom * π₀.prob x)
    (A : Operator n) (hA : A.PosSemidef) (htr : Matrix.trace A = 1)
    (Enc : Operator n →ₗ[ℂ] Operator D)
    (hEnc : ∀ B : Operator n, Matrix.traceNorm (Enc B) = Matrix.traceNorm B)
    (Φ_step : Operator D →ₗ[ℂ] Operator D)
    (hcontract : ∀ X : Operator D, Matrix.traceNorm (Φ_step X) ≤ Matrix.traceNorm X)
    (δ_step : ℝ)
    (hlocal : ∀ m : ℕ,
      Matrix.traceNorm
          (Φ_step
              (Enc (((weightedLift (twoWaySource S₀ S₁ (α_q : ℝ) hα0 hα1)
                (twoWayLaw S₀ S₁ (α_q : ℝ) hα0 hα1 π₀ π₁ hprob))^[m]) A)) -
            Enc (((weightedLift (twoWaySource S₀ S₁ (α_q : ℝ) hα0 hα1)
              (twoWayLaw S₀ S₁ (α_q : ℝ) hα0 hα1 π₀ π₁ hprob))^[m + 1]) A)) / 2 ≤
        δ_step)
    (hδ_step : δ_step ≤ (2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2))) :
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
            (1 / 2 : ℝ) ^ (K + 1)))) := by
  dsimp only
  let S_α := twoWaySource S₀ S₁ (α_q : ℝ) hα0 hα1
  let π_α := twoWayLaw S₀ S₁ (α_q : ℝ) hα0 hα1 π₀ π₁ hprob
  have hCP_α := completelyPositive_twoWaySource S₀ S₁ (α_q : ℝ) hα0 hα1 π₀ π₁ hprob hCP₀ hCP₁
  have hC_α := twoWayRationalCoupling_cast S₀ S₁ C₀ C₁ hC₀ hC₁ α_q hα0 hα1
  have hP_α := twoWayRationalKernel_cast S₀ S₁ P₀ P₁ hP₀ hP₁ α_q hα0 hα1
  have hDB_q := isRationalDetailedBalanced_twoWayRationalKernel α_q hDB₀_q hDB₁_q
  have hDB_α := detailedBalanced_of_isRationalDetailedBalanced
    S_α π₀.prob (twoWayRationalKernel P₀ P₁ α_q) π_q hP_α hπ hDB_q
  have hstep_α := twoWaySource_doeblin_one_step_le S₀ S₁ (α_q : ℝ) hα0 hα1 hstep₁
  have hαγ0 : 0 ≤ (α_q : ℝ) * γ := mul_nonneg hα0 hγ0
  have hαγ1 : (α_q : ℝ) * γ ≤ 1 := by nlinarith
  have hsyn := sharedRationalTrajectoryPrecision_synthesis (R := R)
    S_α π_α hCP_α (twoWayRationalCoupling C₀ C₁ α_q) (twoWayRationalKernel P₀ P₁ α_q)
    hC_α hP_α hk T hT s q hq hs hn_s checked hchk hαγ0 hαγ1 hstep_α hN hC0 hCB hmass
    A hA htr Enc hEnc Φ_step hcontract δ_step hlocal hδ_step
  dsimp only at hsyn
  rcases hsyn with
    ⟨hleg, hunitW, hunitU, hqueries, hgate, herr_blk, hcoupl, hδ, hideal, _, htot⟩
  refine ⟨⟨hDB_q, hDB_α, hCP_α, hstep_α⟩,
    ⟨hleg, hunitW, hunitU, hqueries, hgate⟩,
    ⟨herr_blk, hcoupl, hδ, hideal, htot⟩,
    fun f =>
      ⟨stationaryExpectation_kernelAct_of_twoWayRationalCast S₀ S₁ α_q hα0 hα1 π₀ π₁ hprob f,
       stationaryVariance_kernelAct_of_twoWayRationalCast_diff_eq S₀ S₁ α_q hα0 hα1 π₀ π₁ hprob f,
       stationaryVariance_kernelAct_of_twoWayRationalCast_le S₀ S₁ α_q hα0 hα1 π₀ π₁ hprob f⟩,
    ⟨fun f => dirichletForm_twoWaySource S₀ S₁ (α_q : ℝ) hα0 hα1 π₀.prob f,
     fun f h₀ h₁ => poincare_inequality_twoWaySource S₀ S₁ (α_q : ℝ) hα0 hα1 π₀.prob h₀ h₁,
     fun f h₀ =>
       poincare_inequality_twoWaySource_left S₀ S₁ (α_q : ℝ) hα0 hα1
         (fun x => le_of_lt (π₀.positive x)) h₀,
     fun f h₁ =>
       poincare_inequality_twoWaySource_right S₀ S₁ (α_q : ℝ) hα0 hα1
         (fun x => le_of_lt (π₀.positive x)) h₁⟩,
    ⟨fun B =>
       ⟨diagPart_weightedLift_of_twoWayRationalCast S₀ S₁ α_q hα0 hα1 π₀ π₁ hprob B,
        offDiagPart_weightedLift_of_twoWayRationalCast S₀ S₁ α_q hα0 hα1 π₀ π₁ hprob B,
        frobeniusNormSq_offDiagPart_weightedLift_of_twoWayRationalCast_le
          S₀ S₁ α_q hα0 hα1 π₀ π₁ hprob B⟩,
     fun B x y =>
       ⟨compiled_stepKraus_twoWay_diagPart_approx S₀ S₁ α_q hα0 hα1 π₀ π₁ hprob _ B x y,
        compiled_stepKraus_twoWay_offDiagPart_approx S₀ S₁ α_q hα0 hα1 π₀ π₁ hprob _ B x y⟩⟩,
    ⟨fun B =>
       ⟨diagPart_stepKrausChannel_idealStepKraus_iterate_offDiagPart_eq_zero
          S_α π_α _ _ hC_α hP_α k T hT _ B,
        diagPart_stepKrausChannel_idealStepKraus_iterate_eq_diagPart
          S_α π_α _ _ hC_α hP_α k T hT _ B,
        diagPart_compiledCesaroChannel_idealStepKraus_offDiagPart_eq_zero
          S_α π_α _ _ hC_α hP_α k T hT _ B,
        diagPart_compiledCesaroChannel_idealStepKraus_eq_diagPart
          S_α π_α _ _ hC_α hP_α k T hT _ B⟩,
     fun δ_t hδ_t =>
       ⟨fun B x y hstep =>
          compiled_cesaro_coherence_leakage_precision_budget
            S_α π_α _ hk δ_t hδ_t B x y hstep,
        fun B x y hstep =>
          compiled_cesaro_diagPart_decoupling_precision_budget
            S_α π_α _ hk δ_t hδ_t B x y hstep⟩⟩⟩

/-- Concrete `Fin 3` instantiation of `sharedRationalTwoWayMixtureAndCesaro_master_synthesis`
for the two-way convex mixture of `swapSource3` and
`coalescingSource swapLaw3.prob swapLaw3.positive swapLaw3.normalized`
(`twoWayRationalCoupling swapRationalCoupling3 (coalescingRationalCoupling uniformRationalProb3) α_q`
and `twoWayRationalKernel swapRationalKernel3 (coalescingRationalKernel uniformRationalProb3) α_q`,
with `γ = 1`, `B_c = 2`, `C_dom = 3 ≤ 2 ^ 2`). -/
theorem sharedRationalTwoWaySwapCoalescing3_synthesis
    {R : Type*} [Fintype R] [DecidableEq R]
    {D : ℕ} (α_q : ℚ) (hα0 : 0 ≤ (α_q : ℝ)) (hα1 : (α_q : ℝ) ≤ 1)
    {N_ε B_M K k : ℕ}
    (hk : trajectoryCompilationPrecision (quantitativeMixingSteps N_ε 2 (K + 1)) B_M K ≤ k)
    (T : RoundedTargets 3)
    (hT : compileTargets 3
      (twoWayRationalCoupling swapRationalCoupling3
        (coalescingRationalCoupling uniformRationalProb3) α_q)
      (twoWayRationalKernel swapRationalKernel3
        (coalescingRationalKernel uniformRationalProb3) α_q) k = some T)
    (s q : ℕ) (hq : sharedFullBankSelectorBits 3 T.registerBits k ≤ q)
    (hs : s - 1 ≤ sharedReflectWorkCount T.registerBits q)
    (hn_s : 3 ≤ 2 ^ s)
    (checked : Fin 3 → CheckedCompletion (2 ^ T.registerBits))
    (hchk : ∀ x : Fin 3, compileCheckedBlock T k x = some (checked x))
    (hN : (1 : ℝ) ≤ (N_ε : ℝ) * (α_q : ℝ))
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
        δ_step)
    (hδ_step : δ_step ≤ (2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2))) :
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
            (1 / 2 : ℝ) ^ (K + 1)))) := by
  have hmass : ∀ x : Fin 3, 1 ≤ (3 : ℝ) * swapLaw3.prob x := by
    intro x
    norm_num [swapLaw3]
  exact sharedRationalTwoWayMixtureAndCesaro_master_synthesis (R := R)
    swapSource3 (coalescingSource swapLaw3.prob swapLaw3.positive swapLaw3.normalized)
    swapLaw3 (coalescingLaw swapLaw3.prob swapLaw3.positive swapLaw3.normalized) rfl
    swapSource3_completelyPositive
    (coalescingSource_completelyPositive swapLaw3.prob swapLaw3.positive swapLaw3.normalized
      (coalescingLaw swapLaw3.prob swapLaw3.positive swapLaw3.normalized))
    swapRationalCoupling3 (coalescingRationalCoupling uniformRationalProb3)
    swapRationalKernel3 (coalescingRationalKernel uniformRationalProb3) uniformRationalProb3
    swapRationalCoupling3_cast
    (coalescingRationalCoupling_cast swapLaw3.prob swapLaw3.positive swapLaw3.normalized
      uniformRationalProb3 uniformRationalProb3_cast)
    swapRationalKernel3_cast
    (coalescingRationalKernel_cast swapLaw3.prob swapLaw3.positive swapLaw3.normalized
      uniformRationalProb3 uniformRationalProb3_cast)
    uniformRationalProb3_cast
    isRationalDetailedBalanced_swapRationalKernel3
    (isRationalDetailedBalanced_coalescingRationalKernel uniformRationalProb3)
    α_q hα0 hα1 hk T hT s q hq hs hn_s checked hchk
    (γ := 1) (C_dom := 3) (by norm_num) (by norm_num)
    (fun x y _ => by
      rw [survival_coalescingSource_succ swapLaw3.prob swapLaw3.positive swapLaw3.normalized 0 x y,
        sub_self])
    (by simpa only [mul_one] using hN) (by norm_num) (by norm_num) hmass
    A hA htr Enc hEnc Φ_step hcontract δ_step hlocal hδ_step

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.SharedRationalChannel

export QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern
  (kernelAct_of_twoWayRationalCast
   stationaryExpectation_kernelAct_of_twoWayRationalCast
   stationaryVariance_kernelAct_of_twoWayRationalCast_diff_eq
   stationaryVariance_kernelAct_of_twoWayRationalCast_le
   stationaryVariance_kernelAct_of_twoWayRationalCast_le_of_contraction
   dirichletForm_of_twoWayRationalCast
   poincare_inequality_of_twoWayRationalCast
   poincare_inequality_of_twoWayRationalCast_left
   poincare_inequality_of_twoWayRationalCast_right
   diagPart_weightedLift_of_twoWayRationalCast
   offDiagPart_weightedLift_of_twoWayRationalCast
   frobeniusNormSq_offDiagPart_weightedLift_of_twoWayRationalCast_le
   frobeniusNormSq_offDiagPart_weightedLift_of_twoWayRationalCast_of_survival
   compiled_stepKraus_twoWay_diagPart_approx
   compiled_stepKraus_twoWay_offDiagPart_approx
   sharedRationalTwoWayMixtureAndCesaro_master_synthesis
   sharedRationalTwoWaySwapCoalescing3_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.SharedRationalChannel

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General

export DyadicPattern
  (kernelAct_of_twoWayRationalCast
   stationaryExpectation_kernelAct_of_twoWayRationalCast
   stationaryVariance_kernelAct_of_twoWayRationalCast_diff_eq
   stationaryVariance_kernelAct_of_twoWayRationalCast_le
   stationaryVariance_kernelAct_of_twoWayRationalCast_le_of_contraction
   dirichletForm_of_twoWayRationalCast
   poincare_inequality_of_twoWayRationalCast
   poincare_inequality_of_twoWayRationalCast_left
   poincare_inequality_of_twoWayRationalCast_right
   diagPart_weightedLift_of_twoWayRationalCast
   offDiagPart_weightedLift_of_twoWayRationalCast
   frobeniusNormSq_offDiagPart_weightedLift_of_twoWayRationalCast_le
   frobeniusNormSq_offDiagPart_weightedLift_of_twoWayRationalCast_of_survival
   compiled_stepKraus_twoWay_diagPart_approx
   compiled_stepKraus_twoWay_offDiagPart_approx
   sharedRationalTwoWayMixtureAndCesaro_master_synthesis
   sharedRationalTwoWaySwapCoalescing3_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization.General

namespace QuantumAlgorithmResearch.CouplingCPCharacterization

export QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern
  (kernelAct_of_twoWayRationalCast
   stationaryExpectation_kernelAct_of_twoWayRationalCast
   stationaryVariance_kernelAct_of_twoWayRationalCast_diff_eq
   stationaryVariance_kernelAct_of_twoWayRationalCast_le
   stationaryVariance_kernelAct_of_twoWayRationalCast_le_of_contraction
   dirichletForm_of_twoWayRationalCast
   poincare_inequality_of_twoWayRationalCast
   poincare_inequality_of_twoWayRationalCast_left
   poincare_inequality_of_twoWayRationalCast_right
   diagPart_weightedLift_of_twoWayRationalCast
   offDiagPart_weightedLift_of_twoWayRationalCast
   frobeniusNormSq_offDiagPart_weightedLift_of_twoWayRationalCast_le
   frobeniusNormSq_offDiagPart_weightedLift_of_twoWayRationalCast_of_survival
   compiled_stepKraus_twoWay_diagPart_approx
   compiled_stepKraus_twoWay_offDiagPart_approx
   sharedRationalTwoWayMixtureAndCesaro_master_synthesis
   sharedRationalTwoWaySwapCoalescing3_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.RationalLDL

export QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern
  (kernelAct_of_twoWayRationalCast
   stationaryExpectation_kernelAct_of_twoWayRationalCast
   stationaryVariance_kernelAct_of_twoWayRationalCast_diff_eq
   stationaryVariance_kernelAct_of_twoWayRationalCast_le
   stationaryVariance_kernelAct_of_twoWayRationalCast_le_of_contraction
   dirichletForm_of_twoWayRationalCast
   poincare_inequality_of_twoWayRationalCast
   poincare_inequality_of_twoWayRationalCast_left
   poincare_inequality_of_twoWayRationalCast_right
   diagPart_weightedLift_of_twoWayRationalCast
   offDiagPart_weightedLift_of_twoWayRationalCast
   frobeniusNormSq_offDiagPart_weightedLift_of_twoWayRationalCast_le
   frobeniusNormSq_offDiagPart_weightedLift_of_twoWayRationalCast_of_survival
   compiled_stepKraus_twoWay_diagPart_approx
   compiled_stepKraus_twoWay_offDiagPart_approx
   sharedRationalTwoWayMixtureAndCesaro_master_synthesis
   sharedRationalTwoWaySwapCoalescing3_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization.RationalLDL
