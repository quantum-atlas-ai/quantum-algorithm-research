import QuantumAlgorithmResearch.CouplingCPCharacterization.SharedRationalFullQuantumDirichletAndPoincareBridge
import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralFullQuantumRayleighQuotientAndSpectralGap
set_option backward.isDefEq.respectTransparency false
/-! # Shared-register rational full-operator quantum Rayleigh quotient, centered full-operator calculus, and compiled Cesàro centered Rayleigh inner-product bridge

Only Section 1 below is
formalized (`stationaryExpectation_of_rationalCast` through
`decoupledFullQuantumRayleighCovariance_of_rationalCast_add_decoupledDirichlet`). Items 2–5 of the list
are the planned continuation and are **not yet proved**.

This module connects the centered full-operator projection `centeredFullOperator`, the $t$-step
full-operator quantum Rayleigh covariance functional `fullQuantumRayleighCovariance`, the
$\gamma$-damped block-decoupled Rayleigh covariance `decoupledFullQuantumRayleighCovariance`, and
the Cesàro full-operator quantum Rayleigh covariance `cesaroFullQuantumRayleighCovariance`
(`GeneralFullQuantumRayleighQuotientAndSpectralGap`) with the shared-register rational compilation
pipeline and compiled Cesàro channels (`SharedRationalFullQuantumDirichletAndPoincareBridge`):

1. **Rational-Cast Centered Full Operator & Rayleigh–Dirichlet Conservation**:
   - Defines `centeredObservable` and proves `stationaryExpectation_of_rationalCast`,
     `centeredFullOperator_of_rationalCast`, `centeredFullOperator_diagObservable`, and
     `totalCenteredQuantumEnergy_centeredFullOperator_of_rationalCast`.
   - Proves `fullQuantumRayleighCovariance_of_rationalCast_add_fullQuantumDirichletEnergy`,
     `fullQuantumRayleighCovariance_of_rationalCast_of_pos`,
     `fullQuantumPoincare_iff_rayleigh_upper_bound_of_rationalCast`, and
     `decoupledFullQuantumRayleighCovariance_of_rationalCast_add_decoupledDirichlet`.
2. **Rational Detailed-Balance $2t$-Step Full-Operator Rayleigh Positivity & Antitonicity**:
   - Under `IsRationalDetailedBalanced P π_q`, proves
     `fullQuantumRayleighCovariance_two_mul_eq_totalCenteredQuantumEnergy_iter_of_rationalDetailedBalanced`,
     `fullQuantumRayleighCovariance_two_mul_nonneg_of_rationalDetailedBalanced`,
     `fullQuantumRayleighCovariance_two_mul_le_totalCenteredQuantumEnergy_of_rationalDetailedBalanced`,
     and `fullQuantumRayleighCovariance_two_mul_anti_of_rationalDetailedBalanced`.
3. **Rational Refresh & Lazy-Refresh Full-Operator Rayleigh Upper Bounds**:
   - Proves 1-step and $2t$-step full-operator quantum Rayleigh covariance upper bounds
     `fullQuantumRayleighCovariance_one_of_refreshRationalCast_le`,
     `fullQuantumRayleighCovariance_two_mul_of_refreshRationalCast_le`,
     `fullQuantumRayleighCovariance_one_of_lazyRefreshRationalCast_le`, and
     `fullQuantumRayleighCovariance_two_mul_of_lazyRefreshRationalCast_le`.
4. **Compiled Cesàro Centered Rayleigh Covariance Tracking & $2^{-(K+1)}$ Precision Budget**:
   - Defines `cesaroFullQuantumRayleighCovariance` and proves
     `cesaroFullQuantumRayleighCovariance_add_cesaroFullQuantumDirichletEnergy_of_rationalCast`,
     `cesaroFullQuantumRayleighCovariance_eq_cesaro_fullQuantumRayleighCovariance_of_rationalCast`,
     `cesaroFullQuantumRayleighCovariance_diagObservable_eq`,
     `compiled_cesaro_idealStepKraus_cesaroFullQuantumRayleighCovariance_eq`,
     `compiled_cesaro_cesaroFullQuantumRayleighCovariance_approx`, and
     `compiled_cesaro_cesaroFullQuantumRayleighCovariance_precision_budget`.
5. **Master Synthesis & 3-State Canonical Instantiation**:
   - Proves `sharedRationalFullQuantumRayleighAndCentered_master_synthesis` and its concrete `Fin 3`
     instantiation `sharedRationalRefreshSwap3_fullQuantumRayleigh_synthesis`.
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
open QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralMultiStepDirichletAndCesaroVarianceBridge
open QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralReversibleRayleighQuotientAndSpectralGap
open QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralReversibleEvenPowerPositivityAndDirichlet
open QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralQuantumKMSInnerProductAndDetailedBalance
open QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralFullQuantumKMSOrthogonalDecompositionAndContraction
open QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralFullQuantumDirichletAndPoincareInequality
open QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralFullQuantumRayleighQuotientAndSpectralGap
open QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
open QuantumAlgorithmResearch.CouplingCPCharacterization.RationalLDL
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator Kronecker ComplexOrder

/-! ## Section 1: Rational-Cast Centered Full Operator & Rayleigh–Dirichlet Conservation -/

/-- Centered classical observable `centeredObservable π_prob f x = f x - stationaryExpectation π_prob f`. -/
noncomputable def centeredObservable {n : ℕ}
    (π_prob : Fin n → ℝ) (f : Fin n → ℝ) : Fin n → ℝ :=
  fun x => f x - stationaryExpectation π_prob f

/-- Expression of `stationaryExpectation π_prob f` via a rational stationary distribution
`π_q : Fin n → ℚ` casting to `π_prob`. -/
theorem stationaryExpectation_of_rationalCast {n : ℕ}
    (π_prob : Fin n → ℝ) (π_q : Fin n → ℚ)
    (hπ : ∀ x : Fin n, (π_q x : ℝ) = π_prob x)
    (f : Fin n → ℝ) :
    stationaryExpectation π_prob f = ∑ x : Fin n, (π_q x : ℝ) * f x := by
  unfold stationaryExpectation
  apply Finset.sum_congr rfl
  intro x _
  rw [hπ x]

/-- Rational-cast representation of `centeredFullOperator π_prob A` via `π_q : Fin n → ℚ`. -/
theorem centeredFullOperator_of_rationalCast {n : ℕ}
    (π_prob : Fin n → ℝ) (π_q : Fin n → ℚ)
    (hπ : ∀ x : Fin n, (π_q x : ℝ) = π_prob x)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    centeredFullOperator π_prob A =
      A - diagObservable (fun x => (π_q x : ℝ))
        (fun _ => ∑ x : Fin n, (π_q x : ℝ) * realDiag π_prob A x) := by
  have hprob : (fun x => (π_q x : ℝ)) = π_prob := by
    ext x
    exact hπ x
  unfold centeredFullOperator
  rw [hprob, stationaryExpectation_of_rationalCast π_prob π_q hπ (realDiag π_prob A)]

/-- On any embedded classical observable `diagObservable π.prob g`, `centeredFullOperator`
intertwines with `centeredObservable`. -/
theorem centeredFullOperator_diagObservable {n : ℕ}
    {S : CouplingSource (Fin n)} (π : StationaryLaw S) (g : Fin n → ℝ) :
    centeredFullOperator π.prob (diagObservable π.prob g) =
      diagObservable π.prob (centeredObservable π.prob g) := by
  unfold centeredFullOperator centeredObservable
  rw [realDiag_diagObservable π.positive g]
  ext x y
  by_cases hxy : x = y
  · subst hxy
    simp [diagObservable]
    ring
  · simp [diagObservable, hxy]

/-- Invariance of `totalCenteredQuantumEnergy` under `centeredFullOperator` for any coupling `S`
with rational stationary cast `π_q`. -/
theorem totalCenteredQuantumEnergy_centeredFullOperator_of_rationalCast {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (π_q : Fin n → ℚ) (_hπ : ∀ x : Fin n, (π_q x : ℝ) = π.prob x)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    totalCenteredQuantumEnergy π.prob (centeredFullOperator π.prob A) =
      totalCenteredQuantumEnergy π.prob A :=
  totalCenteredQuantumEnergy_centeredFullOperator π.positive π.normalized A

/-- Complementary conservation law
`fullQuantumRayleighCovariance S π t A + fullQuantumDirichletEnergy S π t A = totalCenteredQuantumEnergy π.prob A`
for any coupling `S` with rational casts `(P, π_q)`. -/
theorem fullQuantumRayleighCovariance_of_rationalCast_add_fullQuantumDirichletEnergy {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (P : Fin n → Fin n → ℚ) (π_q : Fin n → ℚ)
    (_hP : ∀ a x : Fin n, (P a x : ℝ) = S.kernel a x)
    (_hπ : ∀ x : Fin n, (π_q x : ℝ) = π.prob x)
    (t : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    fullQuantumRayleighCovariance S π t A +
      fullQuantumDirichletEnergy S π t A =
      totalCenteredQuantumEnergy π.prob A :=
  fullQuantumRayleighCovariance_add_fullQuantumDirichletEnergy S π t A

/-- For $1 \le t$, `fullQuantumRayleighCovariance S π t A` reduces to the classical $t$-step
Rayleigh covariance of `centeredObservable π.prob (realDiag π.prob A)` because `(diagWeightedLift S π)^[t]`
annihilates the off-diagonal coherence block. -/
theorem fullQuantumRayleighCovariance_of_rationalCast_of_pos {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (P : Fin n → Fin n → ℚ) (π_q : Fin n → ℚ)
    (_hP : ∀ a x : Fin n, (P a x : ℝ) = S.kernel a x)
    (_hπ : ∀ x : Fin n, (π_q x : ℝ) = π.prob x)
    {t : ℕ} (ht : 1 ≤ t) (A : Matrix (Fin n) (Fin n) ℂ) :
    fullQuantumRayleighCovariance S π t A =
      stationaryInner π.prob
        (centeredObservable π.prob (realDiag π.prob A))
        (iterKernelAct S t (centeredObservable π.prob (realDiag π.prob A))) := by
  have hsum := fullQuantumRayleighCovariance_add_fullQuantumDirichletEnergy S π t A
  rw [fullQuantumDirichletEnergy_of_pos S π ht A] at hsum
  unfold totalCenteredQuantumEnergy quantumDiagDirichletEnergy at hsum
  have hvar := stationaryVariance_eq_stationaryInner_centered π.prob (realDiag π.prob A)
  have hshift :=
    iterDirichletEnergy_shift_const S π t (realDiag π.prob A)
      (stationaryExpectation π.prob (realDiag π.prob A))
  unfold iterDirichletEnergy at hshift
  change stationaryVariance π.prob (realDiag π.prob A) =
    stationaryInner π.prob (centeredObservable π.prob (realDiag π.prob A))
      (centeredObservable π.prob (realDiag π.prob A)) at hvar
  change stationaryInner π.prob (centeredObservable π.prob (realDiag π.prob A))
      (centeredObservable π.prob (realDiag π.prob A)) -
    stationaryInner π.prob (centeredObservable π.prob (realDiag π.prob A))
      (iterKernelAct S t (centeredObservable π.prob (realDiag π.prob A))) =
    iterDirichletEnergy S π.prob t (realDiag π.prob A) at hshift
  linarith

/-- Equivalence between the $t$-step full-operator quantum Poincaré inequality and the $t$-step
full-operator Rayleigh covariance upper bound for any coupling `S` with rational casts `(P, π_q)`. -/
theorem fullQuantumPoincare_iff_rayleigh_upper_bound_of_rationalCast {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (P : Fin n → Fin n → ℚ) (π_q : Fin n → ℚ)
    (_hP : ∀ a x : Fin n, (P a x : ℝ) = S.kernel a x)
    (_hπ : ∀ x : Fin n, (π_q x : ℝ) = π.prob x)
    (γ : ℝ) (t : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    γ * totalCenteredQuantumEnergy π.prob A ≤ fullQuantumDirichletEnergy S π t A ↔
      fullQuantumRayleighCovariance S π t A ≤
        (1 - γ) * totalCenteredQuantumEnergy π.prob A :=
  fullQuantumPoincare_iff_rayleigh_upper_bound_pointwise S π γ t A

/-- Complementary conservation law for `decoupledFullQuantumRayleighCovariance` and the closed-form
$\gamma$-damped Dirichlet energy. -/
theorem decoupledFullQuantumRayleighCovariance_of_rationalCast_add_decoupledDirichlet {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (P : Fin n → Fin n → ℚ) (π_q : Fin n → ℚ)
    (_hP : ∀ a x : Fin n, (P a x : ℝ) = S.kernel a x)
    (_hπ : ∀ x : Fin n, (π_q x : ℝ) = π.prob x)
    (γ : ℝ) (t : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    decoupledFullQuantumRayleighCovariance S π γ t A +
      (quantumDiagDirichletEnergy S π.prob t A +
        (1 - γ ^ t) * frobNormSq (offDiagPart A)) =
      totalCenteredQuantumEnergy π.prob A := by
  rw [← decoupledFullQuantumDirichlet_eq S π γ t A]
  exact decoupledFullQuantumRayleighCovariance_add_decoupledDirichlet S π γ t A
