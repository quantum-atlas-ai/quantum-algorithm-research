import QuantumAlgorithmResearch.CouplingCPCharacterization.SharedRationalEvenPowerAndIteratedDirichletBridge
import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralQuantumKMSInnerProductAndDetailedBalance
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.AdaptiveCP.BranchTrace

/-! # Shared-register rational quantum KMS diagonal inner product, quantum–classical diagonal intertwining, and quantum diagonal Dirichlet energy

This module connects the stationary KMS-weighted diagonal inner product `kmsDiagInner`,
the $\pi$-weighted diagonal observable embedding `diagObservable`, the $\pi$-relative real
diagonal extraction `realDiag`, and the $t$-step quantum diagonal Dirichlet energy
`quantumDiagDirichletEnergy` (`GeneralQuantumKMSInnerProductAndDetailedBalance`) with the
shared-register rational compilation pipeline and compiled Cesàro channels
(`SharedRationalEvenPowerAndIteratedDirichletBridge`):

1. **Rational-Cast Quantum–Classical Diagonal Intertwining**:
   - Proves `weightedLift_iter_diagObservable_of_rationalCast`,
     `realDiag_weightedLift_of_rationalCast`, `realDiag_weightedLift_iter_of_rationalCast`,
     and `realDiag_cesaroLift_of_rationalCast`.
2. **Rational-Cast Quantum KMS Diagonal Self-Adjointness and Even-Power Positivity**:
   - Proves directly from `IsRationalDetailedBalanced P π_q`:
     `kmsDiagInner_weightedLift_selfAdjoint_of_rationalDetailedBalanced`,
     `kmsDiagInner_weightedLift_iter_selfAdjoint_of_rationalDetailedBalanced`,
     `kmsDiagInner_cesaroLift_selfAdjoint_of_rationalDetailedBalanced`,
     `kmsDiagInner_weightedLift_iter_two_mul_nonneg_of_rationalDetailedBalanced`,
     `stationaryVariance_realDiag_weightedLift_iter_eq_kmsDiagInner_two_mul_of_rationalDetailedBalanced`,
     `kmsDiagInner_weightedLift_iter_two_mul_le_self_of_rationalDetailedBalanced`, and
     `kmsDiagInner_weightedLift_iter_two_mul_anti_of_rationalDetailedBalanced`.
3. **Rational-Cast Quantum Diagonal Dirichlet Energy**:
   - Proves `quantumDiagDirichletEnergy_of_rationalCast`,
     `quantumDiagDirichletEnergy_two_mul_eq_variance_diff_of_rationalDetailedBalanced`,
     `quantumDiagDirichletEnergy_two_mul_nonneg_of_rationalDetailedBalanced`,
     `quantumDiagDirichletEnergy_two_mul_le_stationaryVariance_of_rationalDetailedBalanced`,
     `quantumDiagDirichletEnergy_two_mul_mono_of_rationalDetailedBalanced`,
     `quantumDiagDirichletEnergy_two_mul_of_refreshRationalCast_ge`, and
     `quantumDiagDirichletEnergy_two_mul_of_lazyRefreshRationalCast_ge`.
4. **Compiled Step-Kraus & Cesàro Quantum Diagonal Bridges**:
   - Proves `compiled_cesaro_idealStepKraus_realDiag_eq`,
     `compiled_cesaro_idealStepKraus_kmsDiagInner_eq`,
     `compiled_cesaro_idealStepKraus_quantumDiagDirichletEnergy_eq`,
     `compiled_cesaro_realDiag_approx`, `compiled_cesaro_kmsDiagInner_approx`, and
     `compiled_cesaro_kmsDiagInner_precision_budget`.
5. **Master Synthesis & Canonical `Fin 3` Specialization**:
   - Proves `sharedRationalQuantumKMSAndDiagDirichlet_master_synthesis` and its concrete `Fin 3`
     instantiation `sharedRationalRefreshSwap3_quantumKMS_synthesis`.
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
open QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
open QuantumAlgorithmResearch.CouplingCPCharacterization.RationalLDL
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator Kronecker ComplexOrder

/-! ## Section 1: Rational-Cast Quantum–Classical Diagonal Intertwining -/

/-- Exact $t$-step intertwining of `diagPart ∘ (weightedLift S π)^[t]` with `iterKernelAct S t`
on `diagObservable (fun x => (π_q x : ℝ)) f` for a rational stationary distribution `π_q`. -/
theorem weightedLift_iter_diagObservable_of_rationalCast {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (π_q : Fin n → ℚ) (hπ : ∀ x : Fin n, (π_q x : ℝ) = π.prob x)
    (t : ℕ) (f : Fin n → ℝ) :
    diagPart (((weightedLift S π)^[t]) (diagObservable (fun x => (π_q x : ℝ)) f)) =
      diagObservable (fun x => (π_q x : ℝ)) (iterKernelAct S t f) := by
  have hprob : (fun x => (π_q x : ℝ)) = π.prob := by
    ext x
    exact hπ x
  rw [hprob]
  exact weightedLift_iter_diagObservable S π t f

/-- Exact 1-step intertwining of `realDiag π.prob (weightedLift S π A)` with the rational kernel
cast `P : Fin n → Fin n → ℚ`. -/
theorem realDiag_weightedLift_of_rationalCast {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (P : Fin n → Fin n → ℚ) (hP : ∀ a x : Fin n, (P a x : ℝ) = S.kernel a x)
    (A : Matrix (Fin n) (Fin n) ℂ) (x : Fin n) :
    realDiag π.prob (weightedLift S π A) x =
      ∑ a : Fin n, (P a x : ℝ) * realDiag π.prob A a := by
  rw [congr_fun (realDiag_weightedLift S π A) x]
  dsimp [kernelAct]
  apply Finset.sum_congr rfl
  intro a _
  rw [hP a x]

/-- Exact $t$-step intertwining of `realDiag (fun x => (π_q x : ℝ))` with `(weightedLift S π)^[t]`
and `iterKernelAct S t` for a rational stationary distribution `π_q`. -/
theorem realDiag_weightedLift_iter_of_rationalCast {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (π_q : Fin n → ℚ) (hπ : ∀ x : Fin n, (π_q x : ℝ) = π.prob x)
    (t : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    realDiag (fun x => (π_q x : ℝ)) (((weightedLift S π)^[t]) A) =
      iterKernelAct S t (realDiag (fun x => (π_q x : ℝ)) A) := by
  have hprob : (fun x => (π_q x : ℝ)) = π.prob := by
    ext x
    exact hπ x
  rw [hprob]
  exact realDiag_weightedLift_iter S π t A

/-- Exact intertwining of `realDiag (fun x => (π_q x : ℝ))` with `cesaroLift S π t` and
`cesaroKernelAct S t` for a rational stationary distribution `π_q`. -/
theorem realDiag_cesaroLift_of_rationalCast {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (π_q : Fin n → ℚ) (hπ : ∀ x : Fin n, (π_q x : ℝ) = π.prob x)
    (t : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    realDiag (fun x => (π_q x : ℝ)) (cesaroLift S π t A) =
      cesaroKernelAct S t (realDiag (fun x => (π_q x : ℝ)) A) := by
  have hprob : (fun x => (π_q x : ℝ)) = π.prob := by
    ext x
    exact hπ x
  rw [hprob]
  exact realDiag_cesaroLift S π t A

/-! ## Section 2: Rational-Cast Quantum KMS Diagonal Self-Adjointness and Even-Power Positivity -/

/-- Self-adjointness of `weightedLift S π` with respect to `kmsDiagInner π.prob` derived directly
from rational detailed balance `IsRationalDetailedBalanced P π_q`. -/
theorem kmsDiagInner_weightedLift_selfAdjoint_of_rationalDetailedBalanced {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (P : Fin n → Fin n → ℚ) (π_q : Fin n → ℚ)
    (hP : ∀ a x : Fin n, (P a x : ℝ) = S.kernel a x)
    (hπ : ∀ x : Fin n, (π_q x : ℝ) = π.prob x)
    (hDB_q : IsRationalDetailedBalanced P π_q)
    (A B : Matrix (Fin n) (Fin n) ℂ) :
    kmsDiagInner π.prob A (weightedLift S π B) =
      kmsDiagInner π.prob (weightedLift S π A) B :=
  kmsDiagInner_weightedLift_selfAdjoint S π
    (detailedBalanced_of_isRationalDetailedBalanced S π.prob P π_q hP hπ hDB_q) A B

/-- Self-adjointness of `(weightedLift S π)^[t]` with respect to `kmsDiagInner π.prob` derived
directly from rational detailed balance `IsRationalDetailedBalanced P π_q`. -/
theorem kmsDiagInner_weightedLift_iter_selfAdjoint_of_rationalDetailedBalanced {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (P : Fin n → Fin n → ℚ) (π_q : Fin n → ℚ)
    (hP : ∀ a x : Fin n, (P a x : ℝ) = S.kernel a x)
    (hπ : ∀ x : Fin n, (π_q x : ℝ) = π.prob x)
    (hDB_q : IsRationalDetailedBalanced P π_q)
    (t : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ) :
    kmsDiagInner π.prob A (((weightedLift S π)^[t]) B) =
      kmsDiagInner π.prob (((weightedLift S π)^[t]) A) B :=
  kmsDiagInner_weightedLift_iter_selfAdjoint S π
    (detailedBalanced_of_isRationalDetailedBalanced S π.prob P π_q hP hπ hDB_q) t A B

/-- Self-adjointness of `cesaroLift S π t` with respect to `kmsDiagInner π.prob` derived directly
from rational detailed balance `IsRationalDetailedBalanced P π_q`. -/
theorem kmsDiagInner_cesaroLift_selfAdjoint_of_rationalDetailedBalanced {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (P : Fin n → Fin n → ℚ) (π_q : Fin n → ℚ)
    (hP : ∀ a x : Fin n, (P a x : ℝ) = S.kernel a x)
    (hπ : ∀ x : Fin n, (π_q x : ℝ) = π.prob x)
    (hDB_q : IsRationalDetailedBalanced P π_q)
    (t : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ) :
    kmsDiagInner π.prob A (cesaroLift S π t B) =
      kmsDiagInner π.prob (cesaroLift S π t A) B :=
  kmsDiagInner_cesaroLift_selfAdjoint S π
    (detailedBalanced_of_isRationalDetailedBalanced S π.prob P π_q hP hπ hDB_q) t A B

/-- Even-power positivity `0 ≤ kmsDiagInner π.prob A (((weightedLift S π)^[2 * t]) A)` derived
directly from rational detailed balance `IsRationalDetailedBalanced P π_q`. -/
theorem kmsDiagInner_weightedLift_iter_two_mul_nonneg_of_rationalDetailedBalanced {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (P : Fin n → Fin n → ℚ) (π_q : Fin n → ℚ)
    (hP : ∀ a x : Fin n, (P a x : ℝ) = S.kernel a x)
    (hπ : ∀ x : Fin n, (π_q x : ℝ) = π.prob x)
    (hDB_q : IsRationalDetailedBalanced P π_q)
    (t : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    0 ≤ kmsDiagInner π.prob A (((weightedLift S π)^[2 * t]) A) :=
  kmsDiagInner_weightedLift_iter_two_mul_nonneg S π
    (detailedBalanced_of_isRationalDetailedBalanced S π.prob P π_q hP hπ hDB_q) t A

/-- Exact $2t$-step `kmsDiagInner` representation of
`stationaryVariance π.prob (realDiag π.prob (((weightedLift S π)^[t]) A))` derived directly from
rational detailed balance `IsRationalDetailedBalanced P π_q`. -/
theorem stationaryVariance_realDiag_weightedLift_iter_eq_kmsDiagInner_two_mul_of_rationalDetailedBalanced {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (P : Fin n → Fin n → ℚ) (π_q : Fin n → ℚ)
    (hP : ∀ a x : Fin n, (P a x : ℝ) = S.kernel a x)
    (hπ : ∀ x : Fin n, (π_q x : ℝ) = π.prob x)
    (hDB_q : IsRationalDetailedBalanced P π_q)
    (t : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    stationaryVariance π.prob (realDiag π.prob (((weightedLift S π)^[t]) A)) =
      kmsDiagInner π.prob A (((weightedLift S π)^[2 * t]) A) -
        (stationaryExpectation π.prob (realDiag π.prob A)) ^ 2 := by
  unfold kmsDiagInner
  rw [realDiag_weightedLift_iter S π t A, realDiag_weightedLift_iter S π (2 * t) A]
  exact stationaryVariance_iterKernelAct_eq_stationaryInner_two_mul_of_rationalDetailedBalanced
    S π P π_q hP hπ hDB_q t (realDiag π.prob A)

/-- Upper bound `kmsDiagInner π.prob A (((weightedLift S π)^[2 * t]) A) ≤ kmsDiagInner π.prob A A`
derived directly from rational detailed balance `IsRationalDetailedBalanced P π_q`. -/
theorem kmsDiagInner_weightedLift_iter_two_mul_le_self_of_rationalDetailedBalanced {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (P : Fin n → Fin n → ℚ) (π_q : Fin n → ℚ)
    (hP : ∀ a x : Fin n, (P a x : ℝ) = S.kernel a x)
    (hπ : ∀ x : Fin n, (π_q x : ℝ) = π.prob x)
    (hDB_q : IsRationalDetailedBalanced P π_q)
    (t : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    kmsDiagInner π.prob A (((weightedLift S π)^[2 * t]) A) ≤
      kmsDiagInner π.prob A A := by
  unfold kmsDiagInner
  rw [realDiag_weightedLift_iter S π (2 * t) A]
  exact stationaryInner_iterKernelAct_two_mul_le_self_of_rationalDetailedBalanced
    S π P π_q hP hπ hDB_q t (realDiag π.prob A)

/-- Antitonicity `kmsDiagInner π.prob A (((weightedLift S π)^[2 * t]) A) ≤ kmsDiagInner π.prob A (((weightedLift S π)^[2 * s]) A)`
(`s ≤ t`) derived directly from rational detailed balance `IsRationalDetailedBalanced P π_q`. -/
theorem kmsDiagInner_weightedLift_iter_two_mul_anti_of_rationalDetailedBalanced {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (P : Fin n → Fin n → ℚ) (π_q : Fin n → ℚ)
    (hP : ∀ a x : Fin n, (P a x : ℝ) = S.kernel a x)
    (hπ : ∀ x : Fin n, (π_q x : ℝ) = π.prob x)
    (hDB_q : IsRationalDetailedBalanced P π_q)
    {s t : ℕ} (hst : s ≤ t) (A : Matrix (Fin n) (Fin n) ℂ) :
    kmsDiagInner π.prob A (((weightedLift S π)^[2 * t]) A) ≤
      kmsDiagInner π.prob A (((weightedLift S π)^[2 * s]) A) := by
  unfold kmsDiagInner
  rw [realDiag_weightedLift_iter S π (2 * t) A, realDiag_weightedLift_iter S π (2 * s) A]
  exact stationaryInner_iterKernelAct_two_mul_anti_of_rationalDetailedBalanced
    S π P π_q hP hπ hDB_q hst (realDiag π.prob A)

/-! ## Section 3: Rational-Cast Quantum Diagonal Dirichlet Energy -/

/-- Expression of `quantumDiagDirichletEnergy S π_prob t A` via a rational stationary distribution
`π_q : Fin n → ℚ` casting to `π_prob`. -/
theorem quantumDiagDirichletEnergy_of_rationalCast {n : ℕ}
    (S : CouplingSource (Fin n)) (π_prob : Fin n → ℝ)
    (π_q : Fin n → ℚ) (hπ : ∀ x : Fin n, (π_q x : ℝ) = π_prob x)
    (t : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    quantumDiagDirichletEnergy S π_prob t A =
      (∑ x : Fin n, (π_q x : ℝ) * realDiag π_prob A x * realDiag π_prob A x) -
        ∑ x : Fin n, (π_q x : ℝ) * realDiag π_prob A x *
          iterKernelAct S t (realDiag π_prob A) x := by
  unfold quantumDiagDirichletEnergy
  exact iterDirichletEnergy_of_rationalCast S π_prob π_q hπ t (realDiag π_prob A)

/-- Exact $2t$-step variance-relaxation identity for `quantumDiagDirichletEnergy` derived directly
from rational detailed balance `IsRationalDetailedBalanced P π_q`. -/
theorem quantumDiagDirichletEnergy_two_mul_eq_variance_diff_of_rationalDetailedBalanced {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (P : Fin n → Fin n → ℚ) (π_q : Fin n → ℚ)
    (hP : ∀ a x : Fin n, (P a x : ℝ) = S.kernel a x)
    (hπ : ∀ x : Fin n, (π_q x : ℝ) = π.prob x)
    (hDB_q : IsRationalDetailedBalanced P π_q)
    (t : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    quantumDiagDirichletEnergy S π.prob (2 * t) A =
      stationaryVariance π.prob (realDiag π.prob A) -
        stationaryVariance π.prob (realDiag π.prob (((weightedLift S π)^[t]) A)) :=
  quantumDiagDirichletEnergy_two_mul_eq_variance_diff S π
    (detailedBalanced_of_isRationalDetailedBalanced S π.prob P π_q hP hπ hDB_q) t A

/-- Non-negativity `0 ≤ quantumDiagDirichletEnergy S π.prob (2 * t) A` derived directly from
rational detailed balance `IsRationalDetailedBalanced P π_q`. -/
theorem quantumDiagDirichletEnergy_two_mul_nonneg_of_rationalDetailedBalanced {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (P : Fin n → Fin n → ℚ) (π_q : Fin n → ℚ)
    (hP : ∀ a x : Fin n, (P a x : ℝ) = S.kernel a x)
    (hπ : ∀ x : Fin n, (π_q x : ℝ) = π.prob x)
    (hDB_q : IsRationalDetailedBalanced P π_q)
    (t : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    0 ≤ quantumDiagDirichletEnergy S π.prob (2 * t) A :=
  quantumDiagDirichletEnergy_two_mul_nonneg S π
    (detailedBalanced_of_isRationalDetailedBalanced S π.prob P π_q hP hπ hDB_q) t A

/-- Upper bound `quantumDiagDirichletEnergy S π.prob (2 * t) A ≤ stationaryVariance π.prob (realDiag π.prob A)`
derived directly from rational detailed balance `IsRationalDetailedBalanced P π_q`. -/
theorem quantumDiagDirichletEnergy_two_mul_le_stationaryVariance_of_rationalDetailedBalanced {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (P : Fin n → Fin n → ℚ) (π_q : Fin n → ℚ)
    (hP : ∀ a x : Fin n, (P a x : ℝ) = S.kernel a x)
    (hπ : ∀ x : Fin n, (π_q x : ℝ) = π.prob x)
    (hDB_q : IsRationalDetailedBalanced P π_q)
    (t : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    quantumDiagDirichletEnergy S π.prob (2 * t) A ≤
      stationaryVariance π.prob (realDiag π.prob A) :=
  iterDirichletEnergy_two_mul_le_stationaryVariance_of_rationalDetailedBalanced
    S π P π_q hP hπ hDB_q t (realDiag π.prob A)

/-- Monotonicity `quantumDiagDirichletEnergy S π.prob (2 * s) A ≤ quantumDiagDirichletEnergy S π.prob (2 * t) A`
(`s ≤ t`) derived directly from rational detailed balance `IsRationalDetailedBalanced P π_q`. -/
theorem quantumDiagDirichletEnergy_two_mul_mono_of_rationalDetailedBalanced {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (P : Fin n → Fin n → ℚ) (π_q : Fin n → ℚ)
    (hP : ∀ a x : Fin n, (P a x : ℝ) = S.kernel a x)
    (hπ : ∀ x : Fin n, (π_q x : ℝ) = π.prob x)
    (hDB_q : IsRationalDetailedBalanced P π_q)
    {s t : ℕ} (hst : s ≤ t) (A : Matrix (Fin n) (Fin n) ℂ) :
    quantumDiagDirichletEnergy S π.prob (2 * s) A ≤
      quantumDiagDirichletEnergy S π.prob (2 * t) A :=
  quantumDiagDirichletEnergy_two_mul_mono S π
    (detailedBalanced_of_isRationalDetailedBalanced S π.prob P π_q hP hπ hDB_q) hst A

/-- Quantitative $2t$-step quantum diagonal Dirichlet energy lower bound
`(1 - (1 - α_q) ^ (2 * t)) * stationaryVariance π.prob (realDiag π.prob A) ≤ quantumDiagDirichletEnergy S_ref π.prob (2 * t) A`
for any coupling `S_ref` whose one-copy kernel casts `refreshRationalKernel P π_q α_q`. -/
theorem quantumDiagDirichletEnergy_two_mul_of_refreshRationalCast_ge {n : ℕ}
    (S S_ref : CouplingSource (Fin n)) (π : StationaryLaw S)
    (P : Fin n → Fin n → ℚ) (π_q : Fin n → ℚ)
    (hP : ∀ a x : Fin n, (P a x : ℝ) = S.kernel a x)
    (hπ : ∀ x : Fin n, (π_q x : ℝ) = π.prob x)
    (hDB_q : IsRationalDetailedBalanced P π_q)
    (α_q : ℚ) (hα0 : 0 ≤ (α_q : ℝ)) (hα1 : (α_q : ℝ) ≤ 1)
    (hP_ref : ∀ a x : Fin n, (refreshRationalKernel P π_q α_q a x : ℝ) = S_ref.kernel a x)
    (t : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    (1 - (1 - (α_q : ℝ)) ^ (2 * t)) * stationaryVariance π.prob (realDiag π.prob A) ≤
      quantumDiagDirichletEnergy S_ref π.prob (2 * t) A :=
  iterDirichletEnergy_two_mul_of_refreshRationalCast_ge
    S S_ref π P π_q hP hπ hDB_q α_q hα0 hα1 hP_ref t (realDiag π.prob A)

/-- Quantitative $2t$-step quantum diagonal Dirichlet energy lower bound
`(1 - (1 - α_ref_q) ^ (2 * t)) * stationaryVariance π.prob (realDiag π.prob A) ≤ quantumDiagDirichletEnergy S_lr π.prob (2 * t) A`
for any coupling `S_lr` whose one-copy kernel casts `lazyRefreshRationalKernel P π_q α_lazy_q α_ref_q`. -/
theorem quantumDiagDirichletEnergy_two_mul_of_lazyRefreshRationalCast_ge {n : ℕ}
    (S S_lr : CouplingSource (Fin n)) (π : StationaryLaw S)
    (P : Fin n → Fin n → ℚ) (π_q : Fin n → ℚ)
    (hP : ∀ a x : Fin n, (P a x : ℝ) = S.kernel a x)
    (hπ : ∀ x : Fin n, (π_q x : ℝ) = π.prob x)
    (hDB_q : IsRationalDetailedBalanced P π_q)
    (α_lazy_q α_ref_q : ℚ)
    (hl0 : 0 ≤ (α_lazy_q : ℝ)) (hl1 : (α_lazy_q : ℝ) ≤ 1)
    (hr0 : 0 ≤ (α_ref_q : ℝ)) (hr1 : (α_ref_q : ℝ) ≤ 1)
    (hP_lr : ∀ a x : Fin n,
      (lazyRefreshRationalKernel P π_q α_lazy_q α_ref_q a x : ℝ) = S_lr.kernel a x)
    (t : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    (1 - (1 - (α_ref_q : ℝ)) ^ (2 * t)) * stationaryVariance π.prob (realDiag π.prob A) ≤
      quantumDiagDirichletEnergy S_lr π.prob (2 * t) A :=
  iterDirichletEnergy_two_mul_of_lazyRefreshRationalCast_ge
    S S_lr π P π_q hP hπ hDB_q α_lazy_q α_ref_q hl0 hl1 hr0 hr1 hP_lr t (realDiag π.prob A)

/-! ## Section 4: Compiled Step-Kraus & Cesàro Quantum Diagonal Bridges -/

/-- Exact intertwining of `realDiag π.prob` with the ideal step-Kraus Cesàro channel
`compiledCesaroChannel (idealStepKraus S π P T) t`:
`realDiag π.prob (compiledCesaroChannel (idealStepKraus S π P T) t A) = cesaroKernelAct S t (realDiag π.prob A)`. -/
theorem compiled_cesaro_idealStepKraus_realDiag_eq {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ)
    (hC : ∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y)
    (hP : ∀ a x, (P a x : ℝ) = S.kernel a x)
    (k : ℕ) (T : RoundedTargets n) (hT : compileTargets n C P k = some T)
    (t : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    realDiag π.prob (compiledCesaroChannel (idealStepKraus S π P T) t A) =
      cesaroKernelAct S t (realDiag π.prob A) := by
  rw [compiledCesaroChannel_idealStepKraus_eq_cesaroLift S π C P hC hP k T hT,
    realDiag_cesaroLift S π t A]

/-- Exact `kmsDiagInner` identity for the ideal step-Kraus Cesàro channel
`compiledCesaroChannel (idealStepKraus S π P T) t`:
`kmsDiagInner π.prob A (compiledCesaroChannel (idealStepKraus S π P T) t B) = stationaryInner π.prob (realDiag π.prob A) (cesaroKernelAct S t (realDiag π.prob B))`. -/
theorem compiled_cesaro_idealStepKraus_kmsDiagInner_eq {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ)
    (hC : ∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y)
    (hP : ∀ a x, (P a x : ℝ) = S.kernel a x)
    (k : ℕ) (T : RoundedTargets n) (hT : compileTargets n C P k = some T)
    (t : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ) :
    kmsDiagInner π.prob A (compiledCesaroChannel (idealStepKraus S π P T) t B) =
      stationaryInner π.prob (realDiag π.prob A)
        (cesaroKernelAct S t (realDiag π.prob B)) := by
  unfold kmsDiagInner
  rw [compiled_cesaro_idealStepKraus_realDiag_eq S π C P hC hP k T hT t B]

/-- Exact ideal compiled-Cesàro quantum diagonal Dirichlet energy identity:
`((kmsDiagInner π.prob A A : ℝ) : ℂ) - ∑ x, (realDiag π.prob A x : ℂ) * (compiledCesaroChannel (idealStepKraus S π P T) t (diagObservable π.prob (realDiag π.prob A))) x x = ((cesaroDirichletEnergy S π.prob t (realDiag π.prob A) : ℝ) : ℂ)`. -/
theorem compiled_cesaro_idealStepKraus_quantumDiagDirichletEnergy_eq {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ)
    (hC : ∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y)
    (hP : ∀ a x, (P a x : ℝ) = S.kernel a x)
    (k : ℕ) (T : RoundedTargets n) (hT : compileTargets n C P k = some T)
    (t : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    ((kmsDiagInner π.prob A A : ℝ) : ℂ) -
        (∑ x : Fin n,
          (realDiag π.prob A x : ℂ) *
            (compiledCesaroChannel (idealStepKraus S π P T) t
              (diagObservable π.prob (realDiag π.prob A))) x x) =
      ((cesaroDirichletEnergy S π.prob t (realDiag π.prob A) : ℝ) : ℂ) :=
  compiled_cesaro_idealStepKraus_cesaroDirichletEnergy_eq
    S π C P hC hP k T hT t (realDiag π.prob A)

/-- Pointwise bound on the `realDiag` deviation between `compiledCesaroChannel K t A` and the
classical Cesàro observable `cesaroKernelAct S t (realDiag π.prob A)`. -/
theorem compiled_cesaro_realDiag_approx {n r : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (K : Fin (2 ^ r) → Matrix (Fin n) (Fin n) ℂ)
    (t : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (x : Fin n) :
    |realDiag π.prob (compiledCesaroChannel K t A) x -
        cesaroKernelAct S t (realDiag π.prob A) x| ≤
      ‖(compiledCesaroChannel K t A) x x - (cesaroLift S π t A) x x‖ / π.prob x := by
  rw [← congr_fun (realDiag_cesaroLift S π t A) x]
  dsimp [realDiag]
  rw [← sub_div, abs_div, abs_of_pos (π.positive x), ← Complex.sub_re]
  exact div_le_div_of_nonneg_right (Complex.abs_re_le_norm _) (le_of_lt (π.positive x))

/-- Weighted diagonal approximation bound between the quantum compiled-Cesàro KMS pairing
`∑ x, (realDiag π.prob A x : ℂ) * (compiledCesaroChannel K t (diagObservable π.prob (realDiag π.prob B))) x x`
and `((kmsDiagInner π.prob A (cesaroLift S π t B) : ℝ) : ℂ)`. -/
theorem compiled_cesaro_kmsDiagInner_approx {n r : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (K : Fin (2 ^ r) → Matrix (Fin n) (Fin n) ℂ)
    (t : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ) :
    ‖(∑ x : Fin n,
        (realDiag π.prob A x : ℂ) *
          (compiledCesaroChannel K t
            (diagObservable π.prob (realDiag π.prob B))) x x) -
      ((kmsDiagInner π.prob A (cesaroLift S π t B) : ℝ) : ℂ)‖ ≤
      ∑ x : Fin n,
        |realDiag π.prob A x| *
          ‖(compiledCesaroChannel K t
              (diagObservable π.prob (realDiag π.prob B))) x x -
            (cesaroLift S π t
              (diagObservable π.prob (realDiag π.prob B))) x x‖ := by
  unfold kmsDiagInner
  rw [realDiag_cesaroLift S π t B]
  exact compiled_cesaro_stationaryInner_approx S π K t (realDiag π.prob A) (realDiag π.prob B)

/-- Logarithmic precision budget (`trajectoryCompilationPrecision t B_M K ≤ k`) for compiled
Cesàro tracking of `kmsDiagInner π.prob A (cesaroLift S π t B)`:
bounds the compiled Cesàro KMS pairing error by
`(∑ x : Fin n, |realDiag π.prob A x|) * (1 / 2 : ℝ) ^ (K + 1)`. -/
theorem compiled_cesaro_kmsDiagInner_precision_budget {n r : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (K_comp : Fin (2 ^ r) → Matrix (Fin n) (Fin n) ℂ)
    {t B_M K k : ℕ}
    (hk : trajectoryCompilationPrecision t B_M K ≤ k)
    (δ_t : ℝ)
    (hδ_t : δ_t ≤ (t : ℝ) * ((2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2))))
    (A B : Matrix (Fin n) (Fin n) ℂ)
    (hstep : ∀ x : Fin n, ∀ s ∈ Finset.range (t + 1),
      ‖(((stepKrausChannel K_comp)^[s])
          (diagObservable π.prob (realDiag π.prob B)) -
        ((weightedLift S π)^[s])
          (diagObservable π.prob (realDiag π.prob B))) x x‖ ≤ δ_t) :
    ‖(∑ x : Fin n,
        (realDiag π.prob A x : ℂ) *
          (compiledCesaroChannel K_comp t
            (diagObservable π.prob (realDiag π.prob B))) x x) -
      ((kmsDiagInner π.prob A (cesaroLift S π t B) : ℝ) : ℂ)‖ ≤
      (∑ x : Fin n, |realDiag π.prob A x|) * (1 / 2 : ℝ) ^ (K + 1) := by
  unfold kmsDiagInner
  rw [realDiag_cesaroLift S π t B]
  exact compiled_cesaro_stationaryInner_precision_budget
    S π K_comp hk δ_t hδ_t (realDiag π.prob A) (realDiag π.prob B) hstep

/-! ## Section 5: Master Shared-Register Quantum KMS & Diagonal Dirichlet Synthesis + Canonical `Fin 3` Specialization -/

/-- Flagship Wave 22A master synthesis for `lazyRefreshSource S π (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1`
compiled on the shared physical register from `lazyRefreshRationalCoupling C π_q α_lazy_q α_ref_q`
and `lazyRefreshRationalKernel P π_q α_lazy_q α_ref_q`:
at `t := quantitativeMixingSteps N_ε B_c (K + 1)` under
`trajectoryCompilationPrecision t B_M K ≤ k`, unifies:
1. Rational and real detailed balance, complete positivity, and simultaneous aperiodicity + Doeblin
   diagonal lower bound `(1 - α_ref_q) * α_lazy_q + α_ref_q * π.prob x ≤ S_lr.kernel x x`,
2. Zero quantum queries, legality, unitarity, and explicit gate bill for `allStatesBankWord`,
3. Cumulative sector-block and effective-coupling precision `≤ (1 / 2) ^ (K + 1)` + ideal and
   physical trajectory half-trace convergence `≤ (1 / 2) ^ (K + 1)` and `≤ (1 / 2) ^ K`,
4. Rational-cast `realDiag` intertwining with `(weightedLift S_lr π_lr)^[t]` and `cesaroLift S_lr π_lr t`,
   `kmsDiagInner` self-adjointness of `weightedLift S_lr π_lr`, `(weightedLift S_lr π_lr)^[t]`,
   and `cesaroLift S_lr π_lr t`, even-power positivity `0 ≤ kmsDiagInner π.prob B (((weightedLift S_lr π_lr)^[2 * t]) B)`,
   and the $2t$-step quantum diagonal Dirichlet energy variance-relaxation identity, non-negativity,
   monotonicity, and geometric lower bound `(1 - (1 - α_ref_q) ^ (2 * t)) * Var_π(realDiag π.prob B)`,
5. Exact ideal compiled-Cesàro `realDiag`, `kmsDiagInner`, and Cesàro Dirichlet energy identities,
6. Pointwise `realDiag` and weighted `kmsDiagInner` approximation bounds for `compiledCesaroChannel K_comp t`,
7. Logarithmic precision-budgeted compiled Cesàro KMS pairing bound
   `≤ (∑ x : Fin n, |realDiag π.prob B x|) * (1 / 2) ^ (K + 1)`. -/
theorem sharedRationalQuantumKMSAndDiagDirichlet_master_synthesis
    {R : Type*} [Fintype R] [DecidableEq R]
    {n D : ℕ} (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (hCP : CompletelyPositive (weightedMap S π))
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ)
    (π_q : Fin n → ℚ)
    (hC : ∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y)
    (hP : ∀ a x, (P a x : ℝ) = S.kernel a x)
    (hπ : ∀ x, (π_q x : ℝ) = π.prob x)
    (hDB_q : IsRationalDetailedBalanced P π_q)
    (α_lazy_q α_ref_q : ℚ)
    (hl0 : 0 ≤ (α_lazy_q : ℝ)) (hl1 : (α_lazy_q : ℝ) ≤ 1)
    (hr0 : 0 ≤ (α_ref_q : ℝ)) (hr1 : (α_ref_q : ℝ) ≤ 1)
    {N_ε B_c B_M K k : ℕ}
    (hk : trajectoryCompilationPrecision (quantitativeMixingSteps N_ε B_c (K + 1)) B_M K ≤ k)
    (T : RoundedTargets n)
    (hT : compileTargets n (lazyRefreshRationalCoupling C π_q α_lazy_q α_ref_q)
      (lazyRefreshRationalKernel P π_q α_lazy_q α_ref_q) k = some T)
    (s q : ℕ) (hq : sharedFullBankSelectorBits n T.registerBits k ≤ q)
    (hs : s - 1 ≤ sharedReflectWorkCount T.registerBits q)
    (hn_s : n ≤ 2 ^ s)
    (checked : Fin n → CheckedCompletion (2 ^ T.registerBits))
    (hchk : ∀ x : Fin n, compileCheckedBlock T k x = some (checked x))
    (hN : (1 : ℝ) ≤ (N_ε : ℝ) * (α_ref_q : ℝ))
    {C_dom : ℝ} (hC0 : 0 ≤ C_dom) (hCB : C_dom ≤ (2 : ℝ) ^ B_c)
    (hmass : ∀ x : Fin n, 1 ≤ C_dom * π.prob x)
    (A : Operator n) (hA : A.PosSemidef) (htr : Matrix.trace A = 1)
    (Enc : Operator n →ₗ[ℂ] Operator D)
    (hEnc : ∀ B : Operator n, Matrix.traceNorm (Enc B) = Matrix.traceNorm B)
    (Φ_step : Operator D →ₗ[ℂ] Operator D)
    (hcontract : ∀ X : Operator D, Matrix.traceNorm (Φ_step X) ≤ Matrix.traceNorm X)
    (δ_step : ℝ)
    (hlocal : ∀ m : ℕ,
      Matrix.traceNorm
          (Φ_step
              (Enc (((weightedLift
                (lazyRefreshSource S π (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1)
                (lazyRefreshLaw S π (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1))^[m]) A)) -
            Enc (((weightedLift
              (lazyRefreshSource S π (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1)
              (lazyRefreshLaw S π (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1))^[m + 1]) A)) / 2 ≤
        δ_step)
    (hδ_step : δ_step ≤ (2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2))) :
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
    (∀ B C_op : Operator n,
      realDiag (fun x => (π_q x : ℝ)) (((weightedLift S_lr π_lr)^[t]) B) =
        iterKernelAct S_lr t (realDiag (fun x => (π_q x : ℝ)) B) ∧
      realDiag (fun x => (π_q x : ℝ)) (cesaroLift S_lr π_lr t B) =
        cesaroKernelAct S_lr t (realDiag (fun x => (π_q x : ℝ)) B) ∧
      kmsDiagInner π.prob B (weightedLift S_lr π_lr C_op) =
        kmsDiagInner π.prob (weightedLift S_lr π_lr B) C_op ∧
      kmsDiagInner π.prob B (((weightedLift S_lr π_lr)^[t]) C_op) =
        kmsDiagInner π.prob (((weightedLift S_lr π_lr)^[t]) B) C_op ∧
      kmsDiagInner π.prob B (cesaroLift S_lr π_lr t C_op) =
        kmsDiagInner π.prob (cesaroLift S_lr π_lr t B) C_op ∧
      0 ≤ kmsDiagInner π.prob B (((weightedLift S_lr π_lr)^[2 * t]) B) ∧
      stationaryVariance π.prob (realDiag π.prob (((weightedLift S_lr π_lr)^[t]) B)) =
        kmsDiagInner π.prob B (((weightedLift S_lr π_lr)^[2 * t]) B) -
          (stationaryExpectation π.prob (realDiag π.prob B)) ^ 2 ∧
      kmsDiagInner π.prob B (((weightedLift S_lr π_lr)^[2 * t]) B) ≤
        kmsDiagInner π.prob B B ∧
      quantumDiagDirichletEnergy S_lr π.prob (2 * t) B =
        stationaryVariance π.prob (realDiag π.prob B) -
          stationaryVariance π.prob (realDiag π.prob (((weightedLift S_lr π_lr)^[t]) B)) ∧
      0 ≤ quantumDiagDirichletEnergy S_lr π.prob (2 * t) B ∧
      quantumDiagDirichletEnergy S_lr π.prob (2 * t) B ≤
        stationaryVariance π.prob (realDiag π.prob B) ∧
      (∀ {m : ℕ}, m ≤ t →
        quantumDiagDirichletEnergy S_lr π.prob (2 * m) B ≤
          quantumDiagDirichletEnergy S_lr π.prob (2 * t) B) ∧
      (1 - (1 - (α_ref_q : ℝ)) ^ (2 * t)) * stationaryVariance π.prob (realDiag π.prob B) ≤
        quantumDiagDirichletEnergy S_lr π.prob (2 * t) B) ∧
    (∀ B C_op : Operator n,
      realDiag π.prob (compiledCesaroChannel K_ideal t B) =
        cesaroKernelAct S_lr t (realDiag π.prob B) ∧
      kmsDiagInner π.prob B (compiledCesaroChannel K_ideal t C_op) =
        stationaryInner π.prob (realDiag π.prob B)
          (cesaroKernelAct S_lr t (realDiag π.prob C_op)) ∧
      ((kmsDiagInner π.prob B B : ℝ) : ℂ) -
          (∑ x : Fin n,
            (realDiag π.prob B x : ℂ) *
              (compiledCesaroChannel K_ideal t
                (diagObservable π.prob (realDiag π.prob B))) x x) =
        ((cesaroDirichletEnergy S_lr π.prob t (realDiag π.prob B) : ℝ) : ℂ)) ∧
    (∀ (B C_op : Operator n) (x : Fin n),
      |realDiag π.prob (compiledCesaroChannel K_comp t B) x -
          cesaroKernelAct S_lr t (realDiag π.prob B) x| ≤
        ‖(compiledCesaroChannel K_comp t B) x x -
          (cesaroLift S_lr π_lr t B) x x‖ / π.prob x ∧
      ‖(∑ y : Fin n,
          (realDiag π.prob B y : ℂ) *
            (compiledCesaroChannel K_comp t
              (diagObservable π.prob (realDiag π.prob C_op))) y y) -
        ((kmsDiagInner π.prob B (cesaroLift S_lr π_lr t C_op) : ℝ) : ℂ)‖ ≤
        ∑ y : Fin n,
          |realDiag π.prob B y| *
            ‖(compiledCesaroChannel K_comp t
                (diagObservable π.prob (realDiag π.prob C_op))) y y -
              (cesaroLift S_lr π_lr t
                (diagObservable π.prob (realDiag π.prob C_op))) y y‖) ∧
    (∀ (δ_t : ℝ),
      δ_t ≤ (t : ℝ) * ((2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2))) →
      ∀ B C_op : Operator n,
        (∀ x : Fin n, ∀ m ∈ Finset.range (t + 1),
          ‖(((stepKrausChannel K_comp)^[m])
              (diagObservable π.prob (realDiag π.prob C_op)) -
            ((weightedLift S_lr π_lr)^[m])
              (diagObservable π.prob (realDiag π.prob C_op))) x x‖ ≤ δ_t) →
        ‖(∑ x : Fin n,
            (realDiag π.prob B x : ℂ) *
              (compiledCesaroChannel K_comp t
                (diagObservable π.prob (realDiag π.prob C_op))) x x) -
          ((kmsDiagInner π.prob B (cesaroLift S_lr π_lr t C_op) : ℝ) : ℂ)‖ ≤
          (∑ x : Fin n, |realDiag π.prob B x|) * (1 / 2 : ℝ) ^ (K + 1)) := by
  dsimp only
  let S_lr := lazyRefreshSource S π (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1
  let π_lr := lazyRefreshLaw S π (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1
  have hC_lr := lazyRefreshRationalCoupling_cast S π C hC π_q hπ α_lazy_q α_ref_q hl0 hl1 hr0 hr1
  have hP_lr := lazyRefreshRationalKernel_cast S π P hP π_q hπ α_lazy_q α_ref_q hl0 hl1 hr0 hr1
  have hDB_lr_q := isRationalDetailedBalanced_lazyRefreshRationalKernel α_lazy_q α_ref_q hDB_q
  have h21 := sharedRationalEvenPowerAndIteratedDirichlet_master_synthesis (R := R)
    S π hCP C P π_q hC hP hπ hDB_q α_lazy_q α_ref_q hl0 hl1 hr0 hr1
    hk T hT s q hq hs hn_s checked hchk hN hC0 hCB hmass
    A hA htr Enc hEnc Φ_step hcontract δ_step hlocal hδ_step
  dsimp only at h21
  rcases h21 with ⟨hDB_part, hcirc_part, htraj_part, _, _, _, _⟩
  refine ⟨hDB_part, hcirc_part, htraj_part,
    fun B C_op =>
      ⟨realDiag_weightedLift_iter_of_rationalCast S_lr π_lr π_q hπ _ B,
       realDiag_cesaroLift_of_rationalCast S_lr π_lr π_q hπ _ B,
       kmsDiagInner_weightedLift_selfAdjoint_of_rationalDetailedBalanced
         S_lr π_lr _ π_q hP_lr hπ hDB_lr_q B C_op,
       kmsDiagInner_weightedLift_iter_selfAdjoint_of_rationalDetailedBalanced
         S_lr π_lr _ π_q hP_lr hπ hDB_lr_q _ B C_op,
       kmsDiagInner_cesaroLift_selfAdjoint_of_rationalDetailedBalanced
         S_lr π_lr _ π_q hP_lr hπ hDB_lr_q _ B C_op,
       kmsDiagInner_weightedLift_iter_two_mul_nonneg_of_rationalDetailedBalanced
         S_lr π_lr _ π_q hP_lr hπ hDB_lr_q _ B,
       stationaryVariance_realDiag_weightedLift_iter_eq_kmsDiagInner_two_mul_of_rationalDetailedBalanced
         S_lr π_lr _ π_q hP_lr hπ hDB_lr_q _ B,
       kmsDiagInner_weightedLift_iter_two_mul_le_self_of_rationalDetailedBalanced
         S_lr π_lr _ π_q hP_lr hπ hDB_lr_q _ B,
       quantumDiagDirichletEnergy_two_mul_eq_variance_diff_of_rationalDetailedBalanced
         S_lr π_lr _ π_q hP_lr hπ hDB_lr_q _ B,
       quantumDiagDirichletEnergy_two_mul_nonneg_of_rationalDetailedBalanced
         S_lr π_lr _ π_q hP_lr hπ hDB_lr_q _ B,
       quantumDiagDirichletEnergy_two_mul_le_stationaryVariance_of_rationalDetailedBalanced
         S_lr π_lr _ π_q hP_lr hπ hDB_lr_q _ B,
       fun hm =>
         quantumDiagDirichletEnergy_two_mul_mono_of_rationalDetailedBalanced
           S_lr π_lr _ π_q hP_lr hπ hDB_lr_q hm B,
       quantumDiagDirichletEnergy_two_mul_of_lazyRefreshRationalCast_ge
         S S_lr π P π_q hP hπ hDB_q α_lazy_q α_ref_q hl0 hl1 hr0 hr1 hP_lr _ B⟩,
    fun B C_op =>
      ⟨compiled_cesaro_idealStepKraus_realDiag_eq
         S_lr π_lr _ _ hC_lr hP_lr k T hT _ B,
       compiled_cesaro_idealStepKraus_kmsDiagInner_eq
         S_lr π_lr _ _ hC_lr hP_lr k T hT _ B C_op,
       compiled_cesaro_idealStepKraus_quantumDiagDirichletEnergy_eq
         S_lr π_lr _ _ hC_lr hP_lr k T hT _ B⟩,
    fun B C_op x =>
      ⟨compiled_cesaro_realDiag_approx S_lr π_lr _ _ B x,
       compiled_cesaro_kmsDiagInner_approx S_lr π_lr _ _ B C_op⟩,
    fun δ_t hδ_t B C_op hstep =>
      compiled_cesaro_kmsDiagInner_precision_budget
        S_lr π_lr _ hk δ_t hδ_t B C_op hstep⟩

/-- Concrete `Fin 3` instantiation of `sharedRationalQuantumKMSAndDiagDirichlet_master_synthesis`
for `lazyRefreshSwapRationalCoupling3 α_lazy_q α_ref_q` (`swapSource3`, `swapLaw3`,
`B_c = 2`, `C_dom = 3 ≤ 2 ^ 2`):
combines the $m$-step exponential survival bound `≤ if x = y then 0 else (1 - α_ref_q) ^ m`
with all 7 master conclusions of `sharedRationalQuantumKMSAndDiagDirichlet_master_synthesis` at
`t := quantitativeMixingSteps N_ε 2 (K + 1)`. -/
theorem sharedRationalRefreshSwap3_quantumKMS_synthesis
    {R : Type*} [Fintype R] [DecidableEq R]
    {D : ℕ} (α_lazy_q α_ref_q : ℚ)
    (hl0 : 0 ≤ (α_lazy_q : ℝ)) (hl1 : (α_lazy_q : ℝ) ≤ 1)
    (hr0 : 0 ≤ (α_ref_q : ℝ)) (hr1 : (α_ref_q : ℝ) ≤ 1)
    {N_ε B_M K k : ℕ}
    (hk : trajectoryCompilationPrecision (quantitativeMixingSteps N_ε 2 (K + 1)) B_M K ≤ k)
    (T : RoundedTargets 3)
    (hT : compileTargets 3 (lazyRefreshSwapRationalCoupling3 α_lazy_q α_ref_q)
      (lazyRefreshSwapRationalKernel3 α_lazy_q α_ref_q) k = some T)
    (s q : ℕ) (hq : sharedFullBankSelectorBits 3 T.registerBits k ≤ q)
    (hs : s - 1 ≤ sharedReflectWorkCount T.registerBits q)
    (hn_s : 3 ≤ 2 ^ s)
    (checked : Fin 3 → CheckedCompletion (2 ^ T.registerBits))
    (hchk : ∀ x : Fin 3, compileCheckedBlock T k x = some (checked x))
    (hN : (1 : ℝ) ≤ (N_ε : ℝ) * (α_ref_q : ℝ))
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
                  (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1)
                (lazyRefreshLaw swapSource3 swapLaw3
                  (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1))^[m]) A)) -
            Enc (((weightedLift
              (lazyRefreshSource swapSource3 swapLaw3
                (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1)
              (lazyRefreshLaw swapSource3 swapLaw3
                (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1))^[m + 1]) A)) / 2 ≤
        δ_step)
    (hδ_step : δ_step ≤ (2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2))) :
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
    (∀ B C_op : Operator 3,
      realDiag (fun x => (uniformRationalProb3 x : ℝ)) (((weightedLift S_lr π_lr)^[t]) B) =
        iterKernelAct S_lr t (realDiag (fun x => (uniformRationalProb3 x : ℝ)) B) ∧
      realDiag (fun x => (uniformRationalProb3 x : ℝ)) (cesaroLift S_lr π_lr t B) =
        cesaroKernelAct S_lr t (realDiag (fun x => (uniformRationalProb3 x : ℝ)) B) ∧
      kmsDiagInner swapLaw3.prob B (weightedLift S_lr π_lr C_op) =
        kmsDiagInner swapLaw3.prob (weightedLift S_lr π_lr B) C_op ∧
      kmsDiagInner swapLaw3.prob B (((weightedLift S_lr π_lr)^[t]) C_op) =
        kmsDiagInner swapLaw3.prob (((weightedLift S_lr π_lr)^[t]) B) C_op ∧
      kmsDiagInner swapLaw3.prob B (cesaroLift S_lr π_lr t C_op) =
        kmsDiagInner swapLaw3.prob (cesaroLift S_lr π_lr t B) C_op ∧
      0 ≤ kmsDiagInner swapLaw3.prob B (((weightedLift S_lr π_lr)^[2 * t]) B) ∧
      stationaryVariance swapLaw3.prob (realDiag swapLaw3.prob (((weightedLift S_lr π_lr)^[t]) B)) =
        kmsDiagInner swapLaw3.prob B (((weightedLift S_lr π_lr)^[2 * t]) B) -
          (stationaryExpectation swapLaw3.prob (realDiag swapLaw3.prob B)) ^ 2 ∧
      kmsDiagInner swapLaw3.prob B (((weightedLift S_lr π_lr)^[2 * t]) B) ≤
        kmsDiagInner swapLaw3.prob B B ∧
      quantumDiagDirichletEnergy S_lr swapLaw3.prob (2 * t) B =
        stationaryVariance swapLaw3.prob (realDiag swapLaw3.prob B) -
          stationaryVariance swapLaw3.prob (realDiag swapLaw3.prob (((weightedLift S_lr π_lr)^[t]) B)) ∧
      0 ≤ quantumDiagDirichletEnergy S_lr swapLaw3.prob (2 * t) B ∧
      quantumDiagDirichletEnergy S_lr swapLaw3.prob (2 * t) B ≤
        stationaryVariance swapLaw3.prob (realDiag swapLaw3.prob B) ∧
      (∀ {m : ℕ}, m ≤ t →
        quantumDiagDirichletEnergy S_lr swapLaw3.prob (2 * m) B ≤
          quantumDiagDirichletEnergy S_lr swapLaw3.prob (2 * t) B) ∧
      (1 - (1 - (α_ref_q : ℝ)) ^ (2 * t)) *
          stationaryVariance swapLaw3.prob (realDiag swapLaw3.prob B) ≤
        quantumDiagDirichletEnergy S_lr swapLaw3.prob (2 * t) B) ∧
    (∀ B C_op : Operator 3,
      realDiag swapLaw3.prob (compiledCesaroChannel K_ideal t B) =
        cesaroKernelAct S_lr t (realDiag swapLaw3.prob B) ∧
      kmsDiagInner swapLaw3.prob B (compiledCesaroChannel K_ideal t C_op) =
        stationaryInner swapLaw3.prob (realDiag swapLaw3.prob B)
          (cesaroKernelAct S_lr t (realDiag swapLaw3.prob C_op)) ∧
      ((kmsDiagInner swapLaw3.prob B B : ℝ) : ℂ) -
          (∑ x : Fin 3,
            (realDiag swapLaw3.prob B x : ℂ) *
              (compiledCesaroChannel K_ideal t
                (diagObservable swapLaw3.prob (realDiag swapLaw3.prob B))) x x) =
        ((cesaroDirichletEnergy S_lr swapLaw3.prob t (realDiag swapLaw3.prob B) : ℝ) : ℂ)) ∧
    (∀ (B C_op : Operator 3) (x : Fin 3),
      |realDiag swapLaw3.prob (compiledCesaroChannel K_comp t B) x -
          cesaroKernelAct S_lr t (realDiag swapLaw3.prob B) x| ≤
        ‖(compiledCesaroChannel K_comp t B) x x -
          (cesaroLift S_lr π_lr t B) x x‖ / swapLaw3.prob x ∧
      ‖(∑ y : Fin 3,
          (realDiag swapLaw3.prob B y : ℂ) *
            (compiledCesaroChannel K_comp t
              (diagObservable swapLaw3.prob (realDiag swapLaw3.prob C_op))) y y) -
        ((kmsDiagInner swapLaw3.prob B (cesaroLift S_lr π_lr t C_op) : ℝ) : ℂ)‖ ≤
        ∑ y : Fin 3,
          |realDiag swapLaw3.prob B y| *
            ‖(compiledCesaroChannel K_comp t
                (diagObservable swapLaw3.prob (realDiag swapLaw3.prob C_op))) y y -
              (cesaroLift S_lr π_lr t
                (diagObservable swapLaw3.prob (realDiag swapLaw3.prob C_op))) y y‖) ∧
    (∀ (δ_t : ℝ),
      δ_t ≤ (t : ℝ) * ((2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2))) →
      ∀ B C_op : Operator 3,
        (∀ x : Fin 3, ∀ m ∈ Finset.range (t + 1),
          ‖(((stepKrausChannel K_comp)^[m])
              (diagObservable swapLaw3.prob (realDiag swapLaw3.prob C_op)) -
            ((weightedLift S_lr π_lr)^[m])
              (diagObservable swapLaw3.prob (realDiag swapLaw3.prob C_op))) x x‖ ≤ δ_t) →
        ‖(∑ x : Fin 3,
            (realDiag swapLaw3.prob B x : ℂ) *
              (compiledCesaroChannel K_comp t
                (diagObservable swapLaw3.prob (realDiag swapLaw3.prob C_op))) x x) -
          ((kmsDiagInner swapLaw3.prob B (cesaroLift S_lr π_lr t C_op) : ℝ) : ℂ)‖ ≤
          (∑ x : Fin 3, |realDiag swapLaw3.prob B x|) * (1 / 2 : ℝ) ^ (K + 1)) := by
  dsimp only
  have hmass : ∀ x : Fin 3, 1 ≤ (3 : ℝ) * swapLaw3.prob x := by
    intro x
    norm_num [swapLaw3]
  have hsyn := sharedRationalQuantumKMSAndDiagDirichlet_master_synthesis (R := R)
    swapSource3 swapLaw3 swapSource3_completelyPositive
    swapRationalCoupling3 swapRationalKernel3 uniformRationalProb3
    swapRationalCoupling3_cast swapRationalKernel3_cast uniformRationalProb3_cast
    isRationalDetailedBalanced_swapRationalKernel3
    α_lazy_q α_ref_q hl0 hl1 hr0 hr1 hk T hT s q hq hs hn_s checked hchk hN
    (C_dom := 3) (by norm_num) (by norm_num) hmass
    A hA htr Enc hEnc Φ_step hcontract δ_step hlocal hδ_step
  exact ⟨survival_lazyRefreshSource_le_pow
      swapSource3 swapLaw3 (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1,
    hsyn⟩

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.SharedRationalChannel

export QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern
  (weightedLift_iter_diagObservable_of_rationalCast
   realDiag_weightedLift_of_rationalCast
   realDiag_weightedLift_iter_of_rationalCast
   realDiag_cesaroLift_of_rationalCast
   kmsDiagInner_weightedLift_selfAdjoint_of_rationalDetailedBalanced
   kmsDiagInner_weightedLift_iter_selfAdjoint_of_rationalDetailedBalanced
   kmsDiagInner_cesaroLift_selfAdjoint_of_rationalDetailedBalanced
   kmsDiagInner_weightedLift_iter_two_mul_nonneg_of_rationalDetailedBalanced
   stationaryVariance_realDiag_weightedLift_iter_eq_kmsDiagInner_two_mul_of_rationalDetailedBalanced
   kmsDiagInner_weightedLift_iter_two_mul_le_self_of_rationalDetailedBalanced
   kmsDiagInner_weightedLift_iter_two_mul_anti_of_rationalDetailedBalanced
   quantumDiagDirichletEnergy_of_rationalCast
   quantumDiagDirichletEnergy_two_mul_eq_variance_diff_of_rationalDetailedBalanced
   quantumDiagDirichletEnergy_two_mul_nonneg_of_rationalDetailedBalanced
   quantumDiagDirichletEnergy_two_mul_le_stationaryVariance_of_rationalDetailedBalanced
   quantumDiagDirichletEnergy_two_mul_mono_of_rationalDetailedBalanced
   quantumDiagDirichletEnergy_two_mul_of_refreshRationalCast_ge
   quantumDiagDirichletEnergy_two_mul_of_lazyRefreshRationalCast_ge
   compiled_cesaro_idealStepKraus_realDiag_eq
   compiled_cesaro_idealStepKraus_kmsDiagInner_eq
   compiled_cesaro_idealStepKraus_quantumDiagDirichletEnergy_eq
   compiled_cesaro_realDiag_approx
   compiled_cesaro_kmsDiagInner_approx
   compiled_cesaro_kmsDiagInner_precision_budget
   sharedRationalQuantumKMSAndDiagDirichlet_master_synthesis
   sharedRationalRefreshSwap3_quantumKMS_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.SharedRationalChannel

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General

export DyadicPattern
  (weightedLift_iter_diagObservable_of_rationalCast
   realDiag_weightedLift_of_rationalCast
   realDiag_weightedLift_iter_of_rationalCast
   realDiag_cesaroLift_of_rationalCast
   kmsDiagInner_weightedLift_selfAdjoint_of_rationalDetailedBalanced
   kmsDiagInner_weightedLift_iter_selfAdjoint_of_rationalDetailedBalanced
   kmsDiagInner_cesaroLift_selfAdjoint_of_rationalDetailedBalanced
   kmsDiagInner_weightedLift_iter_two_mul_nonneg_of_rationalDetailedBalanced
   stationaryVariance_realDiag_weightedLift_iter_eq_kmsDiagInner_two_mul_of_rationalDetailedBalanced
   kmsDiagInner_weightedLift_iter_two_mul_le_self_of_rationalDetailedBalanced
   kmsDiagInner_weightedLift_iter_two_mul_anti_of_rationalDetailedBalanced
   quantumDiagDirichletEnergy_of_rationalCast
   quantumDiagDirichletEnergy_two_mul_eq_variance_diff_of_rationalDetailedBalanced
   quantumDiagDirichletEnergy_two_mul_nonneg_of_rationalDetailedBalanced
   quantumDiagDirichletEnergy_two_mul_le_stationaryVariance_of_rationalDetailedBalanced
   quantumDiagDirichletEnergy_two_mul_mono_of_rationalDetailedBalanced
   quantumDiagDirichletEnergy_two_mul_of_refreshRationalCast_ge
   quantumDiagDirichletEnergy_two_mul_of_lazyRefreshRationalCast_ge
   compiled_cesaro_idealStepKraus_realDiag_eq
   compiled_cesaro_idealStepKraus_kmsDiagInner_eq
   compiled_cesaro_idealStepKraus_quantumDiagDirichletEnergy_eq
   compiled_cesaro_realDiag_approx
   compiled_cesaro_kmsDiagInner_approx
   compiled_cesaro_kmsDiagInner_precision_budget
   sharedRationalQuantumKMSAndDiagDirichlet_master_synthesis
   sharedRationalRefreshSwap3_quantumKMS_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization.General

namespace QuantumAlgorithmResearch.CouplingCPCharacterization

export QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern
  (weightedLift_iter_diagObservable_of_rationalCast
   realDiag_weightedLift_of_rationalCast
   realDiag_weightedLift_iter_of_rationalCast
   realDiag_cesaroLift_of_rationalCast
   kmsDiagInner_weightedLift_selfAdjoint_of_rationalDetailedBalanced
   kmsDiagInner_weightedLift_iter_selfAdjoint_of_rationalDetailedBalanced
   kmsDiagInner_cesaroLift_selfAdjoint_of_rationalDetailedBalanced
   kmsDiagInner_weightedLift_iter_two_mul_nonneg_of_rationalDetailedBalanced
   stationaryVariance_realDiag_weightedLift_iter_eq_kmsDiagInner_two_mul_of_rationalDetailedBalanced
   kmsDiagInner_weightedLift_iter_two_mul_le_self_of_rationalDetailedBalanced
   kmsDiagInner_weightedLift_iter_two_mul_anti_of_rationalDetailedBalanced
   quantumDiagDirichletEnergy_of_rationalCast
   quantumDiagDirichletEnergy_two_mul_eq_variance_diff_of_rationalDetailedBalanced
   quantumDiagDirichletEnergy_two_mul_nonneg_of_rationalDetailedBalanced
   quantumDiagDirichletEnergy_two_mul_le_stationaryVariance_of_rationalDetailedBalanced
   quantumDiagDirichletEnergy_two_mul_mono_of_rationalDetailedBalanced
   quantumDiagDirichletEnergy_two_mul_of_refreshRationalCast_ge
   quantumDiagDirichletEnergy_two_mul_of_lazyRefreshRationalCast_ge
   compiled_cesaro_idealStepKraus_realDiag_eq
   compiled_cesaro_idealStepKraus_kmsDiagInner_eq
   compiled_cesaro_idealStepKraus_quantumDiagDirichletEnergy_eq
   compiled_cesaro_realDiag_approx
   compiled_cesaro_kmsDiagInner_approx
   compiled_cesaro_kmsDiagInner_precision_budget
   sharedRationalQuantumKMSAndDiagDirichlet_master_synthesis
   sharedRationalRefreshSwap3_quantumKMS_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.RationalLDL

export QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern
  (weightedLift_iter_diagObservable_of_rationalCast
   realDiag_weightedLift_of_rationalCast
   realDiag_weightedLift_iter_of_rationalCast
   realDiag_cesaroLift_of_rationalCast
   kmsDiagInner_weightedLift_selfAdjoint_of_rationalDetailedBalanced
   kmsDiagInner_weightedLift_iter_selfAdjoint_of_rationalDetailedBalanced
   kmsDiagInner_cesaroLift_selfAdjoint_of_rationalDetailedBalanced
   kmsDiagInner_weightedLift_iter_two_mul_nonneg_of_rationalDetailedBalanced
   stationaryVariance_realDiag_weightedLift_iter_eq_kmsDiagInner_two_mul_of_rationalDetailedBalanced
   kmsDiagInner_weightedLift_iter_two_mul_le_self_of_rationalDetailedBalanced
   kmsDiagInner_weightedLift_iter_two_mul_anti_of_rationalDetailedBalanced
   quantumDiagDirichletEnergy_of_rationalCast
   quantumDiagDirichletEnergy_two_mul_eq_variance_diff_of_rationalDetailedBalanced
   quantumDiagDirichletEnergy_two_mul_nonneg_of_rationalDetailedBalanced
   quantumDiagDirichletEnergy_two_mul_le_stationaryVariance_of_rationalDetailedBalanced
   quantumDiagDirichletEnergy_two_mul_mono_of_rationalDetailedBalanced
   quantumDiagDirichletEnergy_two_mul_of_refreshRationalCast_ge
   quantumDiagDirichletEnergy_two_mul_of_lazyRefreshRationalCast_ge
   compiled_cesaro_idealStepKraus_realDiag_eq
   compiled_cesaro_idealStepKraus_kmsDiagInner_eq
   compiled_cesaro_idealStepKraus_quantumDiagDirichletEnergy_eq
   compiled_cesaro_realDiag_approx
   compiled_cesaro_kmsDiagInner_approx
   compiled_cesaro_kmsDiagInner_precision_budget
   sharedRationalQuantumKMSAndDiagDirichlet_master_synthesis
   sharedRationalRefreshSwap3_quantumKMS_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization.RationalLDL
