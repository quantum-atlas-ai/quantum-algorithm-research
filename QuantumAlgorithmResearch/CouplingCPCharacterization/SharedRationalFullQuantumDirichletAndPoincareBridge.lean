import QuantumAlgorithmResearch.CouplingCPCharacterization.SharedRationalFullQuantumKMSAndTotalEnergyBridge
import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralFullQuantumDirichletAndPoincareInequality
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.AdaptiveCP.BranchTrace

/-! # Shared-register rational full-operator quantum Dirichlet energy, full-operator quantum Poincaré inequalities, and compiled Cesàro full-operator Dirichlet precision bridge

This module connects the off-diagonal coherence Dirichlet dissipation `offDiagCoherenceDirichlet`,
the $t$-step full-operator quantum Dirichlet energy `fullQuantumDirichletEnergy`, the $\gamma$-damped
block-decoupled quantum Dirichlet energy `decoupledFullQuantumDirichlet`, and the Cesàro
full-operator quantum Dirichlet energy `cesaroFullQuantumDirichletEnergy`
(`GeneralFullQuantumDirichletAndPoincareInequality`) with the shared-register rational compilation
pipeline and compiled Cesàro channels (`SharedRationalFullQuantumKMSAndTotalEnergyBridge`):

1. **Rational-Cast Off-Diagonal Coherence Dissipation & Full-Operator Quantum Dirichlet Energy**:
   - Proves `offDiagCoherenceDirichlet_of_rationalCast_zero`,
     `offDiagCoherenceDirichlet_of_rationalCast_of_pos`,
     `offDiagCoherenceDirichlet_of_rationalCast_nonneg`, and
     `offDiagCoherenceDirichlet_of_rationalCast_mono`.
   - Proves `fullQuantumDirichletEnergy_of_rationalCast_orthogonal_decomp`,
     `fullQuantumDirichletEnergy_of_rationalCast_of_pos`,
     `fullQuantumDirichletEnergy_of_rationalCast_diagObservable`, and
     `decoupledFullQuantumDirichlet_of_rationalCast_eq`.
2. **Rational-Cast Reversible $2t$-Step Full-Operator Quantum Dirichlet Relaxation & Monotonicity**:
   - Under `IsRationalDetailedBalanced P π_q`, proves
     `fullQuantumDirichletEnergy_two_mul_eq_totalCenteredQuantumEnergy_diff_of_rationalDetailedBalanced`,
     `fullQuantumDirichletEnergy_two_mul_nonneg_of_rationalDetailedBalanced`,
     `fullQuantumDirichletEnergy_two_mul_le_totalCenteredQuantumEnergy_of_rationalDetailedBalanced`,
     `fullQuantumDirichletEnergy_two_mul_mono_of_rationalDetailedBalanced`, and
     `decoupledFullQuantumDirichlet_two_mul_nonneg_of_rationalDetailedBalanced`.
3. **Rational-Cast Full-Operator Quantum Poincaré Inequalities for Refresh & Lazy-Refresh Kernels**:
   - Proves 1-step and $2t$-step full-operator quantum Poincaré inequalities
     `fullQuantumDirichletEnergy_one_of_refreshRationalCast_ge`,
     `fullQuantumDirichletEnergy_two_mul_of_refreshRationalCast_ge`,
     `fullQuantumDirichletEnergy_one_of_lazyRefreshRationalCast_ge`, and
     `fullQuantumDirichletEnergy_two_mul_of_lazyRefreshRationalCast_ge`.
4. **Compiled Step-Kraus & Cesàro Full-Operator Quantum Dirichlet Bridges**:
   - Proves `cesaroFullQuantumDirichletEnergy_eq_cesaro_fullQuantumDirichletEnergy_of_rationalCast`,
     `cesaroFullQuantumDirichletEnergy_diagObservable_eq_cesaroDirichletEnergy`,
     `compiled_cesaro_idealStepKraus_cesaroFullQuantumDirichletEnergy_eq`,
     `compiled_cesaro_cesaroFullQuantumDirichletEnergy_approx`, and
     `compiled_cesaro_cesaroFullQuantumDirichletEnergy_precision_budget`.
5. **Master Synthesis & Canonical `Fin 3` Specialization**:
   - Proves `sharedRationalFullQuantumDirichletAndPoincare_master_synthesis` and its concrete `Fin 3`
     instantiation `sharedRationalRefreshSwap3_fullQuantumDirichlet_synthesis`.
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
open QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
open QuantumAlgorithmResearch.CouplingCPCharacterization.RationalLDL
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator Kronecker ComplexOrder

/-! ## Section 1: Rational-Cast Off-Diagonal Coherence Dissipation & Full-Operator Quantum Dirichlet Energy -/

/-- At $t = 0$, `offDiagCoherenceDirichlet S π 0 A = 0` for any coupling `S` with rational casts `(P, π_q)`. -/
theorem offDiagCoherenceDirichlet_of_rationalCast_zero {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (P : Fin n → Fin n → ℚ) (π_q : Fin n → ℚ)
    (_hP : ∀ a x : Fin n, (P a x : ℝ) = S.kernel a x)
    (_hπ : ∀ x : Fin n, (π_q x : ℝ) = π.prob x)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    offDiagCoherenceDirichlet S π 0 A = 0 :=
  offDiagCoherenceDirichlet_zero S π A

/-- For $1 \le t$, `offDiagCoherenceDirichlet S π t A = frobNormSq (offDiagPart A)` for any coupling
`S` with rational casts `(P, π_q)`. -/
theorem offDiagCoherenceDirichlet_of_rationalCast_of_pos {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (P : Fin n → Fin n → ℚ) (π_q : Fin n → ℚ)
    (_hP : ∀ a x : Fin n, (P a x : ℝ) = S.kernel a x)
    (_hπ : ∀ x : Fin n, (π_q x : ℝ) = π.prob x)
    {t : ℕ} (ht : 1 ≤ t) (A : Matrix (Fin n) (Fin n) ℂ) :
    offDiagCoherenceDirichlet S π t A = frobNormSq (offDiagPart A) :=
  offDiagCoherenceDirichlet_of_pos S π ht A

/-- Non-negativity `0 ≤ offDiagCoherenceDirichlet S π t A` for any coupling `S` with rational casts `(P, π_q)`. -/
theorem offDiagCoherenceDirichlet_of_rationalCast_nonneg {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (P : Fin n → Fin n → ℚ) (π_q : Fin n → ℚ)
    (_hP : ∀ a x : Fin n, (P a x : ℝ) = S.kernel a x)
    (_hπ : ∀ x : Fin n, (π_q x : ℝ) = π.prob x)
    (t : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    0 ≤ offDiagCoherenceDirichlet S π t A :=
  offDiagCoherenceDirichlet_nonneg S π t A

/-- Monotonicity `offDiagCoherenceDirichlet S π t₁ A ≤ offDiagCoherenceDirichlet S π t₂ A` (`t₁ ≤ t₂`)
for any coupling `S` with rational casts `(P, π_q)`. -/
theorem offDiagCoherenceDirichlet_of_rationalCast_mono {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (P : Fin n → Fin n → ℚ) (π_q : Fin n → ℚ)
    (_hP : ∀ a x : Fin n, (P a x : ℝ) = S.kernel a x)
    (_hπ : ∀ x : Fin n, (π_q x : ℝ) = π.prob x)
    {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) (A : Matrix (Fin n) (Fin n) ℂ) :
    offDiagCoherenceDirichlet S π t₁ A ≤ offDiagCoherenceDirichlet S π t₂ A :=
  offDiagCoherenceDirichlet_mono S π ht A

/-- Orthogonal decomposition of `fullQuantumDirichletEnergy S π t A` into
`quantumDiagDirichletEnergy S π.prob t A + offDiagCoherenceDirichlet S π t A` for any coupling `S`
with rational casts `(P, π_q)`. -/
theorem fullQuantumDirichletEnergy_of_rationalCast_orthogonal_decomp {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (P : Fin n → Fin n → ℚ) (π_q : Fin n → ℚ)
    (_hP : ∀ a x : Fin n, (P a x : ℝ) = S.kernel a x)
    (_hπ : ∀ x : Fin n, (π_q x : ℝ) = π.prob x)
    (t : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    fullQuantumDirichletEnergy S π t A =
      quantumDiagDirichletEnergy S π.prob t A +
        offDiagCoherenceDirichlet S π t A :=
  fullQuantumDirichletEnergy_orthogonal_decomp S π t A

/-- For $1 \le t$, `fullQuantumDirichletEnergy S π t A = iterDirichletEnergy S π.prob t (realDiag π.prob A) + frobNormSq (offDiagPart A)`
for any coupling `S` with rational casts `(P, π_q)`. -/
theorem fullQuantumDirichletEnergy_of_rationalCast_of_pos {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (P : Fin n → Fin n → ℚ) (π_q : Fin n → ℚ)
    (_hP : ∀ a x : Fin n, (P a x : ℝ) = S.kernel a x)
    (_hπ : ∀ x : Fin n, (π_q x : ℝ) = π.prob x)
    {t : ℕ} (ht : 1 ≤ t) (A : Matrix (Fin n) (Fin n) ℂ) :
    fullQuantumDirichletEnergy S π t A =
      iterDirichletEnergy S π.prob t (realDiag π.prob A) +
        frobNormSq (offDiagPart A) := by
  rw [fullQuantumDirichletEnergy_of_pos S π ht A]
  rfl

/-- On an embedded classical observable `diagObservable π.prob f`,
`fullQuantumDirichletEnergy S π t (diagObservable π.prob f) = iterDirichletEnergy S π.prob t f`
for any coupling `S` with rational casts `(P, π_q)`. -/
theorem fullQuantumDirichletEnergy_of_rationalCast_diagObservable {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (P : Fin n → Fin n → ℚ) (π_q : Fin n → ℚ)
    (_hP : ∀ a x : Fin n, (P a x : ℝ) = S.kernel a x)
    (_hπ : ∀ x : Fin n, (π_q x : ℝ) = π.prob x)
    (t : ℕ) (f : Fin n → ℝ) :
    fullQuantumDirichletEnergy S π t (diagObservable π.prob f) =
      iterDirichletEnergy S π.prob t f :=
  fullQuantumDirichletEnergy_diagObservable S π t f

/-- Closed-form decomposition of `decoupledFullQuantumDirichlet S π γ t A` into
`iterDirichletEnergy S π.prob t (realDiag π.prob A) + (1 - γ ^ t) * frobNormSq (offDiagPart A)`
for any coupling `S` with rational casts `(P, π_q)`. -/
theorem decoupledFullQuantumDirichlet_of_rationalCast_eq {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (P : Fin n → Fin n → ℚ) (π_q : Fin n → ℚ)
    (_hP : ∀ a x : Fin n, (P a x : ℝ) = S.kernel a x)
    (_hπ : ∀ x : Fin n, (π_q x : ℝ) = π.prob x)
    (γ : ℝ) (t : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    decoupledFullQuantumDirichlet S π γ t A =
      iterDirichletEnergy S π.prob t (realDiag π.prob A) +
        (1 - γ ^ t) * frobNormSq (offDiagPart A) := by
  rw [decoupledFullQuantumDirichlet_eq S π γ t A]
  rfl

/-! ## Section 2: Rational-Cast Reversible $2t$-Step Full-Operator Quantum Dirichlet Relaxation & Monotonicity -/

/-- Under `IsRationalDetailedBalanced P π_q`, the $2t$-step full-operator quantum Dirichlet energy
equals the $t$-step drop in `totalCenteredQuantumEnergy` along `diagWeightedLift S π`:
`fullQuantumDirichletEnergy S π (2 * t) A = totalCenteredQuantumEnergy π.prob A - totalCenteredQuantumEnergy π.prob (((diagWeightedLift S π)^[t]) A)`. -/
theorem fullQuantumDirichletEnergy_two_mul_eq_totalCenteredQuantumEnergy_diff_of_rationalDetailedBalanced {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (P : Fin n → Fin n → ℚ) (π_q : Fin n → ℚ)
    (hP : ∀ a x : Fin n, (P a x : ℝ) = S.kernel a x)
    (hπ : ∀ x : Fin n, (π_q x : ℝ) = π.prob x)
    (hDB_q : IsRationalDetailedBalanced P π_q)
    (t : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    fullQuantumDirichletEnergy S π (2 * t) A =
      totalCenteredQuantumEnergy π.prob A -
        totalCenteredQuantumEnergy π.prob (((diagWeightedLift S π)^[t]) A) :=
  fullQuantumDirichletEnergy_two_mul_eq_totalCenteredQuantumEnergy_diff S π
    (detailedBalanced_of_isRationalDetailedBalanced S π.prob P π_q hP hπ hDB_q) t A

/-- Non-negativity `0 ≤ fullQuantumDirichletEnergy S π (2 * t) A` derived directly from
rational detailed balance `IsRationalDetailedBalanced P π_q`. -/
theorem fullQuantumDirichletEnergy_two_mul_nonneg_of_rationalDetailedBalanced {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (P : Fin n → Fin n → ℚ) (π_q : Fin n → ℚ)
    (hP : ∀ a x : Fin n, (P a x : ℝ) = S.kernel a x)
    (hπ : ∀ x : Fin n, (π_q x : ℝ) = π.prob x)
    (hDB_q : IsRationalDetailedBalanced P π_q)
    (t : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    0 ≤ fullQuantumDirichletEnergy S π (2 * t) A :=
  fullQuantumDirichletEnergy_two_mul_nonneg S π
    (detailedBalanced_of_isRationalDetailedBalanced S π.prob P π_q hP hπ hDB_q) t A

/-- Upper bound `fullQuantumDirichletEnergy S π (2 * t) A ≤ totalCenteredQuantumEnergy π.prob A`
derived directly from rational detailed balance `IsRationalDetailedBalanced P π_q`. -/
theorem fullQuantumDirichletEnergy_two_mul_le_totalCenteredQuantumEnergy_of_rationalDetailedBalanced {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (P : Fin n → Fin n → ℚ) (π_q : Fin n → ℚ)
    (hP : ∀ a x : Fin n, (P a x : ℝ) = S.kernel a x)
    (hπ : ∀ x : Fin n, (π_q x : ℝ) = π.prob x)
    (hDB_q : IsRationalDetailedBalanced P π_q)
    (t : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    fullQuantumDirichletEnergy S π (2 * t) A ≤
      totalCenteredQuantumEnergy π.prob A :=
  fullQuantumDirichletEnergy_two_mul_le_totalCenteredQuantumEnergy S π
    (detailedBalanced_of_isRationalDetailedBalanced S π.prob P π_q hP hπ hDB_q) t A

/-- Monotonicity `fullQuantumDirichletEnergy S π (2 * s) A ≤ fullQuantumDirichletEnergy S π (2 * t) A`
(`s ≤ t`) derived directly from rational detailed balance `IsRationalDetailedBalanced P π_q`. -/
theorem fullQuantumDirichletEnergy_two_mul_mono_of_rationalDetailedBalanced {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (P : Fin n → Fin n → ℚ) (π_q : Fin n → ℚ)
    (hP : ∀ a x : Fin n, (P a x : ℝ) = S.kernel a x)
    (hπ : ∀ x : Fin n, (π_q x : ℝ) = π.prob x)
    (hDB_q : IsRationalDetailedBalanced P π_q)
    {s t : ℕ} (hst : s ≤ t) (A : Matrix (Fin n) (Fin n) ℂ) :
    fullQuantumDirichletEnergy S π (2 * s) A ≤
      fullQuantumDirichletEnergy S π (2 * t) A :=
  fullQuantumDirichletEnergy_two_mul_mono S π
    (detailedBalanced_of_isRationalDetailedBalanced S π.prob P π_q hP hπ hDB_q) hst A

/-- Under `IsRationalDetailedBalanced P π_q` and `γ ^ (2 * t) ≤ 1`,
`0 ≤ decoupledFullQuantumDirichlet S π γ (2 * t) A`. -/
theorem decoupledFullQuantumDirichlet_two_mul_nonneg_of_rationalDetailedBalanced {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (P : Fin n → Fin n → ℚ) (π_q : Fin n → ℚ)
    (hP : ∀ a x : Fin n, (P a x : ℝ) = S.kernel a x)
    (hπ : ∀ x : Fin n, (π_q x : ℝ) = π.prob x)
    (hDB_q : IsRationalDetailedBalanced P π_q)
    {γ : ℝ} {t : ℕ} (hγ : γ ^ (2 * t) ≤ 1) (A : Matrix (Fin n) (Fin n) ℂ) :
    0 ≤ decoupledFullQuantumDirichlet S π γ (2 * t) A :=
  decoupledFullQuantumDirichlet_two_mul_nonneg S π
    (detailedBalanced_of_isRationalDetailedBalanced S π.prob P π_q hP hπ hDB_q) hγ A

/-! ## Section 3: Rational-Cast Full-Operator Quantum Poincaré Inequalities for Refresh & Lazy-Refresh Kernels -/

/-- Unconditional 1-step full-operator quantum Poincaré inequality for any coupling `S_ref` whose
one-copy kernel casts `refreshRationalKernel P π_q α_q`:
`(α_q : ℝ) * totalCenteredQuantumEnergy π.prob A ≤ fullQuantumDirichletEnergy S_ref π_ref 1 A`. -/
theorem fullQuantumDirichletEnergy_one_of_refreshRationalCast_ge {n : ℕ}
    (S S_ref : CouplingSource (Fin n)) (π : StationaryLaw S) (π_ref : StationaryLaw S_ref)
    (P : Fin n → Fin n → ℚ) (π_q : Fin n → ℚ)
    (hP : ∀ a x : Fin n, (P a x : ℝ) = S.kernel a x)
    (hπ : ∀ x : Fin n, (π_q x : ℝ) = π.prob x)
    (hπ_ref : π_ref.prob = π.prob)
    (α_q : ℚ) (hα0 : 0 ≤ (α_q : ℝ)) (hα1 : (α_q : ℝ) ≤ 1)
    (hP_ref : ∀ a x : Fin n, (refreshRationalKernel P π_q α_q a x : ℝ) = S_ref.kernel a x)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    (α_q : ℝ) * totalCenteredQuantumEnergy π.prob A ≤
      fullQuantumDirichletEnergy S_ref π_ref 1 A := by
  rw [fullQuantumDirichletEnergy_of_pos S_ref π_ref (le_refl 1) A]
  unfold totalCenteredQuantumEnergy quantumDiagDirichletEnergy
  rw [iterDirichletEnergy_one S_ref π_ref (realDiag π_ref.prob A), hπ_ref]
  have hker : S_ref.kernel = (refreshSource S π (α_q : ℝ) hα0 hα1).kernel := by
    ext a x
    rw [← hP_ref a x, refreshRationalKernel_cast S π P hP π_q hπ α_q hα0 hα1 a x]
  have hdf :
      dirichletForm S_ref π.prob (realDiag π.prob A) =
        dirichletForm (refreshSource S π (α_q : ℝ) hα0 hα1) π.prob (realDiag π.prob A) := by
    unfold dirichletForm
    simp only [hker]
  rw [hdf]
  have hpoinc := poincare_inequality_refreshSource S π (α_q : ℝ) hα0 hα1 (realDiag π.prob A)
  have hcoh :
      (α_q : ℝ) * frobNormSq (offDiagPart A) ≤ 1 * frobNormSq (offDiagPart A) :=
    mul_le_mul_of_nonneg_right hα1 (frobeniusNormSq_nonneg (offDiagPart A))
  linarith

/-- Multi-step ($2t$-step) full-operator quantum Poincaré inequality for any coupling `S_ref` whose
one-copy kernel casts `refreshRationalKernel P π_q α_q` under `IsRationalDetailedBalanced P π_q`:
`(1 - (1 - (α_q : ℝ)) ^ (2 * t)) * totalCenteredQuantumEnergy π.prob A ≤ fullQuantumDirichletEnergy S_ref π_ref (2 * t) A`. -/
theorem fullQuantumDirichletEnergy_two_mul_of_refreshRationalCast_ge {n : ℕ}
    (S S_ref : CouplingSource (Fin n)) (π : StationaryLaw S) (π_ref : StationaryLaw S_ref)
    (P : Fin n → Fin n → ℚ) (π_q : Fin n → ℚ)
    (hP : ∀ a x : Fin n, (P a x : ℝ) = S.kernel a x)
    (hπ : ∀ x : Fin n, (π_q x : ℝ) = π.prob x)
    (hπ_ref : π_ref.prob = π.prob)
    (hDB_q : IsRationalDetailedBalanced P π_q)
    (α_q : ℚ) (hα0 : 0 ≤ (α_q : ℝ)) (hα1 : (α_q : ℝ) ≤ 1)
    (hP_ref : ∀ a x : Fin n, (refreshRationalKernel P π_q α_q a x : ℝ) = S_ref.kernel a x)
    (t : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    (1 - (1 - (α_q : ℝ)) ^ (2 * t)) * totalCenteredQuantumEnergy π.prob A ≤
      fullQuantumDirichletEnergy S_ref π_ref (2 * t) A := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp
  · have h2t : 1 ≤ 2 * t := by omega
    rw [fullQuantumDirichletEnergy_of_pos S_ref π_ref h2t A, hπ_ref]
    unfold totalCenteredQuantumEnergy
    have hdiag := quantumDiagDirichletEnergy_two_mul_of_refreshRationalCast_ge
      S S_ref π P π_q hP hπ hDB_q α_q hα0 hα1 hP_ref t A
    have hpow : 0 ≤ (1 - (α_q : ℝ)) ^ (2 * t) := pow_nonneg (sub_nonneg.mpr hα1) (2 * t)
    have hle1 : 1 - (1 - (α_q : ℝ)) ^ (2 * t) ≤ 1 := by linarith
    have hcoh :
        (1 - (1 - (α_q : ℝ)) ^ (2 * t)) * frobNormSq (offDiagPart A) ≤
          1 * frobNormSq (offDiagPart A) :=
      mul_le_mul_of_nonneg_right hle1 (frobeniusNormSq_nonneg (offDiagPart A))
    linarith

/-- Unconditional 1-step full-operator quantum Poincaré inequality for any coupling `S_lr` whose
one-copy kernel casts `lazyRefreshRationalKernel P π_q α_lazy_q α_ref_q`:
`(α_ref_q : ℝ) * totalCenteredQuantumEnergy π.prob A ≤ fullQuantumDirichletEnergy S_lr π_lr 1 A`. -/
theorem fullQuantumDirichletEnergy_one_of_lazyRefreshRationalCast_ge {n : ℕ}
    (S S_lr : CouplingSource (Fin n)) (π : StationaryLaw S) (π_lr : StationaryLaw S_lr)
    (P : Fin n → Fin n → ℚ) (π_q : Fin n → ℚ)
    (hP : ∀ a x : Fin n, (P a x : ℝ) = S.kernel a x)
    (hπ : ∀ x : Fin n, (π_q x : ℝ) = π.prob x)
    (hπ_lr : π_lr.prob = π.prob)
    (α_lazy_q α_ref_q : ℚ)
    (hl0 : 0 ≤ (α_lazy_q : ℝ)) (hl1 : (α_lazy_q : ℝ) ≤ 1)
    (hr0 : 0 ≤ (α_ref_q : ℝ)) (hr1 : (α_ref_q : ℝ) ≤ 1)
    (hP_lr : ∀ a x : Fin n,
      (lazyRefreshRationalKernel P π_q α_lazy_q α_ref_q a x : ℝ) = S_lr.kernel a x)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    (α_ref_q : ℝ) * totalCenteredQuantumEnergy π.prob A ≤
      fullQuantumDirichletEnergy S_lr π_lr 1 A := by
  have hcast : ((1 - α_lazy_q : ℚ) : ℝ) = 1 - (α_lazy_q : ℝ) := by push_cast; rfl
  have hP_lazy :
      ∀ a x : Fin n,
        (lazyRationalKernel P (1 - α_lazy_q) a x : ℝ) =
          (lazySource S (1 - (α_lazy_q : ℝ)) (sub_nonneg.mpr hl1) (sub_le_self 1 hl0)).kernel a x := by
    intro a x
    simpa only [hcast] using
      lazyRationalKernel_cast S P hP (1 - α_lazy_q)
        (by rw [hcast]; exact sub_nonneg.mpr hl1)
        (by rw [hcast]; exact sub_le_self 1 hl0) a x
  exact fullQuantumDirichletEnergy_one_of_refreshRationalCast_ge
    (lazySource S (1 - (α_lazy_q : ℝ)) (sub_nonneg.mpr hl1) (sub_le_self 1 hl0))
    S_lr
    (lazyLaw S (1 - (α_lazy_q : ℝ)) (sub_nonneg.mpr hl1) (sub_le_self 1 hl0) π)
    π_lr
    (lazyRationalKernel P (1 - α_lazy_q)) π_q
    hP_lazy hπ hπ_lr α_ref_q hr0 hr1 hP_lr A

/-- Multi-step ($2t$-step) full-operator quantum Poincaré inequality for any coupling `S_lr` whose
one-copy kernel casts `lazyRefreshRationalKernel P π_q α_lazy_q α_ref_q` under
`IsRationalDetailedBalanced P π_q`:
`(1 - (1 - (α_ref_q : ℝ)) ^ (2 * t)) * totalCenteredQuantumEnergy π.prob A ≤ fullQuantumDirichletEnergy S_lr π_lr (2 * t) A`. -/
theorem fullQuantumDirichletEnergy_two_mul_of_lazyRefreshRationalCast_ge {n : ℕ}
    (S S_lr : CouplingSource (Fin n)) (π : StationaryLaw S) (π_lr : StationaryLaw S_lr)
    (P : Fin n → Fin n → ℚ) (π_q : Fin n → ℚ)
    (hP : ∀ a x : Fin n, (P a x : ℝ) = S.kernel a x)
    (hπ : ∀ x : Fin n, (π_q x : ℝ) = π.prob x)
    (hπ_lr : π_lr.prob = π.prob)
    (hDB_q : IsRationalDetailedBalanced P π_q)
    (α_lazy_q α_ref_q : ℚ)
    (hl0 : 0 ≤ (α_lazy_q : ℝ)) (hl1 : (α_lazy_q : ℝ) ≤ 1)
    (hr0 : 0 ≤ (α_ref_q : ℝ)) (hr1 : (α_ref_q : ℝ) ≤ 1)
    (hP_lr : ∀ a x : Fin n,
      (lazyRefreshRationalKernel P π_q α_lazy_q α_ref_q a x : ℝ) = S_lr.kernel a x)
    (t : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    (1 - (1 - (α_ref_q : ℝ)) ^ (2 * t)) * totalCenteredQuantumEnergy π.prob A ≤
      fullQuantumDirichletEnergy S_lr π_lr (2 * t) A := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp
  · have h2t : 1 ≤ 2 * t := by omega
    rw [fullQuantumDirichletEnergy_of_pos S_lr π_lr h2t A, hπ_lr]
    unfold totalCenteredQuantumEnergy
    have hdiag := quantumDiagDirichletEnergy_two_mul_of_lazyRefreshRationalCast_ge
      S S_lr π P π_q hP hπ hDB_q α_lazy_q α_ref_q hl0 hl1 hr0 hr1 hP_lr t A
    have hpow : 0 ≤ (1 - (α_ref_q : ℝ)) ^ (2 * t) := pow_nonneg (sub_nonneg.mpr hr1) (2 * t)
    have hle1 : 1 - (1 - (α_ref_q : ℝ)) ^ (2 * t) ≤ 1 := by linarith
    have hcoh :
        (1 - (1 - (α_ref_q : ℝ)) ^ (2 * t)) * frobNormSq (offDiagPart A) ≤
          1 * frobNormSq (offDiagPart A) :=
      mul_le_mul_of_nonneg_right hle1 (frobeniusNormSq_nonneg (offDiagPart A))
    linarith

/-! ## Section 4: Compiled Step-Kraus & Cesàro Full-Operator Quantum Dirichlet Bridges -/

/-- Rational-cast Cesàro decomposition of `cesaroFullQuantumDirichletEnergy` as the $(t + 1)$-point
time-average of `fullQuantumDirichletEnergy`. -/
theorem cesaroFullQuantumDirichletEnergy_eq_cesaro_fullQuantumDirichletEnergy_of_rationalCast {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (P : Fin n → Fin n → ℚ) (π_q : Fin n → ℚ)
    (_hP : ∀ a x : Fin n, (P a x : ℝ) = S.kernel a x)
    (_hπ : ∀ x : Fin n, (π_q x : ℝ) = π.prob x)
    (t : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    cesaroFullQuantumDirichletEnergy S π t A =
      (t + 1 : ℝ)⁻¹ * ∑ s ∈ Finset.range (t + 1), fullQuantumDirichletEnergy S π s A :=
  cesaroFullQuantumDirichletEnergy_eq_cesaro_fullQuantumDirichletEnergy S π t A

/-- On an embedded classical observable `diagObservable π.prob g`,
`cesaroFullQuantumDirichletEnergy S π t (diagObservable π.prob g)` coincides with
`cesaroDirichletEnergy S π.prob t g`. -/
theorem cesaroFullQuantumDirichletEnergy_diagObservable_eq_cesaroDirichletEnergy {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S) (t : ℕ) (g : Fin n → ℝ) :
    cesaroFullQuantumDirichletEnergy S π t (diagObservable π.prob g) =
      cesaroDirichletEnergy S π.prob t g := by
  rw [cesaroFullQuantumDirichletEnergy_eq_cesaro_fullQuantumDirichletEnergy,
    cesaroDirichletEnergy_eq_cesaro_iterDirichletEnergy]
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  exact fullQuantumDirichletEnergy_diagObservable S π s g

/-- Exact ideal compiled-Cesàro full-operator quantum Dirichlet energy identity on
`diagObservable π.prob g`:
`fullKMSCoherenceInner π.prob (diagObservable π.prob g) (diagObservable π.prob g) - fullKMSCoherenceInner π.prob (compiledCesaroChannel (idealStepKraus S π P T) t (diagObservable π.prob g)) (diagObservable π.prob g) = cesaroFullQuantumDirichletEnergy S π t (diagObservable π.prob g)`. -/
theorem compiled_cesaro_idealStepKraus_cesaroFullQuantumDirichletEnergy_eq {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ)
    (hC : ∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y)
    (hP : ∀ a x, (P a x : ℝ) = S.kernel a x)
    (k : ℕ) (T : RoundedTargets n) (hT : compileTargets n C P k = some T)
    (t : ℕ) (g : Fin n → ℝ) :
    fullKMSCoherenceInner π.prob (diagObservable π.prob g) (diagObservable π.prob g) -
        fullKMSCoherenceInner π.prob
          (compiledCesaroChannel (idealStepKraus S π P T) t (diagObservable π.prob g))
          (diagObservable π.prob g) =
      cesaroFullQuantumDirichletEnergy S π t (diagObservable π.prob g) := by
  rw [cesaroFullQuantumDirichletEnergy_diagObservable_eq_cesaroDirichletEnergy,
    fullKMSCoherenceInner_eq_kmsDiagInner_of_offDiagPart_right π.prob
      (diagObservable π.prob g) (offDiagPart_diagObservable π.prob g),
    compiled_cesaro_idealStepKraus_fullKMSCoherenceInner_eq
      S π C P hC hP k T hT t g (offDiagPart_diagObservable π.prob g)]
  unfold kmsDiagInner cesaroDirichletEnergy
  rw [realDiag_diagObservable π.positive g, stationaryInner_comm π.prob (cesaroKernelAct S t g) g]

/-- Quantitative approximation bound between the compiled-Cesàro full-operator quantum Dirichlet
estimator on `diagObservable π.prob g` and `cesaroFullQuantumDirichletEnergy S π t (diagObservable π.prob g)`. -/
theorem compiled_cesaro_cesaroFullQuantumDirichletEnergy_approx {n r : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (K : Fin (2 ^ r) → Matrix (Fin n) (Fin n) ℂ)
    (t : ℕ) (g : Fin n → ℝ) :
    |(fullKMSCoherenceInner π.prob (diagObservable π.prob g) (diagObservable π.prob g) -
        fullKMSCoherenceInner π.prob
          (compiledCesaroChannel K t (diagObservable π.prob g)) (diagObservable π.prob g)) -
      cesaroFullQuantumDirichletEnergy S π t (diagObservable π.prob g)| ≤
      ∑ x : Fin n,
        |g x| *
          ‖(compiledCesaroChannel K t (diagObservable π.prob g)) x x -
            (cesaroLift S π t (diagObservable π.prob g)) x x‖ := by
  have h1 :
      fullKMSCoherenceInner π.prob (diagObservable π.prob g) (diagObservable π.prob g) =
        stationaryInner π.prob g g := by
    rw [fullKMSCoherenceInner_eq_kmsDiagInner_of_offDiagPart_right π.prob
      (diagObservable π.prob g) (offDiagPart_diagObservable π.prob g)]
    unfold kmsDiagInner
    rw [realDiag_diagObservable π.positive g]
  have h2 :
      cesaroFullQuantumDirichletEnergy S π t (diagObservable π.prob g) =
        stationaryInner π.prob g g -
          stationaryInner π.prob (cesaroKernelAct S t g)
            (realDiag π.prob (diagObservable π.prob g)) := by
    rw [cesaroFullQuantumDirichletEnergy_diagObservable_eq_cesaroDirichletEnergy,
      realDiag_diagObservable π.positive g]
    unfold cesaroDirichletEnergy
    rw [stationaryInner_comm π.prob g (cesaroKernelAct S t g)]
  have hsub :
      (fullKMSCoherenceInner π.prob (diagObservable π.prob g) (diagObservable π.prob g) -
          fullKMSCoherenceInner π.prob
            (compiledCesaroChannel K t (diagObservable π.prob g)) (diagObservable π.prob g)) -
        cesaroFullQuantumDirichletEnergy S π t (diagObservable π.prob g) =
      -(fullKMSCoherenceInner π.prob
          (compiledCesaroChannel K t (diagObservable π.prob g)) (diagObservable π.prob g) -
        stationaryInner π.prob (cesaroKernelAct S t g)
          (realDiag π.prob (diagObservable π.prob g))) := by
    rw [h1, h2]
    ring
  rw [hsub, abs_neg]
  simpa only [realDiag_diagObservable π.positive g] using
    compiled_cesaro_fullKMSCoherenceInner_approx_of_offDiagPart_right
      S π K t g (offDiagPart_diagObservable π.prob g)

/-- Logarithmic precision budget (`trajectoryCompilationPrecision t B_M K ≤ k`) for compiled
Cesàro tracking of `cesaroFullQuantumDirichletEnergy S π t (diagObservable π.prob g)`:
bounds the compiled Cesàro full-operator quantum Dirichlet energy error by
`(∑ x : Fin n, |g x|) * (1 / 2 : ℝ) ^ (K + 1)`. -/
theorem compiled_cesaro_cesaroFullQuantumDirichletEnergy_precision_budget {n r : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (K_comp : Fin (2 ^ r) → Matrix (Fin n) (Fin n) ℂ)
    {t B_M K k : ℕ}
    (hk : trajectoryCompilationPrecision t B_M K ≤ k)
    (δ_t : ℝ)
    (hδ_t : δ_t ≤ (t : ℝ) * ((2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2))))
    (g : Fin n → ℝ)
    (hstep : ∀ x : Fin n, ∀ s ∈ Finset.range (t + 1),
      ‖(((stepKrausChannel K_comp)^[s]) (diagObservable π.prob g) -
        ((weightedLift S π)^[s]) (diagObservable π.prob g)) x x‖ ≤ δ_t) :
    |(fullKMSCoherenceInner π.prob (diagObservable π.prob g) (diagObservable π.prob g) -
        fullKMSCoherenceInner π.prob
          (compiledCesaroChannel K_comp t (diagObservable π.prob g)) (diagObservable π.prob g)) -
      cesaroFullQuantumDirichletEnergy S π t (diagObservable π.prob g)| ≤
      (∑ x : Fin n, |g x|) * (1 / 2 : ℝ) ^ (K + 1) := by
  refine (compiled_cesaro_cesaroFullQuantumDirichletEnergy_approx S π K_comp t g).trans ?_
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro x _
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [compiledCesaroChannel_eq_cesaroChannelMap, ← Matrix.sub_apply]
  exact (cesaroChannelMap_precision_budget S π hk
    (fun s => (stepKrausChannel K_comp)^[s]) δ_t hδ_t).1
    (diagObservable π.prob g) x x (hstep x)

/-! ## Section 5: Master Shared-Register Full Quantum Dirichlet & Poincaré Synthesis + Canonical `Fin 3` Specialization -/

/-- Flagship Wave 24A master synthesis for `lazyRefreshSource S π (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1`
compiled on the shared physical register from `lazyRefreshRationalCoupling C π_q α_lazy_q α_ref_q`
and `lazyRefreshRationalKernel P π_q α_lazy_q α_ref_q`:
at `t := quantitativeMixingSteps N_ε B_c (K + 1)` under
`trajectoryCompilationPrecision t B_M K ≤ k`, unifies:
1. Rational and real detailed balance of `S_lr`, rational and real two-copy amplitude reversibility
   of `S_lazy`, complete positivity, and simultaneous aperiodicity + Doeblin diagonal lower bound,
2. Zero quantum queries, legality, unitarity, and explicit gate bill for `allStatesBankWord`,
3. Cumulative sector-block and effective-coupling precision `≤ (1 / 2) ^ (K + 1)` + ideal and
   physical trajectory half-trace convergence `≤ (1 / 2) ^ (K + 1)` and `≤ (1 / 2) ^ K`,
4. Full-operator `fullQuantumDirichletEnergy` orthogonal decomposition, $\gamma$-damped
   `decoupledFullQuantumDirichlet` decomposition, $2t$-step reversible relaxation identity
   `fullQuantumDirichletEnergy S_lr π_lr (2 * t) B = totalCenteredQuantumEnergy π.prob B - totalCenteredQuantumEnergy π.prob (((diagWeightedLift S_lr π_lr)^[t]) B)`,
   non-negativity, monotonicity, and 1-step and $2t$-step full-operator quantum Poincaré
   inequalities `α_ref_q * totalCenteredQuantumEnergy π.prob B ≤ fullQuantumDirichletEnergy S_lr π_lr 1 B`
   and `(1 - (1 - α_ref_q) ^ (2 * t)) * totalCenteredQuantumEnergy π.prob B ≤ fullQuantumDirichletEnergy S_lr π_lr (2 * t) B`,
5. Exact Cesàro time-average decomposition of `cesaroFullQuantumDirichletEnergy` and exact ideal
   compiled-Cesàro full-operator quantum Dirichlet energy identity on `diagObservable π.prob g`,
6. Quantitative approximation and logarithmic precision budget
   `≤ (∑ x : Fin n, |g x|) * (1 / 2) ^ (K + 1)` for `compiledCesaroChannel K_comp t` tracking of
   `cesaroFullQuantumDirichletEnergy S_lr π_lr t (diagObservable π.prob g)`. -/
theorem sharedRationalFullQuantumDirichletAndPoincare_master_synthesis
    {R : Type*} [Fintype R] [DecidableEq R]
    {n D : ℕ} (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (hCP : CompletelyPositive (weightedMap S π))
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ)
    (π_q : Fin n → ℚ)
    (hC : ∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y)
    (hP : ∀ a x, (P a x : ℝ) = S.kernel a x)
    (hπ : ∀ x, (π_q x : ℝ) = π.prob x)
    (hDB_q : IsRationalDetailedBalanced P π_q)
    (hAR_q : IsRationalAmplitudeReversible C π_q)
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
    let S_lazy := lazySource S (1 - (α_lazy_q : ℝ)) (sub_nonneg.mpr hl1) (sub_le_self 1 hl0)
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
      IsRationalAmplitudeReversible (lazyRationalCoupling C (1 - α_lazy_q)) π_q ∧
      S_lazy.AmplitudeReversible π.prob ∧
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
    (∀ (B : Operator n) (γ : ℝ),
      fullQuantumDirichletEnergy S_lr π_lr t B =
        quantumDiagDirichletEnergy S_lr π.prob t B +
          offDiagCoherenceDirichlet S_lr π_lr t B ∧
      decoupledFullQuantumDirichlet S_lr π_lr γ t B =
        iterDirichletEnergy S_lr π.prob t (realDiag π.prob B) +
          (1 - γ ^ t) * frobNormSq (offDiagPart B) ∧
      fullQuantumDirichletEnergy S_lr π_lr (2 * t) B =
        totalCenteredQuantumEnergy π.prob B -
          totalCenteredQuantumEnergy π.prob (((diagWeightedLift S_lr π_lr)^[t]) B) ∧
      0 ≤ fullQuantumDirichletEnergy S_lr π_lr (2 * t) B ∧
      fullQuantumDirichletEnergy S_lr π_lr (2 * t) B ≤
        totalCenteredQuantumEnergy π.prob B ∧
      (∀ {m : ℕ}, m ≤ t →
        fullQuantumDirichletEnergy S_lr π_lr (2 * m) B ≤
          fullQuantumDirichletEnergy S_lr π_lr (2 * t) B) ∧
      (α_ref_q : ℝ) * totalCenteredQuantumEnergy π.prob B ≤
        fullQuantumDirichletEnergy S_lr π_lr 1 B ∧
      (1 - (1 - (α_ref_q : ℝ)) ^ (2 * t)) * totalCenteredQuantumEnergy π.prob B ≤
        fullQuantumDirichletEnergy S_lr π_lr (2 * t) B) ∧
    (∀ (g : Fin n → ℝ) (B : Operator n),
      cesaroFullQuantumDirichletEnergy S_lr π_lr t B =
        (t + 1 : ℝ)⁻¹ * ∑ m ∈ Finset.range (t + 1), fullQuantumDirichletEnergy S_lr π_lr m B ∧
      cesaroFullQuantumDirichletEnergy S_lr π_lr t (diagObservable π.prob g) =
        cesaroDirichletEnergy S_lr π.prob t g ∧
      fullKMSCoherenceInner π.prob (diagObservable π.prob g) (diagObservable π.prob g) -
          fullKMSCoherenceInner π.prob
            (compiledCesaroChannel K_ideal t (diagObservable π.prob g))
            (diagObservable π.prob g) =
        cesaroFullQuantumDirichletEnergy S_lr π_lr t (diagObservable π.prob g)) ∧
    (∀ (g : Fin n → ℝ),
      |(fullKMSCoherenceInner π.prob (diagObservable π.prob g) (diagObservable π.prob g) -
          fullKMSCoherenceInner π.prob
            (compiledCesaroChannel K_comp t (diagObservable π.prob g))
            (diagObservable π.prob g)) -
        cesaroFullQuantumDirichletEnergy S_lr π_lr t (diagObservable π.prob g)| ≤
        ∑ x : Fin n,
          |g x| *
            ‖(compiledCesaroChannel K_comp t (diagObservable π.prob g)) x x -
              (cesaroLift S_lr π_lr t (diagObservable π.prob g)) x x‖ ∧
      ∀ (δ_t : ℝ),
        δ_t ≤ (t : ℝ) * ((2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2))) →
        (∀ x : Fin n, ∀ m ∈ Finset.range (t + 1),
          ‖(((stepKrausChannel K_comp)^[m]) (diagObservable π.prob g) -
            ((weightedLift S_lr π_lr)^[m]) (diagObservable π.prob g)) x x‖ ≤ δ_t) →
        |(fullKMSCoherenceInner π.prob (diagObservable π.prob g) (diagObservable π.prob g) -
            fullKMSCoherenceInner π.prob
              (compiledCesaroChannel K_comp t (diagObservable π.prob g))
              (diagObservable π.prob g)) -
          cesaroFullQuantumDirichletEnergy S_lr π_lr t (diagObservable π.prob g)| ≤
          (∑ x : Fin n, |g x|) * (1 / 2 : ℝ) ^ (K + 1)) := by
  dsimp only
  let S_lr := lazyRefreshSource S π (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1
  let π_lr := lazyRefreshLaw S π (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1
  have hC_lr := lazyRefreshRationalCoupling_cast S π C hC π_q hπ α_lazy_q α_ref_q hl0 hl1 hr0 hr1
  have hP_lr := lazyRefreshRationalKernel_cast S π P hP π_q hπ α_lazy_q α_ref_q hl0 hl1 hr0 hr1
  have hDB_lr_q := isRationalDetailedBalanced_lazyRefreshRationalKernel α_lazy_q α_ref_q hDB_q
  have h23 := sharedRationalFullQuantumKMSAndTotalEnergy_master_synthesis (R := R)
    S π hCP C P π_q hC hP hπ hDB_q hAR_q α_lazy_q α_ref_q hl0 hl1 hr0 hr1
    hk T hT s q hq hs hn_s checked hchk hN hC0 hCB hmass
    A hA htr Enc hEnc Φ_step hcontract δ_step hlocal hδ_step
  dsimp only at h23
  rcases h23 with ⟨hDB_part, hcirc_part, htraj_part, _, _, _⟩
  refine ⟨hDB_part, hcirc_part, htraj_part,
    fun B γ =>
      ⟨fullQuantumDirichletEnergy_of_rationalCast_orthogonal_decomp
         S_lr π_lr _ π_q hP_lr hπ _ B,
       decoupledFullQuantumDirichlet_of_rationalCast_eq
         S_lr π_lr _ π_q hP_lr hπ γ _ B,
       fullQuantumDirichletEnergy_two_mul_eq_totalCenteredQuantumEnergy_diff_of_rationalDetailedBalanced
         S_lr π_lr _ π_q hP_lr hπ hDB_lr_q _ B,
       fullQuantumDirichletEnergy_two_mul_nonneg_of_rationalDetailedBalanced
         S_lr π_lr _ π_q hP_lr hπ hDB_lr_q _ B,
       fullQuantumDirichletEnergy_two_mul_le_totalCenteredQuantumEnergy_of_rationalDetailedBalanced
         S_lr π_lr _ π_q hP_lr hπ hDB_lr_q _ B,
       fun hm =>
         fullQuantumDirichletEnergy_two_mul_mono_of_rationalDetailedBalanced
           S_lr π_lr _ π_q hP_lr hπ hDB_lr_q hm B,
       fullQuantumDirichletEnergy_one_of_lazyRefreshRationalCast_ge
         S S_lr π π_lr P π_q hP hπ rfl α_lazy_q α_ref_q hl0 hl1 hr0 hr1 hP_lr B,
       fullQuantumDirichletEnergy_two_mul_of_lazyRefreshRationalCast_ge
         S S_lr π π_lr P π_q hP hπ rfl hDB_q α_lazy_q α_ref_q hl0 hl1 hr0 hr1 hP_lr _ B⟩,
    fun g B =>
      ⟨cesaroFullQuantumDirichletEnergy_eq_cesaro_fullQuantumDirichletEnergy_of_rationalCast
         S_lr π_lr _ π_q hP_lr hπ _ B,
       cesaroFullQuantumDirichletEnergy_diagObservable_eq_cesaroDirichletEnergy S_lr π_lr _ g,
       compiled_cesaro_idealStepKraus_cesaroFullQuantumDirichletEnergy_eq
         S_lr π_lr _ _ hC_lr hP_lr k T hT _ g⟩,
    fun g =>
      ⟨compiled_cesaro_cesaroFullQuantumDirichletEnergy_approx S_lr π_lr _ _ g,
       fun δ_t hδ_t hstep =>
         compiled_cesaro_cesaroFullQuantumDirichletEnergy_precision_budget
           S_lr π_lr _ hk δ_t hδ_t g hstep⟩⟩

/-- Concrete `Fin 3` instantiation of `sharedRationalFullQuantumDirichletAndPoincare_master_synthesis`
for `lazyRefreshSwapRationalCoupling3 α_lazy_q α_ref_q` (`swapSource3`, `swapLaw3`,
`B_c = 2`, `C_dom = 3 ≤ 2 ^ 2`):
combines the $m$-step exponential survival bound `≤ if x = y then 0 else (1 - α_ref_q) ^ m`
with all 6 master conclusions of `sharedRationalFullQuantumDirichletAndPoincare_master_synthesis`
at `t := quantitativeMixingSteps N_ε 2 (K + 1)`. -/
theorem sharedRationalRefreshSwap3_fullQuantumDirichlet_synthesis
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
    let S_lazy := lazySource swapSource3 (1 - (α_lazy_q : ℝ)) (sub_nonneg.mpr hl1) (sub_le_self 1 hl0)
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
      IsRationalAmplitudeReversible
        (lazyRationalCoupling swapRationalCoupling3 (1 - α_lazy_q)) uniformRationalProb3 ∧
      S_lazy.AmplitudeReversible swapLaw3.prob ∧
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
      fullQuantumDirichletEnergy S_lr π_lr (2 * t) B ≤
        totalCenteredQuantumEnergy swapLaw3.prob B ∧
      (∀ {m : ℕ}, m ≤ t →
        fullQuantumDirichletEnergy S_lr π_lr (2 * m) B ≤
          fullQuantumDirichletEnergy S_lr π_lr (2 * t) B) ∧
      (α_ref_q : ℝ) * totalCenteredQuantumEnergy swapLaw3.prob B ≤
        fullQuantumDirichletEnergy S_lr π_lr 1 B ∧
      (1 - (1 - (α_ref_q : ℝ)) ^ (2 * t)) * totalCenteredQuantumEnergy swapLaw3.prob B ≤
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
    (∀ (g : Fin 3 → ℝ),
      |(fullKMSCoherenceInner swapLaw3.prob
          (diagObservable swapLaw3.prob g) (diagObservable swapLaw3.prob g) -
        fullKMSCoherenceInner swapLaw3.prob
          (compiledCesaroChannel K_comp t (diagObservable swapLaw3.prob g))
          (diagObservable swapLaw3.prob g)) -
        cesaroFullQuantumDirichletEnergy S_lr π_lr t (diagObservable swapLaw3.prob g)| ≤
        ∑ x : Fin 3,
          |g x| *
            ‖(compiledCesaroChannel K_comp t (diagObservable swapLaw3.prob g)) x x -
              (cesaroLift S_lr π_lr t (diagObservable swapLaw3.prob g)) x x‖ ∧
      ∀ (δ_t : ℝ),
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
  have hmass : ∀ x : Fin 3, 1 ≤ (3 : ℝ) * swapLaw3.prob x := by
    intro x
    norm_num [swapLaw3]
  have hsyn := sharedRationalFullQuantumDirichletAndPoincare_master_synthesis (R := R)
    swapSource3 swapLaw3 swapSource3_completelyPositive
    swapRationalCoupling3 swapRationalKernel3 uniformRationalProb3
    swapRationalCoupling3_cast swapRationalKernel3_cast uniformRationalProb3_cast
    isRationalDetailedBalanced_swapRationalKernel3
    isRationalAmplitudeReversible_swapRationalCoupling3
    α_lazy_q α_ref_q hl0 hl1 hr0 hr1 hk T hT s q hq hs hn_s checked hchk hN
    (C_dom := 3) (by norm_num) (by norm_num) hmass
    A hA htr Enc hEnc Φ_step hcontract δ_step hlocal hδ_step
  exact ⟨survival_lazyRefreshSource_le_pow
      swapSource3 swapLaw3 (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1,
    hsyn⟩

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General.SharedRationalChannel

export QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern
  (offDiagCoherenceDirichlet_of_rationalCast_zero
   offDiagCoherenceDirichlet_of_rationalCast_of_pos
   offDiagCoherenceDirichlet_of_rationalCast_nonneg
   offDiagCoherenceDirichlet_of_rationalCast_mono
   fullQuantumDirichletEnergy_of_rationalCast_orthogonal_decomp
   fullQuantumDirichletEnergy_of_rationalCast_of_pos
   fullQuantumDirichletEnergy_of_rationalCast_diagObservable
   decoupledFullQuantumDirichlet_of_rationalCast_eq
   fullQuantumDirichletEnergy_two_mul_eq_totalCenteredQuantumEnergy_diff_of_rationalDetailedBalanced
   fullQuantumDirichletEnergy_two_mul_nonneg_of_rationalDetailedBalanced
   fullQuantumDirichletEnergy_two_mul_le_totalCenteredQuantumEnergy_of_rationalDetailedBalanced
   fullQuantumDirichletEnergy_two_mul_mono_of_rationalDetailedBalanced
   decoupledFullQuantumDirichlet_two_mul_nonneg_of_rationalDetailedBalanced
   fullQuantumDirichletEnergy_one_of_refreshRationalCast_ge
   fullQuantumDirichletEnergy_two_mul_of_refreshRationalCast_ge
   fullQuantumDirichletEnergy_one_of_lazyRefreshRationalCast_ge
   fullQuantumDirichletEnergy_two_mul_of_lazyRefreshRationalCast_ge
   cesaroFullQuantumDirichletEnergy_eq_cesaro_fullQuantumDirichletEnergy_of_rationalCast
   cesaroFullQuantumDirichletEnergy_diagObservable_eq_cesaroDirichletEnergy
   compiled_cesaro_idealStepKraus_cesaroFullQuantumDirichletEnergy_eq
   compiled_cesaro_cesaroFullQuantumDirichletEnergy_approx
   compiled_cesaro_cesaroFullQuantumDirichletEnergy_precision_budget
   sharedRationalFullQuantumDirichletAndPoincare_master_synthesis
   sharedRationalRefreshSwap3_fullQuantumDirichlet_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.SharedRationalChannel

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General

export DyadicPattern
  (offDiagCoherenceDirichlet_of_rationalCast_zero
   offDiagCoherenceDirichlet_of_rationalCast_of_pos
   offDiagCoherenceDirichlet_of_rationalCast_nonneg
   offDiagCoherenceDirichlet_of_rationalCast_mono
   fullQuantumDirichletEnergy_of_rationalCast_orthogonal_decomp
   fullQuantumDirichletEnergy_of_rationalCast_of_pos
   fullQuantumDirichletEnergy_of_rationalCast_diagObservable
   decoupledFullQuantumDirichlet_of_rationalCast_eq
   fullQuantumDirichletEnergy_two_mul_eq_totalCenteredQuantumEnergy_diff_of_rationalDetailedBalanced
   fullQuantumDirichletEnergy_two_mul_nonneg_of_rationalDetailedBalanced
   fullQuantumDirichletEnergy_two_mul_le_totalCenteredQuantumEnergy_of_rationalDetailedBalanced
   fullQuantumDirichletEnergy_two_mul_mono_of_rationalDetailedBalanced
   decoupledFullQuantumDirichlet_two_mul_nonneg_of_rationalDetailedBalanced
   fullQuantumDirichletEnergy_one_of_refreshRationalCast_ge
   fullQuantumDirichletEnergy_two_mul_of_refreshRationalCast_ge
   fullQuantumDirichletEnergy_one_of_lazyRefreshRationalCast_ge
   fullQuantumDirichletEnergy_two_mul_of_lazyRefreshRationalCast_ge
   cesaroFullQuantumDirichletEnergy_eq_cesaro_fullQuantumDirichletEnergy_of_rationalCast
   cesaroFullQuantumDirichletEnergy_diagObservable_eq_cesaroDirichletEnergy
   compiled_cesaro_idealStepKraus_cesaroFullQuantumDirichletEnergy_eq
   compiled_cesaro_cesaroFullQuantumDirichletEnergy_approx
   compiled_cesaro_cesaroFullQuantumDirichletEnergy_precision_budget
   sharedRationalFullQuantumDirichletAndPoincare_master_synthesis
   sharedRationalRefreshSwap3_fullQuantumDirichlet_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization.General

namespace QuantumAlgorithmResearch.CouplingCPCharacterization

export QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern
  (offDiagCoherenceDirichlet_of_rationalCast_zero
   offDiagCoherenceDirichlet_of_rationalCast_of_pos
   offDiagCoherenceDirichlet_of_rationalCast_nonneg
   offDiagCoherenceDirichlet_of_rationalCast_mono
   fullQuantumDirichletEnergy_of_rationalCast_orthogonal_decomp
   fullQuantumDirichletEnergy_of_rationalCast_of_pos
   fullQuantumDirichletEnergy_of_rationalCast_diagObservable
   decoupledFullQuantumDirichlet_of_rationalCast_eq
   fullQuantumDirichletEnergy_two_mul_eq_totalCenteredQuantumEnergy_diff_of_rationalDetailedBalanced
   fullQuantumDirichletEnergy_two_mul_nonneg_of_rationalDetailedBalanced
   fullQuantumDirichletEnergy_two_mul_le_totalCenteredQuantumEnergy_of_rationalDetailedBalanced
   fullQuantumDirichletEnergy_two_mul_mono_of_rationalDetailedBalanced
   decoupledFullQuantumDirichlet_two_mul_nonneg_of_rationalDetailedBalanced
   fullQuantumDirichletEnergy_one_of_refreshRationalCast_ge
   fullQuantumDirichletEnergy_two_mul_of_refreshRationalCast_ge
   fullQuantumDirichletEnergy_one_of_lazyRefreshRationalCast_ge
   fullQuantumDirichletEnergy_two_mul_of_lazyRefreshRationalCast_ge
   cesaroFullQuantumDirichletEnergy_eq_cesaro_fullQuantumDirichletEnergy_of_rationalCast
   cesaroFullQuantumDirichletEnergy_diagObservable_eq_cesaroDirichletEnergy
   compiled_cesaro_idealStepKraus_cesaroFullQuantumDirichletEnergy_eq
   compiled_cesaro_cesaroFullQuantumDirichletEnergy_approx
   compiled_cesaro_cesaroFullQuantumDirichletEnergy_precision_budget
   sharedRationalFullQuantumDirichletAndPoincare_master_synthesis
   sharedRationalRefreshSwap3_fullQuantumDirichlet_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.RationalLDL

export QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern
  (offDiagCoherenceDirichlet_of_rationalCast_zero
   offDiagCoherenceDirichlet_of_rationalCast_of_pos
   offDiagCoherenceDirichlet_of_rationalCast_nonneg
   offDiagCoherenceDirichlet_of_rationalCast_mono
   fullQuantumDirichletEnergy_of_rationalCast_orthogonal_decomp
   fullQuantumDirichletEnergy_of_rationalCast_of_pos
   fullQuantumDirichletEnergy_of_rationalCast_diagObservable
   decoupledFullQuantumDirichlet_of_rationalCast_eq
   fullQuantumDirichletEnergy_two_mul_eq_totalCenteredQuantumEnergy_diff_of_rationalDetailedBalanced
   fullQuantumDirichletEnergy_two_mul_nonneg_of_rationalDetailedBalanced
   fullQuantumDirichletEnergy_two_mul_le_totalCenteredQuantumEnergy_of_rationalDetailedBalanced
   fullQuantumDirichletEnergy_two_mul_mono_of_rationalDetailedBalanced
   decoupledFullQuantumDirichlet_two_mul_nonneg_of_rationalDetailedBalanced
   fullQuantumDirichletEnergy_one_of_refreshRationalCast_ge
   fullQuantumDirichletEnergy_two_mul_of_refreshRationalCast_ge
   fullQuantumDirichletEnergy_one_of_lazyRefreshRationalCast_ge
   fullQuantumDirichletEnergy_two_mul_of_lazyRefreshRationalCast_ge
   cesaroFullQuantumDirichletEnergy_eq_cesaro_fullQuantumDirichletEnergy_of_rationalCast
   cesaroFullQuantumDirichletEnergy_diagObservable_eq_cesaroDirichletEnergy
   compiled_cesaro_idealStepKraus_cesaroFullQuantumDirichletEnergy_eq
   compiled_cesaro_cesaroFullQuantumDirichletEnergy_approx
   compiled_cesaro_cesaroFullQuantumDirichletEnergy_precision_budget
   sharedRationalFullQuantumDirichletAndPoincare_master_synthesis
   sharedRationalRefreshSwap3_fullQuantumDirichlet_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization.RationalLDL
