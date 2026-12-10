import QuantumAlgorithmResearch.CouplingCPCharacterization.SharedRationalQuantumKMSAndDiagDirichletBridge
import QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralFullQuantumKMSOrthogonalDecompositionAndContraction
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.AdaptiveCP.BranchTrace

/-! # Shared-register rational full-operator quantum KMS–coherence inner product, total centered quantum energy contraction, and compiled precision bridge

This module connects the full-operator quantum KMS–coherence inner product `fullKMSCoherenceInner`,
the off-diagonal real Frobenius inner product `offDiagFrobInner`, the block-decoupled quantum lifts
`decoupledLift` and `decoupledCesaroLift`, and the total centered quantum Lyapunov functional
`totalCenteredQuantumEnergy` (`GeneralFullQuantumKMSOrthogonalDecompositionAndContraction`) with the
shared-register rational compilation pipeline and compiled Cesàro channels
(`SharedRationalQuantumKMSAndDiagDirichletBridge`):

1. **Rational-Cast Full-Operator Quantum KMS–Coherence Inner Product, Rational Amplitude Reversibility & Off-Diagonal Annihilation**:
   - Proves `fullKMSCoherenceInner_of_rationalCast`, `fullKMSCoherenceNormSq_of_rationalCast`,
     `fullKMSCoherenceInner_eq_kmsDiagInner_of_offDiagPart_left`, and
     `fullKMSCoherenceInner_eq_kmsDiagInner_of_offDiagPart_right`.
   - Defines rational two-copy amplitude reversibility `IsRationalAmplitudeReversible C π_q`
     and proves `amplitudeReversible_of_isRationalAmplitudeReversible` and combinator closure
     (`isRationalAmplitudeReversible_identityRationalCoupling`,
     `isRationalAmplitudeReversible_swapRationalCoupling3`,
     `isRationalAmplitudeReversible_twoWayRationalCoupling`,
     `isRationalAmplitudeReversible_lazyRationalCoupling`).
   - Proves `offDiagFrobInner_weightedLift_selfAdjoint_of_rationalCast`,
     `offDiagFrobInner_weightedLift_iter_selfAdjoint_of_rationalCast`,
     `offDiagFrobInner_cesaroLift_selfAdjoint_of_rationalCast`, and
     `offDiagFrobInner_weightedLift_iter_two_mul_nonneg_of_rationalCast`.
   - Proves coalescing rational-cast off-diagonal annihilation
     (`offDiagPart_weightedLift_of_rationalCast`, `offDiagPart_weightedLift_iter_of_rationalCast`,
     `fullKMSCoherenceInner_weightedLift_eq_kmsDiagInner_of_rationalCast`,
     `fullKMSCoherenceInner_weightedLift_iter_eq_kmsDiagInner_of_rationalCast`).
2. **Rational-Cast Reversible Full-Operator KMS–Coherence Self-Adjointness & Even-Power Positivity**:
   - Proves `fullKMSCoherenceInner_weightedLift_selfAdjoint_of_rationalDetailedBalanced`,
     `fullKMSCoherenceInner_weightedLift_iter_selfAdjoint_of_rationalDetailedBalanced`,
     `fullKMSCoherenceInner_cesaroLift_selfAdjoint_of_rationalDetailedBalanced`,
     `fullKMSCoherenceInner_weightedLift_iter_two_mul_nonneg_of_rationalDetailedBalanced`,
     `fullKMSCoherenceNormSq_weightedLift_iter_eq_fullKMSCoherenceInner_two_mul_of_rationalDetailedBalanced`,
     `stationaryVariance_realDiag_weightedLift_iter_eq_fullKMSCoherenceInner_two_mul_of_rationalDetailedBalanced`,
     `fullKMSCoherenceInner_weightedLift_iter_two_mul_le_self_of_rationalDetailedBalanced`, and
     `fullKMSCoherenceInner_weightedLift_iter_two_mul_anti_of_rationalDetailedBalanced`.
3. **Rational-Cast Total Centered Quantum Lyapunov Energy & Multi-Step Geometric Contraction**:
   - Proves `totalCenteredQuantumEnergy_of_rationalCast`,
     `totalCenteredQuantumEnergy_weightedLift_iter_of_rationalCast_eq_stationaryVariance`,
     `totalCenteredQuantumEnergy_weightedLift_iter_of_refreshRationalCast_le`, and
     `totalCenteredQuantumEnergy_weightedLift_iter_of_lazyRefreshRationalCast_le`.
4. **Compiled Step-Kraus & Cesàro Full-Operator Quantum KMS–Coherence Bridges**:
   - Proves `offDiagPart_compiled_cesaro_idealStepKraus`,
     `compiled_cesaro_idealStepKraus_fullKMSCoherenceInner_eq`,
     `compiled_cesaro_idealStepKraus_totalCenteredQuantumEnergy_eq`,
     `compiled_cesaro_fullKMSCoherenceInner_approx_of_offDiagPart_right`, and
     `compiled_cesaro_fullKMSCoherenceInner_precision_budget_of_offDiagPart_right`.
5. **Master Synthesis & Canonical `Fin 3` Specialization**:
   - Proves `sharedRationalFullQuantumKMSAndTotalEnergy_master_synthesis` and its concrete `Fin 3`
     instantiation `sharedRationalRefreshSwap3_fullQuantumKMS_synthesis`.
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
open QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
open QuantumAlgorithmResearch.CouplingCPCharacterization.RationalLDL
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator Kronecker ComplexOrder

/-! ## Section 1: Rational-Cast Full-Operator Quantum KMS–Coherence Inner Product, Rational Amplitude Reversibility & Off-Diagonal Annihilation -/

/-- Expression of `fullKMSCoherenceInner π_prob A B` via a rational stationary distribution
`π_q : Fin n → ℚ` casting to `π_prob`. -/
theorem fullKMSCoherenceInner_of_rationalCast {n : ℕ}
    (π_prob : Fin n → ℝ) (π_q : Fin n → ℚ)
    (hπ : ∀ x : Fin n, (π_q x : ℝ) = π_prob x)
    (A B : Matrix (Fin n) (Fin n) ℂ) :
    fullKMSCoherenceInner π_prob A B =
      (∑ x : Fin n, (π_q x : ℝ) * realDiag π_prob A x * realDiag π_prob B x) +
        offDiagFrobInner A B := by
  unfold fullKMSCoherenceInner kmsDiagInner
  rw [stationaryInner_of_rationalCast π_prob π_q hπ (realDiag π_prob A) (realDiag π_prob B)]

/-- Expression of `fullKMSCoherenceNormSq π_prob A` via a rational stationary distribution
`π_q : Fin n → ℚ` casting to `π_prob`. -/
theorem fullKMSCoherenceNormSq_of_rationalCast {n : ℕ}
    (π_prob : Fin n → ℝ) (π_q : Fin n → ℚ)
    (hπ : ∀ x : Fin n, (π_q x : ℝ) = π_prob x)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    fullKMSCoherenceNormSq π_prob A =
      (∑ x : Fin n, (π_q x : ℝ) * realDiag π_prob A x * realDiag π_prob A x) +
        frobNormSq (offDiagPart A) := by
  rw [fullKMSCoherenceNormSq_eq]
  unfold kmsDiagInner
  rw [stationaryInner_of_rationalCast π_prob π_q hπ (realDiag π_prob A) (realDiag π_prob A)]

/-- Whenever `offDiagPart A = 0`, `fullKMSCoherenceInner π_prob A B` reduces to
`kmsDiagInner π_prob A B` for every operator `B`. -/
theorem fullKMSCoherenceInner_eq_kmsDiagInner_of_offDiagPart_left {n : ℕ}
    (π_prob : Fin n → ℝ) {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : offDiagPart A = 0) (B : Matrix (Fin n) (Fin n) ℂ) :
    fullKMSCoherenceInner π_prob A B = kmsDiagInner π_prob A B := by
  unfold fullKMSCoherenceInner offDiagFrobInner
  rw [hA]
  simp

/-- Whenever `offDiagPart B = 0`, `fullKMSCoherenceInner π_prob A B` reduces to
`kmsDiagInner π_prob A B` for every operator `A`. -/
theorem fullKMSCoherenceInner_eq_kmsDiagInner_of_offDiagPart_right {n : ℕ}
    (π_prob : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℂ)
    {B : Matrix (Fin n) (Fin n) ℂ} (hB : offDiagPart B = 0) :
    fullKMSCoherenceInner π_prob A B = kmsDiagInner π_prob A B := by
  rw [fullKMSCoherenceInner_comm,
    fullKMSCoherenceInner_eq_kmsDiagInner_of_offDiagPart_left π_prob hB A,
    kmsDiagInner_comm]

/-- Rational two-copy product detailed balance (amplitude reversibility) of a rational coupling
table `C : Fin n → Fin n → Fin n → Fin n → ℚ` with respect to `π_q : Fin n → ℚ`. -/
def IsRationalAmplitudeReversible {n : ℕ}
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (π_q : Fin n → ℚ) : Prop :=
  ∀ a b x y : Fin n,
    (π_q x * π_q y) * C a b x y = (π_q a * π_q b) * C x y a b

/-- Rational amplitude reversibility of `(C, π_q)` implies real `S.AmplitudeReversible π_prob`
whenever `C` casts to `S.coupling` and `π_q` casts to `π_prob`. -/
theorem amplitudeReversible_of_isRationalAmplitudeReversible {n : ℕ}
    (S : CouplingSource (Fin n)) (π_prob : Fin n → ℝ)
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (π_q : Fin n → ℚ)
    (hC : ∀ a b x y : Fin n, (C a b x y : ℝ) = S.coupling a b x y)
    (hπ : ∀ x : Fin n, (π_q x : ℝ) = π_prob x)
    (hAR_q : IsRationalAmplitudeReversible C π_q) :
    S.AmplitudeReversible π_prob := by
  intro a b x y
  rw [← hπ x, ← hπ y, ← hπ a, ← hπ b, ← hC a b x y, ← hC x y a b]
  exact_mod_cast hAR_q a b x y

/-- `identityRationalCoupling` satisfies `IsRationalAmplitudeReversible` for every `π_q`. -/
theorem isRationalAmplitudeReversible_identityRationalCoupling {n : ℕ}
    (π_q : Fin n → ℚ) :
    IsRationalAmplitudeReversible (identityRationalCoupling (n := n)) π_q := by
  intro a b x y
  dsimp [identityRationalCoupling]
  by_cases h : a = x ∧ b = y
  · rcases h with ⟨rfl, rfl⟩
    simp
  · have h' : ¬(x = a ∧ y = b) := by
      rintro ⟨rfl, rfl⟩
      exact h ⟨rfl, rfl⟩
    simp [h, h']

/-- `swapRationalCoupling3` satisfies `IsRationalAmplitudeReversible` with respect to
`uniformRationalProb3`. -/
theorem isRationalAmplitudeReversible_swapRationalCoupling3 :
    IsRationalAmplitudeReversible swapRationalCoupling3 uniformRationalProb3 := by
  intro a b x y
  dsimp [swapRationalCoupling3, uniformRationalProb3]
  have hiff : (a + x = b + y) ↔ (x + a = y + b) := by
    rw [add_comm a x, add_comm b y]
  simp only [hiff]

/-- `twoWayRationalCoupling C₀ C₁ α_q` preserves `IsRationalAmplitudeReversible`. -/
theorem isRationalAmplitudeReversible_twoWayRationalCoupling {n : ℕ}
    {C₀ C₁ : Fin n → Fin n → Fin n → Fin n → ℚ} {π_q : Fin n → ℚ} (α_q : ℚ)
    (h₀ : IsRationalAmplitudeReversible C₀ π_q)
    (h₁ : IsRationalAmplitudeReversible C₁ π_q) :
    IsRationalAmplitudeReversible (twoWayRationalCoupling C₀ C₁ α_q) π_q := by
  intro a b x y
  dsimp [twoWayRationalCoupling]
  have h0 := h₀ a b x y
  have h1 := h₁ a b x y
  linear_combination (1 - α_q) * h0 + α_q * h1

/-- `lazyRationalCoupling C α_q` preserves `IsRationalAmplitudeReversible`. -/
theorem isRationalAmplitudeReversible_lazyRationalCoupling {n : ℕ}
    {C : Fin n → Fin n → Fin n → Fin n → ℚ} {π_q : Fin n → ℚ} (α_q : ℚ)
    (hC : IsRationalAmplitudeReversible C π_q) :
    IsRationalAmplitudeReversible (lazyRationalCoupling C α_q) π_q :=
  isRationalAmplitudeReversible_twoWayRationalCoupling α_q
    (isRationalAmplitudeReversible_identityRationalCoupling π_q) hC

/-- Self-adjointness of `weightedLift S π` on `offDiagPart` with respect to `offDiagFrobInner`
derived directly from `IsRationalAmplitudeReversible C π_q`. -/
theorem offDiagFrobInner_weightedLift_selfAdjoint_of_rationalCast {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (π_q : Fin n → ℚ)
    (hC : ∀ a b x y : Fin n, (C a b x y : ℝ) = S.coupling a b x y)
    (hπ : ∀ x : Fin n, (π_q x : ℝ) = π.prob x)
    (hAR_q : IsRationalAmplitudeReversible C π_q)
    (A B : Matrix (Fin n) (Fin n) ℂ) :
    offDiagFrobInner (weightedLift S π (offDiagPart A)) B =
      offDiagFrobInner A (weightedLift S π (offDiagPart B)) :=
  offDiagFrobInner_weightedLift_selfAdjoint S π
    (amplitudeReversible_of_isRationalAmplitudeReversible S π.prob C π_q hC hπ hAR_q) A B

/-- Self-adjointness of `(weightedLift S π)^[t]` on `offDiagPart` with respect to `offDiagFrobInner`
derived directly from `IsRationalAmplitudeReversible C π_q`. -/
theorem offDiagFrobInner_weightedLift_iter_selfAdjoint_of_rationalCast {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (π_q : Fin n → ℚ)
    (hC : ∀ a b x y : Fin n, (C a b x y : ℝ) = S.coupling a b x y)
    (hπ : ∀ x : Fin n, (π_q x : ℝ) = π.prob x)
    (hAR_q : IsRationalAmplitudeReversible C π_q)
    (t : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ) :
    offDiagFrobInner (((weightedLift S π)^[t]) (offDiagPart A)) B =
      offDiagFrobInner A (((weightedLift S π)^[t]) (offDiagPart B)) :=
  offDiagFrobInner_weightedLift_iter_selfAdjoint S π
    (amplitudeReversible_of_isRationalAmplitudeReversible S π.prob C π_q hC hπ hAR_q) t A B

/-- Self-adjointness of `cesaroLift S π t` on `offDiagPart` with respect to `offDiagFrobInner`
derived directly from `IsRationalAmplitudeReversible C π_q`. -/
theorem offDiagFrobInner_cesaroLift_selfAdjoint_of_rationalCast {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (π_q : Fin n → ℚ)
    (hC : ∀ a b x y : Fin n, (C a b x y : ℝ) = S.coupling a b x y)
    (hπ : ∀ x : Fin n, (π_q x : ℝ) = π.prob x)
    (hAR_q : IsRationalAmplitudeReversible C π_q)
    (t : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ) :
    offDiagFrobInner (cesaroLift S π t (offDiagPart A)) B =
      offDiagFrobInner A (cesaroLift S π t (offDiagPart B)) :=
  offDiagFrobInner_cesaroLift_selfAdjoint S π
    (amplitudeReversible_of_isRationalAmplitudeReversible S π.prob C π_q hC hπ hAR_q) t A B

/-- Even-power positivity `0 ≤ offDiagFrobInner (((weightedLift S π)^[2 * t]) (offDiagPart A)) A`
derived directly from `IsRationalAmplitudeReversible C π_q`. -/
theorem offDiagFrobInner_weightedLift_iter_two_mul_nonneg_of_rationalCast {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (π_q : Fin n → ℚ)
    (hC : ∀ a b x y : Fin n, (C a b x y : ℝ) = S.coupling a b x y)
    (hπ : ∀ x : Fin n, (π_q x : ℝ) = π.prob x)
    (hAR_q : IsRationalAmplitudeReversible C π_q)
    (t : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    0 ≤ offDiagFrobInner (((weightedLift S π)^[2 * t]) (offDiagPart A)) A :=
  offDiagFrobInner_weightedLift_iter_two_mul_nonneg S π
    (amplitudeReversible_of_isRationalAmplitudeReversible S π.prob C π_q hC hπ hAR_q) t A

/-- One-step off-diagonal coherence annihilation for any coupling `S_coal` whose coupling casts
`coalescingRationalCoupling π_q`. -/
theorem offDiagPart_weightedLift_of_rationalCast {n : ℕ}
    (S_coal : CouplingSource (Fin n)) (π_coal : StationaryLaw S_coal)
    (π_q : Fin n → ℚ)
    (hπ : ∀ x : Fin n, (π_q x : ℝ) = π_coal.prob x)
    (hC_coal : ∀ a b x y : Fin n,
      (coalescingRationalCoupling π_q a b x y : ℝ) = S_coal.coupling a b x y)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    weightedLift S_coal π_coal (offDiagPart A) = 0 ∧
    offDiagPart (decoupledLift S_coal π_coal A) = 0 := by
  have h1 : weightedLift S_coal π_coal (offDiagPart A) = 0 := by
    rw [stationaryProjector_of_coalescingRationalCast S_coal π_coal π_q hπ hC_coal (offDiagPart A),
      stationaryProjector_offDiagPart]
  exact ⟨h1, by rw [offDiagPart_decoupledLift, h1]⟩

/-- Multi-step (`1 ≤ t`) off-diagonal coherence annihilation for any coupling `S_coal` whose
coupling casts `coalescingRationalCoupling π_q`. -/
theorem offDiagPart_weightedLift_iter_of_rationalCast {n : ℕ}
    (S_coal : CouplingSource (Fin n)) (π_coal : StationaryLaw S_coal)
    (π_q : Fin n → ℚ)
    (hπ : ∀ x : Fin n, (π_q x : ℝ) = π_coal.prob x)
    (hC_coal : ∀ a b x y : Fin n,
      (coalescingRationalCoupling π_q a b x y : ℝ) = S_coal.coupling a b x y)
    {t : ℕ} (ht : 1 ≤ t) (A : Matrix (Fin n) (Fin n) ℂ) :
    ((weightedLift S_coal π_coal)^[t]) (offDiagPart A) = 0 ∧
    offDiagPart (((decoupledLift S_coal π_coal)^[t]) A) = 0 := by
  cases t with
  | zero => omega
  | succ m =>
    have h1 : ((weightedLift S_coal π_coal)^[m + 1]) (offDiagPart A) = 0 := by
      rw [Function.iterate_succ_apply', ← offDiagPart_weightedLift_iter_offDiagPart]
      exact (offDiagPart_weightedLift_of_rationalCast S_coal π_coal π_q hπ hC_coal _).1
    exact ⟨h1, by rw [offDiagPart_decoupledLift_iter, h1]⟩

/-- For any coupling `S_coal` whose coupling casts `coalescingRationalCoupling π_q`,
`fullKMSCoherenceInner` on `decoupledLift S_coal π_coal A` reduces to `kmsDiagInner` on
`weightedLift S_coal π_coal A`. -/
theorem fullKMSCoherenceInner_weightedLift_eq_kmsDiagInner_of_rationalCast {n : ℕ}
    (S_coal : CouplingSource (Fin n)) (π_coal : StationaryLaw S_coal)
    (π_q : Fin n → ℚ)
    (hπ : ∀ x : Fin n, (π_q x : ℝ) = π_coal.prob x)
    (hC_coal : ∀ a b x y : Fin n,
      (coalescingRationalCoupling π_q a b x y : ℝ) = S_coal.coupling a b x y)
    (A B : Matrix (Fin n) (Fin n) ℂ) :
    fullKMSCoherenceInner π_coal.prob (decoupledLift S_coal π_coal A) B =
      kmsDiagInner π_coal.prob (weightedLift S_coal π_coal A) B := by
  rw [fullKMSCoherenceInner_eq_kmsDiagInner_of_offDiagPart_left π_coal.prob
    (offDiagPart_weightedLift_of_rationalCast S_coal π_coal π_q hπ hC_coal A).2 B]
  unfold kmsDiagInner
  rw [realDiag_decoupledLift]

/-- For `1 ≤ t` and any coupling `S_coal` whose coupling casts `coalescingRationalCoupling π_q`,
`fullKMSCoherenceInner` on `((decoupledLift S_coal π_coal)^[t]) A` reduces to `kmsDiagInner` on
`((weightedLift S_coal π_coal)^[t]) A`. -/
theorem fullKMSCoherenceInner_weightedLift_iter_eq_kmsDiagInner_of_rationalCast {n : ℕ}
    (S_coal : CouplingSource (Fin n)) (π_coal : StationaryLaw S_coal)
    (π_q : Fin n → ℚ)
    (hπ : ∀ x : Fin n, (π_q x : ℝ) = π_coal.prob x)
    (hC_coal : ∀ a b x y : Fin n,
      (coalescingRationalCoupling π_q a b x y : ℝ) = S_coal.coupling a b x y)
    {t : ℕ} (ht : 1 ≤ t) (A B : Matrix (Fin n) (Fin n) ℂ) :
    fullKMSCoherenceInner π_coal.prob (((decoupledLift S_coal π_coal)^[t]) A) B =
      kmsDiagInner π_coal.prob (((weightedLift S_coal π_coal)^[t]) A) B := by
  rw [fullKMSCoherenceInner_eq_kmsDiagInner_of_offDiagPart_left π_coal.prob
    (offDiagPart_weightedLift_iter_of_rationalCast S_coal π_coal π_q hπ hC_coal ht A).2 B]
  unfold kmsDiagInner
  rw [realDiag_decoupledLift_iter]

/-! ## Section 2: Rational-Cast Reversible Full-Operator KMS–Coherence Self-Adjointness & Even-Power Positivity -/

/-- Full-operator self-adjointness of `decoupledLift S π` with respect to `fullKMSCoherenceInner`
derived directly from `IsRationalDetailedBalanced P π_q` and `IsRationalAmplitudeReversible C π_q`. -/
theorem fullKMSCoherenceInner_weightedLift_selfAdjoint_of_rationalDetailedBalanced {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ)
    (π_q : Fin n → ℚ)
    (hC : ∀ a b x y : Fin n, (C a b x y : ℝ) = S.coupling a b x y)
    (hP : ∀ a x : Fin n, (P a x : ℝ) = S.kernel a x)
    (hπ : ∀ x : Fin n, (π_q x : ℝ) = π.prob x)
    (hDB_q : IsRationalDetailedBalanced P π_q)
    (hAR_q : IsRationalAmplitudeReversible C π_q)
    (A B : Matrix (Fin n) (Fin n) ℂ) :
    fullKMSCoherenceInner π.prob (decoupledLift S π A) B =
      fullKMSCoherenceInner π.prob A (decoupledLift S π B) :=
  fullKMSCoherenceInner_weightedLift_selfAdjoint S π
    (detailedBalanced_of_isRationalDetailedBalanced S π.prob P π_q hP hπ hDB_q)
    (amplitudeReversible_of_isRationalAmplitudeReversible S π.prob C π_q hC hπ hAR_q) A B

/-- Full-operator $t$-step self-adjointness of `(decoupledLift S π)^[t]` with respect to
`fullKMSCoherenceInner` derived directly from `IsRationalDetailedBalanced P π_q` and
`IsRationalAmplitudeReversible C π_q`. -/
theorem fullKMSCoherenceInner_weightedLift_iter_selfAdjoint_of_rationalDetailedBalanced {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ)
    (π_q : Fin n → ℚ)
    (hC : ∀ a b x y : Fin n, (C a b x y : ℝ) = S.coupling a b x y)
    (hP : ∀ a x : Fin n, (P a x : ℝ) = S.kernel a x)
    (hπ : ∀ x : Fin n, (π_q x : ℝ) = π.prob x)
    (hDB_q : IsRationalDetailedBalanced P π_q)
    (hAR_q : IsRationalAmplitudeReversible C π_q)
    (t : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ) :
    fullKMSCoherenceInner π.prob (((decoupledLift S π)^[t]) A) B =
      fullKMSCoherenceInner π.prob A (((decoupledLift S π)^[t]) B) :=
  fullKMSCoherenceInner_weightedLift_iter_selfAdjoint S π
    (detailedBalanced_of_isRationalDetailedBalanced S π.prob P π_q hP hπ hDB_q)
    (amplitudeReversible_of_isRationalAmplitudeReversible S π.prob C π_q hC hπ hAR_q) t A B

/-- Full-operator self-adjointness of `decoupledCesaroLift S π t` with respect to
`fullKMSCoherenceInner` derived directly from `IsRationalDetailedBalanced P π_q` and
`IsRationalAmplitudeReversible C π_q`. -/
theorem fullKMSCoherenceInner_cesaroLift_selfAdjoint_of_rationalDetailedBalanced {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ)
    (π_q : Fin n → ℚ)
    (hC : ∀ a b x y : Fin n, (C a b x y : ℝ) = S.coupling a b x y)
    (hP : ∀ a x : Fin n, (P a x : ℝ) = S.kernel a x)
    (hπ : ∀ x : Fin n, (π_q x : ℝ) = π.prob x)
    (hDB_q : IsRationalDetailedBalanced P π_q)
    (hAR_q : IsRationalAmplitudeReversible C π_q)
    (t : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ) :
    fullKMSCoherenceInner π.prob (decoupledCesaroLift S π t A) B =
      fullKMSCoherenceInner π.prob A (decoupledCesaroLift S π t B) :=
  fullKMSCoherenceInner_cesaroLift_selfAdjoint S π
    (detailedBalanced_of_isRationalDetailedBalanced S π.prob P π_q hP hπ hDB_q)
    (amplitudeReversible_of_isRationalAmplitudeReversible S π.prob C π_q hC hπ hAR_q) t A B

/-- Full-operator even-power positivity `0 ≤ fullKMSCoherenceInner π.prob (((decoupledLift S π)^[2 * t]) A) A`
derived directly from `IsRationalDetailedBalanced P π_q` and `IsRationalAmplitudeReversible C π_q`. -/
theorem fullKMSCoherenceInner_weightedLift_iter_two_mul_nonneg_of_rationalDetailedBalanced {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ)
    (π_q : Fin n → ℚ)
    (hC : ∀ a b x y : Fin n, (C a b x y : ℝ) = S.coupling a b x y)
    (hP : ∀ a x : Fin n, (P a x : ℝ) = S.kernel a x)
    (hπ : ∀ x : Fin n, (π_q x : ℝ) = π.prob x)
    (hDB_q : IsRationalDetailedBalanced P π_q)
    (hAR_q : IsRationalAmplitudeReversible C π_q)
    (t : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    0 ≤ fullKMSCoherenceInner π.prob (((decoupledLift S π)^[2 * t]) A) A :=
  fullKMSCoherenceInner_weightedLift_iter_two_mul_nonneg S π
    (detailedBalanced_of_isRationalDetailedBalanced S π.prob P π_q hP hπ hDB_q)
    (amplitudeReversible_of_isRationalAmplitudeReversible S π.prob C π_q hC hπ hAR_q) t A

/-- Exact $2t$-step inner-product representation of `fullKMSCoherenceNormSq π.prob (((decoupledLift S π)^[t]) A)`
under `IsRationalDetailedBalanced P π_q` and `IsRationalAmplitudeReversible C π_q`. -/
theorem fullKMSCoherenceNormSq_weightedLift_iter_eq_fullKMSCoherenceInner_two_mul_of_rationalDetailedBalanced {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ)
    (π_q : Fin n → ℚ)
    (hC : ∀ a b x y : Fin n, (C a b x y : ℝ) = S.coupling a b x y)
    (hP : ∀ a x : Fin n, (P a x : ℝ) = S.kernel a x)
    (hπ : ∀ x : Fin n, (π_q x : ℝ) = π.prob x)
    (hDB_q : IsRationalDetailedBalanced P π_q)
    (hAR_q : IsRationalAmplitudeReversible C π_q)
    (t : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    fullKMSCoherenceNormSq π.prob (((decoupledLift S π)^[t]) A) =
      fullKMSCoherenceInner π.prob A (((decoupledLift S π)^[2 * t]) A) := by
  unfold fullKMSCoherenceNormSq
  rw [fullKMSCoherenceInner_weightedLift_iter_selfAdjoint_of_rationalDetailedBalanced
    S π C P π_q hC hP hπ hDB_q hAR_q t A (((decoupledLift S π)^[t]) A),
    ← Function.iterate_add_apply, ← two_mul]

/-- Exact $2t$-step `fullKMSCoherenceInner` representation of
`stationaryVariance π.prob (realDiag π.prob (((weightedLift S π)^[t]) A))` when `offDiagPart A = 0`
under `IsRationalDetailedBalanced P π_q`. -/
theorem stationaryVariance_realDiag_weightedLift_iter_eq_fullKMSCoherenceInner_two_mul_of_rationalDetailedBalanced {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (P : Fin n → Fin n → ℚ) (π_q : Fin n → ℚ)
    (hP : ∀ a x : Fin n, (P a x : ℝ) = S.kernel a x)
    (hπ : ∀ x : Fin n, (π_q x : ℝ) = π.prob x)
    (hDB_q : IsRationalDetailedBalanced P π_q)
    (t : ℕ) {A : Matrix (Fin n) (Fin n) ℂ} (hA : offDiagPart A = 0) :
    stationaryVariance π.prob (realDiag π.prob (((weightedLift S π)^[t]) A)) =
      fullKMSCoherenceInner π.prob A (((decoupledLift S π)^[2 * t]) A) -
        (stationaryExpectation π.prob (realDiag π.prob A)) ^ 2 := by
  rw [fullKMSCoherenceInner_eq_kmsDiagInner_of_offDiagPart_left π.prob hA]
  unfold kmsDiagInner
  rw [realDiag_decoupledLift_iter]
  exact stationaryVariance_realDiag_weightedLift_iter_eq_kmsDiagInner_two_mul_of_rationalDetailedBalanced
    S π P π_q hP hπ hDB_q t A

/-- Full-operator even-power upper bound
`fullKMSCoherenceInner π.prob A (((decoupledLift S π)^[2 * t]) A) ≤ fullKMSCoherenceInner π.prob A A`
under `IsRationalDetailedBalanced P π_q`, `IsRationalAmplitudeReversible C π_q`, and non-expansion
of `frobNormSq (offDiagPart A)`. -/
theorem fullKMSCoherenceInner_weightedLift_iter_two_mul_le_self_of_rationalDetailedBalanced {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ)
    (π_q : Fin n → ℚ)
    (hC : ∀ a b x y : Fin n, (C a b x y : ℝ) = S.coupling a b x y)
    (hP : ∀ a x : Fin n, (P a x : ℝ) = S.kernel a x)
    (hπ : ∀ x : Fin n, (π_q x : ℝ) = π.prob x)
    (hDB_q : IsRationalDetailedBalanced P π_q)
    (hAR_q : IsRationalAmplitudeReversible C π_q)
    (t : ℕ) (A : Matrix (Fin n) (Fin n) ℂ)
    (hfrob : frobNormSq (((weightedLift S π)^[t]) (offDiagPart A)) ≤ frobNormSq (offDiagPart A)) :
    fullKMSCoherenceInner π.prob A (((decoupledLift S π)^[2 * t]) A) ≤
      fullKMSCoherenceInner π.prob A A := by
  rw [← fullKMSCoherenceNormSq_weightedLift_iter_eq_fullKMSCoherenceInner_two_mul_of_rationalDetailedBalanced
    S π C P π_q hC hP hπ hDB_q hAR_q t A]
  change fullKMSCoherenceNormSq π.prob (((decoupledLift S π)^[t]) A) ≤ fullKMSCoherenceNormSq π.prob A
  rw [fullKMSCoherenceNormSq_eq, fullKMSCoherenceNormSq_eq, offDiagPart_decoupledLift_iter]
  have hdiag :
      kmsDiagInner π.prob (((decoupledLift S π)^[t]) A) (((decoupledLift S π)^[t]) A) ≤
        kmsDiagInner π.prob A A := by
    have h1 :
        kmsDiagInner π.prob (((decoupledLift S π)^[t]) A) (((decoupledLift S π)^[t]) A) =
          kmsDiagInner π.prob A (((weightedLift S π)^[2 * t]) A) := by
      have hdec :
          kmsDiagInner π.prob (((decoupledLift S π)^[t]) A) (((decoupledLift S π)^[t]) A) =
            kmsDiagInner π.prob (((weightedLift S π)^[t]) A) (((weightedLift S π)^[t]) A) := by
        unfold kmsDiagInner
        rw [realDiag_decoupledLift_iter]
      rw [hdec,
        ← kmsDiagInner_weightedLift_iter_selfAdjoint_of_rationalDetailedBalanced
          S π P π_q hP hπ hDB_q t A (((weightedLift S π)^[t]) A),
        ← Function.iterate_add_apply, ← two_mul]
    rw [h1]
    exact kmsDiagInner_weightedLift_iter_two_mul_le_self_of_rationalDetailedBalanced
      S π P π_q hP hπ hDB_q t A
  linarith

/-- Full-operator even-power antitonicity
`fullKMSCoherenceInner π.prob A (((decoupledLift S π)^[2 * t]) A) ≤ fullKMSCoherenceInner π.prob A (((decoupledLift S π)^[2 * s]) A)`
(`s ≤ t`) under `IsRationalDetailedBalanced P π_q`, `IsRationalAmplitudeReversible C π_q`, and
off-diagonal Frobenius non-expansion from step `s` to step `t`. -/
theorem fullKMSCoherenceInner_weightedLift_iter_two_mul_anti_of_rationalDetailedBalanced {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ)
    (π_q : Fin n → ℚ)
    (hC : ∀ a b x y : Fin n, (C a b x y : ℝ) = S.coupling a b x y)
    (hP : ∀ a x : Fin n, (P a x : ℝ) = S.kernel a x)
    (hπ : ∀ x : Fin n, (π_q x : ℝ) = π.prob x)
    (hDB_q : IsRationalDetailedBalanced P π_q)
    (hAR_q : IsRationalAmplitudeReversible C π_q)
    {s t : ℕ} (hst : s ≤ t) (A : Matrix (Fin n) (Fin n) ℂ)
    (hfrob : frobNormSq (((weightedLift S π)^[t]) (offDiagPart A)) ≤
      frobNormSq (((weightedLift S π)^[s]) (offDiagPart A))) :
    fullKMSCoherenceInner π.prob A (((decoupledLift S π)^[2 * t]) A) ≤
      fullKMSCoherenceInner π.prob A (((decoupledLift S π)^[2 * s]) A) := by
  rw [← fullKMSCoherenceNormSq_weightedLift_iter_eq_fullKMSCoherenceInner_two_mul_of_rationalDetailedBalanced
      S π C P π_q hC hP hπ hDB_q hAR_q t A,
    ← fullKMSCoherenceNormSq_weightedLift_iter_eq_fullKMSCoherenceInner_two_mul_of_rationalDetailedBalanced
      S π C P π_q hC hP hπ hDB_q hAR_q s A,
    fullKMSCoherenceNormSq_eq, fullKMSCoherenceNormSq_eq,
    offDiagPart_decoupledLift_iter, offDiagPart_decoupledLift_iter]
  have h1 (m : ℕ) :
      kmsDiagInner π.prob (((decoupledLift S π)^[m]) A) (((decoupledLift S π)^[m]) A) =
        kmsDiagInner π.prob A (((weightedLift S π)^[2 * m]) A) := by
    have hdec :
        kmsDiagInner π.prob (((decoupledLift S π)^[m]) A) (((decoupledLift S π)^[m]) A) =
          kmsDiagInner π.prob (((weightedLift S π)^[m]) A) (((weightedLift S π)^[m]) A) := by
      unfold kmsDiagInner
      rw [realDiag_decoupledLift_iter]
    rw [hdec,
      ← kmsDiagInner_weightedLift_iter_selfAdjoint_of_rationalDetailedBalanced
        S π P π_q hP hπ hDB_q m A (((weightedLift S π)^[m]) A),
      ← Function.iterate_add_apply, ← two_mul]
  rw [h1 t, h1 s]
  have hdiag := kmsDiagInner_weightedLift_iter_two_mul_anti_of_rationalDetailedBalanced
    S π P π_q hP hπ hDB_q hst A
  linarith

/-! ## Section 3: Rational-Cast Total Centered Quantum Lyapunov Energy & Multi-Step Geometric Contraction -/

/-- Expression of `totalCenteredQuantumEnergy` for a rational stationary distribution
`π_q : Fin n → ℚ` casting to `π_prob`. -/
theorem totalCenteredQuantumEnergy_of_rationalCast {n : ℕ}
    (π_prob : Fin n → ℝ) (π_q : Fin n → ℚ)
    (hπ : ∀ x : Fin n, (π_q x : ℝ) = π_prob x)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    totalCenteredQuantumEnergy (fun x => (π_q x : ℝ)) A =
      stationaryVariance π_prob (realDiag π_prob A) + frobNormSq (offDiagPart A) := by
  have hprob : (fun x => (π_q x : ℝ)) = π_prob := by
    ext x
    exact hπ x
  rw [hprob]
  rfl

/-- For `1 ≤ t` and any coupling `S_coal` whose coupling casts `coalescingRationalCoupling π_q`,
`totalCenteredQuantumEnergy` along `((decoupledLift S_coal π_coal)^[t]) A` equals the diagonal
stationary variance `stationaryVariance π_coal.prob (realDiag π_coal.prob (((weightedLift S_coal π_coal)^[t]) A))`. -/
theorem totalCenteredQuantumEnergy_weightedLift_iter_of_rationalCast_eq_stationaryVariance {n : ℕ}
    (S_coal : CouplingSource (Fin n)) (π_coal : StationaryLaw S_coal)
    (π_q : Fin n → ℚ)
    (hπ : ∀ x : Fin n, (π_q x : ℝ) = π_coal.prob x)
    (hC_coal : ∀ a b x y : Fin n,
      (coalescingRationalCoupling π_q a b x y : ℝ) = S_coal.coupling a b x y)
    {t : ℕ} (ht : 1 ≤ t) (A : Matrix (Fin n) (Fin n) ℂ) :
    totalCenteredQuantumEnergy π_coal.prob (((decoupledLift S_coal π_coal)^[t]) A) =
      stationaryVariance π_coal.prob
        (realDiag π_coal.prob (((weightedLift S_coal π_coal)^[t]) A)) := by
  unfold totalCenteredQuantumEnergy
  have hoff := (offDiagPart_weightedLift_iter_of_rationalCast S_coal π_coal π_q hπ hC_coal ht A).2
  have hzero : frobNormSq (0 : Matrix (Fin n) (Fin n) ℂ) = 0 := by
    unfold frobNormSq frobeniusNormSq
    simp
  rw [realDiag_decoupledLift_iter, hoff, hzero, add_zero]

/-- Multi-step `(1 - α_q) ^ (2 * t)` contraction bounds for `totalCenteredQuantumEnergy` along
`decoupledLift S_ref π_ref` for any coupling `S_ref` casting `refreshRationalCoupling C π_q α_q`. -/
theorem totalCenteredQuantumEnergy_weightedLift_iter_of_refreshRationalCast_le {n : ℕ}
    (S S_ref : CouplingSource (Fin n)) (π : StationaryLaw S) (π_ref : StationaryLaw S_ref)
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (π_q : Fin n → ℚ)
    (hC : ∀ a b x y : Fin n, (C a b x y : ℝ) = S.coupling a b x y)
    (hπ : ∀ x : Fin n, (π_q x : ℝ) = π.prob x)
    (hπ_ref : π_ref.prob = π.prob)
    (α_q : ℚ) (hα0 : 0 ≤ (α_q : ℝ)) (hα1 : (α_q : ℝ) ≤ 1)
    (hC_ref : ∀ a b x y : Fin n,
      (refreshRationalCoupling C π_q α_q a b x y : ℝ) = S_ref.coupling a b x y)
    (t : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    totalCenteredQuantumEnergy π.prob (((decoupledLift S_ref π_ref)^[t]) A) ≤
      (1 - (α_q : ℝ)) ^ (2 * t) * stationaryVariance π.prob (realDiag π.prob A) +
        (1 - (α_q : ℝ)) ^ (2 * t) * frobNormSq (((weightedLift S π)^[t]) (offDiagPart A)) ∧
    (frobNormSq (((weightedLift S π)^[t]) (offDiagPart A)) ≤ frobNormSq (offDiagPart A) →
      totalCenteredQuantumEnergy π.prob (((decoupledLift S_ref π_ref)^[t]) A) ≤
        (1 - (α_q : ℝ)) ^ (2 * t) * totalCenteredQuantumEnergy π.prob A) := by
  have hcoupl :
      S_ref.coupling = (refreshSource S π (α_q : ℝ) hα0 hα1).coupling := by
    ext a b x y
    rw [← hC_ref a b x y, refreshRationalCoupling_cast S π C hC π_q hπ α_q hα0 hα1 a b x y]
  have hprob : (refreshLaw S π (α_q : ℝ) hα0 hα1).prob = π.prob := rfl
  have hwl :
      weightedLift S_ref π_ref =
        weightedLift (refreshSource S π (α_q : ℝ) hα0 hα1)
          (refreshLaw S π (α_q : ℝ) hα0 hα1) := by
    funext B
    ext x y
    simp only [weightedLift, sourceAmplitude, hπ_ref, hprob, hcoupl]
  have hdec :
      decoupledLift S_ref π_ref =
        decoupledLift (refreshSource S π (α_q : ℝ) hα0 hα1)
          (refreshLaw S π (α_q : ℝ) hα0 hα1) := by
    funext B
    simp only [decoupledLift, hwl]
  rw [hdec]
  exact ⟨totalCenteredQuantumEnergy_weightedLift_iter_RefreshSource_le
      S π (α_q : ℝ) hα0 hα1 t A,
    totalCenteredQuantumEnergy_weightedLift_iter_RefreshSource_geometric_contraction
      S π (α_q : ℝ) hα0 hα1 t A⟩

/-- Multi-step `(1 - α_ref_q) ^ (2 * t)` contraction bounds for `totalCenteredQuantumEnergy` along
`decoupledLift S_lr π_lr` for any coupling `S_lr` casting
`lazyRefreshRationalCoupling C π_q α_lazy_q α_ref_q`. -/
theorem totalCenteredQuantumEnergy_weightedLift_iter_of_lazyRefreshRationalCast_le {n : ℕ}
    (S S_lr : CouplingSource (Fin n)) (π : StationaryLaw S) (π_lr : StationaryLaw S_lr)
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (π_q : Fin n → ℚ)
    (hC : ∀ a b x y : Fin n, (C a b x y : ℝ) = S.coupling a b x y)
    (hπ : ∀ x : Fin n, (π_q x : ℝ) = π.prob x)
    (hπ_lr : π_lr.prob = π.prob)
    (α_lazy_q α_ref_q : ℚ)
    (hl0 : 0 ≤ (α_lazy_q : ℝ)) (hl1 : (α_lazy_q : ℝ) ≤ 1)
    (hr0 : 0 ≤ (α_ref_q : ℝ)) (hr1 : (α_ref_q : ℝ) ≤ 1)
    (hC_lr : ∀ a b x y : Fin n,
      (lazyRefreshRationalCoupling C π_q α_lazy_q α_ref_q a b x y : ℝ) = S_lr.coupling a b x y)
    (t : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    let S_lazy := lazySource S (1 - (α_lazy_q : ℝ)) (sub_nonneg.mpr hl1) (sub_le_self 1 hl0)
    let π_lazy := lazyLaw S (1 - (α_lazy_q : ℝ)) (sub_nonneg.mpr hl1) (sub_le_self 1 hl0) π
    totalCenteredQuantumEnergy π.prob (((decoupledLift S_lr π_lr)^[t]) A) ≤
      (1 - (α_ref_q : ℝ)) ^ (2 * t) * stationaryVariance π.prob (realDiag π.prob A) +
        (1 - (α_ref_q : ℝ)) ^ (2 * t) *
          frobNormSq (((weightedLift S_lazy π_lazy)^[t]) (offDiagPart A)) ∧
    (frobNormSq (((weightedLift S_lazy π_lazy)^[t]) (offDiagPart A)) ≤ frobNormSq (offDiagPart A) →
      totalCenteredQuantumEnergy π.prob (((decoupledLift S_lr π_lr)^[t]) A) ≤
        (1 - (α_ref_q : ℝ)) ^ (2 * t) * totalCenteredQuantumEnergy π.prob A) := by
  dsimp only
  have hC_lazy :
      ∀ a b x y : Fin n,
        (lazyRationalCoupling C (1 - α_lazy_q) a b x y : ℝ) =
          (lazySource S (1 - (α_lazy_q : ℝ)) (sub_nonneg.mpr hl1) (sub_le_self 1 hl0)).coupling a b x y := by
    intro a b x y
    have hcast : ((1 - α_lazy_q : ℚ) : ℝ) = 1 - (α_lazy_q : ℝ) := by push_cast; rfl
    simpa only [hcast] using
      lazyRationalCoupling_cast S C hC (1 - α_lazy_q)
        (by rw [hcast]; exact sub_nonneg.mpr hl1)
        (by rw [hcast]; exact sub_le_self 1 hl0) a b x y
  exact totalCenteredQuantumEnergy_weightedLift_iter_of_refreshRationalCast_le
    (lazySource S (1 - (α_lazy_q : ℝ)) (sub_nonneg.mpr hl1) (sub_le_self 1 hl0))
    S_lr
    (lazyLaw S (1 - (α_lazy_q : ℝ)) (sub_nonneg.mpr hl1) (sub_le_self 1 hl0) π)
    π_lr
    (lazyRationalCoupling C (1 - α_lazy_q)) π_q
    hC_lazy hπ hπ_lr α_ref_q hr0 hr1 hC_lr t A

/-! ## Section 4: Compiled Step-Kraus & Cesàro Full-Operator Quantum KMS–Coherence Bridges -/

/-- Exact off-diagonal decoupling identities for the ideal step-Kraus Cesàro channel
`compiledCesaroChannel (idealStepKraus S π P T) t`. -/
theorem offDiagPart_compiled_cesaro_idealStepKraus {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ)
    (hC : ∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y)
    (hP : ∀ a x, (P a x : ℝ) = S.kernel a x)
    (k : ℕ) (T : RoundedTargets n) (hT : compileTargets n C P k = some T)
    (t : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    offDiagPart (diagPart (compiledCesaroChannel (idealStepKraus S π P T) t A)) = 0 ∧
    offDiagPart (compiledCesaroChannel (idealStepKraus S π P T) t (offDiagPart A)) =
      cesaroLift S π t (offDiagPart A) := by
  refine ⟨offDiagPart_diagPart _, ?_⟩
  rw [compiledCesaroChannel_idealStepKraus_eq_cesaroLift S π C P hC hP k T hT,
    offDiagPart_cesaroLift_offDiagPart]

/-- Exact `fullKMSCoherenceInner` evaluation for the ideal step-Kraus Cesàro channel
`compiledCesaroChannel (idealStepKraus S π P T) t (diagObservable π.prob g)` paired with any
diagonal operator `B` (`offDiagPart B = 0`). -/
theorem compiled_cesaro_idealStepKraus_fullKMSCoherenceInner_eq {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ)
    (hC : ∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y)
    (hP : ∀ a x, (P a x : ℝ) = S.kernel a x)
    (k : ℕ) (T : RoundedTargets n) (hT : compileTargets n C P k = some T)
    (t : ℕ) (g : Fin n → ℝ)
    {B : Matrix (Fin n) (Fin n) ℂ} (hB : offDiagPart B = 0) :
    fullKMSCoherenceInner π.prob
        (compiledCesaroChannel (idealStepKraus S π P T) t (diagObservable π.prob g)) B =
      stationaryInner π.prob (cesaroKernelAct S t g) (realDiag π.prob B) := by
  rw [fullKMSCoherenceInner_eq_kmsDiagInner_of_offDiagPart_right π.prob _ hB,
    kmsDiagInner_comm,
    compiled_cesaro_idealStepKraus_kmsDiagInner_eq S π C P hC hP k T hT t B (diagObservable π.prob g),
    realDiag_diagObservable π.positive g, stationaryInner_comm]

/-- Exact `totalCenteredQuantumEnergy` evaluation for the ideal step-Kraus Cesàro channel
`diagPart (compiledCesaroChannel (idealStepKraus S π P T) t (diagObservable π.prob g))`. -/
theorem compiled_cesaro_idealStepKraus_totalCenteredQuantumEnergy_eq {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ)
    (hC : ∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y)
    (hP : ∀ a x, (P a x : ℝ) = S.kernel a x)
    (k : ℕ) (T : RoundedTargets n) (hT : compileTargets n C P k = some T)
    (t : ℕ) (g : Fin n → ℝ) :
    totalCenteredQuantumEnergy π.prob
        (diagPart (compiledCesaroChannel (idealStepKraus S π P T) t (diagObservable π.prob g))) =
      stationaryVariance π.prob (cesaroKernelAct S t g) := by
  rw [totalCenteredQuantumEnergy_diagPart,
    compiled_cesaro_idealStepKraus_realDiag_eq S π C P hC hP k T hT t (diagObservable π.prob g),
    realDiag_diagObservable π.positive g]

/-- Quantitative `fullKMSCoherenceInner` approximation bound between
`compiledCesaroChannel K t (diagObservable π.prob g)` and the classical Cesàro inner product
`stationaryInner π.prob (cesaroKernelAct S t g) (realDiag π.prob B)` whenever `offDiagPart B = 0`. -/
theorem compiled_cesaro_fullKMSCoherenceInner_approx_of_offDiagPart_right {n r : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (K : Fin (2 ^ r) → Matrix (Fin n) (Fin n) ℂ)
    (t : ℕ) (g : Fin n → ℝ)
    {B : Matrix (Fin n) (Fin n) ℂ} (hB : offDiagPart B = 0) :
    |fullKMSCoherenceInner π.prob
        (compiledCesaroChannel K t (diagObservable π.prob g)) B -
      stationaryInner π.prob (cesaroKernelAct S t g) (realDiag π.prob B)| ≤
      ∑ x : Fin n,
        |realDiag π.prob B x| *
          ‖(compiledCesaroChannel K t (diagObservable π.prob g)) x x -
            (cesaroLift S π t (diagObservable π.prob g)) x x‖ := by
  rw [fullKMSCoherenceInner_eq_kmsDiagInner_of_offDiagPart_right π.prob _ hB]
  unfold kmsDiagInner stationaryInner
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro x _
  have hpos : 0 < π.prob x := π.positive x
  have hterm :
      π.prob x * realDiag π.prob (compiledCesaroChannel K t (diagObservable π.prob g)) x *
          realDiag π.prob B x -
        π.prob x * cesaroKernelAct S t g x * realDiag π.prob B x =
      realDiag π.prob B x *
        (π.prob x *
          (realDiag π.prob (compiledCesaroChannel K t (diagObservable π.prob g)) x -
            cesaroKernelAct S t g x)) := by ring
  rw [hterm, abs_mul, abs_mul, abs_of_pos hpos]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have hpt := compiled_cesaro_realDiag_approx S π K t (diagObservable π.prob g) x
  rw [realDiag_diagObservable π.positive g] at hpt
  have hmul := mul_le_mul_of_nonneg_left hpt (le_of_lt hpos)
  rwa [mul_div_cancel₀ _ (ne_of_gt hpos)] at hmul

/-- Logarithmic precision budget (`trajectoryCompilationPrecision t B_M K ≤ k`) for compiled
Cesàro tracking of `fullKMSCoherenceInner` against any diagonal operator `B` (`offDiagPart B = 0`):
bounds the `fullKMSCoherenceInner` error by
`(∑ x : Fin n, |realDiag π.prob B x|) * (1 / 2 : ℝ) ^ (K + 1)`. -/
theorem compiled_cesaro_fullKMSCoherenceInner_precision_budget_of_offDiagPart_right {n r : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (K_comp : Fin (2 ^ r) → Matrix (Fin n) (Fin n) ℂ)
    {t B_M K k : ℕ}
    (hk : trajectoryCompilationPrecision t B_M K ≤ k)
    (δ_t : ℝ)
    (hδ_t : δ_t ≤ (t : ℝ) * ((2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2))))
    (g : Fin n → ℝ)
    {B : Matrix (Fin n) (Fin n) ℂ} (hB : offDiagPart B = 0)
    (hstep : ∀ x : Fin n, ∀ s ∈ Finset.range (t + 1),
      ‖(((stepKrausChannel K_comp)^[s]) (diagObservable π.prob g) -
        ((weightedLift S π)^[s]) (diagObservable π.prob g)) x x‖ ≤ δ_t) :
    |fullKMSCoherenceInner π.prob
        (compiledCesaroChannel K_comp t (diagObservable π.prob g)) B -
      stationaryInner π.prob (cesaroKernelAct S t g) (realDiag π.prob B)| ≤
      (∑ x : Fin n, |realDiag π.prob B x|) * (1 / 2 : ℝ) ^ (K + 1) := by
  refine (compiled_cesaro_fullKMSCoherenceInner_approx_of_offDiagPart_right
    S π K_comp t g hB).trans ?_
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro x _
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [compiledCesaroChannel_eq_cesaroChannelMap, ← Matrix.sub_apply]
  exact (cesaroChannelMap_precision_budget S π hk
    (fun s => (stepKrausChannel K_comp)^[s]) δ_t hδ_t).1
    (diagObservable π.prob g) x x (hstep x)

/-! ## Section 5: Master Shared-Register Full Quantum KMS & Total Energy Synthesis + Canonical `Fin 3` Specialization -/

/-- Flagship Wave 23A master synthesis for `lazyRefreshSource S π (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1`
compiled on the shared physical register from `lazyRefreshRationalCoupling C π_q α_lazy_q α_ref_q`
and `lazyRefreshRationalKernel P π_q α_lazy_q α_ref_q`:
at `t := quantitativeMixingSteps N_ε B_c (K + 1)` under
`trajectoryCompilationPrecision t B_M K ≤ k`, unifies:
1. Rational and real detailed balance of `S_lr`, rational and real two-copy amplitude reversibility
   of `S_lazy`, complete positivity, and simultaneous aperiodicity + Doeblin diagonal lower bound,
2. Zero quantum queries, legality, unitarity, and explicit gate bill for `allStatesBankWord`,
3. Cumulative sector-block and effective-coupling precision `≤ (1 / 2) ^ (K + 1)` + ideal and
   physical trajectory half-trace convergence `≤ (1 / 2) ^ (K + 1)` and `≤ (1 / 2) ^ K`,
4. Full-operator `fullKMSCoherenceInner` orthogonal decomposition, `decoupledLift S_lazy π_lazy`
   self-adjointness and even-power positivity, and `(1 - α_ref_q) ^ (2 * t)` multi-step contraction
   of `totalCenteredQuantumEnergy` under `decoupledLift S_lr π_lr`,
5. Exact ideal compiled-Cesàro `offDiagPart`, `fullKMSCoherenceInner`, and
   `totalCenteredQuantumEnergy` identities,
6. Quantitative `fullKMSCoherenceInner` approximation and logarithmic precision budget
   `≤ (∑ x : Fin n, |realDiag π.prob C_op x|) * (1 / 2) ^ (K + 1)` for `compiledCesaroChannel K_comp t`. -/
theorem sharedRationalFullQuantumKMSAndTotalEnergy_master_synthesis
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
    let π_lazy := lazyLaw S (1 - (α_lazy_q : ℝ)) (sub_nonneg.mpr hl1) (sub_le_self 1 hl0) π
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
    (∀ B C_op : Operator n,
      fullKMSCoherenceInner π.prob (diagPart B) (offDiagPart C_op) = 0 ∧
      fullKMSCoherenceNormSq π.prob B =
        fullKMSCoherenceNormSq π.prob (diagPart B) +
          fullKMSCoherenceNormSq π.prob (offDiagPart B) ∧
      fullKMSCoherenceInner π.prob (decoupledLift S_lazy π_lazy B) C_op =
        fullKMSCoherenceInner π.prob B (decoupledLift S_lazy π_lazy C_op) ∧
      fullKMSCoherenceInner π.prob (((decoupledLift S_lazy π_lazy)^[t]) B) C_op =
        fullKMSCoherenceInner π.prob B (((decoupledLift S_lazy π_lazy)^[t]) C_op) ∧
      fullKMSCoherenceInner π.prob (decoupledCesaroLift S_lazy π_lazy t B) C_op =
        fullKMSCoherenceInner π.prob B (decoupledCesaroLift S_lazy π_lazy t C_op) ∧
      0 ≤ fullKMSCoherenceInner π.prob (((decoupledLift S_lazy π_lazy)^[2 * t]) B) B ∧
      fullKMSCoherenceNormSq π.prob (((decoupledLift S_lazy π_lazy)^[t]) B) =
        fullKMSCoherenceInner π.prob B (((decoupledLift S_lazy π_lazy)^[2 * t]) B) ∧
      totalCenteredQuantumEnergy π.prob (((decoupledLift S_lr π_lr)^[t]) B) ≤
        (1 - (α_ref_q : ℝ)) ^ (2 * t) * stationaryVariance π.prob (realDiag π.prob B) +
          (1 - (α_ref_q : ℝ)) ^ (2 * t) *
            frobNormSq (((weightedLift S_lazy π_lazy)^[t]) (offDiagPart B)) ∧
      (frobNormSq (((weightedLift S_lazy π_lazy)^[t]) (offDiagPart B)) ≤
          frobNormSq (offDiagPart B) →
        totalCenteredQuantumEnergy π.prob (((decoupledLift S_lr π_lr)^[t]) B) ≤
          (1 - (α_ref_q : ℝ)) ^ (2 * t) * totalCenteredQuantumEnergy π.prob B)) ∧
    (∀ (g : Fin n → ℝ) (B C_op : Operator n),
      offDiagPart C_op = 0 →
      offDiagPart (diagPart (compiledCesaroChannel K_ideal t B)) = 0 ∧
      offDiagPart (compiledCesaroChannel K_ideal t (offDiagPart B)) =
        cesaroLift S_lr π_lr t (offDiagPart B) ∧
      fullKMSCoherenceInner π.prob
          (compiledCesaroChannel K_ideal t (diagObservable π.prob g)) C_op =
        stationaryInner π.prob (cesaroKernelAct S_lr t g) (realDiag π.prob C_op) ∧
      totalCenteredQuantumEnergy π.prob
          (diagPart (compiledCesaroChannel K_ideal t (diagObservable π.prob g))) =
        stationaryVariance π.prob (cesaroKernelAct S_lr t g)) ∧
    (∀ (g : Fin n → ℝ) (C_op : Operator n),
      offDiagPart C_op = 0 →
      |fullKMSCoherenceInner π.prob
          (compiledCesaroChannel K_comp t (diagObservable π.prob g)) C_op -
        stationaryInner π.prob (cesaroKernelAct S_lr t g) (realDiag π.prob C_op)| ≤
        ∑ x : Fin n,
          |realDiag π.prob C_op x| *
            ‖(compiledCesaroChannel K_comp t (diagObservable π.prob g)) x x -
              (cesaroLift S_lr π_lr t (diagObservable π.prob g)) x x‖ ∧
      ∀ (δ_t : ℝ),
        δ_t ≤ (t : ℝ) * ((2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2))) →
        (∀ x : Fin n, ∀ m ∈ Finset.range (t + 1),
          ‖(((stepKrausChannel K_comp)^[m]) (diagObservable π.prob g) -
            ((weightedLift S_lr π_lr)^[m]) (diagObservable π.prob g)) x x‖ ≤ δ_t) →
        |fullKMSCoherenceInner π.prob
            (compiledCesaroChannel K_comp t (diagObservable π.prob g)) C_op -
          stationaryInner π.prob (cesaroKernelAct S_lr t g) (realDiag π.prob C_op)| ≤
          (∑ x : Fin n, |realDiag π.prob C_op x|) * (1 / 2 : ℝ) ^ (K + 1)) := by
  dsimp only
  let S_lr := lazyRefreshSource S π (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1
  let π_lr := lazyRefreshLaw S π (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1
  let S_lazy := lazySource S (1 - (α_lazy_q : ℝ)) (sub_nonneg.mpr hl1) (sub_le_self 1 hl0)
  let π_lazy := lazyLaw S (1 - (α_lazy_q : ℝ)) (sub_nonneg.mpr hl1) (sub_le_self 1 hl0) π
  have hC_lr := lazyRefreshRationalCoupling_cast S π C hC π_q hπ α_lazy_q α_ref_q hl0 hl1 hr0 hr1
  have hP_lr := lazyRefreshRationalKernel_cast S π P hP π_q hπ α_lazy_q α_ref_q hl0 hl1 hr0 hr1
  have hcast_lazy : ((1 - α_lazy_q : ℚ) : ℝ) = 1 - (α_lazy_q : ℝ) := by push_cast; rfl
  have hC_lazy :
      ∀ a b x y : Fin n,
        (lazyRationalCoupling C (1 - α_lazy_q) a b x y : ℝ) = S_lazy.coupling a b x y := by
    intro a b x y
    simpa only [hcast_lazy] using
      lazyRationalCoupling_cast S C hC (1 - α_lazy_q)
        (by rw [hcast_lazy]; exact sub_nonneg.mpr hl1)
        (by rw [hcast_lazy]; exact sub_le_self 1 hl0) a b x y
  have hP_lazy :
      ∀ a x : Fin n,
        (lazyRationalKernel P (1 - α_lazy_q) a x : ℝ) = S_lazy.kernel a x := by
    intro a x
    simpa only [hcast_lazy] using
      lazyRationalKernel_cast S P hP (1 - α_lazy_q)
        (by rw [hcast_lazy]; exact sub_nonneg.mpr hl1)
        (by rw [hcast_lazy]; exact sub_le_self 1 hl0) a x
  have hDB_lazy_q := isRationalDetailedBalanced_lazyRationalKernel (1 - α_lazy_q) hDB_q
  have hAR_lazy_q := isRationalAmplitudeReversible_lazyRationalCoupling (1 - α_lazy_q) hAR_q
  have hAR_lazy := amplitudeReversible_of_isRationalAmplitudeReversible
    S_lazy π.prob (lazyRationalCoupling C (1 - α_lazy_q)) π_q hC_lazy hπ hAR_lazy_q
  have h22 := sharedRationalQuantumKMSAndDiagDirichlet_master_synthesis (R := R)
    S π hCP C P π_q hC hP hπ hDB_q α_lazy_q α_ref_q hl0 hl1 hr0 hr1
    hk T hT s q hq hs hn_s checked hchk hN hC0 hCB hmass
    A hA htr Enc hEnc Φ_step hcontract δ_step hlocal hδ_step
  dsimp only at h22
  rcases h22 with ⟨⟨hDB_lr_q, hDB_lr, hCP_lr, hdiag_lr⟩, hcirc_part, htraj_part, _, _, _, _⟩
  refine ⟨⟨hDB_lr_q, hDB_lr, hAR_lazy_q, hAR_lazy, hCP_lr, hdiag_lr⟩,
    hcirc_part, htraj_part,
    fun B C_op =>
      ⟨fullKMSCoherenceInner_diagPart_offDiagPart π.prob B C_op,
       fullKMSCoherenceNormSq_pythagorean π.prob B,
       fullKMSCoherenceInner_weightedLift_selfAdjoint_of_rationalDetailedBalanced
         S_lazy π_lazy _ _ π_q hC_lazy hP_lazy hπ hDB_lazy_q hAR_lazy_q B C_op,
       fullKMSCoherenceInner_weightedLift_iter_selfAdjoint_of_rationalDetailedBalanced
         S_lazy π_lazy _ _ π_q hC_lazy hP_lazy hπ hDB_lazy_q hAR_lazy_q _ B C_op,
       fullKMSCoherenceInner_cesaroLift_selfAdjoint_of_rationalDetailedBalanced
         S_lazy π_lazy _ _ π_q hC_lazy hP_lazy hπ hDB_lazy_q hAR_lazy_q _ B C_op,
       fullKMSCoherenceInner_weightedLift_iter_two_mul_nonneg_of_rationalDetailedBalanced
         S_lazy π_lazy _ _ π_q hC_lazy hP_lazy hπ hDB_lazy_q hAR_lazy_q _ B,
       fullKMSCoherenceNormSq_weightedLift_iter_eq_fullKMSCoherenceInner_two_mul_of_rationalDetailedBalanced
         S_lazy π_lazy _ _ π_q hC_lazy hP_lazy hπ hDB_lazy_q hAR_lazy_q _ B,
       (totalCenteredQuantumEnergy_weightedLift_iter_of_lazyRefreshRationalCast_le
         S S_lr π π_lr C π_q hC hπ rfl α_lazy_q α_ref_q hl0 hl1 hr0 hr1 hC_lr _ B).1,
       (totalCenteredQuantumEnergy_weightedLift_iter_of_lazyRefreshRationalCast_le
         S S_lr π π_lr C π_q hC hπ rfl α_lazy_q α_ref_q hl0 hl1 hr0 hr1 hC_lr _ B).2⟩,
    fun g B C_op hC_op =>
      ⟨(offDiagPart_compiled_cesaro_idealStepKraus S_lr π_lr _ _ hC_lr hP_lr k T hT _ B).1,
       (offDiagPart_compiled_cesaro_idealStepKraus S_lr π_lr _ _ hC_lr hP_lr k T hT _ B).2,
       compiled_cesaro_idealStepKraus_fullKMSCoherenceInner_eq
         S_lr π_lr _ _ hC_lr hP_lr k T hT _ g hC_op,
       compiled_cesaro_idealStepKraus_totalCenteredQuantumEnergy_eq
         S_lr π_lr _ _ hC_lr hP_lr k T hT _ g⟩,
    fun g C_op hC_op =>
      ⟨compiled_cesaro_fullKMSCoherenceInner_approx_of_offDiagPart_right
         S_lr π_lr _ _ g hC_op,
       fun δ_t hδ_t hstep =>
         compiled_cesaro_fullKMSCoherenceInner_precision_budget_of_offDiagPart_right
           S_lr π_lr _ hk δ_t hδ_t g hC_op hstep⟩⟩

/-- Concrete `Fin 3` instantiation of `sharedRationalFullQuantumKMSAndTotalEnergy_master_synthesis`
for `lazyRefreshSwapRationalCoupling3 α_lazy_q α_ref_q` (`swapSource3`, `swapLaw3`,
`B_c = 2`, `C_dom = 3 ≤ 2 ^ 2`):
combines the $m$-step exponential survival bound `≤ if x = y then 0 else (1 - α_ref_q) ^ m`
with all 6 master conclusions of `sharedRationalFullQuantumKMSAndTotalEnergy_master_synthesis` at
`t := quantitativeMixingSteps N_ε 2 (K + 1)`. -/
theorem sharedRationalRefreshSwap3_fullQuantumKMS_synthesis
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
    let π_lazy := lazyLaw swapSource3 (1 - (α_lazy_q : ℝ)) (sub_nonneg.mpr hl1) (sub_le_self 1 hl0) swapLaw3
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
    (∀ B C_op : Operator 3,
      fullKMSCoherenceInner swapLaw3.prob (diagPart B) (offDiagPart C_op) = 0 ∧
      fullKMSCoherenceNormSq swapLaw3.prob B =
        fullKMSCoherenceNormSq swapLaw3.prob (diagPart B) +
          fullKMSCoherenceNormSq swapLaw3.prob (offDiagPart B) ∧
      fullKMSCoherenceInner swapLaw3.prob (decoupledLift S_lazy π_lazy B) C_op =
        fullKMSCoherenceInner swapLaw3.prob B (decoupledLift S_lazy π_lazy C_op) ∧
      fullKMSCoherenceInner swapLaw3.prob (((decoupledLift S_lazy π_lazy)^[t]) B) C_op =
        fullKMSCoherenceInner swapLaw3.prob B (((decoupledLift S_lazy π_lazy)^[t]) C_op) ∧
      fullKMSCoherenceInner swapLaw3.prob (decoupledCesaroLift S_lazy π_lazy t B) C_op =
        fullKMSCoherenceInner swapLaw3.prob B (decoupledCesaroLift S_lazy π_lazy t C_op) ∧
      0 ≤ fullKMSCoherenceInner swapLaw3.prob (((decoupledLift S_lazy π_lazy)^[2 * t]) B) B ∧
      fullKMSCoherenceNormSq swapLaw3.prob (((decoupledLift S_lazy π_lazy)^[t]) B) =
        fullKMSCoherenceInner swapLaw3.prob B (((decoupledLift S_lazy π_lazy)^[2 * t]) B) ∧
      totalCenteredQuantumEnergy swapLaw3.prob (((decoupledLift S_lr π_lr)^[t]) B) ≤
        (1 - (α_ref_q : ℝ)) ^ (2 * t) * stationaryVariance swapLaw3.prob (realDiag swapLaw3.prob B) +
          (1 - (α_ref_q : ℝ)) ^ (2 * t) *
            frobNormSq (((weightedLift S_lazy π_lazy)^[t]) (offDiagPart B)) ∧
      (frobNormSq (((weightedLift S_lazy π_lazy)^[t]) (offDiagPart B)) ≤
          frobNormSq (offDiagPart B) →
        totalCenteredQuantumEnergy swapLaw3.prob (((decoupledLift S_lr π_lr)^[t]) B) ≤
          (1 - (α_ref_q : ℝ)) ^ (2 * t) * totalCenteredQuantumEnergy swapLaw3.prob B)) ∧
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
      |fullKMSCoherenceInner swapLaw3.prob
          (compiledCesaroChannel K_comp t (diagObservable swapLaw3.prob g)) C_op -
        stationaryInner swapLaw3.prob (cesaroKernelAct S_lr t g) (realDiag swapLaw3.prob C_op)| ≤
        ∑ x : Fin 3,
          |realDiag swapLaw3.prob C_op x| *
            ‖(compiledCesaroChannel K_comp t (diagObservable swapLaw3.prob g)) x x -
              (cesaroLift S_lr π_lr t (diagObservable swapLaw3.prob g)) x x‖ ∧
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
  have hmass : ∀ x : Fin 3, 1 ≤ (3 : ℝ) * swapLaw3.prob x := by
    intro x
    norm_num [swapLaw3]
  have hsyn := sharedRationalFullQuantumKMSAndTotalEnergy_master_synthesis (R := R)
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
  (fullKMSCoherenceInner_of_rationalCast
   fullKMSCoherenceNormSq_of_rationalCast
   fullKMSCoherenceInner_eq_kmsDiagInner_of_offDiagPart_left
   fullKMSCoherenceInner_eq_kmsDiagInner_of_offDiagPart_right
   IsRationalAmplitudeReversible
   amplitudeReversible_of_isRationalAmplitudeReversible
   isRationalAmplitudeReversible_identityRationalCoupling
   isRationalAmplitudeReversible_swapRationalCoupling3
   isRationalAmplitudeReversible_twoWayRationalCoupling
   isRationalAmplitudeReversible_lazyRationalCoupling
   offDiagFrobInner_weightedLift_selfAdjoint_of_rationalCast
   offDiagFrobInner_weightedLift_iter_selfAdjoint_of_rationalCast
   offDiagFrobInner_cesaroLift_selfAdjoint_of_rationalCast
   offDiagFrobInner_weightedLift_iter_two_mul_nonneg_of_rationalCast
   offDiagPart_weightedLift_of_rationalCast
   offDiagPart_weightedLift_iter_of_rationalCast
   fullKMSCoherenceInner_weightedLift_eq_kmsDiagInner_of_rationalCast
   fullKMSCoherenceInner_weightedLift_iter_eq_kmsDiagInner_of_rationalCast
   fullKMSCoherenceInner_weightedLift_selfAdjoint_of_rationalDetailedBalanced
   fullKMSCoherenceInner_weightedLift_iter_selfAdjoint_of_rationalDetailedBalanced
   fullKMSCoherenceInner_cesaroLift_selfAdjoint_of_rationalDetailedBalanced
   fullKMSCoherenceInner_weightedLift_iter_two_mul_nonneg_of_rationalDetailedBalanced
   fullKMSCoherenceNormSq_weightedLift_iter_eq_fullKMSCoherenceInner_two_mul_of_rationalDetailedBalanced
   stationaryVariance_realDiag_weightedLift_iter_eq_fullKMSCoherenceInner_two_mul_of_rationalDetailedBalanced
   fullKMSCoherenceInner_weightedLift_iter_two_mul_le_self_of_rationalDetailedBalanced
   fullKMSCoherenceInner_weightedLift_iter_two_mul_anti_of_rationalDetailedBalanced
   totalCenteredQuantumEnergy_of_rationalCast
   totalCenteredQuantumEnergy_weightedLift_iter_of_rationalCast_eq_stationaryVariance
   totalCenteredQuantumEnergy_weightedLift_iter_of_refreshRationalCast_le
   totalCenteredQuantumEnergy_weightedLift_iter_of_lazyRefreshRationalCast_le
   offDiagPart_compiled_cesaro_idealStepKraus
   compiled_cesaro_idealStepKraus_fullKMSCoherenceInner_eq
   compiled_cesaro_idealStepKraus_totalCenteredQuantumEnergy_eq
   compiled_cesaro_fullKMSCoherenceInner_approx_of_offDiagPart_right
   compiled_cesaro_fullKMSCoherenceInner_precision_budget_of_offDiagPart_right
   sharedRationalFullQuantumKMSAndTotalEnergy_master_synthesis
   sharedRationalRefreshSwap3_fullQuantumKMS_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization.General.SharedRationalChannel

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.General

export DyadicPattern
  (fullKMSCoherenceInner_of_rationalCast
   fullKMSCoherenceNormSq_of_rationalCast
   fullKMSCoherenceInner_eq_kmsDiagInner_of_offDiagPart_left
   fullKMSCoherenceInner_eq_kmsDiagInner_of_offDiagPart_right
   IsRationalAmplitudeReversible
   amplitudeReversible_of_isRationalAmplitudeReversible
   isRationalAmplitudeReversible_identityRationalCoupling
   isRationalAmplitudeReversible_swapRationalCoupling3
   isRationalAmplitudeReversible_twoWayRationalCoupling
   isRationalAmplitudeReversible_lazyRationalCoupling
   offDiagFrobInner_weightedLift_selfAdjoint_of_rationalCast
   offDiagFrobInner_weightedLift_iter_selfAdjoint_of_rationalCast
   offDiagFrobInner_cesaroLift_selfAdjoint_of_rationalCast
   offDiagFrobInner_weightedLift_iter_two_mul_nonneg_of_rationalCast
   offDiagPart_weightedLift_of_rationalCast
   offDiagPart_weightedLift_iter_of_rationalCast
   fullKMSCoherenceInner_weightedLift_eq_kmsDiagInner_of_rationalCast
   fullKMSCoherenceInner_weightedLift_iter_eq_kmsDiagInner_of_rationalCast
   fullKMSCoherenceInner_weightedLift_selfAdjoint_of_rationalDetailedBalanced
   fullKMSCoherenceInner_weightedLift_iter_selfAdjoint_of_rationalDetailedBalanced
   fullKMSCoherenceInner_cesaroLift_selfAdjoint_of_rationalDetailedBalanced
   fullKMSCoherenceInner_weightedLift_iter_two_mul_nonneg_of_rationalDetailedBalanced
   fullKMSCoherenceNormSq_weightedLift_iter_eq_fullKMSCoherenceInner_two_mul_of_rationalDetailedBalanced
   stationaryVariance_realDiag_weightedLift_iter_eq_fullKMSCoherenceInner_two_mul_of_rationalDetailedBalanced
   fullKMSCoherenceInner_weightedLift_iter_two_mul_le_self_of_rationalDetailedBalanced
   fullKMSCoherenceInner_weightedLift_iter_two_mul_anti_of_rationalDetailedBalanced
   totalCenteredQuantumEnergy_of_rationalCast
   totalCenteredQuantumEnergy_weightedLift_iter_of_rationalCast_eq_stationaryVariance
   totalCenteredQuantumEnergy_weightedLift_iter_of_refreshRationalCast_le
   totalCenteredQuantumEnergy_weightedLift_iter_of_lazyRefreshRationalCast_le
   offDiagPart_compiled_cesaro_idealStepKraus
   compiled_cesaro_idealStepKraus_fullKMSCoherenceInner_eq
   compiled_cesaro_idealStepKraus_totalCenteredQuantumEnergy_eq
   compiled_cesaro_fullKMSCoherenceInner_approx_of_offDiagPart_right
   compiled_cesaro_fullKMSCoherenceInner_precision_budget_of_offDiagPart_right
   sharedRationalFullQuantumKMSAndTotalEnergy_master_synthesis
   sharedRationalRefreshSwap3_fullQuantumKMS_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization.General

namespace QuantumAlgorithmResearch.CouplingCPCharacterization

export QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern
  (fullKMSCoherenceInner_of_rationalCast
   fullKMSCoherenceNormSq_of_rationalCast
   fullKMSCoherenceInner_eq_kmsDiagInner_of_offDiagPart_left
   fullKMSCoherenceInner_eq_kmsDiagInner_of_offDiagPart_right
   IsRationalAmplitudeReversible
   amplitudeReversible_of_isRationalAmplitudeReversible
   isRationalAmplitudeReversible_identityRationalCoupling
   isRationalAmplitudeReversible_swapRationalCoupling3
   isRationalAmplitudeReversible_twoWayRationalCoupling
   isRationalAmplitudeReversible_lazyRationalCoupling
   offDiagFrobInner_weightedLift_selfAdjoint_of_rationalCast
   offDiagFrobInner_weightedLift_iter_selfAdjoint_of_rationalCast
   offDiagFrobInner_cesaroLift_selfAdjoint_of_rationalCast
   offDiagFrobInner_weightedLift_iter_two_mul_nonneg_of_rationalCast
   offDiagPart_weightedLift_of_rationalCast
   offDiagPart_weightedLift_iter_of_rationalCast
   fullKMSCoherenceInner_weightedLift_eq_kmsDiagInner_of_rationalCast
   fullKMSCoherenceInner_weightedLift_iter_eq_kmsDiagInner_of_rationalCast
   fullKMSCoherenceInner_weightedLift_selfAdjoint_of_rationalDetailedBalanced
   fullKMSCoherenceInner_weightedLift_iter_selfAdjoint_of_rationalDetailedBalanced
   fullKMSCoherenceInner_cesaroLift_selfAdjoint_of_rationalDetailedBalanced
   fullKMSCoherenceInner_weightedLift_iter_two_mul_nonneg_of_rationalDetailedBalanced
   fullKMSCoherenceNormSq_weightedLift_iter_eq_fullKMSCoherenceInner_two_mul_of_rationalDetailedBalanced
   stationaryVariance_realDiag_weightedLift_iter_eq_fullKMSCoherenceInner_two_mul_of_rationalDetailedBalanced
   fullKMSCoherenceInner_weightedLift_iter_two_mul_le_self_of_rationalDetailedBalanced
   fullKMSCoherenceInner_weightedLift_iter_two_mul_anti_of_rationalDetailedBalanced
   totalCenteredQuantumEnergy_of_rationalCast
   totalCenteredQuantumEnergy_weightedLift_iter_of_rationalCast_eq_stationaryVariance
   totalCenteredQuantumEnergy_weightedLift_iter_of_refreshRationalCast_le
   totalCenteredQuantumEnergy_weightedLift_iter_of_lazyRefreshRationalCast_le
   offDiagPart_compiled_cesaro_idealStepKraus
   compiled_cesaro_idealStepKraus_fullKMSCoherenceInner_eq
   compiled_cesaro_idealStepKraus_totalCenteredQuantumEnergy_eq
   compiled_cesaro_fullKMSCoherenceInner_approx_of_offDiagPart_right
   compiled_cesaro_fullKMSCoherenceInner_precision_budget_of_offDiagPart_right
   sharedRationalFullQuantumKMSAndTotalEnergy_master_synthesis
   sharedRationalRefreshSwap3_fullQuantumKMS_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization

namespace QuantumAlgorithmResearch.CouplingCPCharacterization.RationalLDL

export QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern
  (fullKMSCoherenceInner_of_rationalCast
   fullKMSCoherenceNormSq_of_rationalCast
   fullKMSCoherenceInner_eq_kmsDiagInner_of_offDiagPart_left
   fullKMSCoherenceInner_eq_kmsDiagInner_of_offDiagPart_right
   IsRationalAmplitudeReversible
   amplitudeReversible_of_isRationalAmplitudeReversible
   isRationalAmplitudeReversible_identityRationalCoupling
   isRationalAmplitudeReversible_swapRationalCoupling3
   isRationalAmplitudeReversible_twoWayRationalCoupling
   isRationalAmplitudeReversible_lazyRationalCoupling
   offDiagFrobInner_weightedLift_selfAdjoint_of_rationalCast
   offDiagFrobInner_weightedLift_iter_selfAdjoint_of_rationalCast
   offDiagFrobInner_cesaroLift_selfAdjoint_of_rationalCast
   offDiagFrobInner_weightedLift_iter_two_mul_nonneg_of_rationalCast
   offDiagPart_weightedLift_of_rationalCast
   offDiagPart_weightedLift_iter_of_rationalCast
   fullKMSCoherenceInner_weightedLift_eq_kmsDiagInner_of_rationalCast
   fullKMSCoherenceInner_weightedLift_iter_eq_kmsDiagInner_of_rationalCast
   fullKMSCoherenceInner_weightedLift_selfAdjoint_of_rationalDetailedBalanced
   fullKMSCoherenceInner_weightedLift_iter_selfAdjoint_of_rationalDetailedBalanced
   fullKMSCoherenceInner_cesaroLift_selfAdjoint_of_rationalDetailedBalanced
   fullKMSCoherenceInner_weightedLift_iter_two_mul_nonneg_of_rationalDetailedBalanced
   fullKMSCoherenceNormSq_weightedLift_iter_eq_fullKMSCoherenceInner_two_mul_of_rationalDetailedBalanced
   stationaryVariance_realDiag_weightedLift_iter_eq_fullKMSCoherenceInner_two_mul_of_rationalDetailedBalanced
   fullKMSCoherenceInner_weightedLift_iter_two_mul_le_self_of_rationalDetailedBalanced
   fullKMSCoherenceInner_weightedLift_iter_two_mul_anti_of_rationalDetailedBalanced
   totalCenteredQuantumEnergy_of_rationalCast
   totalCenteredQuantumEnergy_weightedLift_iter_of_rationalCast_eq_stationaryVariance
   totalCenteredQuantumEnergy_weightedLift_iter_of_refreshRationalCast_le
   totalCenteredQuantumEnergy_weightedLift_iter_of_lazyRefreshRationalCast_le
   offDiagPart_compiled_cesaro_idealStepKraus
   compiled_cesaro_idealStepKraus_fullKMSCoherenceInner_eq
   compiled_cesaro_idealStepKraus_totalCenteredQuantumEnergy_eq
   compiled_cesaro_fullKMSCoherenceInner_approx_of_offDiagPart_right
   compiled_cesaro_fullKMSCoherenceInner_precision_budget_of_offDiagPart_right
   sharedRationalFullQuantumKMSAndTotalEnergy_master_synthesis
   sharedRationalRefreshSwap3_fullQuantumKMS_synthesis)

end QuantumAlgorithmResearch.CouplingCPCharacterization.RationalLDL
