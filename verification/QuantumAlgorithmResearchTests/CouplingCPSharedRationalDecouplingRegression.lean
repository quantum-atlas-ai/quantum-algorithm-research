import QuantumAlgorithmResearch.CouplingCPCharacterization.SharedRationalDiagonalOffDiagonalDecoupling
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.AdaptiveCP.BranchTrace

/-! # Regression tests for `SharedRationalDiagonalOffDiagonalDecoupling`

Strict regression coverage (`set_option warningAsError true`, `set_option autoImplicit false`)
for Wave 17A (`SharedRationalDiagonalOffDiagonalDecoupling.lean`):
1. Type-signature `#check` assertions for all 21 exported declarations across
   `QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern`,
   `QuantumAlgorithmResearch.CouplingCPCharacterization.General.SharedRationalChannel`,
   `QuantumAlgorithmResearch.CouplingCPCharacterization.General`,
   `QuantumAlgorithmResearch.CouplingCPCharacterization`, and
   `QuantumAlgorithmResearch.CouplingCPCharacterization.RationalLDL`.
2. Concrete `Fin 3` regression theorem `shared_rational_coherence_decoupling_swap3_example`
   exercising `norm_diagPart_sub_le`, `norm_offDiagPart_sub_le`,
   `compiled_iterated_offDiagPart_leakage_to_diagPart_le`,
   `compiled_iterated_diagPart_decoupling_approx`,
   `compiled_cesaro_offDiagPart_leakage_to_diagPart_le`,
   `compiled_cesaro_diagPart_decoupling_approx`, and
   `compiled_iterated_lazyRefresh_offDiagPart_damping_approx` on `swapSource3`.
3. `#print axioms` audit on all 21 module declarations and the concrete regression theorem.
-/

namespace QuantumAlgorithmResearchTests.CouplingCPSharedRationalDecouplingRegression

set_option autoImplicit false
set_option warningAsError true


open QuantumAlgorithmResearch.CouplingCPCharacterization
open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.SharedRationalChannel
open QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralSpectralContractionAndVarianceBridge
open QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralCesaroMixingAndProjectorSynthesis
open QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralReversibleSpectralAndLazyRefreshBridge
open QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralQuantumCoherenceDecayAndSpectralProjector
open QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
open QuantumAlgorithmResearch.CouplingCPCharacterization.RationalLDL
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator Kronecker ComplexOrder

/-! ## Part 1: Type-Signature `#check` Assertions -/

#check (norm_diagPart_sub_eq :
  ∀ {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) ℂ) (x y : Fin n),
    ‖diagPart A x y - diagPart B x y‖ = if x = y then ‖A x x - B x x‖ else 0)

#check (norm_diagPart_sub_le :
  ∀ {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) ℂ) (x y : Fin n),
    ‖diagPart A x y - diagPart B x y‖ ≤ ‖A x y - B x y‖)

#check (norm_offDiagPart_sub_eq :
  ∀ {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) ℂ) (x y : Fin n),
    ‖offDiagPart A x y - offDiagPart B x y‖ = if x = y then 0 else ‖A x y - B x y‖)

#check (norm_offDiagPart_sub_le :
  ∀ {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) ℂ) (x y : Fin n),
    ‖offDiagPart A x y - offDiagPart B x y‖ ≤ ‖A x y - B x y‖)

#check (norm_diagPart_entry_le_of_entry_le :
  ∀ {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) {M : ℝ},
    0 ≤ M →
    (∀ x y : Fin n, ‖A x y‖ ≤ M) →
    ∀ x y : Fin n, ‖diagPart A x y‖ ≤ M)

#check (norm_offDiagPart_entry_le_of_entry_le :
  ∀ {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) {M : ℝ},
    0 ≤ M →
    (∀ x y : Fin n, ‖A x y‖ ≤ M) →
    ∀ x y : Fin n, ‖offDiagPart A x y‖ ≤ M)

#check (diagPart_stepKrausChannel_idealStepKraus_offDiagPart_eq_zero :
  ∀ {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ),
    (∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y) →
    (∀ a x, (P a x : ℝ) = S.kernel a x) →
    ∀ (k : ℕ) (T : RoundedTargets n),
      compileTargets n C P k = some T →
      ∀ A : Matrix (Fin n) (Fin n) ℂ,
        diagPart (stepKrausChannel (idealStepKraus S π P T) (offDiagPart A)) = 0)

#check (diagPart_stepKrausChannel_idealStepKraus_iterate_offDiagPart_eq_zero :
  ∀ {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ),
    (∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y) →
    (∀ a x, (P a x : ℝ) = S.kernel a x) →
    ∀ (k : ℕ) (T : RoundedTargets n),
      compileTargets n C P k = some T →
      ∀ (t : ℕ) (A : Matrix (Fin n) (Fin n) ℂ),
        diagPart (((stepKrausChannel (idealStepKraus S π P T))^[t]) (offDiagPart A)) = 0)

#check (diagPart_stepKrausChannel_idealStepKraus_iterate_eq_diagPart :
  ∀ {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ),
    (∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y) →
    (∀ a x, (P a x : ℝ) = S.kernel a x) →
    ∀ (k : ℕ) (T : RoundedTargets n),
      compileTargets n C P k = some T →
      ∀ (t : ℕ) (A : Matrix (Fin n) (Fin n) ℂ),
        diagPart (((stepKrausChannel (idealStepKraus S π P T))^[t]) A) =
          diagPart (((stepKrausChannel (idealStepKraus S π P T))^[t]) (diagPart A)))

#check (diagPart_compiledCesaroChannel_idealStepKraus_offDiagPart_eq_zero :
  ∀ {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ),
    (∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y) →
    (∀ a x, (P a x : ℝ) = S.kernel a x) →
    ∀ (k : ℕ) (T : RoundedTargets n),
      compileTargets n C P k = some T →
      ∀ (t : ℕ) (A : Matrix (Fin n) (Fin n) ℂ),
        diagPart (compiledCesaroChannel (idealStepKraus S π P T) t (offDiagPart A)) = 0)

#check (diagPart_compiledCesaroChannel_idealStepKraus_eq_diagPart :
  ∀ {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ),
    (∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y) →
    (∀ a x, (P a x : ℝ) = S.kernel a x) →
    ∀ (k : ℕ) (T : RoundedTargets n),
      compileTargets n C P k = some T →
      ∀ (t : ℕ) (A : Matrix (Fin n) (Fin n) ℂ),
        diagPart (compiledCesaroChannel (idealStepKraus S π P T) t A) =
          diagPart (compiledCesaroChannel (idealStepKraus S π P T) t (diagPart A)))

#check (compiled_iterated_offDiagPart_leakage_to_diagPart_le :
  ∀ {n r : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (K : Fin (2 ^ r) → Matrix (Fin n) (Fin n) ℂ)
    (t : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (x y : Fin n),
    ‖(diagPart (((stepKrausChannel K)^[t]) (offDiagPart A))) x y‖ ≤
      ‖(((stepKrausChannel K)^[t]) (offDiagPart A)) x y -
        (((weightedLift S π)^[t]) (offDiagPart A)) x y‖)

#check (compiled_iterated_diagPart_decoupling_approx :
  ∀ {n r : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (K : Fin (2 ^ r) → Matrix (Fin n) (Fin n) ℂ)
    (t : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (x y : Fin n),
    ‖(diagPart (((stepKrausChannel K)^[t]) A)) x y -
        (diagPart (((weightedLift S π)^[t]) (diagPart A))) x y‖ ≤
      ‖(((stepKrausChannel K)^[t]) A) x y -
        (((weightedLift S π)^[t]) A) x y‖)

#check (compiled_cesaro_offDiagPart_leakage_to_diagPart_le :
  ∀ {n r : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (K : Fin (2 ^ r) → Matrix (Fin n) (Fin n) ℂ)
    (t : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (x y : Fin n),
    ‖(diagPart (compiledCesaroChannel K t (offDiagPart A))) x y‖ ≤
      ‖(compiledCesaroChannel K t (offDiagPart A)) x y -
        (cesaroLift S π t (offDiagPart A)) x y‖)

#check (compiled_cesaro_diagPart_decoupling_approx :
  ∀ {n r : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (K : Fin (2 ^ r) → Matrix (Fin n) (Fin n) ℂ)
    (t : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (x y : Fin n),
    ‖(diagPart (compiledCesaroChannel K t A)) x y -
        (diagPart (cesaroLift S π t (diagPart A))) x y‖ ≤
      ‖(compiledCesaroChannel K t A) x y -
        (cesaroLift S π t A) x y‖)

#check (compiled_cesaro_coherence_leakage_precision_budget :
  ∀ {n r : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (K_comp : Fin (2 ^ r) → Matrix (Fin n) (Fin n) ℂ)
    {t B_M K k : ℕ},
    trajectoryCompilationPrecision t B_M K ≤ k →
    ∀ (δ_t : ℝ),
      δ_t ≤ (t : ℝ) * ((2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2))) →
      ∀ (A : Operator n) (x y : Fin n),
        (∀ s ∈ Finset.range (t + 1),
          ‖(((stepKrausChannel K_comp)^[s]) (offDiagPart A) -
            ((weightedLift S π)^[s]) (offDiagPart A)) x y‖ ≤ δ_t) →
        ‖(diagPart (compiledCesaroChannel K_comp t (offDiagPart A))) x y‖ ≤
          (1 / 2 : ℝ) ^ (K + 1))

#check (compiled_cesaro_diagPart_decoupling_precision_budget :
  ∀ {n r : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (K_comp : Fin (2 ^ r) → Matrix (Fin n) (Fin n) ℂ)
    {t B_M K k : ℕ},
    trajectoryCompilationPrecision t B_M K ≤ k →
    ∀ (δ_t : ℝ),
      δ_t ≤ (t : ℝ) * ((2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2))) →
      ∀ (A : Operator n) (x y : Fin n),
        (∀ s ∈ Finset.range (t + 1),
          ‖(((stepKrausChannel K_comp)^[s]) A -
            ((weightedLift S π)^[s]) A) x y‖ ≤ δ_t) →
        ‖(diagPart (compiledCesaroChannel K_comp t A)) x y -
            (diagPart (cesaroLift S π t (diagPart A))) x y‖ ≤
          (1 / 2 : ℝ) ^ (K + 1))

#check (compiled_iterated_refresh_offDiagPart_damping_approx :
  ∀ {n r : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (K_comp : Fin (2 ^ r) → Matrix (Fin n) (Fin n) ℂ)
    (t : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (x y : Fin n),
    let S_ref := refreshSource S π α hα0 hα1
    let π_ref := refreshLaw S π α hα0 hα1
    ‖(offDiagPart (((stepKrausChannel K_comp)^[t]) (offDiagPart A))) x y -
        (((1 - α) ^ t : ℝ) : ℂ) *
          (offDiagPart (((weightedLift S π)^[t]) (offDiagPart A)) x y)‖ ≤
      ‖(((stepKrausChannel K_comp)^[t]) (offDiagPart A)) x y -
        (((weightedLift S_ref π_ref)^[t]) (offDiagPart A)) x y‖ ∧
    ‖(((stepKrausChannel K_comp)^[t]) (offDiagPart A)) x y -
        (((1 - α) ^ t : ℝ) : ℂ) *
          (((weightedLift S π)^[t]) (offDiagPart A) x y)‖ =
      ‖(((stepKrausChannel K_comp)^[t]) (offDiagPart A)) x y -
        (((weightedLift S_ref π_ref)^[t]) (offDiagPart A)) x y‖)

#check (compiled_iterated_lazyRefresh_offDiagPart_damping_approx :
  ∀ {n r : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (α_lazy α_ref : ℝ) (hl0 : 0 ≤ α_lazy) (hl1 : α_lazy ≤ 1)
    (hr0 : 0 ≤ α_ref) (hr1 : α_ref ≤ 1)
    (K_comp : Fin (2 ^ r) → Matrix (Fin n) (Fin n) ℂ)
    (t : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (x y : Fin n),
    let S_lr := lazyRefreshSource S π α_lazy α_ref hl0 hl1 hr0 hr1
    let π_lr := lazyRefreshLaw S π α_lazy α_ref hl0 hl1 hr0 hr1
    let S_lazy := lazySource S (1 - α_lazy) (sub_nonneg.mpr hl1) (sub_le_self 1 hl0)
    let π_lazy := lazyLaw S (1 - α_lazy) (sub_nonneg.mpr hl1) (sub_le_self 1 hl0) π
    ‖(offDiagPart (((stepKrausChannel K_comp)^[t]) (offDiagPart A))) x y -
        (((1 - α_ref) ^ t : ℝ) : ℂ) *
          (offDiagPart (((weightedLift S_lazy π_lazy)^[t]) (offDiagPart A)) x y)‖ ≤
      ‖(((stepKrausChannel K_comp)^[t]) (offDiagPart A)) x y -
        (((weightedLift S_lr π_lr)^[t]) (offDiagPart A)) x y‖ ∧
    ‖(((stepKrausChannel K_comp)^[t]) (offDiagPart A)) x y -
        (((1 - α_ref) ^ t : ℝ) : ℂ) *
          (((weightedLift S_lazy π_lazy)^[t]) (offDiagPart A) x y)‖ =
      ‖(((stepKrausChannel K_comp)^[t]) (offDiagPart A)) x y -
        (((weightedLift S_lr π_lr)^[t]) (offDiagPart A)) x y‖)

#check (sharedRationalDiagonalCoherenceDecoupling_master_synthesis :
  ∀ {R : Type*} [Fintype R] [DecidableEq R]
    {n D : ℕ} (S : CouplingSource (Fin n)) (π : StationaryLaw S),
    CompletelyPositive (weightedMap S π) →
    ∀ (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ)
      (π_q : Fin n → ℚ),
      (∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y) →
      (∀ a x, (P a x : ℝ) = S.kernel a x) →
      (∀ x, (π_q x : ℝ) = π.prob x) →
      IsRationalDetailedBalanced P π_q →
      ∀ (α_lazy_q α_ref_q : ℚ)
        (hl0 : 0 ≤ (α_lazy_q : ℝ)) (hl1 : (α_lazy_q : ℝ) ≤ 1)
        (hr0 : 0 ≤ (α_ref_q : ℝ)) (hr1 : (α_ref_q : ℝ) ≤ 1)
        {N_ε B_c B_M K k : ℕ},
        trajectoryCompilationPrecision (quantitativeMixingSteps N_ε B_c (K + 1)) B_M K ≤ k →
        ∀ (T : RoundedTargets n)
          (hT : compileTargets n (lazyRefreshRationalCoupling C π_q α_lazy_q α_ref_q)
            (lazyRefreshRationalKernel P π_q α_lazy_q α_ref_q) k = some T)
          (s q : ℕ),
          sharedFullBankSelectorBits n T.registerBits k ≤ q →
          s - 1 ≤ sharedReflectWorkCount T.registerBits q →
          n ≤ 2 ^ s →
          ∀ (checked : Fin n → CheckedCompletion (2 ^ T.registerBits)),
            (∀ x : Fin n, compileCheckedBlock T k x = some (checked x)) →
            (1 : ℝ) ≤ (N_ε : ℝ) * (α_ref_q : ℝ) →
            ∀ {C_dom : ℝ},
              0 ≤ C_dom →
              C_dom ≤ (2 : ℝ) ^ B_c →
              (∀ x : Fin n, 1 ≤ C_dom * π.prob x) →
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
                                (Enc (((weightedLift
                                  (lazyRefreshSource S π (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1)
                                  (lazyRefreshLaw S π (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1))^[m]) A)) -
                              Enc (((weightedLift
                                (lazyRefreshSource S π (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1)
                                (lazyRefreshLaw S π (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1))^[m + 1]) A)) / 2 ≤
                          δ_step) →
                      δ_step ≤ (2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2)) →
                      let S_lr := lazyRefreshSource S π (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1
                      let π_lr := lazyRefreshLaw S π (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1
                      let S_lazy := lazySource S (1 - (α_lazy_q : ℝ)) (sub_nonneg.mpr hl1) (sub_le_self 1 hl0)
                      let π_lazy := lazyLaw S (1 - (α_lazy_q : ℝ)) (sub_nonneg.mpr hl1) (sub_le_self 1 hl0) π
                      let r := T.registerBits
                      let hn_r : n ≤ 2 ^ r :=
                        (compileTargets_endpoint n (lazyRefreshRationalCoupling C π_q α_lazy_q α_ref_q)
                          (lazyRefreshRationalKernel P π_q α_lazy_q α_ref_q) k T hT).2.2.2.2.1
                      let w := allStatesBankWord s r q checked
                      let U := allStatesBankIdealMatrix s r q checked
                      let t := quantitativeMixingSteps N_ε B_c (K + 1)
                      let K_comp := compiledStepKraus S_lr π_lr hn_r checked
                      let K_ideal := idealStepKraus S_lr π_lr
                        (lazyRefreshRationalKernel P π_q α_lazy_q α_ref_q) T
                      (IsRationalDetailedBalanced
                          (lazyRefreshRationalKernel P π_q α_lazy_q α_ref_q) π_q ∧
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
                      (∀ B : Operator n,
                        diagPart (((stepKrausChannel K_ideal)^[t]) (offDiagPart B)) = 0 ∧
                        diagPart (((stepKrausChannel K_ideal)^[t]) B) =
                          diagPart (((stepKrausChannel K_ideal)^[t]) (diagPart B)) ∧
                        diagPart (compiledCesaroChannel K_ideal t (offDiagPart B)) = 0 ∧
                        diagPart (compiledCesaroChannel K_ideal t B) =
                          diagPart (compiledCesaroChannel K_ideal t (diagPart B)) ∧
                        ((weightedLift S_lr π_lr)^[t]) (offDiagPart B) =
                          (((1 - (α_ref_q : ℝ)) ^ t : ℝ) : ℂ) • ((weightedLift S_lazy π_lazy)^[t]) (offDiagPart B) ∧
                        (Matrix.trace ((((weightedLift S_lr π_lr)^[t]) B).conjTranspose *
                            ((weightedLift S_lr π_lr)^[t]) B)).re =
                          (Matrix.trace
                            ((diagPart (((weightedLift S_lr π_lr)^[t]) (diagPart B))).conjTranspose *
                              diagPart (((weightedLift S_lr π_lr)^[t]) (diagPart B)))).re +
                            (Matrix.trace
                              ((offDiagPart (((weightedLift S_lr π_lr)^[t]) B)).conjTranspose *
                                offDiagPart (((weightedLift S_lr π_lr)^[t]) B))).re) ∧
                      (∀ (B : Operator n) (x y : Fin n),
                        ‖(diagPart (((stepKrausChannel K_comp)^[t]) (offDiagPart B))) x y‖ ≤
                          ‖(((stepKrausChannel K_comp)^[t]) (offDiagPart B)) x y -
                            (((weightedLift S_lr π_lr)^[t]) (offDiagPart B)) x y‖ ∧
                        ‖(diagPart (((stepKrausChannel K_comp)^[t]) B)) x y -
                            (diagPart (((weightedLift S_lr π_lr)^[t]) (diagPart B))) x y‖ ≤
                          ‖(((stepKrausChannel K_comp)^[t]) B) x y -
                            (((weightedLift S_lr π_lr)^[t]) B) x y‖ ∧
                        ‖(offDiagPart (((stepKrausChannel K_comp)^[t]) (offDiagPart B))) x y -
                            (((1 - (α_ref_q : ℝ)) ^ t : ℝ) : ℂ) *
                              (offDiagPart (((weightedLift S_lazy π_lazy)^[t]) (offDiagPart B)) x y)‖ ≤
                          ‖(((stepKrausChannel K_comp)^[t]) (offDiagPart B)) x y -
                            (((weightedLift S_lr π_lr)^[t]) (offDiagPart B)) x y‖) ∧
                      (∀ (δ_t : ℝ),
                        δ_t ≤ (t : ℝ) * ((2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2))) →
                        (∀ (B : Operator n) (x y : Fin n),
                          (∀ m ∈ Finset.range (t + 1),
                            ‖(((stepKrausChannel K_comp)^[m]) (offDiagPart B) -
                              ((weightedLift S_lr π_lr)^[m]) (offDiagPart B)) x y‖ ≤ δ_t) →
                          ‖(diagPart (compiledCesaroChannel K_comp t (offDiagPart B))) x y‖ ≤
                            (1 / 2 : ℝ) ^ (K + 1)) ∧
                        (∀ (B : Operator n) (x y : Fin n),
                          (∀ m ∈ Finset.range (t + 1),
                            ‖(((stepKrausChannel K_comp)^[m]) B -
                              ((weightedLift S_lr π_lr)^[m]) B) x y‖ ≤ δ_t) →
                          ‖(diagPart (compiledCesaroChannel K_comp t B)) x y -
                              (diagPart (cesaroLift S_lr π_lr t (diagPart B))) x y‖ ≤
                            (1 / 2 : ℝ) ^ (K + 1))) ∧
                      ((∀ f : Fin n → ℝ,
                          dirichletForm S_lr π.prob f =
                            (1 - (α_ref_q : ℝ)) * (1 - (α_lazy_q : ℝ)) * dirichletForm S π.prob f +
                              (α_ref_q : ℝ) * stationaryVariance π.prob f ∧
                          (α_ref_q : ℝ) * stationaryVariance π.prob f ≤ dirichletForm S_lr π.prob f ∧
                          stationaryVariance π.prob (iterKernelAct S_lr t f) ≤
                            (1 - (α_ref_q : ℝ)) ^ (2 * t) * stationaryVariance π.prob f) ∧
                        (∀ {γ : ℝ},
                          (∀ g : Fin n → ℝ, γ * stationaryVariance π.prob g ≤ dirichletForm S π.prob g) →
                          ∀ f : Fin n → ℝ,
                            ((α_ref_q : ℝ) + (1 - (α_ref_q : ℝ)) * (1 - (α_lazy_q : ℝ)) * γ) *
                                stationaryVariance π.prob f ≤
                              dirichletForm S_lr π.prob f)))

#check (sharedRationalRefreshSwap3_coherence_decoupling_synthesis :
  ∀ {R : Type*} [Fintype R] [DecidableEq R]
    {D : ℕ} (α_lazy_q α_ref_q : ℚ)
    (hl0 : 0 ≤ (α_lazy_q : ℝ)) (hl1 : (α_lazy_q : ℝ) ≤ 1)
    (hr0 : 0 ≤ (α_ref_q : ℝ)) (hr1 : (α_ref_q : ℝ) ≤ 1)
    {N_ε B_M K k : ℕ},
    trajectoryCompilationPrecision (quantitativeMixingSteps N_ε 2 (K + 1)) B_M K ≤ k →
    ∀ (T : RoundedTargets 3)
      (hT : compileTargets 3 (lazyRefreshSwapRationalCoupling3 α_lazy_q α_ref_q)
        (lazyRefreshSwapRationalKernel3 α_lazy_q α_ref_q) k = some T)
      (s q : ℕ),
      sharedFullBankSelectorBits 3 T.registerBits k ≤ q →
      s - 1 ≤ sharedReflectWorkCount T.registerBits q →
      3 ≤ 2 ^ s →
      ∀ (checked : Fin 3 → CheckedCompletion (2 ^ T.registerBits)),
        (∀ x : Fin 3, compileCheckedBlock T k x = some (checked x)) →
        (1 : ℝ) ≤ (N_ε : ℝ) * (α_ref_q : ℝ) →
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
                            (lazyRefreshSource swapSource3 swapLaw3
                              (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1)
                            (lazyRefreshLaw swapSource3 swapLaw3
                              (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1))^[m]) A)) -
                        Enc (((weightedLift
                          (lazyRefreshSource swapSource3 swapLaw3
                            (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1)
                          (lazyRefreshLaw swapSource3 swapLaw3
                            (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1))^[m + 1]) A)) / 2 ≤
                    δ_step) →
                δ_step ≤ (2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2)) →
                let S_lr := lazyRefreshSource swapSource3 swapLaw3 (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1
                let π_lr := lazyRefreshLaw swapSource3 swapLaw3 (α_lazy_q : ℝ) (α_ref_q : ℝ) hl0 hl1 hr0 hr1
                let S_lazy := lazySource swapSource3 (1 - (α_lazy_q : ℝ)) (sub_nonneg.mpr hl1) (sub_le_self 1 hl0)
                let π_lazy := lazyLaw swapSource3 (1 - (α_lazy_q : ℝ)) (sub_nonneg.mpr hl1) (sub_le_self 1 hl0) swapLaw3
                let r := T.registerBits
                let hn_r : 3 ≤ 2 ^ r :=
                  (compileTargets_endpoint 3 (lazyRefreshSwapRationalCoupling3 α_lazy_q α_ref_q)
                    (lazyRefreshSwapRationalKernel3 α_lazy_q α_ref_q) k T hT).2.2.2.2.1
                let w := allStatesBankWord s r q checked
                let U := allStatesBankIdealMatrix s r q checked
                let t := quantitativeMixingSteps N_ε 2 (K + 1)
                let K_comp := compiledStepKraus S_lr π_lr hn_r checked
                let K_ideal := idealStepKraus S_lr π_lr
                  (lazyRefreshSwapRationalKernel3 α_lazy_q α_ref_q) T
                (∀ (m : ℕ) (x y : Fin 3),
                  SourcePair.survival S_lr m x y ≤ if x = y then 0 else (1 - (α_ref_q : ℝ)) ^ m) ∧
                (IsRationalDetailedBalanced
                    (lazyRefreshSwapRationalKernel3 α_lazy_q α_ref_q) uniformRationalProb3 ∧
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
                (∀ B : Operator 3,
                  diagPart (((stepKrausChannel K_ideal)^[t]) (offDiagPart B)) = 0 ∧
                  diagPart (((stepKrausChannel K_ideal)^[t]) B) =
                    diagPart (((stepKrausChannel K_ideal)^[t]) (diagPart B)) ∧
                  diagPart (compiledCesaroChannel K_ideal t (offDiagPart B)) = 0 ∧
                  diagPart (compiledCesaroChannel K_ideal t B) =
                    diagPart (compiledCesaroChannel K_ideal t (diagPart B)) ∧
                  ((weightedLift S_lr π_lr)^[t]) (offDiagPart B) =
                    (((1 - (α_ref_q : ℝ)) ^ t : ℝ) : ℂ) • ((weightedLift S_lazy π_lazy)^[t]) (offDiagPart B) ∧
                  (Matrix.trace ((((weightedLift S_lr π_lr)^[t]) B).conjTranspose *
                      ((weightedLift S_lr π_lr)^[t]) B)).re =
                    (Matrix.trace
                      ((diagPart (((weightedLift S_lr π_lr)^[t]) (diagPart B))).conjTranspose *
                        diagPart (((weightedLift S_lr π_lr)^[t]) (diagPart B)))).re +
                      (Matrix.trace
                        ((offDiagPart (((weightedLift S_lr π_lr)^[t]) B)).conjTranspose *
                          offDiagPart (((weightedLift S_lr π_lr)^[t]) B))).re) ∧
                (∀ (B : Operator 3) (x y : Fin 3),
                  ‖(diagPart (((stepKrausChannel K_comp)^[t]) (offDiagPart B))) x y‖ ≤
                    ‖(((stepKrausChannel K_comp)^[t]) (offDiagPart B)) x y -
                      (((weightedLift S_lr π_lr)^[t]) (offDiagPart B)) x y‖ ∧
                  ‖(diagPart (((stepKrausChannel K_comp)^[t]) B)) x y -
                      (diagPart (((weightedLift S_lr π_lr)^[t]) (diagPart B))) x y‖ ≤
                    ‖(((stepKrausChannel K_comp)^[t]) B) x y -
                      (((weightedLift S_lr π_lr)^[t]) B) x y‖ ∧
                  ‖(offDiagPart (((stepKrausChannel K_comp)^[t]) (offDiagPart B))) x y -
                      (((1 - (α_ref_q : ℝ)) ^ t : ℝ) : ℂ) *
                        (offDiagPart (((weightedLift S_lazy π_lazy)^[t]) (offDiagPart B)) x y)‖ ≤
                    ‖(((stepKrausChannel K_comp)^[t]) (offDiagPart B)) x y -
                      (((weightedLift S_lr π_lr)^[t]) (offDiagPart B)) x y‖) ∧
                (∀ (δ_t : ℝ),
                  δ_t ≤ (t : ℝ) * ((2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2))) →
                  (∀ (B : Operator 3) (x y : Fin 3),
                    (∀ m ∈ Finset.range (t + 1),
                      ‖(((stepKrausChannel K_comp)^[m]) (offDiagPart B) -
                        ((weightedLift S_lr π_lr)^[m]) (offDiagPart B)) x y‖ ≤ δ_t) →
                    ‖(diagPart (compiledCesaroChannel K_comp t (offDiagPart B))) x y‖ ≤
                      (1 / 2 : ℝ) ^ (K + 1)) ∧
                  (∀ (B : Operator 3) (x y : Fin 3),
                    (∀ m ∈ Finset.range (t + 1),
                      ‖(((stepKrausChannel K_comp)^[m]) B -
                        ((weightedLift S_lr π_lr)^[m]) B) x y‖ ≤ δ_t) →
                    ‖(diagPart (compiledCesaroChannel K_comp t B)) x y -
                        (diagPart (cesaroLift S_lr π_lr t (diagPart B))) x y‖ ≤
                      (1 / 2 : ℝ) ^ (K + 1))) ∧
                ((∀ f : Fin 3 → ℝ,
                    dirichletForm S_lr swapLaw3.prob f =
                      (1 - (α_ref_q : ℝ)) * (1 - (α_lazy_q : ℝ)) * dirichletForm swapSource3 swapLaw3.prob f +
                        (α_ref_q : ℝ) * stationaryVariance swapLaw3.prob f ∧
                    (α_ref_q : ℝ) * stationaryVariance swapLaw3.prob f ≤ dirichletForm S_lr swapLaw3.prob f ∧
                    stationaryVariance swapLaw3.prob (iterKernelAct S_lr t f) ≤
                      (1 - (α_ref_q : ℝ)) ^ (2 * t) * stationaryVariance swapLaw3.prob f) ∧
                  (∀ {γ : ℝ},
                    (∀ g : Fin 3 → ℝ,
                      γ * stationaryVariance swapLaw3.prob g ≤ dirichletForm swapSource3 swapLaw3.prob g) →
                    ∀ f : Fin 3 → ℝ,
                      ((α_ref_q : ℝ) + (1 - (α_ref_q : ℝ)) * (1 - (α_lazy_q : ℝ)) * γ) *
                          stationaryVariance swapLaw3.prob f ≤
                        dirichletForm S_lr swapLaw3.prob f)))

/-! ## Part 2: Namespace Export Verification & Concrete `Fin 3` Regression Theorem -/

#check QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.sharedRationalDiagonalCoherenceDecoupling_master_synthesis
#check QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.sharedRationalDiagonalCoherenceDecoupling_master_synthesis
#check QuantumAlgorithmResearch.CouplingCPCharacterization.sharedRationalDiagonalCoherenceDecoupling_master_synthesis
#check QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern.sharedRationalDiagonalCoherenceDecoupling_master_synthesis

/-- Concrete `Fin 3` regression theorem exercising `norm_diagPart_sub_le`,
`norm_offDiagPart_sub_le`, `compiled_iterated_offDiagPart_leakage_to_diagPart_le`,
`compiled_iterated_diagPart_decoupling_approx`,
`compiled_cesaro_offDiagPart_leakage_to_diagPart_le`,
`compiled_cesaro_diagPart_decoupling_approx`, and
`compiled_iterated_lazyRefresh_offDiagPart_damping_approx` on `swapSource3`
with `(α_lazy_q, α_ref_q) = (1/4, 1/2)`. -/
theorem shared_rational_coherence_decoupling_swap3_example
    {r : ℕ} (K : Fin (2 ^ r) → Matrix (Fin 3) (Fin 3) ℂ)
    (t : ℕ) (A : Matrix (Fin 3) (Fin 3) ℂ) (x y : Fin 3) :
    let hl0 : 0 ≤ ((1 / 4 : ℚ) : ℝ) := by norm_num
    let hl1 : ((1 / 4 : ℚ) : ℝ) ≤ 1 := by norm_num
    let hr0 : 0 ≤ ((1 / 2 : ℚ) : ℝ) := by norm_num
    let hr1 : ((1 / 2 : ℚ) : ℝ) ≤ 1 := by norm_num
    let S_lr := lazyRefreshSource swapSource3 swapLaw3
      ((1 / 4 : ℚ) : ℝ) ((1 / 2 : ℚ) : ℝ) hl0 hl1 hr0 hr1
    let π_lr := lazyRefreshLaw swapSource3 swapLaw3
      ((1 / 4 : ℚ) : ℝ) ((1 / 2 : ℚ) : ℝ) hl0 hl1 hr0 hr1
    let S_lazy := lazySource swapSource3 (1 - ((1 / 4 : ℚ) : ℝ))
      (sub_nonneg.mpr hl1) (sub_le_self 1 hl0)
    let π_lazy := lazyLaw swapSource3 (1 - ((1 / 4 : ℚ) : ℝ))
      (sub_nonneg.mpr hl1) (sub_le_self 1 hl0) swapLaw3
    ‖diagPart A x y - diagPart (1 : Matrix (Fin 3) (Fin 3) ℂ) x y‖ ≤
      ‖A x y - (1 : Matrix (Fin 3) (Fin 3) ℂ) x y‖ ∧
    ‖offDiagPart A x y - offDiagPart (1 : Matrix (Fin 3) (Fin 3) ℂ) x y‖ ≤
      ‖A x y - (1 : Matrix (Fin 3) (Fin 3) ℂ) x y‖ ∧
    ‖(diagPart (((stepKrausChannel K)^[t]) (offDiagPart A))) x y‖ ≤
      ‖(((stepKrausChannel K)^[t]) (offDiagPart A)) x y -
        (((weightedLift S_lr π_lr)^[t]) (offDiagPart A)) x y‖ ∧
    ‖(diagPart (((stepKrausChannel K)^[t]) A)) x y -
        (diagPart (((weightedLift S_lr π_lr)^[t]) (diagPart A))) x y‖ ≤
      ‖(((stepKrausChannel K)^[t]) A) x y -
        (((weightedLift S_lr π_lr)^[t]) A) x y‖ ∧
    ‖(diagPart (compiledCesaroChannel K t (offDiagPart A))) x y‖ ≤
      ‖(compiledCesaroChannel K t (offDiagPart A)) x y -
        (cesaroLift S_lr π_lr t (offDiagPart A)) x y‖ ∧
    ‖(diagPart (compiledCesaroChannel K t A)) x y -
        (diagPart (cesaroLift S_lr π_lr t (diagPart A))) x y‖ ≤
      ‖(compiledCesaroChannel K t A) x y -
        (cesaroLift S_lr π_lr t A) x y‖ ∧
    ‖(offDiagPart (((stepKrausChannel K)^[t]) (offDiagPart A))) x y -
        (((1 - ((1 / 2 : ℚ) : ℝ)) ^ t : ℝ) : ℂ) *
          (offDiagPart (((weightedLift S_lazy π_lazy)^[t]) (offDiagPart A)) x y)‖ ≤
      ‖(((stepKrausChannel K)^[t]) (offDiagPart A)) x y -
        (((weightedLift S_lr π_lr)^[t]) (offDiagPart A)) x y‖ := by
  dsimp only
  refine ⟨norm_diagPart_sub_le A 1 x y, norm_offDiagPart_sub_le A 1 x y,
    compiled_iterated_offDiagPart_leakage_to_diagPart_le _ _ K t A x y,
    compiled_iterated_diagPart_decoupling_approx _ _ K t A x y,
    compiled_cesaro_offDiagPart_leakage_to_diagPart_le _ _ K t A x y,
    compiled_cesaro_diagPart_decoupling_approx _ _ K t A x y,
    (compiled_iterated_lazyRefresh_offDiagPart_damping_approx
      swapSource3 swapLaw3 ((1 / 4 : ℚ) : ℝ) ((1 / 2 : ℚ) : ℝ)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) K t A x y).1⟩

/-! ## Part 3: Axiom Audit -/

#print axioms norm_diagPart_sub_eq
#print axioms norm_diagPart_sub_le
#print axioms norm_offDiagPart_sub_eq
#print axioms norm_offDiagPart_sub_le
#print axioms norm_diagPart_entry_le_of_entry_le
#print axioms norm_offDiagPart_entry_le_of_entry_le
#print axioms diagPart_stepKrausChannel_idealStepKraus_offDiagPart_eq_zero
#print axioms diagPart_stepKrausChannel_idealStepKraus_iterate_offDiagPart_eq_zero
#print axioms diagPart_stepKrausChannel_idealStepKraus_iterate_eq_diagPart
#print axioms diagPart_compiledCesaroChannel_idealStepKraus_offDiagPart_eq_zero
#print axioms diagPart_compiledCesaroChannel_idealStepKraus_eq_diagPart
#print axioms compiled_iterated_offDiagPart_leakage_to_diagPart_le
#print axioms compiled_iterated_diagPart_decoupling_approx
#print axioms compiled_cesaro_offDiagPart_leakage_to_diagPart_le
#print axioms compiled_cesaro_diagPart_decoupling_approx
#print axioms compiled_cesaro_coherence_leakage_precision_budget
#print axioms compiled_cesaro_diagPart_decoupling_precision_budget
#print axioms compiled_iterated_refresh_offDiagPart_damping_approx
#print axioms compiled_iterated_lazyRefresh_offDiagPart_damping_approx
#print axioms sharedRationalDiagonalCoherenceDecoupling_master_synthesis
#print axioms sharedRationalRefreshSwap3_coherence_decoupling_synthesis
#print axioms shared_rational_coherence_decoupling_swap3_example

end QuantumAlgorithmResearchTests.CouplingCPSharedRationalDecouplingRegression
