import QuantumAlgorithmResearch.CouplingCPCharacterization.SharedRationalCesaroAndProjectorSynthesis
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.AdaptiveCP.BranchTrace

/-! # Regression tests for `SharedRationalCesaroAndProjectorSynthesis`

Strict regression coverage (`set_option warningAsError true`, `set_option autoImplicit false`)
for Wave 15A (`SharedRationalCesaroAndProjectorSynthesis.lean`):
1. Type-signature `#check` assertions for all 26 exported declarations across
   `QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern`,
   `QuantumAlgorithmResearch.CouplingCPCharacterization.General.SharedRationalChannel`,
   `QuantumAlgorithmResearch.CouplingCPCharacterization.General`,
   `QuantumAlgorithmResearch.CouplingCPCharacterization`, and
   `QuantumAlgorithmResearch.CouplingCPCharacterization.RationalLDL`.
2. Concrete `Fin 3` regression theorem `shared_rational_cesaro_and_projector_swap3_example`
   exercising `stationaryProjector_of_coalescingRationalCast`,
   `cesaroLift_of_coalescingRationalCast`, `compiledCesaroChannel_sub_stepKrausChannel_compiledCesaroChannel`,
   `cesaroLift_diagonal_kms_symmetry_mul`, and pure-phase Cesàro geometric contraction on `swapSource3`.
3. `#print axioms` audit on all 26 module declarations and the concrete regression theorem.
-/

namespace QuantumAlgorithmResearchTests.CouplingCPSharedRationalCesaroRegression

set_option autoImplicit false
set_option warningAsError true


open QuantumAlgorithmResearch.CouplingCPCharacterization
open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.DyadicPattern
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.SharedRationalChannel
open QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralSpectralContractionAndVarianceBridge
open QuantumAlgorithmResearch.CouplingCPCharacterization.GeneralCesaroMixingAndProjectorSynthesis
open QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
open QuantumAlgorithmResearch.CouplingCPCharacterization.RationalLDL
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator Kronecker ComplexOrder

/-! ## Part 1: Type-Signature `#check` Assertions -/

#check (cesaroChannelMap :
  ∀ {n : ℕ},
    (ℕ → Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ) →
    ℕ → Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ)

#check (compiledCesaroChannel :
  ∀ {n r : ℕ},
    (Fin (2 ^ r) → Matrix (Fin n) (Fin n) ℂ) →
    ℕ → Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ)

#check (compiledCesaroChannel_eq_cesaroChannelMap :
  ∀ {n r : ℕ}
    (K : Fin (2 ^ r) → Matrix (Fin n) (Fin n) ℂ)
    (t : ℕ) (A : Matrix (Fin n) (Fin n) ℂ),
    compiledCesaroChannel K t A =
      cesaroChannelMap (fun s => (stepKrausChannel K)^[s]) t A)

#check (cesaroChannelMap_zero :
  ∀ {n : ℕ}
    (Φ : ℕ → Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ)
    (A : Matrix (Fin n) (Fin n) ℂ),
    cesaroChannelMap Φ 0 A = Φ 0 A)

#check (cesaroChannelMap_weightedLift_eq_cesaroLift :
  ∀ {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (t : ℕ) (A : Matrix (Fin n) (Fin n) ℂ),
    cesaroChannelMap (fun s => (weightedLift S π)^[s]) t A = cesaroLift S π t A)

#check (compiledCesaroChannel_zero :
  ∀ {n r : ℕ}
    (K : Fin (2 ^ r) → Matrix (Fin n) (Fin n) ℂ)
    (A : Matrix (Fin n) (Fin n) ℂ),
    compiledCesaroChannel K 0 A = A)

#check (compiledCesaroChannel_idealStepKraus_eq_cesaroLift :
  ∀ {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ),
    (∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y) →
    (∀ a x, (P a x : ℝ) = S.kernel a x) →
    ∀ (k : ℕ) (T : RoundedTargets n),
      compileTargets n C P k = some T →
      ∀ (t : ℕ) (A : Matrix (Fin n) (Fin n) ℂ),
        compiledCesaroChannel (idealStepKraus S π P T) t A = cesaroLift S π t A)

#check (compiledCesaroChannel_sharedBankStepKraus_allStatesBankIdealMatrix_eq :
  ∀ {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    {s r q : ℕ},
    s - 1 ≤ sharedReflectWorkCount r q →
    n ≤ 2 ^ s →
    ∀ (hn_r : n ≤ 2 ^ r)
      (dirsOf : Fin n → CheckedCompletion (2 ^ r)),
      (∀ x : Fin n, ∀ d ∈ (dirsOf x).block.directions,
        (1 / 2 : ℚ) ≤ ∑ j : Fin (2 ^ r), (d.get j) ^ 2) →
      ∀ (t : ℕ) (A : Matrix (Fin n) (Fin n) ℂ),
        compiledCesaroChannel
            (sharedBankStepKraus S π s r q hn_r (allStatesBankIdealMatrix s r q dirsOf)) t A =
          compiledCesaroChannel (compiledStepKraus S π hn_r dirsOf) t A)

#check (compiledCesaroChannel_conjTranspose :
  ∀ {n r : ℕ}
    (K : Fin (2 ^ r) → Matrix (Fin n) (Fin n) ℂ)
    (t : ℕ) (A : Matrix (Fin n) (Fin n) ℂ),
    (compiledCesaroChannel K t A).conjTranspose =
      compiledCesaroChannel K t A.conjTranspose)

#check (compiledCesaroChannel_isHermitian :
  ∀ {n r : ℕ}
    (K : Fin (2 ^ r) → Matrix (Fin n) (Fin n) ℂ)
    (t : ℕ) {A : Matrix (Fin n) (Fin n) ℂ},
    A.IsHermitian → (compiledCesaroChannel K t A).IsHermitian)

#check (compiledCesaroChannel_transpose :
  ∀ {n r : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (hn_r : n ≤ 2 ^ r) (dirsOf : Fin n → CheckedCompletion (2 ^ r))
    (t : ℕ) (A : Matrix (Fin n) (Fin n) ℂ),
    (compiledCesaroChannel (compiledStepKraus S π hn_r dirsOf) t A).transpose =
      compiledCesaroChannel (compiledStepKraus S π hn_r dirsOf) t A.transpose)

#check (stepKrausChannel_add :
  ∀ {n r : ℕ}
    (K : Fin (2 ^ r) → Matrix (Fin n) (Fin n) ℂ)
    (A B : Matrix (Fin n) (Fin n) ℂ),
    stepKrausChannel K (A + B) = stepKrausChannel K A + stepKrausChannel K B)

#check (stepKrausChannel_smul :
  ∀ {n r : ℕ}
    (K : Fin (2 ^ r) → Matrix (Fin n) (Fin n) ℂ)
    (c : ℂ) (A : Matrix (Fin n) (Fin n) ℂ),
    stepKrausChannel K (c • A) = c • stepKrausChannel K A)

#check (stepKrausChannel_sum_range_iterate :
  ∀ {n r : ℕ}
    (K : Fin (2 ^ r) → Matrix (Fin n) (Fin n) ℂ)
    (t : ℕ) (A : Matrix (Fin n) (Fin n) ℂ),
    stepKrausChannel K (∑ s ∈ Finset.range (t + 1), ((stepKrausChannel K)^[s]) A) =
      ∑ s ∈ Finset.range (t + 1), ((stepKrausChannel K)^[s + 1]) A)

#check (sum_range_iterate_sub_stepKrausChannel_sum :
  ∀ {n r : ℕ}
    (K : Fin (2 ^ r) → Matrix (Fin n) (Fin n) ℂ)
    (t : ℕ) (A : Matrix (Fin n) (Fin n) ℂ),
    (∑ s ∈ Finset.range (t + 1), ((stepKrausChannel K)^[s]) A) -
        stepKrausChannel K (∑ s ∈ Finset.range (t + 1), ((stepKrausChannel K)^[s]) A) =
      A - ((stepKrausChannel K)^[t + 1]) A)

#check (compiledCesaroChannel_sub_stepKrausChannel_compiledCesaroChannel :
  ∀ {n r : ℕ}
    (K : Fin (2 ^ r) → Matrix (Fin n) (Fin n) ℂ)
    (t : ℕ) (A : Matrix (Fin n) (Fin n) ℂ),
    compiledCesaroChannel K t A -
        stepKrausChannel K (compiledCesaroChannel K t A) =
      (((t + 1 : ℝ)⁻¹ : ℝ) : ℂ) • (A - ((stepKrausChannel K)^[t + 1]) A))

#check (cesaroLift_diagonal_kms_symmetry_mul :
  ∀ {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S),
    S.DetailedBalanced π.prob →
    ∀ (t : ℕ) (a x : Fin n),
      (π.prob x : ℂ) * cesaroLift S π t (Matrix.single x x (1 : ℂ)) a a =
        (π.prob a : ℂ) * cesaroLift S π t (Matrix.single a a (1 : ℂ)) x x)

#check (cesaroChannelMap_sub_cesaroLift_apply :
  ∀ {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (Ψ : ℕ → Operator n → Operator n) (t : ℕ)
    (A : Operator n) (x y : Fin n),
    (cesaroChannelMap Ψ t A - cesaroLift S π t A) x y =
      (((t + 1 : ℝ)⁻¹ : ℝ) : ℂ) *
        ∑ s ∈ Finset.range (t + 1), (Ψ s A - ((weightedLift S π)^[s]) A) x y)

#check (cesaroChannelMap_entry_approx :
  ∀ {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (Ψ : ℕ → Operator n → Operator n) (t : ℕ) (δ_t : ℝ)
    (A : Operator n) (x y : Fin n),
    (∀ s ∈ Finset.range (t + 1),
      ‖(Ψ s A - ((weightedLift S π)^[s]) A) x y‖ ≤ δ_t) →
    ‖(cesaroChannelMap Ψ t A - cesaroLift S π t A) x y‖ ≤ δ_t)

#check (cesaroChannelMap_trace_approx :
  ∀ {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (Ψ : ℕ → Operator n → Operator n) (t : ℕ) (δ_t : ℝ)
    (A : Operator n),
    (∀ (x : Fin n), ∀ s ∈ Finset.range (t + 1),
      ‖(Ψ s A - ((weightedLift S π)^[s]) A) x x‖ ≤ δ_t) →
    ‖Matrix.trace (cesaroChannelMap Ψ t A) - Matrix.trace A‖ ≤ (n : ℝ) * δ_t)

#check (cesaroChannelMap_diagonal_kms_approx :
  ∀ {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S),
    S.DetailedBalanced π.prob →
    ∀ (Ψ : ℕ → Operator n → Operator n) (t : ℕ) (δ_t : ℝ)
      (a x : Fin n),
      (∀ s ∈ Finset.range (t + 1),
        ‖(Ψ s (Matrix.single x x (1 : ℂ)) -
          ((weightedLift S π)^[s]) (Matrix.single x x (1 : ℂ))) a a‖ ≤ δ_t) →
      (∀ s ∈ Finset.range (t + 1),
        ‖(Ψ s (Matrix.single a a (1 : ℂ)) -
          ((weightedLift S π)^[s]) (Matrix.single a a (1 : ℂ))) x x‖ ≤ δ_t) →
      ‖(π.prob x : ℂ) * cesaroChannelMap Ψ t (Matrix.single x x (1 : ℂ)) a a -
        (π.prob a : ℂ) * cesaroChannelMap Ψ t (Matrix.single a a (1 : ℂ)) x x‖ ≤
        (‖(π.prob x : ℂ)‖ + ‖(π.prob a : ℂ)‖) * δ_t)

#check (cesaroChannelMap_precision_budget :
  ∀ {n : ℕ}
    (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    {t B_M K k : ℕ},
    trajectoryCompilationPrecision t B_M K ≤ k →
    ∀ (Ψ : ℕ → Operator n → Operator n) (δ_t : ℝ),
      δ_t ≤ (t : ℝ) * ((2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2))) →
      (∀ (A : Operator n) (x y : Fin n),
        (∀ s ∈ Finset.range (t + 1),
          ‖(Ψ s A - ((weightedLift S π)^[s]) A) x y‖ ≤ δ_t) →
        ‖(cesaroChannelMap Ψ t A - cesaroLift S π t A) x y‖ ≤ (1 / 2 : ℝ) ^ (K + 1)) ∧
      (∀ (A : Operator n),
        (∀ (x : Fin n), ∀ s ∈ Finset.range (t + 1),
          ‖(Ψ s A - ((weightedLift S π)^[s]) A) x x‖ ≤ δ_t) →
        ‖Matrix.trace (cesaroChannelMap Ψ t A) - Matrix.trace A‖ ≤
          (n : ℝ) * (1 / 2 : ℝ) ^ (K + 1) ∧
        ‖Matrix.trace (cesaroChannelMap Ψ t A) - Matrix.trace A‖ ≤
          (n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ (K + 1)) ∧
      (S.DetailedBalanced π.prob →
        ∀ a x : Fin n,
          (∀ s ∈ Finset.range (t + 1),
            ‖(Ψ s (Matrix.single x x (1 : ℂ)) -
              ((weightedLift S π)^[s]) (Matrix.single x x (1 : ℂ))) a a‖ ≤ δ_t) →
          (∀ s ∈ Finset.range (t + 1),
            ‖(Ψ s (Matrix.single a a (1 : ℂ)) -
              ((weightedLift S π)^[s]) (Matrix.single a a (1 : ℂ))) x x‖ ≤ δ_t) →
          ‖(π.prob x : ℂ) * cesaroChannelMap Ψ t (Matrix.single x x (1 : ℂ)) a a -
            (π.prob a : ℂ) * cesaroChannelMap Ψ t (Matrix.single a a (1 : ℂ)) x x‖ ≤
            (‖(π.prob x : ℂ)‖ + ‖(π.prob a : ℂ)‖) * (1 / 2 : ℝ) ^ (K + 1)))

#check (stationaryProjector_of_coalescingRationalCast :
  ∀ {n : ℕ}
    (S_coal : CouplingSource (Fin n)) (π_coal : StationaryLaw S_coal)
    (π_q : Fin n → ℚ),
    (∀ x : Fin n, (π_q x : ℝ) = π_coal.prob x) →
    (∀ a b x y : Fin n,
      (coalescingRationalCoupling π_q a b x y : ℝ) = S_coal.coupling a b x y) →
    ∀ A : Matrix (Fin n) (Fin n) ℂ,
      weightedLift S_coal π_coal A = stationaryProjector π_coal A)

#check (cesaroLift_of_coalescingRationalCast :
  ∀ {n : ℕ}
    (S_coal : CouplingSource (Fin n)) (π_coal : StationaryLaw S_coal)
    (π_q : Fin n → ℚ),
    (∀ x : Fin n, (π_q x : ℝ) = π_coal.prob x) →
    (∀ a b x y : Fin n,
      (coalescingRationalCoupling π_q a b x y : ℝ) = S_coal.coupling a b x y) →
    ∀ (t : ℕ) (A : Matrix (Fin n) (Fin n) ℂ),
      cesaroLift S_coal π_coal t A =
        (((t + 1 : ℝ)⁻¹ : ℝ) : ℂ) • (A + (t : ℂ) • stationaryProjector π_coal A))

#check (sharedRationalCesaroAndProjector_master_synthesis :
  ∀ {R : Type*} [Fintype R] [DecidableEq R]
    {n D : ℕ} (S : CouplingSource (Fin n)) (π : StationaryLaw S),
    CompletelyPositive (weightedMap S π) →
    ∀ (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ)
      (π_q : Fin n → ℚ),
      (∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y) →
      (∀ a x, (P a x : ℝ) = S.kernel a x) →
      (∀ x, (π_q x : ℝ) = π.prob x) →
      IsRationalDetailedBalanced P π_q →
      ∀ (α_q : ℚ) (hα0 : 0 ≤ (α_q : ℝ)) (hα1 : (α_q : ℝ) ≤ 1)
        {N_ε B_c B_M K k : ℕ},
        trajectoryCompilationPrecision (quantitativeMixingSteps N_ε B_c (K + 1)) B_M K ≤ k →
        ∀ (T : RoundedTargets n)
          (hT : compileTargets n (refreshRationalCoupling C π_q α_q)
            (refreshRationalKernel P π_q α_q) k = some T)
          (s q : ℕ),
          sharedFullBankSelectorBits n T.registerBits k ≤ q →
          s - 1 ≤ sharedReflectWorkCount T.registerBits q →
          n ≤ 2 ^ s →
          ∀ (checked : Fin n → CheckedCompletion (2 ^ T.registerBits)),
            (∀ x : Fin n, compileCheckedBlock T k x = some (checked x)) →
            (1 : ℝ) ≤ (N_ε : ℝ) * (α_q : ℝ) →
            ∀ {C_dom : ℝ}, 0 ≤ C_dom → C_dom ≤ (2 : ℝ) ^ B_c →
              (∀ x : Fin n, 1 ≤ C_dom * π.prob x) →
              ∀ (A : Operator n), A.PosSemidef → Matrix.trace A = 1 →
                ∀ (Enc : Operator n →ₗ[ℂ] Operator D),
                  (∀ B : Operator n, Matrix.traceNorm (Enc B) = Matrix.traceNorm B) →
                  ∀ (Φ_step : Operator D →ₗ[ℂ] Operator D),
                    (∀ X : Operator D, Matrix.traceNorm (Φ_step X) ≤ Matrix.traceNorm X) →
                    ∀ (δ_step : ℝ),
                      (∀ m : ℕ,
                        Matrix.traceNorm
                            (Φ_step
                                (Enc (((weightedLift (refreshSource S π (α_q : ℝ) hα0 hα1)
                                  (refreshLaw S π (α_q : ℝ) hα0 hα1))^[m]) A)) -
                              Enc (((weightedLift (refreshSource S π (α_q : ℝ) hα0 hα1)
                                (refreshLaw S π (α_q : ℝ) hα0 hα1))^[m + 1]) A)) / 2 ≤
                          δ_step) →
                      δ_step ≤ (2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2)) →
                      let S_ref := refreshSource S π (α_q : ℝ) hα0 hα1
                      let π_ref := refreshLaw S π (α_q : ℝ) hα0 hα1
                      let r := T.registerBits
                      let hn_r : n ≤ 2 ^ r :=
                        (compileTargets_endpoint n (refreshRationalCoupling C π_q α_q)
                          (refreshRationalKernel P π_q α_q) k T hT).2.2.2.2.1
                      let w := allStatesBankWord s r q checked
                      let U := allStatesBankIdealMatrix s r q checked
                      let t := quantitativeMixingSteps N_ε B_c (K + 1)
                      let K_comp := compiledStepKraus S_ref π_ref hn_r checked
                      let K_ideal := idealStepKraus S_ref π_ref (refreshRationalKernel P π_q α_q) T
                      (IsRationalDetailedBalanced (refreshRationalKernel P π_q α_q) π_q ∧
                        S_ref.DetailedBalanced π.prob ∧
                        CompletelyPositive (weightedMap S_ref π_ref)) ∧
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
                              |compiledStepCoupling S_ref hn_r checked a b x y - S_ref.coupling a b x y|) ≤
                            (1 / 2 : ℝ) ^ (K + 1)) ∧
                        (t : ℝ) * δ_step ≤ (1 / 2 : ℝ) ^ (K + 1) ∧
                        Matrix.traceNorm (((weightedLift S_ref π_ref)^[t]) A - sourceTarget π) / 2 ≤
                          (1 / 2 : ℝ) ^ (K + 1) ∧
                        Matrix.traceNorm ((Φ_step^[t]) (Enc A) - Enc (sourceTarget π)) / 2 ≤
                          (1 / 2 : ℝ) ^ K) ∧
                      (compiledCesaroChannel K_ideal t A = cesaroLift S_ref π_ref t A ∧
                        (∀ B : Operator n,
                          (compiledCesaroChannel K_comp t B).conjTranspose =
                            compiledCesaroChannel K_comp t B.conjTranspose ∧
                          (compiledCesaroChannel K_comp t B).transpose =
                            compiledCesaroChannel K_comp t B.transpose ∧
                          compiledCesaroChannel K_comp t B -
                              stepKrausChannel K_comp (compiledCesaroChannel K_comp t B) =
                            (((t + 1 : ℝ)⁻¹ : ℝ) : ℂ) • (B - ((stepKrausChannel K_comp)^[t + 1]) B))) ∧
                      (∀ B : Operator n,
                        weightedLift S_ref π_ref B =
                          ((1 - (α_q : ℝ) : ℝ) : ℂ) • weightedLift S π B +
                            (α_q : ℂ) • stationaryProjector π B ∧
                        stationaryProjector π_ref (cesaroLift S_ref π_ref t B) =
                          stationaryProjector π_ref B ∧
                        Matrix.trace (cesaroLift S_ref π_ref t B) = Matrix.trace B ∧
                        cesaroLift S_ref π_ref t B -
                            weightedLift S_ref π_ref (cesaroLift S_ref π_ref t B) =
                          (((t + 1 : ℝ)⁻¹ : ℝ) : ℂ) •
                            (B - ((weightedLift S_ref π_ref)^[t + 1]) B)) ∧
                      (∀ (Ψ : ℕ → Operator n → Operator n) (δ_t : ℝ),
                        δ_t ≤ (t : ℝ) * ((2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2))) →
                        (∀ (B : Operator n) (x y : Fin n),
                          (∀ m ∈ Finset.range (t + 1),
                            ‖(Ψ m B - ((weightedLift S_ref π_ref)^[m]) B) x y‖ ≤ δ_t) →
                          ‖(cesaroChannelMap Ψ t B - cesaroLift S_ref π_ref t B) x y‖ ≤
                            (1 / 2 : ℝ) ^ (K + 1)) ∧
                        (∀ B : Operator n,
                          (∀ (x : Fin n), ∀ m ∈ Finset.range (t + 1),
                            ‖(Ψ m B - ((weightedLift S_ref π_ref)^[m]) B) x x‖ ≤ δ_t) →
                          ‖Matrix.trace (cesaroChannelMap Ψ t B) - Matrix.trace B‖ ≤
                            (n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ (K + 1)) ∧
                        (∀ a x : Fin n,
                          (∀ m ∈ Finset.range (t + 1),
                            ‖(Ψ m (Matrix.single x x (1 : ℂ)) -
                              ((weightedLift S_ref π_ref)^[m]) (Matrix.single x x (1 : ℂ))) a a‖ ≤ δ_t) →
                          (∀ m ∈ Finset.range (t + 1),
                            ‖(Ψ m (Matrix.single a a (1 : ℂ)) -
                              ((weightedLift S_ref π_ref)^[m]) (Matrix.single a a (1 : ℂ))) x x‖ ≤ δ_t) →
                          ‖(π.prob x : ℂ) * cesaroChannelMap Ψ t (Matrix.single x x (1 : ℂ)) a a -
                            (π.prob a : ℂ) * cesaroChannelMap Ψ t (Matrix.single a a (1 : ℂ)) x x‖ ≤
                            (‖(π.prob x : ℂ)‖ + ‖(π.prob a : ℂ)‖) * (1 / 2 : ℝ) ^ (K + 1))) ∧
                      ((∀ f : Fin n → ℝ,
                          (α_q : ℝ) * stationaryVariance π.prob f ≤ dirichletForm S_ref π.prob f ∧
                          stationaryVariance π.prob (iterKernelAct S_ref t f) ≤
                            (1 - (α_q : ℝ)) ^ (2 * t) * stationaryVariance π.prob f) ∧
                        (∀ z : Fin n → ℂ, UnitPhases z →
                          weightedLift S π (phaseProjector π z) = phaseProjector π z →
                          cesaroLift S_ref π_ref t (phaseProjector π z - sourceTarget π) =
                            ((((t + 1 : ℝ)⁻¹ *
                              ∑ m ∈ Finset.range (t + 1), (1 - (α_q : ℝ)) ^ m : ℝ)) : ℂ) •
                              (phaseProjector π z - sourceTarget π))))

#check (sharedRationalRefreshSwap3_cesaro_and_projector_synthesis :
  ∀ {R : Type*} [Fintype R] [DecidableEq R]
    {D : ℕ} (α_q : ℚ) (hα0 : 0 ≤ (α_q : ℝ)) (hα1 : (α_q : ℝ) ≤ 1)
    {N_ε B_M K k : ℕ},
    trajectoryCompilationPrecision (quantitativeMixingSteps N_ε 2 (K + 1)) B_M K ≤ k →
    ∀ (T : RoundedTargets 3)
      (hT : compileTargets 3 (refreshSwapRationalCoupling3 α_q)
        (refreshSwapRationalKernel3 α_q) k = some T)
      (s q : ℕ),
      sharedFullBankSelectorBits 3 T.registerBits k ≤ q →
      s - 1 ≤ sharedReflectWorkCount T.registerBits q →
      3 ≤ 2 ^ s →
      ∀ (checked : Fin 3 → CheckedCompletion (2 ^ T.registerBits)),
        (∀ x : Fin 3, compileCheckedBlock T k x = some (checked x)) →
        (1 : ℝ) ≤ (N_ε : ℝ) * (α_q : ℝ) →
        ∀ (A : Operator 3), A.PosSemidef → Matrix.trace A = 1 →
          ∀ (Enc : Operator 3 →ₗ[ℂ] Operator D),
            (∀ B : Operator 3, Matrix.traceNorm (Enc B) = Matrix.traceNorm B) →
            ∀ (Φ_step : Operator D →ₗ[ℂ] Operator D),
              (∀ X : Operator D, Matrix.traceNorm (Φ_step X) ≤ Matrix.traceNorm X) →
              ∀ (δ_step : ℝ),
                (∀ m : ℕ,
                  Matrix.traceNorm
                      (Φ_step
                          (Enc (((weightedLift (refreshSource swapSource3 swapLaw3 (α_q : ℝ) hα0 hα1)
                            (refreshLaw swapSource3 swapLaw3 (α_q : ℝ) hα0 hα1))^[m]) A)) -
                        Enc (((weightedLift (refreshSource swapSource3 swapLaw3 (α_q : ℝ) hα0 hα1)
                          (refreshLaw swapSource3 swapLaw3 (α_q : ℝ) hα0 hα1))^[m + 1]) A)) / 2 ≤
                    δ_step) →
                δ_step ≤ (2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2)) →
                let S_ref := refreshSource swapSource3 swapLaw3 (α_q : ℝ) hα0 hα1
                let π_ref := refreshLaw swapSource3 swapLaw3 (α_q : ℝ) hα0 hα1
                let r := T.registerBits
                let hn_r : 3 ≤ 2 ^ r :=
                  (compileTargets_endpoint 3 (refreshSwapRationalCoupling3 α_q)
                    (refreshSwapRationalKernel3 α_q) k T hT).2.2.2.2.1
                let w := allStatesBankWord s r q checked
                let U := allStatesBankIdealMatrix s r q checked
                let t := quantitativeMixingSteps N_ε 2 (K + 1)
                let K_comp := compiledStepKraus S_ref π_ref hn_r checked
                let K_ideal := idealStepKraus S_ref π_ref (refreshSwapRationalKernel3 α_q) T
                (∀ (m : ℕ) (x y : Fin 3),
                  SourcePair.survival S_ref m x y = if x = y then 0 else (1 - (α_q : ℝ)) ^ m) ∧
                (IsRationalDetailedBalanced (refreshSwapRationalKernel3 α_q) uniformRationalProb3 ∧
                  S_ref.DetailedBalanced swapLaw3.prob ∧
                  CompletelyPositive (weightedMap S_ref π_ref)) ∧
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
                        |compiledStepCoupling S_ref hn_r checked a b x y - S_ref.coupling a b x y|) ≤
                      (1 / 2 : ℝ) ^ (K + 1)) ∧
                  (t : ℝ) * δ_step ≤ (1 / 2 : ℝ) ^ (K + 1) ∧
                  Matrix.traceNorm (((weightedLift S_ref π_ref)^[t]) A - sourceTarget swapLaw3) / 2 ≤
                    (1 / 2 : ℝ) ^ (K + 1) ∧
                  Matrix.traceNorm ((Φ_step^[t]) (Enc A) - Enc (sourceTarget swapLaw3)) / 2 ≤
                    (1 / 2 : ℝ) ^ K) ∧
                (compiledCesaroChannel K_ideal t A = cesaroLift S_ref π_ref t A ∧
                  (∀ B : Operator 3,
                    (compiledCesaroChannel K_comp t B).conjTranspose =
                      compiledCesaroChannel K_comp t B.conjTranspose ∧
                    (compiledCesaroChannel K_comp t B).transpose =
                      compiledCesaroChannel K_comp t B.transpose ∧
                    compiledCesaroChannel K_comp t B -
                        stepKrausChannel K_comp (compiledCesaroChannel K_comp t B) =
                      (((t + 1 : ℝ)⁻¹ : ℝ) : ℂ) • (B - ((stepKrausChannel K_comp)^[t + 1]) B))) ∧
                (∀ B : Operator 3,
                  weightedLift S_ref π_ref B =
                    ((1 - (α_q : ℝ) : ℝ) : ℂ) • weightedLift swapSource3 swapLaw3 B +
                      (α_q : ℂ) • stationaryProjector swapLaw3 B ∧
                  stationaryProjector π_ref (cesaroLift S_ref π_ref t B) =
                    stationaryProjector π_ref B ∧
                  Matrix.trace (cesaroLift S_ref π_ref t B) = Matrix.trace B ∧
                  cesaroLift S_ref π_ref t B -
                      weightedLift S_ref π_ref (cesaroLift S_ref π_ref t B) =
                    (((t + 1 : ℝ)⁻¹ : ℝ) : ℂ) •
                      (B - ((weightedLift S_ref π_ref)^[t + 1]) B)) ∧
                (∀ (Ψ : ℕ → Operator 3 → Operator 3) (δ_t : ℝ),
                  δ_t ≤ (t : ℝ) * ((2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2))) →
                  (∀ (B : Operator 3) (x y : Fin 3),
                    (∀ m ∈ Finset.range (t + 1),
                      ‖(Ψ m B - ((weightedLift S_ref π_ref)^[m]) B) x y‖ ≤ δ_t) →
                    ‖(cesaroChannelMap Ψ t B - cesaroLift S_ref π_ref t B) x y‖ ≤
                      (1 / 2 : ℝ) ^ (K + 1)) ∧
                  (∀ B : Operator 3,
                    (∀ (x : Fin 3), ∀ m ∈ Finset.range (t + 1),
                      ‖(Ψ m B - ((weightedLift S_ref π_ref)^[m]) B) x x‖ ≤ δ_t) →
                    ‖Matrix.trace (cesaroChannelMap Ψ t B) - Matrix.trace B‖ ≤
                      (3 : ℝ) ^ 2 * (1 / 2 : ℝ) ^ (K + 1)) ∧
                  (∀ a x : Fin 3,
                    (∀ m ∈ Finset.range (t + 1),
                      ‖(Ψ m (Matrix.single x x (1 : ℂ)) -
                        ((weightedLift S_ref π_ref)^[m]) (Matrix.single x x (1 : ℂ))) a a‖ ≤ δ_t) →
                    (∀ m ∈ Finset.range (t + 1),
                      ‖(Ψ m (Matrix.single a a (1 : ℂ)) -
                        ((weightedLift S_ref π_ref)^[m]) (Matrix.single a a (1 : ℂ))) x x‖ ≤ δ_t) →
                    ‖(swapLaw3.prob x : ℂ) * cesaroChannelMap Ψ t (Matrix.single x x (1 : ℂ)) a a -
                      (swapLaw3.prob a : ℂ) * cesaroChannelMap Ψ t (Matrix.single a a (1 : ℂ)) x x‖ ≤
                      (‖(swapLaw3.prob x : ℂ)‖ + ‖(swapLaw3.prob a : ℂ)‖) * (1 / 2 : ℝ) ^ (K + 1))) ∧
                ((∀ f : Fin 3 → ℝ,
                    (α_q : ℝ) * stationaryVariance swapLaw3.prob f ≤ dirichletForm S_ref swapLaw3.prob f ∧
                    stationaryVariance swapLaw3.prob (iterKernelAct S_ref t f) ≤
                      (1 - (α_q : ℝ)) ^ (2 * t) * stationaryVariance swapLaw3.prob f) ∧
                  (∀ z : Fin 3 → ℂ, UnitPhases z →
                    weightedLift swapSource3 swapLaw3 (phaseProjector swapLaw3 z) = phaseProjector swapLaw3 z →
                    cesaroLift S_ref π_ref t (phaseProjector swapLaw3 z - sourceTarget swapLaw3) =
                      ((((t + 1 : ℝ)⁻¹ *
                        ∑ m ∈ Finset.range (t + 1), (1 - (α_q : ℝ)) ^ m : ℝ)) : ℂ) •
                        (phaseProjector swapLaw3 z - sourceTarget swapLaw3))))

/-! ## Part 2: Concrete `Fin 3` Regression Theorem -/

/-- Concrete `Fin 3` regression theorem exercising `stationaryProjector_of_coalescingRationalCast`,
`cesaroLift_of_coalescingRationalCast`, `compiledCesaroChannel_sub_stepKrausChannel_compiledCesaroChannel`,
`cesaroLift_diagonal_kms_symmetry_mul`, and pure-phase Cesàro contraction on `swapSource3`. -/
theorem shared_rational_cesaro_and_projector_swap3_example
    (α_q : ℚ) (hα0 : 0 ≤ (α_q : ℝ)) (hα1 : (α_q : ℝ) ≤ 1)
    {r : ℕ} (K : Fin (2 ^ r) → Matrix (Fin 3) (Fin 3) ℂ)
    (t : ℕ) (A : Matrix (Fin 3) (Fin 3) ℂ) :
    let S_ref := refreshSource swapSource3 swapLaw3 (α_q : ℝ) hα0 hα1
    let π_ref := refreshLaw swapSource3 swapLaw3 (α_q : ℝ) hα0 hα1
    let S_coal := coalescingSource swapLaw3.prob swapLaw3.positive swapLaw3.normalized
    let π_coal := coalescingLaw swapLaw3.prob swapLaw3.positive swapLaw3.normalized
    weightedLift S_coal π_coal A = stationaryProjector π_coal A ∧
    cesaroLift S_coal π_coal t A =
      (((t + 1 : ℝ)⁻¹ : ℝ) : ℂ) • (A + (t : ℂ) • stationaryProjector π_coal A) ∧
    compiledCesaroChannel K t A -
        stepKrausChannel K (compiledCesaroChannel K t A) =
      (((t + 1 : ℝ)⁻¹ : ℝ) : ℂ) • (A - ((stepKrausChannel K)^[t + 1]) A) ∧
    (∀ a x : Fin 3,
      (swapLaw3.prob x : ℂ) * cesaroLift S_ref π_ref t (Matrix.single x x (1 : ℂ)) a a =
        (swapLaw3.prob a : ℂ) * cesaroLift S_ref π_ref t (Matrix.single a a (1 : ℂ)) x x) ∧
    (∀ z : Fin 3 → ℂ, UnitPhases z →
      weightedLift swapSource3 swapLaw3 (phaseProjector swapLaw3 z) = phaseProjector swapLaw3 z →
      cesaroLift S_ref π_ref t (phaseProjector swapLaw3 z - sourceTarget swapLaw3) =
        ((((t + 1 : ℝ)⁻¹ *
          ∑ m ∈ Finset.range (t + 1), (1 - (α_q : ℝ)) ^ m : ℝ)) : ℂ) •
          (phaseProjector swapLaw3 z - sourceTarget swapLaw3)) := by
  dsimp only
  have hDB_ref : (refreshSource swapSource3 swapLaw3 (α_q : ℝ) hα0 hα1).DetailedBalanced swapLaw3.prob :=
    detailedBalanced_of_isRationalDetailedBalanced
      (refreshSource swapSource3 swapLaw3 (α_q : ℝ) hα0 hα1) swapLaw3.prob
      (refreshSwapRationalKernel3 α_q) uniformRationalProb3
      (refreshSwapRationalKernel3_cast α_q hα0 hα1) uniformRationalProb3_cast
      (isRationalDetailedBalanced_refreshRationalKernel α_q
        isRationalDetailedBalanced_swapRationalKernel3)
  refine ⟨stationaryProjector_of_coalescingRationalCast
      (coalescingSource swapLaw3.prob swapLaw3.positive swapLaw3.normalized)
      (coalescingLaw swapLaw3.prob swapLaw3.positive swapLaw3.normalized)
      uniformRationalProb3 uniformRationalProb3_cast
      (coalescingRationalCoupling_cast swapLaw3.prob swapLaw3.positive swapLaw3.normalized
        uniformRationalProb3 uniformRationalProb3_cast) A,
    cesaroLift_of_coalescingRationalCast
      (coalescingSource swapLaw3.prob swapLaw3.positive swapLaw3.normalized)
      (coalescingLaw swapLaw3.prob swapLaw3.positive swapLaw3.normalized)
      uniformRationalProb3 uniformRationalProb3_cast
      (coalescingRationalCoupling_cast swapLaw3.prob swapLaw3.positive swapLaw3.normalized
        uniformRationalProb3 uniformRationalProb3_cast) t A,
    compiledCesaroChannel_sub_stepKrausChannel_compiledCesaroChannel K t A,
    fun a x => cesaroLift_diagonal_kms_symmetry_mul
      (refreshSource swapSource3 swapLaw3 (α_q : ℝ) hα0 hα1)
      (refreshLaw swapSource3 swapLaw3 (α_q : ℝ) hα0 hα1)
      hDB_ref t a x,
    fun z hz hphase => cesaroLift_refreshSource_phaseDeviation
      swapSource3 swapLaw3 (α_q : ℝ) hα0 hα1 hz hphase t⟩

/-! ## Part 3: Axiom Audit -/

#print axioms cesaroChannelMap
#print axioms compiledCesaroChannel
#print axioms compiledCesaroChannel_eq_cesaroChannelMap
#print axioms cesaroChannelMap_zero
#print axioms cesaroChannelMap_weightedLift_eq_cesaroLift
#print axioms compiledCesaroChannel_zero
#print axioms compiledCesaroChannel_idealStepKraus_eq_cesaroLift
#print axioms compiledCesaroChannel_sharedBankStepKraus_allStatesBankIdealMatrix_eq
#print axioms compiledCesaroChannel_conjTranspose
#print axioms compiledCesaroChannel_isHermitian
#print axioms compiledCesaroChannel_transpose
#print axioms stepKrausChannel_add
#print axioms stepKrausChannel_smul
#print axioms stepKrausChannel_sum_range_iterate
#print axioms sum_range_iterate_sub_stepKrausChannel_sum
#print axioms compiledCesaroChannel_sub_stepKrausChannel_compiledCesaroChannel
#print axioms cesaroLift_diagonal_kms_symmetry_mul
#print axioms cesaroChannelMap_sub_cesaroLift_apply
#print axioms cesaroChannelMap_entry_approx
#print axioms cesaroChannelMap_trace_approx
#print axioms cesaroChannelMap_diagonal_kms_approx
#print axioms cesaroChannelMap_precision_budget
#print axioms stationaryProjector_of_coalescingRationalCast
#print axioms cesaroLift_of_coalescingRationalCast
#print axioms sharedRationalCesaroAndProjector_master_synthesis
#print axioms sharedRationalRefreshSwap3_cesaro_and_projector_synthesis
#print axioms shared_rational_cesaro_and_projector_swap3_example

end QuantumAlgorithmResearchTests.CouplingCPSharedRationalCesaroRegression
