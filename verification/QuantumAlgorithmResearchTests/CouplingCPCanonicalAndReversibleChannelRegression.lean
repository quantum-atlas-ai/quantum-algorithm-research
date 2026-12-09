import QuantumAlgorithmResearch.CouplingCPCharacterization.SharedRationalCanonicalAndReversibleSynthesis
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.AdaptiveCP.BranchTrace

/-! # Regression tests for canonical `Fin 3` rational tables, reversible KMS/Hilbert–Schmidt approximations, and shared-bank synthesis -/

namespace QuantumAlgorithmResearchTests.CouplingCPCanonicalAndReversibleChannelRegression

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000


open QuantumAlgorithmResearch.CouplingCPCharacterization
open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open QuantumAlgorithmResearch.CouplingCPCharacterization.General.SharedRationalChannel
open QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
open QuantumAlgorithmResearch.CouplingCPCharacterization.RationalLDL
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator Kronecker ComplexOrder

#check (uniformRationalProb3 : Fin 3 → ℚ)

#check (swapRationalCoupling3 : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℚ)

#check (swapRationalKernel3 : Fin 3 → Fin 3 → ℚ)

#check (lazySwapRationalCoupling3 : ℚ → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℚ)

#check (lazySwapRationalKernel3 : ℚ → Fin 3 → Fin 3 → ℚ)

#check (refreshSwapRationalCoupling3 : ℚ → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℚ)

#check (refreshSwapRationalKernel3 : ℚ → Fin 3 → Fin 3 → ℚ)

#check (uniformRationalProb3_cast :
  ∀ (x : Fin 3), (uniformRationalProb3 x : ℝ) = swapLaw3.prob x)

#check (swapRationalCoupling3_cast :
  ∀ (a b x y : Fin 3), (swapRationalCoupling3 a b x y : ℝ) = swapSource3.coupling a b x y)

#check (swapRationalKernel3_cast :
  ∀ (a x : Fin 3), (swapRationalKernel3 a x : ℝ) = swapSource3.kernel a x)

#check (lazySwapRationalCoupling3_cast :
  ∀ (α_q : ℚ) (hα0 : 0 ≤ (α_q : ℝ)) (hα1 : (α_q : ℝ) ≤ 1) (a b x y : Fin 3),
    (lazySwapRationalCoupling3 α_q a b x y : ℝ) =
      (lazySource swapSource3 (α_q : ℝ) hα0 hα1).coupling a b x y)

#check (lazySwapRationalKernel3_cast :
  ∀ (α_q : ℚ) (hα0 : 0 ≤ (α_q : ℝ)) (hα1 : (α_q : ℝ) ≤ 1) (a x : Fin 3),
    (lazySwapRationalKernel3 α_q a x : ℝ) =
      (lazySource swapSource3 (α_q : ℝ) hα0 hα1).kernel a x)

#check (refreshSwapRationalCoupling3_cast :
  ∀ (α_q : ℚ) (hα0 : 0 ≤ (α_q : ℝ)) (hα1 : (α_q : ℝ) ≤ 1) (a b x y : Fin 3),
    (refreshSwapRationalCoupling3 α_q a b x y : ℝ) =
      (refreshSource swapSource3 swapLaw3 (α_q : ℝ) hα0 hα1).coupling a b x y)

#check (refreshSwapRationalKernel3_cast :
  ∀ (α_q : ℚ) (hα0 : 0 ≤ (α_q : ℝ)) (hα1 : (α_q : ℝ) ≤ 1) (a x : Fin 3),
    (refreshSwapRationalKernel3 α_q a x : ℝ) =
      (refreshSource swapSource3 swapLaw3 (α_q : ℝ) hα0 hα1).kernel a x)

#check (stepKrausChannel_conjTranspose :
  ∀ {n r : ℕ} (K : Fin (2 ^ r) → Matrix (Fin n) (Fin n) ℂ)
    (A : Matrix (Fin n) (Fin n) ℂ),
    (stepKrausChannel K A).conjTranspose = stepKrausChannel K A.conjTranspose)

#check (stepKrausChannel_isHermitian :
  ∀ {n r : ℕ} (K : Fin (2 ^ r) → Matrix (Fin n) (Fin n) ℂ)
    {A : Matrix (Fin n) (Fin n) ℂ},
    A.IsHermitian → (stepKrausChannel K A).IsHermitian)

#check (stepKrausChannel_iterate_isHermitian :
  ∀ {n r : ℕ} (K : Fin (2 ^ r) → Matrix (Fin n) (Fin n) ℂ) (t : ℕ)
    {A : Matrix (Fin n) (Fin n) ℂ},
    A.IsHermitian → (((stepKrausChannel K)^[t]) A).IsHermitian)

#check (stepKrausChannel_compiledStepKraus_single_sub_weightedLift_apply :
  ∀ {n r : ℕ} (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (hn_r : n ≤ 2 ^ r) (dirsOf : Fin n → CheckedCompletion (2 ^ r))
    (a b x y : Fin n),
    (stepKrausChannel (compiledStepKraus S π hn_r dirsOf) (Matrix.single a b (1 : ℂ)) -
        weightedLift S π (Matrix.single a b (1 : ℂ))) x y =
      ((sourceAmplitude π x * sourceAmplitude π y) /
        (sourceAmplitude π a * sourceAmplitude π b)) *
      ((compiledStepCoupling S hn_r dirsOf a b x y - S.coupling a b x y : ℝ) : ℂ))

#check (stepKrausChannel_compiledStepKraus_single_sub_weightedLift_norm_le :
  ∀ {n : ℕ} (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ),
    (∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y) →
    (∀ a x, (P a x : ℝ) = S.kernel a x) →
    ∀ (k : ℕ) (T : RoundedTargets n),
      compileTargets n C P k = some T →
      ∀ (hn_r : n ≤ 2 ^ T.registerBits)
        (checked : Fin n → CheckedCompletion (2 ^ T.registerBits)),
        (∀ x : Fin n, compileCheckedBlock T k x = some (checked x)) →
        ∀ (a b x y : Fin n),
          ‖(stepKrausChannel (compiledStepKraus S π hn_r checked) (Matrix.single a b (1 : ℂ)) -
              weightedLift S π (Matrix.single a b (1 : ℂ))) x y‖ ≤
            ‖(sourceAmplitude π x * sourceAmplitude π y) /
              (sourceAmplitude π a * sourceAmplitude π b)‖ * (1 / (2 : ℝ) ^ (k + 2)))

#check (compiledStepKraus_diagonal_kms_approx :
  ∀ {n : ℕ} (S : CouplingSource (Fin n)) (π : StationaryLaw S),
    S.DetailedBalanced π.prob →
    ∀ (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ),
      (∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y) →
      (∀ a x, (P a x : ℝ) = S.kernel a x) →
      ∀ (k : ℕ) (T : RoundedTargets n),
        compileTargets n C P k = some T →
        ∀ (hn_r : n ≤ 2 ^ T.registerBits)
          (checked : Fin n → CheckedCompletion (2 ^ T.registerBits)),
          (∀ x : Fin n, compileCheckedBlock T k x = some (checked x)) →
          ∀ (a x : Fin n),
            ‖(π.prob x : ℂ) *
                stepKrausChannel (compiledStepKraus S π hn_r checked)
                  (Matrix.single x x (1 : ℂ)) a a -
              (π.prob a : ℂ) *
                stepKrausChannel (compiledStepKraus S π hn_r checked)
                  (Matrix.single a a (1 : ℂ)) x x‖ ≤
              (‖(π.prob x : ℂ)‖ *
                  ‖(sourceAmplitude π a * sourceAmplitude π a) /
                    (sourceAmplitude π x * sourceAmplitude π x)‖ +
                ‖(π.prob a : ℂ)‖ *
                  ‖(sourceAmplitude π x * sourceAmplitude π x) /
                    (sourceAmplitude π a * sourceAmplitude π a)‖) *
                (1 / (2 : ℝ) ^ (k + 2)))

#check (compiledStepKraus_single_entry_symm_approx :
  ∀ {n : ℕ} (S : CouplingSource (Fin n)) (π : StationaryLaw S),
    S.AmplitudeReversible π.prob →
    ∀ (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ),
      (∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y) →
      (∀ a x, (P a x : ℝ) = S.kernel a x) →
      ∀ (k : ℕ) (T : RoundedTargets n),
        compileTargets n C P k = some T →
        ∀ (hn_r : n ≤ 2 ^ T.registerBits)
          (checked : Fin n → CheckedCompletion (2 ^ T.registerBits)),
          (∀ x : Fin n, compileCheckedBlock T k x = some (checked x)) →
          ∀ (a b x y : Fin n),
            ‖stepKrausChannel (compiledStepKraus S π hn_r checked)
                (Matrix.single x y (1 : ℂ)) a b -
              stepKrausChannel (compiledStepKraus S π hn_r checked)
                (Matrix.single a b (1 : ℂ)) x y‖ ≤
              (‖(sourceAmplitude π a * sourceAmplitude π b) /
                  (sourceAmplitude π x * sourceAmplitude π y)‖ +
                ‖(sourceAmplitude π x * sourceAmplitude π y) /
                  (sourceAmplitude π a * sourceAmplitude π b)‖) *
                (1 / (2 : ℝ) ^ (k + 2)))

#check (sharedRationalDetailedBalancedRefreshTrajectory_synthesis :
  ∀ {R : Type*} [Fintype R] [DecidableEq R]
    {n D : ℕ} (S : CouplingSource (Fin n)) (π : StationaryLaw S),
    S.DetailedBalanced π.prob →
    CompletelyPositive (weightedMap S π) →
    ∀ (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ)
      (π_q : Fin n → ℚ),
      (∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y) →
      (∀ a x, (P a x : ℝ) = S.kernel a x) →
      (∀ x, (π_q x : ℝ) = π.prob x) →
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
                      S_ref.DetailedBalanced π.prob ∧
                      (∀ a x : Fin n,
                        weightedLift S_ref π_ref (Matrix.single x x (π.prob x : ℂ)) a a =
                          weightedLift S_ref π_ref (Matrix.single a a (π.prob a : ℂ)) x x) ∧
                      (∀ (m : ℕ) (B : Operator n), B.IsHermitian →
                        (((stepKrausChannel (compiledStepKraus S_ref π_ref hn_r checked))^[m])
                          B).IsHermitian) ∧
                      (∀ a x : Fin n,
                        ‖(π.prob x : ℂ) *
                            stepKrausChannel (compiledStepKraus S_ref π_ref hn_r checked)
                              (Matrix.single x x (1 : ℂ)) a a -
                          (π.prob a : ℂ) *
                            stepKrausChannel (compiledStepKraus S_ref π_ref hn_r checked)
                              (Matrix.single a a (1 : ℂ)) x x‖ ≤
                          (‖(π.prob x : ℂ)‖ *
                              ‖(sourceAmplitude π_ref a * sourceAmplitude π_ref a) /
                                (sourceAmplitude π_ref x * sourceAmplitude π_ref x)‖ +
                            ‖(π.prob a : ℂ)‖ *
                              ‖(sourceAmplitude π_ref x * sourceAmplitude π_ref x) /
                                (sourceAmplitude π_ref a * sourceAmplitude π_ref a)‖) *
                            (1 / (2 : ℝ) ^ (k + 2))) ∧
                      CompletelyPositive (weightedMap S_ref π_ref) ∧
                      (∀ x y : Fin n, SourcePair.survival S_ref 1 x y ≤ 1 - (α_q : ℝ)) ∧
                      finiteWordLegal (sharedWidth s r q) w = true ∧
                      finiteCodeWordMatrix (sharedWidth s r q) w ∈
                        Matrix.unitaryGroup (Reg (sharedWidth s r q)) ℂ ∧
                      U ∈ Matrix.unitaryGroup (Reg (sharedWidth s r q)) ℂ ∧
                      QueryCount (finiteCodeCircuit (sharedWidth s r q) w) = 0 ∧
                      GateCount (finiteCodeCircuit (sharedWidth s r q) w) ≤
                        n * (2 * (32 * s + 1) + 2 * n * sharedOuterReflectionMaxBill r q) ∧
                      (∀ o' o : Fin (2 ^ s),
                        (t : ℝ) *
                          ((2 : ℝ) ^ B_M *
                            ‖(sharedSectorBlock s r q o'.val o.val
                                (finiteCodeWordMatrix (sharedWidth s r q) w) -
                              sharedSectorBlock s r q o'.val o.val U) ⊗ₖ (1 : Matrix R R ℂ)‖) ≤
                          (1 / 2 : ℝ) ^ (K + 1)) ∧
                      (∀ a b x y : Fin n,
                        (t : ℝ) *
                          ((2 : ℝ) ^ B_M *
                            |compiledStepCoupling S_ref hn_r checked a b x y -
                              S_ref.coupling a b x y|) ≤
                          (1 / 2 : ℝ) ^ (K + 1)) ∧
                      (t : ℝ) * δ_step ≤ (1 / 2 : ℝ) ^ (K + 1) ∧
                      Matrix.traceNorm (((weightedLift S_ref π_ref)^[t]) A - sourceTarget π) / 2 ≤
                        (1 / 2 : ℝ) ^ (K + 1) ∧
                      Matrix.traceNorm (((weightedLift S_ref π_ref)^[t]) A - sourceTarget π) / 2 +
                          (t : ℝ) * δ_step ≤
                        (1 / 2 : ℝ) ^ K ∧
                      Matrix.traceNorm ((Φ_step^[t]) (Enc A) - Enc (sourceTarget π)) / 2 ≤
                        (1 / 2 : ℝ) ^ K)

#check (sharedRationalAmplitudeReversibleLazyTrajectory_synthesis :
  ∀ {R : Type*} [Fintype R] [DecidableEq R]
    {n D : ℕ} (S : CouplingSource (Fin n)) (π : StationaryLaw S),
    S.DetailedBalanced π.prob →
    S.AmplitudeReversible π.prob →
    CompletelyPositive (weightedMap S π) →
    ∀ (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ),
      (∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y) →
      (∀ a x, (P a x : ℝ) = S.kernel a x) →
      ∀ (α_q : ℚ) (hα0 : 0 ≤ (α_q : ℝ)) (hα1 : (α_q : ℝ) ≤ 1)
        {N_ε B_c B_M K k : ℕ},
        trajectoryCompilationPrecision (quantitativeMixingSteps N_ε B_c (K + 1)) B_M K ≤ k →
        ∀ (T : RoundedTargets n)
          (hT : compileTargets n (lazyRationalCoupling C α_q)
            (lazyRationalKernel P α_q) k = some T)
          (s q : ℕ),
          sharedFullBankSelectorBits n T.registerBits k ≤ q →
          s - 1 ≤ sharedReflectWorkCount T.registerBits q →
          n ≤ 2 ^ s →
          ∀ (checked : Fin n → CheckedCompletion (2 ^ T.registerBits)),
            (∀ x : Fin n, compileCheckedBlock T k x = some (checked x)) →
            ∀ {γ C_dom : ℝ}, 0 ≤ γ → γ ≤ 1 →
              (∀ x y : Fin n, x ≠ y → SourcePair.survival S 1 x y ≤ 1 - γ) →
              (1 : ℝ) ≤ (N_ε : ℝ) * ((α_q : ℝ) * γ) →
              0 ≤ C_dom → C_dom ≤ (2 : ℝ) ^ B_c →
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
                                (Enc (((weightedLift (lazySource S (α_q : ℝ) hα0 hα1)
                                  (lazyLaw S (α_q : ℝ) hα0 hα1 π))^[m]) A)) -
                              Enc (((weightedLift (lazySource S (α_q : ℝ) hα0 hα1)
                                (lazyLaw S (α_q : ℝ) hα0 hα1 π))^[m + 1]) A)) / 2 ≤
                          δ_step) →
                      δ_step ≤ (2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2)) →
                      let S_lazy := lazySource S (α_q : ℝ) hα0 hα1
                      let π_lazy := lazyLaw S (α_q : ℝ) hα0 hα1 π
                      let r := T.registerBits
                      let hn_r : n ≤ 2 ^ r :=
                        (compileTargets_endpoint n (lazyRationalCoupling C α_q)
                          (lazyRationalKernel P α_q) k T hT).2.2.2.2.1
                      let w := allStatesBankWord s r q checked
                      let U := allStatesBankIdealMatrix s r q checked
                      let t := quantitativeMixingSteps N_ε B_c (K + 1)
                      S_lazy.DetailedBalanced π.prob ∧
                      S_lazy.AmplitudeReversible π.prob ∧
                      (∀ B₁ B₂ : Operator n,
                        Matrix.trace (B₁.conjTranspose * weightedLift S_lazy π_lazy B₂) =
                          Matrix.trace ((weightedLift S_lazy π_lazy B₁).conjTranspose * B₂)) ∧
                      (∀ (m : ℕ) (B : Operator n), B.IsHermitian →
                        (((stepKrausChannel (compiledStepKraus S_lazy π_lazy hn_r checked))^[m])
                          B).IsHermitian) ∧
                      (∀ a b x y : Fin n,
                        ‖stepKrausChannel (compiledStepKraus S_lazy π_lazy hn_r checked)
                            (Matrix.single x y (1 : ℂ)) a b -
                          stepKrausChannel (compiledStepKraus S_lazy π_lazy hn_r checked)
                            (Matrix.single a b (1 : ℂ)) x y‖ ≤
                          (‖(sourceAmplitude π_lazy a * sourceAmplitude π_lazy b) /
                              (sourceAmplitude π_lazy x * sourceAmplitude π_lazy y)‖ +
                            ‖(sourceAmplitude π_lazy x * sourceAmplitude π_lazy y) /
                              (sourceAmplitude π_lazy a * sourceAmplitude π_lazy b)‖) *
                            (1 / (2 : ℝ) ^ (k + 2))) ∧
                      CompletelyPositive (weightedMap S_lazy π_lazy) ∧
                      (∀ B : Operator n,
                        weightedLift S_lazy π_lazy B =
                          ((1 - (α_q : ℝ) : ℝ) : ℂ) • B +
                            ((α_q : ℝ) : ℂ) • weightedLift S π B) ∧
                      (∀ x y : Fin n, x ≠ y →
                        SourcePair.survival S_lazy 1 x y ≤ 1 - (α_q : ℝ) * γ) ∧
                      finiteWordLegal (sharedWidth s r q) w = true ∧
                      finiteCodeWordMatrix (sharedWidth s r q) w ∈
                        Matrix.unitaryGroup (Reg (sharedWidth s r q)) ℂ ∧
                      U ∈ Matrix.unitaryGroup (Reg (sharedWidth s r q)) ℂ ∧
                      QueryCount (finiteCodeCircuit (sharedWidth s r q) w) = 0 ∧
                      GateCount (finiteCodeCircuit (sharedWidth s r q) w) ≤
                        n * (2 * (32 * s + 1) + 2 * n * sharedOuterReflectionMaxBill r q) ∧
                      (∀ o' o : Fin (2 ^ s),
                        (t : ℝ) *
                          ((2 : ℝ) ^ B_M *
                            ‖(sharedSectorBlock s r q o'.val o.val
                                (finiteCodeWordMatrix (sharedWidth s r q) w) -
                              sharedSectorBlock s r q o'.val o.val U) ⊗ₖ (1 : Matrix R R ℂ)‖) ≤
                          (1 / 2 : ℝ) ^ (K + 1)) ∧
                      (∀ a b x y : Fin n,
                        (t : ℝ) *
                          ((2 : ℝ) ^ B_M *
                            |compiledStepCoupling S_lazy hn_r checked a b x y -
                              S_lazy.coupling a b x y|) ≤
                          (1 / 2 : ℝ) ^ (K + 1)) ∧
                      (t : ℝ) * δ_step ≤ (1 / 2 : ℝ) ^ (K + 1) ∧
                      Matrix.traceNorm (((weightedLift S_lazy π_lazy)^[t]) A - sourceTarget π) / 2 ≤
                        (1 / 2 : ℝ) ^ (K + 1) ∧
                      Matrix.traceNorm (((weightedLift S_lazy π_lazy)^[t]) A - sourceTarget π) / 2 +
                          (t : ℝ) * δ_step ≤
                        (1 / 2 : ℝ) ^ K ∧
                      Matrix.traceNorm ((Φ_step^[t]) (Enc A) - Enc (sourceTarget π)) / 2 ≤
                        (1 / 2 : ℝ) ^ K)

#check (sharedRationalRefreshSwap3_trajectory_synthesis :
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
                (∀ (m : ℕ) (x y : Fin 3),
                  SourcePair.survival S_ref m x y =
                    if x = y then 0 else (1 - (α_q : ℝ)) ^ m) ∧
                S_ref.DetailedBalanced swapLaw3.prob ∧
                (∀ a x : Fin 3,
                  weightedLift S_ref π_ref (Matrix.single x x (swapLaw3.prob x : ℂ)) a a =
                    weightedLift S_ref π_ref (Matrix.single a a (swapLaw3.prob a : ℂ)) x x) ∧
                (∀ (m : ℕ) (B : Operator 3), B.IsHermitian →
                  (((stepKrausChannel (compiledStepKraus S_ref π_ref hn_r checked))^[m])
                    B).IsHermitian) ∧
                (∀ a x : Fin 3,
                  ‖(swapLaw3.prob x : ℂ) *
                      stepKrausChannel (compiledStepKraus S_ref π_ref hn_r checked)
                        (Matrix.single x x (1 : ℂ)) a a -
                    (swapLaw3.prob a : ℂ) *
                      stepKrausChannel (compiledStepKraus S_ref π_ref hn_r checked)
                        (Matrix.single a a (1 : ℂ)) x x‖ ≤
                    (‖(swapLaw3.prob x : ℂ)‖ *
                        ‖(sourceAmplitude π_ref a * sourceAmplitude π_ref a) /
                          (sourceAmplitude π_ref x * sourceAmplitude π_ref x)‖ +
                      ‖(swapLaw3.prob a : ℂ)‖ *
                        ‖(sourceAmplitude π_ref x * sourceAmplitude π_ref x) /
                          (sourceAmplitude π_ref a * sourceAmplitude π_ref a)‖) *
                      (1 / (2 : ℝ) ^ (k + 2))) ∧
                CompletelyPositive (weightedMap S_ref π_ref) ∧
                (∀ x y : Fin 3, SourcePair.survival S_ref 1 x y ≤ 1 - (α_q : ℝ)) ∧
                finiteWordLegal (sharedWidth s r q) w = true ∧
                finiteCodeWordMatrix (sharedWidth s r q) w ∈
                  Matrix.unitaryGroup (Reg (sharedWidth s r q)) ℂ ∧
                U ∈ Matrix.unitaryGroup (Reg (sharedWidth s r q)) ℂ ∧
                QueryCount (finiteCodeCircuit (sharedWidth s r q) w) = 0 ∧
                GateCount (finiteCodeCircuit (sharedWidth s r q) w) ≤
                  3 * (2 * (32 * s + 1) + 2 * 3 * sharedOuterReflectionMaxBill r q) ∧
                (∀ o' o : Fin (2 ^ s),
                  (t : ℝ) *
                    ((2 : ℝ) ^ B_M *
                      ‖(sharedSectorBlock s r q o'.val o.val
                          (finiteCodeWordMatrix (sharedWidth s r q) w) -
                        sharedSectorBlock s r q o'.val o.val U) ⊗ₖ (1 : Matrix R R ℂ)‖) ≤
                    (1 / 2 : ℝ) ^ (K + 1)) ∧
                (∀ a b x y : Fin 3,
                  (t : ℝ) *
                    ((2 : ℝ) ^ B_M *
                      |compiledStepCoupling S_ref hn_r checked a b x y -
                        S_ref.coupling a b x y|) ≤
                    (1 / 2 : ℝ) ^ (K + 1)) ∧
                (t : ℝ) * δ_step ≤ (1 / 2 : ℝ) ^ (K + 1) ∧
                Matrix.traceNorm (((weightedLift S_ref π_ref)^[t]) A - sourceTarget swapLaw3) / 2 ≤
                  (1 / 2 : ℝ) ^ (K + 1) ∧
                Matrix.traceNorm (((weightedLift S_ref π_ref)^[t]) A - sourceTarget swapLaw3) / 2 +
                    (t : ℝ) * δ_step ≤
                  (1 / 2 : ℝ) ^ K ∧
                Matrix.traceNorm ((Φ_step^[t]) (Enc A) - Enc (sourceTarget swapLaw3)) / 2 ≤
                  (1 / 2 : ℝ) ^ K)

/-- Concrete regression test for `lazySwapRationalCoupling3`, `lazySwapRationalKernel3`,
`refreshSwapRationalCoupling3`, `refreshSwapRationalKernel3`, `refreshSwapRationalCoupling3_cast`,
and `stepKrausChannel_iterate_isHermitian` on `Fin 3`. -/
theorem canonical_swap3_tables_and_hermitian_example
    (K : Fin (2 ^ 2) → Matrix (Fin 3) (Fin 3) ℂ) (t : ℕ) :
    lazySwapRationalCoupling3 (1 / 4) 0 0 0 0 = 5 / 6 ∧
    lazySwapRationalKernel3 (1 / 4) 0 0 = 5 / 6 ∧
    refreshSwapRationalCoupling3 (1 / 4) 0 0 0 1 = 1 / 12 ∧
    refreshSwapRationalKernel3 (1 / 4) 0 1 = 1 / 3 ∧
    (refreshSwapRationalCoupling3 (1 / 4) 0 0 0 1 : ℝ) =
      (refreshSource swapSource3 swapLaw3 ((1 / 4 : ℚ) : ℝ) (by norm_num) (by norm_num)).coupling
        0 0 0 1 ∧
    (((stepKrausChannel K)^[t]) (1 : Matrix (Fin 3) (Fin 3) ℂ)).IsHermitian := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [lazySwapRationalCoupling3, lazyRationalCoupling, twoWayRationalCoupling,
      identityRationalCoupling, swapRationalCoupling3]
  · norm_num [lazySwapRationalKernel3, lazyRationalKernel, twoWayRationalKernel,
      identityRationalKernel, swapRationalKernel3]
  · norm_num [refreshSwapRationalCoupling3, refreshRationalCoupling, twoWayRationalCoupling,
      coalescingRationalCoupling, swapRationalCoupling3, uniformRationalProb3]
  · norm_num [refreshSwapRationalKernel3, refreshRationalKernel, twoWayRationalKernel,
      coalescingRationalKernel, swapRationalKernel3, uniformRationalProb3]
  · exact refreshSwapRationalCoupling3_cast (1 / 4 : ℚ) (by norm_num) (by norm_num) 0 0 0 1
  · exact stepKrausChannel_iterate_isHermitian K t Matrix.isHermitian_one

#print axioms uniformRationalProb3
#print axioms swapRationalCoupling3
#print axioms swapRationalKernel3
#print axioms lazySwapRationalCoupling3
#print axioms lazySwapRationalKernel3
#print axioms refreshSwapRationalCoupling3
#print axioms refreshSwapRationalKernel3
#print axioms uniformRationalProb3_cast
#print axioms swapRationalCoupling3_cast
#print axioms swapRationalKernel3_cast
#print axioms lazySwapRationalCoupling3_cast
#print axioms lazySwapRationalKernel3_cast
#print axioms refreshSwapRationalCoupling3_cast
#print axioms refreshSwapRationalKernel3_cast
#print axioms stepKrausChannel_conjTranspose
#print axioms stepKrausChannel_isHermitian
#print axioms stepKrausChannel_iterate_isHermitian
#print axioms stepKrausChannel_compiledStepKraus_single_sub_weightedLift_apply
#print axioms stepKrausChannel_compiledStepKraus_single_sub_weightedLift_norm_le
#print axioms compiledStepKraus_diagonal_kms_approx
#print axioms compiledStepKraus_single_entry_symm_approx
#print axioms sharedRationalDetailedBalancedRefreshTrajectory_synthesis
#print axioms sharedRationalAmplitudeReversibleLazyTrajectory_synthesis
#print axioms sharedRationalRefreshSwap3_trajectory_synthesis
#print axioms canonical_swap3_tables_and_hermitian_example

end QuantumAlgorithmResearchTests.CouplingCPCanonicalAndReversibleChannelRegression
