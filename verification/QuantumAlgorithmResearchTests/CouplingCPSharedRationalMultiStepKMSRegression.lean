import QuantumAlgorithmResearch.CouplingCPCharacterization.SharedRationalMultiStepKMSAndSpectralSynthesis
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.AdaptiveCP.BranchTrace

/-! # Regression tests for multi-step KMS symmetry, Hilbert–Schmidt self-adjointness, and spectral-trajectory synthesis -/

namespace QuantumAlgorithmResearchTests.CouplingCPSharedRationalMultiStepKMSRegression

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

#check (compiledStepCoupling_symmetric :
  ∀ {n r : ℕ} (S : CouplingSource (Fin n)) (hn_r : n ≤ 2 ^ r)
    (dirsOf : Fin n → CheckedCompletion (2 ^ r))
    (a b x y : Fin n),
    compiledStepCoupling S hn_r dirsOf b a y x =
      compiledStepCoupling S hn_r dirsOf a b x y)

#check (stepKrausChannel_compiledStepKraus_transpose :
  ∀ {n r : ℕ} (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (hn_r : n ≤ 2 ^ r) (dirsOf : Fin n → CheckedCompletion (2 ^ r))
    (A : Matrix (Fin n) (Fin n) ℂ),
    (stepKrausChannel (compiledStepKraus S π hn_r dirsOf) A).transpose =
      stepKrausChannel (compiledStepKraus S π hn_r dirsOf) A.transpose)

#check (stepKrausChannel_compiledStepKraus_iterate_transpose :
  ∀ {n r : ℕ} (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (hn_r : n ≤ 2 ^ r) (dirsOf : Fin n → CheckedCompletion (2 ^ r))
    (t : ℕ) (A : Matrix (Fin n) (Fin n) ℂ),
    (((stepKrausChannel (compiledStepKraus S π hn_r dirsOf))^[t]) A).transpose =
      ((stepKrausChannel (compiledStepKraus S π hn_r dirsOf))^[t]) A.transpose)

#check (stepKrausChannel_iterate_conjTranspose :
  ∀ {n r : ℕ} (K : Fin (2 ^ r) → Matrix (Fin n) (Fin n) ℂ) (t : ℕ)
    (A : Matrix (Fin n) (Fin n) ℂ),
    (((stepKrausChannel K)^[t]) A).conjTranspose =
      ((stepKrausChannel K)^[t]) A.conjTranspose)

#check (weightedLift_iter_conjTranspose :
  ∀ {n : ℕ} (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (t : ℕ) (A : Matrix (Fin n) (Fin n) ℂ),
    (((weightedLift S π)^[t]) A).conjTranspose =
      ((weightedLift S π)^[t]) A.conjTranspose)

#check (weightedLift_iter_transpose :
  ∀ {n : ℕ} (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (t : ℕ) (A : Matrix (Fin n) (Fin n) ℂ),
    (((weightedLift S π)^[t]) A).transpose =
      ((weightedLift S π)^[t]) A.transpose)

#check (weightedLift_iter_diagonal_kms_symmetry_mul :
  ∀ {n : ℕ} (S : CouplingSource (Fin n)) (π : StationaryLaw S),
    S.DetailedBalanced π.prob →
    ∀ (t : ℕ) (a x : Fin n),
      (π.prob x : ℂ) * ((weightedLift S π)^[t]) (Matrix.single x x (1 : ℂ)) a a =
        (π.prob a : ℂ) * ((weightedLift S π)^[t]) (Matrix.single a a (1 : ℂ)) x x)

#check (weightedLift_iter_single_entry_symm_of_amplitudeReversible :
  ∀ {n : ℕ} (S : CouplingSource (Fin n)) (π : StationaryLaw S),
    S.AmplitudeReversible π.prob →
    ∀ (t : ℕ) (a b x y : Fin n),
      ((weightedLift S π)^[t]) (Matrix.single x y (1 : ℂ)) a b =
        ((weightedLift S π)^[t]) (Matrix.single a b (1 : ℂ)) x y)

#check (iterated_channel_diagonal_kms_approx :
  ∀ {n : ℕ} (S : CouplingSource (Fin n)) (π : StationaryLaw S),
    S.DetailedBalanced π.prob →
    ∀ (t : ℕ) (Ψ_t : Operator n → Operator n) (δ_t : ℝ)
      (a x : Fin n),
      ‖(Ψ_t (Matrix.single x x (1 : ℂ)) -
          ((weightedLift S π)^[t]) (Matrix.single x x (1 : ℂ))) a a‖ ≤ δ_t →
      ‖(Ψ_t (Matrix.single a a (1 : ℂ)) -
          ((weightedLift S π)^[t]) (Matrix.single a a (1 : ℂ))) x x‖ ≤ δ_t →
      ‖(π.prob x : ℂ) * Ψ_t (Matrix.single x x (1 : ℂ)) a a -
        (π.prob a : ℂ) * Ψ_t (Matrix.single a a (1 : ℂ)) x x‖ ≤
        (‖(π.prob x : ℂ)‖ + ‖(π.prob a : ℂ)‖) * δ_t)

#check (iterated_channel_diagonal_kms_precision_budget :
  ∀ {n : ℕ} (S : CouplingSource (Fin n)) (π : StationaryLaw S),
    S.DetailedBalanced π.prob →
    ∀ {t B_M K k : ℕ},
      trajectoryCompilationPrecision t B_M K ≤ k →
      ∀ (Ψ_t : Operator n → Operator n) (δ_t : ℝ),
        δ_t ≤ (t : ℝ) * ((2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2))) →
        ∀ (a x : Fin n),
          ‖(Ψ_t (Matrix.single x x (1 : ℂ)) -
              ((weightedLift S π)^[t]) (Matrix.single x x (1 : ℂ))) a a‖ ≤ δ_t →
          ‖(Ψ_t (Matrix.single a a (1 : ℂ)) -
              ((weightedLift S π)^[t]) (Matrix.single a a (1 : ℂ))) x x‖ ≤ δ_t →
          ‖(π.prob x : ℂ) * Ψ_t (Matrix.single x x (1 : ℂ)) a a -
            (π.prob a : ℂ) * Ψ_t (Matrix.single a a (1 : ℂ)) x x‖ ≤
            (‖(π.prob x : ℂ)‖ + ‖(π.prob a : ℂ)‖) * (1 / 2 : ℝ) ^ (K + 1))

#check (iterated_channel_single_entry_symm_approx :
  ∀ {n : ℕ} (S : CouplingSource (Fin n)) (π : StationaryLaw S),
    S.AmplitudeReversible π.prob →
    ∀ (t : ℕ) (Ψ_t : Operator n → Operator n) (δ_t : ℝ)
      (a b x y : Fin n),
      ‖(Ψ_t (Matrix.single x y (1 : ℂ)) -
          ((weightedLift S π)^[t]) (Matrix.single x y (1 : ℂ))) a b‖ ≤ δ_t →
      ‖(Ψ_t (Matrix.single a b (1 : ℂ)) -
          ((weightedLift S π)^[t]) (Matrix.single a b (1 : ℂ))) x y‖ ≤ δ_t →
      ‖Ψ_t (Matrix.single x y (1 : ℂ)) a b - Ψ_t (Matrix.single a b (1 : ℂ)) x y‖ ≤
        2 * δ_t)

#check (iterated_channel_single_entry_symm_precision_budget :
  ∀ {n : ℕ} (S : CouplingSource (Fin n)) (π : StationaryLaw S),
    S.AmplitudeReversible π.prob →
    ∀ {t B_M K k : ℕ},
      trajectoryCompilationPrecision t B_M K ≤ k →
      ∀ (Ψ_t : Operator n → Operator n) (δ_t : ℝ),
        δ_t ≤ (t : ℝ) * ((2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2))) →
        ∀ (a b x y : Fin n),
          ‖(Ψ_t (Matrix.single x y (1 : ℂ)) -
              ((weightedLift S π)^[t]) (Matrix.single x y (1 : ℂ))) a b‖ ≤ δ_t →
          ‖(Ψ_t (Matrix.single a b (1 : ℂ)) -
              ((weightedLift S π)^[t]) (Matrix.single a b (1 : ℂ))) x y‖ ≤ δ_t →
          ‖Ψ_t (Matrix.single x y (1 : ℂ)) a b - Ψ_t (Matrix.single a b (1 : ℂ)) x y‖ ≤
            (1 / 2 : ℝ) ^ K)

#check (iterated_channel_hilbertSchmidt_approx :
  ∀ {n : ℕ} (S : CouplingSource (Fin n)) (π : StationaryLaw S),
    S.AmplitudeReversible π.prob →
    ∀ (t : ℕ) (Ψ_t : Operator n → Operator n)
      (A B : Operator n),
      ‖Matrix.trace (A.conjTranspose * Ψ_t B) -
          Matrix.trace ((Ψ_t A).conjTranspose * B)‖ ≤
        ‖Matrix.trace (A.conjTranspose * (Ψ_t B - ((weightedLift S π)^[t]) B))‖ +
          ‖Matrix.trace ((Ψ_t A - ((weightedLift S π)^[t]) A).conjTranspose * B)‖)

#check (iterated_channel_trace_approx :
  ∀ {n : ℕ} (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (t : ℕ) (Ψ_t : Operator n → Operator n) (A : Operator n),
    Matrix.trace (Ψ_t A) - Matrix.trace A =
      Matrix.trace (Ψ_t A - ((weightedLift S π)^[t]) A))


#check (sharedRationalMultiStepKMSAndSpectral_refresh_synthesis :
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
                      (∀ (m : ℕ) (a x : Fin n),
                        π.prob x * iterKernel S_ref m a x = π.prob a * iterKernel S_ref m x a) ∧
                      (∀ (m : ℕ) (a x : Fin n),
                        ((weightedLift S_ref π_ref)^[m]) (Matrix.single x x (π.prob x : ℂ)) a a =
                          ((weightedLift S_ref π_ref)^[m]) (Matrix.single a a (π.prob a : ℂ)) x x) ∧
                      (∀ (m : ℕ) (B : Operator n),
                        Matrix.trace (((weightedLift S_ref π_ref)^[m]) B -
                          (Matrix.trace B) • sourceTarget π) = 0) ∧
                      (∀ (m : ℕ) (B : Operator n),
                        (((stepKrausChannel (compiledStepKraus S_ref π_ref hn_r checked))^[m]) B).conjTranspose =
                          ((stepKrausChannel (compiledStepKraus S_ref π_ref hn_r checked))^[m]) B.conjTranspose ∧
                        (((stepKrausChannel (compiledStepKraus S_ref π_ref hn_r checked))^[m]) B).transpose =
                          ((stepKrausChannel (compiledStepKraus S_ref π_ref hn_r checked))^[m]) B.transpose) ∧
                      (∀ f : Fin n → ℝ,
                        dirichletForm S_ref π.prob f =
                          (1 - (α_q : ℝ)) * dirichletForm S π.prob f +
                            (α_q : ℝ) * ∑ x : Fin n, π.prob x * (f x - ∑ y : Fin n, π.prob y * f y) ^ 2) ∧
                      S_ref.DetailedBalanced π.prob ∧
                      (∀ a x : Fin n,
                        weightedLift S_ref π_ref (Matrix.single x x (π.prob x : ℂ)) a a =
                          weightedLift S_ref π_ref (Matrix.single a a (π.prob a : ℂ)) x x) ∧
                      (∀ (m : ℕ) (B : Operator n), B.IsHermitian →
                        (((stepKrausChannel (compiledStepKraus S_ref π_ref hn_r checked))^[m]) B).IsHermitian) ∧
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
                      Matrix.traceNorm (((weightedLift S_ref π_ref)^[t]) A - sourceTarget π) / 2 +
                          (t : ℝ) * δ_step ≤
                        (1 / 2 : ℝ) ^ K ∧
                      Matrix.traceNorm ((Φ_step^[t]) (Enc A) - Enc (sourceTarget π)) / 2 ≤
                        (1 / 2 : ℝ) ^ K)

#check (sharedRationalMultiStepHilbertSchmidtAndSpectral_lazy_synthesis :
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
          (hT : compileTargets n (lazyRationalCoupling C α_q) (lazyRationalKernel P α_q) k = some T)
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
                      (∀ (m : ℕ) (a x : Fin n),
                        π.prob x * iterKernel S_lazy m a x = π.prob a * iterKernel S_lazy m x a) ∧
                      (∀ (m : ℕ) (a x : Fin n),
                        ((weightedLift S_lazy π_lazy)^[m]) (Matrix.single x x (π.prob x : ℂ)) a a =
                          ((weightedLift S_lazy π_lazy)^[m]) (Matrix.single a a (π.prob a : ℂ)) x x) ∧
                      (∀ (m : ℕ) (B₁ B₂ : Operator n),
                        Matrix.trace (B₁.conjTranspose * ((weightedLift S_lazy π_lazy)^[m]) B₂) =
                          Matrix.trace ((((weightedLift S_lazy π_lazy)^[m]) B₁).conjTranspose * B₂)) ∧
                      (∀ (m : ℕ) (a b x y : Fin n),
                        ((weightedLift S_lazy π_lazy)^[m]) (Matrix.single x y (1 : ℂ)) a b =
                          ((weightedLift S_lazy π_lazy)^[m]) (Matrix.single a b (1 : ℂ)) x y) ∧
                      (∀ (m : ℕ) (B : Operator n),
                        (((stepKrausChannel (compiledStepKraus S_lazy π_lazy hn_r checked))^[m]) B).conjTranspose =
                          ((stepKrausChannel (compiledStepKraus S_lazy π_lazy hn_r checked))^[m]) B.conjTranspose ∧
                        (((stepKrausChannel (compiledStepKraus S_lazy π_lazy hn_r checked))^[m]) B).transpose =
                          ((stepKrausChannel (compiledStepKraus S_lazy π_lazy hn_r checked))^[m]) B.transpose) ∧
                      (∀ f : Fin n → ℝ,
                        dirichletForm S_lazy π.prob f = (α_q : ℝ) * dirichletForm S π.prob f) ∧
                      S_lazy.DetailedBalanced π.prob ∧
                      S_lazy.AmplitudeReversible π.prob ∧
                      (∀ B₁ B₂ : Operator n,
                        Matrix.trace (B₁.conjTranspose * weightedLift S_lazy π_lazy B₂) =
                          Matrix.trace ((weightedLift S_lazy π_lazy B₁).conjTranspose * B₂)) ∧
                      (∀ (m : ℕ) (B : Operator n), B.IsHermitian →
                        (((stepKrausChannel (compiledStepKraus S_lazy π_lazy hn_r checked))^[m]) B).IsHermitian) ∧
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
                          ((1 - (α_q : ℝ) : ℝ) : ℂ) • B + ((α_q : ℝ) : ℂ) • weightedLift S π B) ∧
                      (∀ x y : Fin n, x ≠ y → SourcePair.survival S_lazy 1 x y ≤ 1 - (α_q : ℝ) * γ) ∧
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
                            ‖(sharedSectorBlock s r q o'.val o.val (finiteCodeWordMatrix (sharedWidth s r q) w) -
                                sharedSectorBlock s r q o'.val o.val U) ⊗ₖ (1 : Matrix R R ℂ)‖) ≤
                          (1 / 2 : ℝ) ^ (K + 1)) ∧
                      (∀ a b x y : Fin n,
                        (t : ℝ) *
                          ((2 : ℝ) ^ B_M *
                            |compiledStepCoupling S_lazy hn_r checked a b x y - S_lazy.coupling a b x y|) ≤
                          (1 / 2 : ℝ) ^ (K + 1)) ∧
                      (t : ℝ) * δ_step ≤ (1 / 2 : ℝ) ^ (K + 1) ∧
                      Matrix.traceNorm (((weightedLift S_lazy π_lazy)^[t]) A - sourceTarget π) / 2 ≤
                        (1 / 2 : ℝ) ^ (K + 1) ∧
                      Matrix.traceNorm (((weightedLift S_lazy π_lazy)^[t]) A - sourceTarget π) / 2 +
                          (t : ℝ) * δ_step ≤
                        (1 / 2 : ℝ) ^ K ∧
                      Matrix.traceNorm ((Φ_step^[t]) (Enc A) - Enc (sourceTarget π)) / 2 ≤
                        (1 / 2 : ℝ) ^ K)

#check (sharedRationalRefreshSwap3_multiStepKMS_synthesis :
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
                  SourcePair.survival S_ref m x y = if x = y then 0 else (1 - (α_q : ℝ)) ^ m) ∧
                (∀ (m : ℕ) (a x : Fin 3),
                  swapLaw3.prob x * iterKernel S_ref m a x = swapLaw3.prob a * iterKernel S_ref m x a) ∧
                (∀ (m : ℕ) (a x : Fin 3),
                  ((weightedLift S_ref π_ref)^[m]) (Matrix.single x x (swapLaw3.prob x : ℂ)) a a =
                    ((weightedLift S_ref π_ref)^[m]) (Matrix.single a a (swapLaw3.prob a : ℂ)) x x) ∧
                (∀ (m : ℕ) (B : Operator 3),
                  Matrix.trace (((weightedLift S_ref π_ref)^[m]) B -
                    (Matrix.trace B) • sourceTarget swapLaw3) = 0) ∧
                (∀ (m : ℕ) (B : Operator 3),
                  (((stepKrausChannel (compiledStepKraus S_ref π_ref hn_r checked))^[m]) B).conjTranspose =
                    ((stepKrausChannel (compiledStepKraus S_ref π_ref hn_r checked))^[m]) B.conjTranspose ∧
                  (((stepKrausChannel (compiledStepKraus S_ref π_ref hn_r checked))^[m]) B).transpose =
                    ((stepKrausChannel (compiledStepKraus S_ref π_ref hn_r checked))^[m]) B.transpose) ∧
                (∀ f : Fin 3 → ℝ,
                  dirichletForm S_ref swapLaw3.prob f =
                    (1 - (α_q : ℝ)) * dirichletForm swapSource3 swapLaw3.prob f +
                      (α_q : ℝ) * ∑ x : Fin 3, swapLaw3.prob x *
                        (f x - ∑ y : Fin 3, swapLaw3.prob y * f y) ^ 2) ∧
                S_ref.DetailedBalanced swapLaw3.prob ∧
                (∀ a x : Fin 3,
                  weightedLift S_ref π_ref (Matrix.single x x (swapLaw3.prob x : ℂ)) a a =
                    weightedLift S_ref π_ref (Matrix.single a a (swapLaw3.prob a : ℂ)) x x) ∧
                (∀ (m : ℕ) (B : Operator 3), B.IsHermitian →
                  (((stepKrausChannel (compiledStepKraus S_ref π_ref hn_r checked))^[m]) B).IsHermitian) ∧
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
                Matrix.traceNorm (((weightedLift S_ref π_ref)^[t]) A - sourceTarget swapLaw3) / 2 +
                    (t : ℝ) * δ_step ≤
                  (1 / 2 : ℝ) ^ K ∧
                Matrix.traceNorm ((Φ_step^[t]) (Enc A) - Enc (sourceTarget swapLaw3)) / 2 ≤
                  (1 / 2 : ℝ) ^ K)

#check (sharedRationalLazySwap3_multiStepReversible_synthesis :
  ∀ {R : Type*} [Fintype R] [DecidableEq R]
    (α_q : ℚ) (hα0 : 0 ≤ (α_q : ℝ)) (hα1 : (α_q : ℝ) ≤ 1)
    (k : ℕ) (T : RoundedTargets 3)
    (hT : compileTargets 3 (lazySwapRationalCoupling3 α_q)
      (lazySwapRationalKernel3 α_q) k = some T)
    (s q : ℕ),
    sharedFullBankSelectorBits 3 T.registerBits k ≤ q →
    s - 1 ≤ sharedReflectWorkCount T.registerBits q →
    3 ≤ 2 ^ s →
    ∀ (checked : Fin 3 → CheckedCompletion (2 ^ T.registerBits)),
      (∀ x : Fin 3, compileCheckedBlock T k x = some (checked x)) →
      let S_lazy := lazySource swapSource3 (α_q : ℝ) hα0 hα1
      let π_lazy := lazyLaw swapSource3 (α_q : ℝ) hα0 hα1 swapLaw3
      let r := T.registerBits
      let hn_r : 3 ≤ 2 ^ r :=
        (compileTargets_endpoint 3 (lazySwapRationalCoupling3 α_q)
          (lazySwapRationalKernel3 α_q) k T hT).2.2.2.2.1
      let w := allStatesBankWord s r q checked
      let U := allStatesBankIdealMatrix s r q checked
      S_lazy.DetailedBalanced swapLaw3.prob ∧
      S_lazy.AmplitudeReversible swapLaw3.prob ∧
      CompletelyPositive (weightedMap S_lazy π_lazy) ∧
      (∀ (m : ℕ) (a x : Fin 3),
        swapLaw3.prob x * iterKernel S_lazy m a x = swapLaw3.prob a * iterKernel S_lazy m x a) ∧
      (∀ (m : ℕ) (a x : Fin 3),
        ((weightedLift S_lazy π_lazy)^[m]) (Matrix.single x x (swapLaw3.prob x : ℂ)) a a =
          ((weightedLift S_lazy π_lazy)^[m]) (Matrix.single a a (swapLaw3.prob a : ℂ)) x x) ∧
      (∀ (m : ℕ) (B₁ B₂ : Operator 3),
        Matrix.trace (B₁.conjTranspose * ((weightedLift S_lazy π_lazy)^[m]) B₂) =
          Matrix.trace ((((weightedLift S_lazy π_lazy)^[m]) B₁).conjTranspose * B₂)) ∧
      (∀ (m : ℕ) (a b x y : Fin 3),
        ((weightedLift S_lazy π_lazy)^[m]) (Matrix.single x y (1 : ℂ)) a b =
          ((weightedLift S_lazy π_lazy)^[m]) (Matrix.single a b (1 : ℂ)) x y) ∧
      (∀ (m : ℕ) (B : Operator 3),
        (((stepKrausChannel (compiledStepKraus S_lazy π_lazy hn_r checked))^[m]) B).conjTranspose =
          ((stepKrausChannel (compiledStepKraus S_lazy π_lazy hn_r checked))^[m]) B.conjTranspose ∧
        (((stepKrausChannel (compiledStepKraus S_lazy π_lazy hn_r checked))^[m]) B).transpose =
          ((stepKrausChannel (compiledStepKraus S_lazy π_lazy hn_r checked))^[m]) B.transpose) ∧
      (∀ f : Fin 3 → ℝ,
        dirichletForm S_lazy swapLaw3.prob f =
          (α_q : ℝ) * dirichletForm swapSource3 swapLaw3.prob f) ∧
      (∀ a b x y : Fin 3,
        ‖stepKrausChannel (compiledStepKraus S_lazy π_lazy hn_r checked)
            (Matrix.single x y (1 : ℂ)) a b -
          stepKrausChannel (compiledStepKraus S_lazy π_lazy hn_r checked)
            (Matrix.single a b (1 : ℂ)) x y‖ ≤
          (‖(sourceAmplitude π_lazy a * sourceAmplitude π_lazy b) /
              (sourceAmplitude π_lazy x * sourceAmplitude π_lazy y)‖ +
            ‖(sourceAmplitude π_lazy x * sourceAmplitude π_lazy y) /
              (sourceAmplitude π_lazy a * sourceAmplitude π_lazy b)‖) *
            (1 / (2 : ℝ) ^ (k + 2))) ∧
      finiteWordLegal (sharedWidth s r q) w = true ∧
      finiteCodeWordMatrix (sharedWidth s r q) w ∈
        Matrix.unitaryGroup (Reg (sharedWidth s r q)) ℂ ∧
      U ∈ Matrix.unitaryGroup (Reg (sharedWidth s r q)) ℂ ∧
      QueryCount (finiteCodeCircuit (sharedWidth s r q) w) = 0 ∧
      GateCount (finiteCodeCircuit (sharedWidth s r q) w) ≤
        3 * (2 * (32 * s + 1) + 2 * 3 * sharedOuterReflectionMaxBill r q) ∧
      (∀ o' o : Fin (2 ^ s),
        ‖(sharedSectorBlock s r q o'.val o.val (finiteCodeWordMatrix (sharedWidth s r q) w) -
            sharedSectorBlock s r q o'.val o.val U) ⊗ₖ (1 : Matrix R R ℂ)‖ ≤
          1 / (2 : ℝ) ^ (k + 2)) ∧
      (∀ a b x y : Fin 3,
        |compiledStepCoupling S_lazy hn_r checked a b x y - S_lazy.coupling a b x y| ≤
          1 / (2 : ℝ) ^ (k + 2)))

/-- Concrete `Fin 3` regression example on `swapSource3` and `swapLaw3` exercising
multi-step diagonal KMS symmetry, multi-step matrix-unit entry symmetry,
`compiledStepCoupling_symmetric`, and `iterated_channel_trace_approx`. -/
theorem multi_step_kms_and_single_entry_symm_swap3_example
    (t : ℕ) (a b x y : Fin 3) (A : Operator 3)
    {r : ℕ} (hn_r : 3 ≤ 2 ^ r) (dirsOf : Fin 3 → CheckedCompletion (2 ^ r)) :
    (swapLaw3.prob x : ℂ) *
        ((weightedLift swapSource3 swapLaw3)^[t]) (Matrix.single x x (1 : ℂ)) a a =
      (swapLaw3.prob a : ℂ) *
        ((weightedLift swapSource3 swapLaw3)^[t]) (Matrix.single a a (1 : ℂ)) x x ∧
    ((weightedLift swapSource3 swapLaw3)^[t]) (Matrix.single x y (1 : ℂ)) a b =
      ((weightedLift swapSource3 swapLaw3)^[t]) (Matrix.single a b (1 : ℂ)) x y ∧
    compiledStepCoupling swapSource3 hn_r dirsOf b a y x =
      compiledStepCoupling swapSource3 hn_r dirsOf a b x y ∧
    Matrix.trace (((stepKrausChannel (compiledStepKraus swapSource3 swapLaw3 hn_r dirsOf))^[t]) A) -
        Matrix.trace A =
      Matrix.trace
        (((stepKrausChannel (compiledStepKraus swapSource3 swapLaw3 hn_r dirsOf))^[t]) A -
          ((weightedLift swapSource3 swapLaw3)^[t]) A) :=
  ⟨weightedLift_iter_diagonal_kms_symmetry_mul swapSource3 swapLaw3 detailedBalanced_swapSource3 t a x,
    weightedLift_iter_single_entry_symm_of_amplitudeReversible swapSource3 swapLaw3
      amplitudeReversible_swapSource3 t a b x y,
    compiledStepCoupling_symmetric swapSource3 hn_r dirsOf a b x y,
    iterated_channel_trace_approx swapSource3 swapLaw3 t
      ((stepKrausChannel (compiledStepKraus swapSource3 swapLaw3 hn_r dirsOf))^[t]) A⟩

#print axioms compiledStepCoupling_symmetric
#print axioms stepKrausChannel_compiledStepKraus_transpose
#print axioms stepKrausChannel_compiledStepKraus_iterate_transpose
#print axioms stepKrausChannel_iterate_conjTranspose
#print axioms weightedLift_iter_conjTranspose
#print axioms weightedLift_iter_transpose
#print axioms weightedLift_iter_diagonal_kms_symmetry_mul
#print axioms weightedLift_iter_single_entry_symm_of_amplitudeReversible
#print axioms iterated_channel_diagonal_kms_approx
#print axioms iterated_channel_diagonal_kms_precision_budget
#print axioms iterated_channel_single_entry_symm_approx
#print axioms iterated_channel_single_entry_symm_precision_budget
#print axioms iterated_channel_hilbertSchmidt_approx
#print axioms iterated_channel_trace_approx
#print axioms sharedRationalMultiStepKMSAndSpectral_refresh_synthesis
#print axioms sharedRationalMultiStepHilbertSchmidtAndSpectral_lazy_synthesis
#print axioms sharedRationalRefreshSwap3_multiStepKMS_synthesis
#print axioms sharedRationalLazySwap3_multiStepReversible_synthesis
#print axioms multi_step_kms_and_single_entry_symm_swap3_example

end QuantumAlgorithmResearchTests.CouplingCPSharedRationalMultiStepKMSRegression
