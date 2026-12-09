import QuantumAlgorithmResearch.CouplingCPCharacterization.SharedRationalMultiStepTrajectoryBridge
import Qatlib.Concepts.GramQueryCore.GramRealization.MatrixFactors.RationalLDL
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.AdaptiveCP.BranchTrace

/-! # Regression tests for multi-step trajectory bridge from the shared rational bank to quantitative Doeblin mixing -/

namespace QuantumAlgorithmResearchTests.CouplingCPSharedRationalMultiStepTrajectoryRegression

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000


open QuantumAlgorithmResearch.CouplingCPCharacterization
open QuantumAlgorithmResearch.CouplingCPCharacterization.General
open QuantumAlgorithmResearch.CouplingCPCharacterization.Dyadic
open QuantumAlgorithmResearch.CouplingCPCharacterization.RationalLDL
open QuantumAlgorithmResearch.CouplingCPCharacterization.FixedWord
open Matrix
open scoped Classical BigOperators Matrix.Norms.L2Operator Kronecker ComplexOrder

#check (compiledStepCoupling :
  {n r : ℕ} → CouplingSource (Fin n) →
    n ≤ 2 ^ r → (Fin n → CheckedCompletion (2 ^ r)) →
    Fin n → Fin n → Fin n → Fin n → ℝ)

#check (compiledStepCoupling_approx_coupling :
  ∀ {n : ℕ} (S : CouplingSource (Fin n))
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ),
    (∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y) →
    (∀ a x, (P a x : ℝ) = S.kernel a x) →
    ∀ (k : ℕ) (T : RoundedTargets n),
      compileTargets n C P k = some T →
      ∀ (hn_r : n ≤ 2 ^ T.registerBits)
        (checked : Fin n → CheckedCompletion (2 ^ T.registerBits)),
        (∀ x : Fin n, compileCheckedBlock T k x = some (checked x)) →
        ∀ (a b x y : Fin n),
          |compiledStepCoupling S hn_r checked a b x y - S.coupling a b x y| ≤
            1 / (2 : ℝ) ^ (k + 2))

#check (stepKrausChannel_compiledStepKraus_apply :
  ∀ {n r : ℕ} (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (hn_r : n ≤ 2 ^ r) (dirsOf : Fin n → CheckedCompletion (2 ^ r))
    (A : Matrix (Fin n) (Fin n) ℂ) (x y : Fin n),
    stepKrausChannel (compiledStepKraus S π hn_r dirsOf) A x y =
      ∑ a : Fin n, ∑ b : Fin n,
        ((sourceAmplitude π x * sourceAmplitude π y) /
          (sourceAmplitude π a * sourceAmplitude π b)) *
        (compiledStepCoupling S hn_r dirsOf a b x y : ℂ) * A a b)

#check (stepKrausChannel_compiledStepKraus_sub_weightedLift_apply :
  ∀ {n r : ℕ} (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (hn_r : n ≤ 2 ^ r) (dirsOf : Fin n → CheckedCompletion (2 ^ r))
    (A : Matrix (Fin n) (Fin n) ℂ) (x y : Fin n),
    (stepKrausChannel (compiledStepKraus S π hn_r dirsOf) A -
        weightedLift S π A) x y =
      ∑ a : Fin n, ∑ b : Fin n,
        ((sourceAmplitude π x * sourceAmplitude π y) /
          (sourceAmplitude π a * sourceAmplitude π b)) *
        ((compiledStepCoupling S hn_r dirsOf a b x y - S.coupling a b x y : ℝ) : ℂ) *
          A a b)

#check (stepKrausChannel_compiledStepKraus_sub_weightedLift_entry_norm_le :
  ∀ {n : ℕ} (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ),
    (∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y) →
    (∀ a x, (P a x : ℝ) = S.kernel a x) →
    ∀ (k : ℕ) (T : RoundedTargets n),
      compileTargets n C P k = some T →
      ∀ (hn_r : n ≤ 2 ^ T.registerBits)
        (checked : Fin n → CheckedCompletion (2 ^ T.registerBits)),
        (∀ x : Fin n, compileCheckedBlock T k x = some (checked x)) →
        ∀ (A : Matrix (Fin n) (Fin n) ℂ) (x y : Fin n),
          ‖(stepKrausChannel (compiledStepKraus S π hn_r checked) A -
              weightedLift S π A) x y‖ ≤
            (1 / (2 : ℝ) ^ (k + 2)) *
              ∑ a : Fin n, ∑ b : Fin n,
                ‖(sourceAmplitude π x * sourceAmplitude π y) /
                  (sourceAmplitude π a * sourceAmplitude π b)‖ * ‖A a b‖)

#check (stepKrausChannel_idealStepKraus_eq_weightedLift_fun :
  ∀ {n : ℕ} (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ),
    (∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y) →
    (∀ a x, (P a x : ℝ) = S.kernel a x) →
    ∀ (k : ℕ) (T : RoundedTargets n),
      compileTargets n C P k = some T →
      stepKrausChannel (idealStepKraus S π P T) = weightedLift S π)

#check (stepKrausChannel_idealStepKraus_iterate_eq_weightedLift_iterate :
  ∀ {n : ℕ} (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ),
    (∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y) →
    (∀ a x, (P a x : ℝ) = S.kernel a x) →
    ∀ (k : ℕ) (T : RoundedTargets n),
      compileTargets n C P k = some T →
      ∀ (t : ℕ) (A : Matrix (Fin n) (Fin n) ℂ),
        ((stepKrausChannel (idealStepKraus S π P T))^[t]) A =
          ((weightedLift S π)^[t]) A)

#check (stepKrausChannel_sharedBankStepKraus_allStatesBankIdealMatrix_eq :
  ∀ {n : ℕ} (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    {s r q : ℕ}, s - 1 ≤ sharedReflectWorkCount r q →
    n ≤ 2 ^ s → ∀ (hn_r : n ≤ 2 ^ r)
      (dirsOf : Fin n → CheckedCompletion (2 ^ r)),
      (∀ x : Fin n, ∀ d ∈ (dirsOf x).block.directions,
        (1 / 2 : ℚ) ≤ ∑ j : Fin (2 ^ r), (d.get j) ^ 2) →
      stepKrausChannel
          (sharedBankStepKraus S π s r q hn_r (allStatesBankIdealMatrix s r q dirsOf)) =
        stepKrausChannel (compiledStepKraus S π hn_r dirsOf))

#check (stepKrausChannel_sharedBankStepKraus_allStatesBankIdealMatrix_iterate_eq :
  ∀ {n : ℕ} (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    {s r q : ℕ}, s - 1 ≤ sharedReflectWorkCount r q →
    n ≤ 2 ^ s → ∀ (hn_r : n ≤ 2 ^ r)
      (dirsOf : Fin n → CheckedCompletion (2 ^ r)),
      (∀ x : Fin n, ∀ d ∈ (dirsOf x).block.directions,
        (1 / 2 : ℚ) ≤ ∑ j : Fin (2 ^ r), (d.get j) ^ 2) →
      ∀ (t : ℕ) (A : Matrix (Fin n) (Fin n) ℂ),
        ((stepKrausChannel
          (sharedBankStepKraus S π s r q hn_r (allStatesBankIdealMatrix s r q dirsOf)))^[t]) A =
          ((stepKrausChannel (compiledStepKraus S π hn_r dirsOf))^[t]) A)

#check (trajectory_hybrid_traceNorm_le_of_step_recurrence :
  ∀ {n D : ℕ} (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (Enc : Operator n →ₗ[ℂ] Operator D)
    (A : Operator n) (ρ_phys : ℕ → Operator D) (δ_step : ℝ),
    ρ_phys 0 = Enc A →
    (∀ m : ℕ,
      Matrix.traceNorm (ρ_phys (m + 1) - Enc (((weightedLift S π)^[m + 1]) A)) / 2 ≤
        Matrix.traceNorm (ρ_phys m - Enc (((weightedLift S π)^[m]) A)) / 2 + δ_step) →
    ∀ (t : ℕ),
      Matrix.traceNorm (ρ_phys t - Enc (((weightedLift S π)^[t]) A)) / 2 ≤
        (t : ℝ) * δ_step)

#check (iterated_map_hybrid_traceNorm_le :
  ∀ {n D : ℕ} (S : CouplingSource (Fin n)) (π : StationaryLaw S)
    (Enc : Operator n →ₗ[ℂ] Operator D)
    (Φ_step : Operator D →ₗ[ℂ] Operator D),
    (∀ X : Operator D, Matrix.traceNorm (Φ_step X) ≤ Matrix.traceNorm X) →
    ∀ (A : Operator n) (δ_step : ℝ),
      (∀ m : ℕ,
        Matrix.traceNorm
            (Φ_step (Enc (((weightedLift S π)^[m]) A)) -
              Enc (((weightedLift S π)^[m + 1]) A)) / 2 ≤
          δ_step) →
      ∀ (t : ℕ),
        Matrix.traceNorm ((Φ_step^[t]) (Enc A) - Enc (((weightedLift S π)^[t]) A)) / 2 ≤
          (t : ℝ) * δ_step)

#check (sharedRationalMultiStepTrajectory_endpoint :
  ∀ {R : Type*} [Fintype R] [DecidableEq R]
    {n D : ℕ} (S : CouplingSource (Fin n)) (π : StationaryLaw S),
    CompletelyPositive (weightedMap S π) →
    ∀ (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ),
      (∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y) →
      (∀ a x, (P a x : ℝ) = S.kernel a x) →
      ∀ (k : ℕ) (T : RoundedTargets n) (hT : compileTargets n C P k = some T)
        (s q : ℕ),
        sharedFullBankSelectorBits n T.registerBits k ≤ q →
        s - 1 ≤ sharedReflectWorkCount T.registerBits q →
        n ≤ 2 ^ s →
        ∀ (checked : Fin n → CheckedCompletion (2 ^ T.registerBits)),
          (∀ x : Fin n, compileCheckedBlock T k x = some (checked x)) →
          ∀ {γ C_dom : ℝ}, 0 ≤ γ → γ ≤ 1 →
            (∀ x y : Fin n, x ≠ y → SourcePair.survival S 1 x y ≤ 1 - γ) →
            ∀ {N_ε B_c : ℕ}, (1 : ℝ) ≤ (N_ε : ℝ) * γ →
              0 ≤ C_dom → C_dom ≤ (2 : ℝ) ^ B_c →
              (∀ x : Fin n, 1 ≤ C_dom * π.prob x) →
              ∀ (K : ℕ) (A : Operator n), A.PosSemidef → Matrix.trace A = 1 →
                ∀ (Enc : Operator n →ₗ[ℂ] Operator D),
                  (∀ B : Operator n, Matrix.traceNorm (Enc B) = Matrix.traceNorm B) →
                  ∀ (Φ_step : Operator D →ₗ[ℂ] Operator D),
                    (∀ X : Operator D, Matrix.traceNorm (Φ_step X) ≤ Matrix.traceNorm X) →
                    ∀ (δ_step : ℝ),
                      (∀ m : ℕ,
                        Matrix.traceNorm
                            (Φ_step (Enc (((weightedLift S π)^[m]) A)) -
                              Enc (((weightedLift S π)^[m + 1]) A)) / 2 ≤
                          δ_step) →
                      (quantitativeMixingSteps N_ε B_c (K + 1) : ℝ) * δ_step ≤
                        (1 / 2 : ℝ) ^ (K + 1) →
                      let r := T.registerBits
                      let hn_r : n ≤ 2 ^ r := (compileTargets_endpoint n C P k T hT).2.2.2.2.1
                      let w := allStatesBankWord s r q checked
                      let U := allStatesBankIdealMatrix s r q checked
                      let t := quantitativeMixingSteps N_ε B_c (K + 1)
                      finiteWordLegal (sharedWidth s r q) w = true ∧
                      finiteCodeWordMatrix (sharedWidth s r q) w ∈
                        Matrix.unitaryGroup (Reg (sharedWidth s r q)) ℂ ∧
                      U ∈ Matrix.unitaryGroup (Reg (sharedWidth s r q)) ℂ ∧
                      QueryCount (finiteCodeCircuit (sharedWidth s r q) w) = 0 ∧
                      GateCount (finiteCodeCircuit (sharedWidth s r q) w) ≤
                        n * (2 * (32 * s + 1) + 2 * n * sharedOuterReflectionMaxBill r q) ∧
                      ‖((finiteCodeWordMatrix (sharedWidth s r q) w - U) *
                          sharedFreshColumns s r q) ⊗ₖ (1 : Matrix R R ℂ)‖ ≤
                        1 / (2 : ℝ) ^ (k + 2) ∧
                      (∀ o' o : Fin (2 ^ s),
                        ‖(sharedSectorBlock s r q o'.val o.val
                            (finiteCodeWordMatrix (sharedWidth s r q) w) -
                          sharedSectorBlock s r q o'.val o.val U) ⊗ₖ (1 : Matrix R R ℂ)‖ ≤
                          1 / (2 : ℝ) ^ (k + 2)) ∧
                      (∀ (m : ℕ) (B : Matrix (Fin n) (Fin n) ℂ),
                        ((stepKrausChannel (idealStepKraus S π P T))^[m]) B =
                          ((weightedLift S π)^[m]) B) ∧
                      (∀ (m : ℕ) (B : Matrix (Fin n) (Fin n) ℂ),
                        ((stepKrausChannel (sharedBankStepKraus S π s r q hn_r U))^[m]) B =
                          ((stepKrausChannel (compiledStepKraus S π hn_r checked))^[m]) B) ∧
                      (∀ a b x y : Fin n,
                        |compiledStepCoupling S hn_r checked a b x y - S.coupling a b x y| ≤
                          1 / (2 : ℝ) ^ (k + 2)) ∧
                      Matrix.traceNorm
                          ((Φ_step^[t]) (Enc A) - Enc (((weightedLift S π)^[t]) A)) / 2 ≤
                        (t : ℝ) * δ_step ∧
                      Matrix.traceNorm (((weightedLift S π)^[t]) A - sourceTarget π) / 2 ≤
                        (1 / 2 : ℝ) ^ (K + 1) ∧
                      Matrix.traceNorm ((Φ_step^[t]) (Enc A) - Enc (sourceTarget π)) / 2 ≤
                        (1 / 2 : ℝ) ^ K)

#check (sharedRationalMultiStepDoeblinTrajectory_endpoint :
  ∀ {R : Type*} [Fintype R] [DecidableEq R]
    {n D : ℕ} (S : CouplingSource (Fin n)) (π : StationaryLaw S),
    CompletelyPositive (weightedMap S π) →
    ∀ (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ),
      (∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y) →
      (∀ a x, (P a x : ℝ) = S.kernel a x) →
      ∀ (k : ℕ) (T : RoundedTargets n) (hT : compileTargets n C P k = some T)
        (s q : ℕ),
        sharedFullBankSelectorBits n T.registerBits k ≤ q →
        s - 1 ≤ sharedReflectWorkCount T.registerBits q →
        n ≤ 2 ^ s →
        ∀ (checked : Fin n → CheckedCompletion (2 ^ T.registerBits)),
          (∀ x : Fin n, compileCheckedBlock T k x = some (checked x)) →
          ∀ {r_step : ℕ} {γ C_dom : ℝ}, 0 ≤ γ → γ ≤ 1 →
            (∀ x y : Fin n, x ≠ y → SourcePair.survival S r_step x y ≤ 1 - γ) →
            ∀ {N_ε B_c : ℕ}, (1 : ℝ) ≤ (N_ε : ℝ) * γ →
              0 ≤ C_dom → C_dom ≤ (2 : ℝ) ^ B_c →
              (∀ x : Fin n, 1 ≤ C_dom * π.prob x) →
              ∀ (K : ℕ) (A : Operator n), A.PosSemidef → Matrix.trace A = 1 →
                ∀ (Enc : Operator n →ₗ[ℂ] Operator D),
                  (∀ B : Operator n, Matrix.traceNorm (Enc B) = Matrix.traceNorm B) →
                  ∀ (Φ_step : Operator D →ₗ[ℂ] Operator D),
                    (∀ X : Operator D, Matrix.traceNorm (Φ_step X) ≤ Matrix.traceNorm X) →
                    ∀ (δ_step : ℝ),
                      (∀ m : ℕ,
                        Matrix.traceNorm
                            (Φ_step (Enc (((weightedLift S π)^[m]) A)) -
                              Enc (((weightedLift S π)^[m + 1]) A)) / 2 ≤
                          δ_step) →
                      (multiStepQuantitativeMixingSteps r_step N_ε B_c (K + 1) : ℝ) * δ_step ≤
                        (1 / 2 : ℝ) ^ (K + 1) →
                      let r := T.registerBits
                      let hn_r : n ≤ 2 ^ r := (compileTargets_endpoint n C P k T hT).2.2.2.2.1
                      let w := allStatesBankWord s r q checked
                      let U := allStatesBankIdealMatrix s r q checked
                      let t := multiStepQuantitativeMixingSteps r_step N_ε B_c (K + 1)
                      finiteWordLegal (sharedWidth s r q) w = true ∧
                      finiteCodeWordMatrix (sharedWidth s r q) w ∈
                        Matrix.unitaryGroup (Reg (sharedWidth s r q)) ℂ ∧
                      U ∈ Matrix.unitaryGroup (Reg (sharedWidth s r q)) ℂ ∧
                      QueryCount (finiteCodeCircuit (sharedWidth s r q) w) = 0 ∧
                      GateCount (finiteCodeCircuit (sharedWidth s r q) w) ≤
                        n * (2 * (32 * s + 1) + 2 * n * sharedOuterReflectionMaxBill r q) ∧
                      ‖((finiteCodeWordMatrix (sharedWidth s r q) w - U) *
                          sharedFreshColumns s r q) ⊗ₖ (1 : Matrix R R ℂ)‖ ≤
                        1 / (2 : ℝ) ^ (k + 2) ∧
                      (∀ o' o : Fin (2 ^ s),
                        ‖(sharedSectorBlock s r q o'.val o.val
                            (finiteCodeWordMatrix (sharedWidth s r q) w) -
                          sharedSectorBlock s r q o'.val o.val U) ⊗ₖ (1 : Matrix R R ℂ)‖ ≤
                          1 / (2 : ℝ) ^ (k + 2)) ∧
                      (∀ (m : ℕ) (B : Matrix (Fin n) (Fin n) ℂ),
                        ((stepKrausChannel (idealStepKraus S π P T))^[m]) B =
                          ((weightedLift S π)^[m]) B) ∧
                      (∀ (m : ℕ) (B : Matrix (Fin n) (Fin n) ℂ),
                        ((stepKrausChannel (sharedBankStepKraus S π s r q hn_r U))^[m]) B =
                          ((stepKrausChannel (compiledStepKraus S π hn_r checked))^[m]) B) ∧
                      (∀ a b x y : Fin n,
                        |compiledStepCoupling S hn_r checked a b x y - S.coupling a b x y| ≤
                          1 / (2 : ℝ) ^ (k + 2)) ∧
                      Matrix.traceNorm
                          ((Φ_step^[t]) (Enc A) - Enc (((weightedLift S π)^[t]) A)) / 2 ≤
                        (t : ℝ) * δ_step ∧
                      Matrix.traceNorm (((weightedLift S π)^[t]) A - sourceTarget π) / 2 ≤
                        (1 / 2 : ℝ) ^ (K + 1) ∧
                      Matrix.traceNorm ((Φ_step^[t]) (Enc A) - Enc (sourceTarget π)) / 2 ≤
                        (1 / 2 : ℝ) ^ K)

/-- Concrete 2-state completion family on `r = 1`. -/
def trajectoryExampleDirsOf : Fin 2 → CheckedCompletion (2 ^ 1)
  | ⟨0, _⟩ => ⟨⟨Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.materializeData 1, [#v[(1 : ℚ), 0]]⟩, Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.materializeData 1, 0⟩
  | ⟨1, _⟩ => ⟨⟨Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.materializeData 1, [#v[(3 / 5 : ℚ), 4 / 5]]⟩, Qatlib.Concepts.GramQueryCore.GramRealization.RationalLDL.materializeData 1, 0⟩

/-- Concrete regression test for `stepKrausChannel_sharedBankStepKraus_allStatesBankIdealMatrix_iterate_eq`,
`stepKrausChannel_compiledStepKraus_apply`, and `trajectory_hybrid_traceNorm_le_of_step_recurrence` on
`n = 2, r = 1, s = 2`. -/
theorem multi_step_trajectory_kraus_and_telescoping_example
    (S : CouplingSource (Fin 2)) (π : StationaryLaw S)
    (q t : ℕ) (hs : 2 - 1 ≤ sharedReflectWorkCount 1 q)
    (A : Matrix (Fin 2) (Fin 2) ℂ) :
    let hn_r : 2 ≤ 2 ^ 1 := by decide
    ((stepKrausChannel
      (sharedBankStepKraus S π 2 1 q hn_r
        (allStatesBankIdealMatrix 2 1 q trajectoryExampleDirsOf)))^[t]) A =
      ((stepKrausChannel (compiledStepKraus S π hn_r trajectoryExampleDirsOf))^[t]) A ∧
    (∀ x y : Fin 2,
      stepKrausChannel (compiledStepKraus S π hn_r trajectoryExampleDirsOf) A x y =
        ∑ a : Fin 2, ∑ b : Fin 2,
          ((sourceAmplitude π x * sourceAmplitude π y) /
            (sourceAmplitude π a * sourceAmplitude π b)) *
          (compiledStepCoupling S hn_r trajectoryExampleDirsOf a b x y : ℂ) * A a b) ∧
    Matrix.traceNorm
        ((((weightedLift S π)^[t]) A) - ((weightedLift S π)^[t]) A) / 2 ≤
      (t : ℝ) * 0 := by
  dsimp only
  have hn_s : 2 ≤ 2 ^ 2 := by decide
  have hn_r : 2 ≤ 2 ^ 1 := by decide
  have hdirs : ∀ x : Fin 2, ∀ d ∈ (trajectoryExampleDirsOf x).block.directions,
      (1 / 2 : ℚ) ≤ ∑ j : Fin (2 ^ 1), (d.get j) ^ 2 := by
    intro x d hd
    fin_cases x
    · simp only [trajectoryExampleDirsOf, List.mem_singleton] at hd
      subst hd
      change (1 / 2 : ℚ) ≤ ∑ j : Fin 2, ((#v[(1 : ℚ), 0] : Vector ℚ 2).get j) ^ 2
      rw [Fin.sum_univ_two]
      norm_num [Vector.get]
    · simp only [trajectoryExampleDirsOf, List.mem_singleton] at hd
      subst hd
      change (1 / 2 : ℚ) ≤ ∑ j : Fin 2, ((#v[(3 / 5 : ℚ), 4 / 5] : Vector ℚ 2).get j) ^ 2
      rw [Fin.sum_univ_two]
      norm_num [Vector.get]
  refine ⟨?_, ?_, ?_⟩
  · exact stepKrausChannel_sharedBankStepKraus_allStatesBankIdealMatrix_iterate_eq
      S π hs hn_s hn_r trajectoryExampleDirsOf hdirs t A
  · intro x y
    exact stepKrausChannel_compiledStepKraus_apply S π hn_r trajectoryExampleDirsOf A x y
  · exact trajectory_hybrid_traceNorm_le_of_step_recurrence S π LinearMap.id A
      (fun m => ((weightedLift S π)^[m]) A) 0 rfl (fun m => by simp) t

#print axioms compiledStepCoupling
#print axioms compiledStepCoupling_approx_coupling
#print axioms stepKrausChannel_compiledStepKraus_apply
#print axioms stepKrausChannel_compiledStepKraus_sub_weightedLift_apply
#print axioms stepKrausChannel_compiledStepKraus_sub_weightedLift_entry_norm_le
#print axioms stepKrausChannel_idealStepKraus_eq_weightedLift_fun
#print axioms stepKrausChannel_idealStepKraus_iterate_eq_weightedLift_iterate
#print axioms stepKrausChannel_sharedBankStepKraus_allStatesBankIdealMatrix_eq
#print axioms stepKrausChannel_sharedBankStepKraus_allStatesBankIdealMatrix_iterate_eq
#print axioms trajectory_hybrid_traceNorm_le_of_step_recurrence
#print axioms iterated_map_hybrid_traceNorm_le
#print axioms sharedRationalMultiStepTrajectory_endpoint
#print axioms sharedRationalMultiStepDoeblinTrajectory_endpoint
#print axioms multi_step_trajectory_kraus_and_telescoping_example

end QuantumAlgorithmResearchTests.CouplingCPSharedRationalMultiStepTrajectoryRegression
