import QuantumAlgorithmResearch.CouplingCPCharacterization.SharedRationalTrajectoryPrecisionSynthesis
import Qatlib.Foundations.PureStateMath.MixedState
import Qatlib.Concepts.GateVocabulary.FiniteGateDescription
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.UniformBqp.FiniteGateWord
open Qatlib.Concepts.AdaptiveCP.BranchTrace

/-! # Regression tests for logarithmic trajectory precision schedule and end-to-end synthesis -/

namespace QuantumAlgorithmResearchTests.CouplingCPTrajectoryPrecisionSynthesisRegression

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

#check (trajectoryCompilationPrecision : ℕ → ℕ → ℕ → ℕ)

#check (multiStepTrajectoryCompilationPrecision : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ)

#check (nat_cast_le_two_pow_size :
  ∀ (t : ℕ), (t : ℝ) ≤ (2 : ℝ) ^ Nat.size t)

#check (trajectoryCompilationPrecision_step_error_budget :
  ∀ (t B_M K k : ℕ),
    trajectoryCompilationPrecision t B_M K ≤ k →
    (t : ℝ) * ((2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2))) ≤ (1 / 2 : ℝ) ^ (K + 1))

#check (trajectoryCompilationPrecision_zero_step_error_budget :
  ∀ (t K k : ℕ),
    trajectoryCompilationPrecision t 0 K ≤ k →
    (t : ℝ) * (1 / (2 : ℝ) ^ (k + 2)) ≤ (1 / 2 : ℝ) ^ (K + 1))

#check (two_part_precision_budget_le :
  ∀ {d_ideal d_comp : ℝ} (K : ℕ),
    d_ideal ≤ (1 / 2 : ℝ) ^ (K + 1) →
    d_comp ≤ (1 / 2 : ℝ) ^ (K + 1) →
    d_ideal + d_comp ≤ (1 / 2 : ℝ) ^ K)

#check (sharedRationalMultiStepTrajectoryPrecision_synthesis :
  ∀ {R : Type*} [Fintype R] [DecidableEq R]
    {n D : ℕ} (S : CouplingSource (Fin n)) (π : StationaryLaw S),
    CompletelyPositive (weightedMap S π) →
    ∀ (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ),
      (∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y) →
      (∀ a x, (P a x : ℝ) = S.kernel a x) →
      ∀ {r_step N_ε B_c B_M K k : ℕ},
        multiStepTrajectoryCompilationPrecision r_step N_ε B_c B_M K ≤ k →
        ∀ (T : RoundedTargets n) (hT : compileTargets n C P k = some T)
          (s q : ℕ),
          sharedFullBankSelectorBits n T.registerBits k ≤ q →
          s - 1 ≤ sharedReflectWorkCount T.registerBits q →
          n ≤ 2 ^ s →
          ∀ (checked : Fin n → CheckedCompletion (2 ^ T.registerBits)),
            (∀ x : Fin n, compileCheckedBlock T k x = some (checked x)) →
            ∀ {γ C_dom : ℝ}, 0 ≤ γ → γ ≤ 1 →
              (∀ x y : Fin n, x ≠ y → SourcePair.survival S r_step x y ≤ 1 - γ) →
              (1 : ℝ) ≤ (N_ε : ℝ) * γ →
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
                            (Φ_step (Enc (((weightedLift S π)^[m]) A)) -
                              Enc (((weightedLift S π)^[m + 1]) A)) / 2 ≤
                          δ_step) →
                      δ_step ≤ (2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2)) →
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
                            |compiledStepCoupling S hn_r checked a b x y - S.coupling a b x y|) ≤
                          (1 / 2 : ℝ) ^ (K + 1)) ∧
                      (t : ℝ) * δ_step ≤ (1 / 2 : ℝ) ^ (K + 1) ∧
                      Matrix.traceNorm (((weightedLift S π)^[t]) A - sourceTarget π) / 2 ≤
                        (1 / 2 : ℝ) ^ (K + 1) ∧
                      Matrix.traceNorm (((weightedLift S π)^[t]) A - sourceTarget π) / 2 +
                          (t : ℝ) * δ_step ≤
                        (1 / 2 : ℝ) ^ K ∧
                      Matrix.traceNorm ((Φ_step^[t]) (Enc A) - Enc (sourceTarget π)) / 2 ≤
                        (1 / 2 : ℝ) ^ K)

#check (sharedRationalTrajectoryPrecision_synthesis :
  ∀ {R : Type*} [Fintype R] [DecidableEq R]
    {n D : ℕ} (S : CouplingSource (Fin n)) (π : StationaryLaw S),
    CompletelyPositive (weightedMap S π) →
    ∀ (C : Fin n → Fin n → Fin n → Fin n → ℚ) (P : Fin n → Fin n → ℚ),
      (∀ a b x y, (C a b x y : ℝ) = S.coupling a b x y) →
      (∀ a x, (P a x : ℝ) = S.kernel a x) →
      ∀ {N_ε B_c B_M K k : ℕ},
        trajectoryCompilationPrecision (quantitativeMixingSteps N_ε B_c (K + 1)) B_M K ≤ k →
        ∀ (T : RoundedTargets n) (hT : compileTargets n C P k = some T)
          (s q : ℕ),
          sharedFullBankSelectorBits n T.registerBits k ≤ q →
          s - 1 ≤ sharedReflectWorkCount T.registerBits q →
          n ≤ 2 ^ s →
          ∀ (checked : Fin n → CheckedCompletion (2 ^ T.registerBits)),
            (∀ x : Fin n, compileCheckedBlock T k x = some (checked x)) →
            ∀ {γ C_dom : ℝ}, 0 ≤ γ → γ ≤ 1 →
              (∀ x y : Fin n, x ≠ y → SourcePair.survival S 1 x y ≤ 1 - γ) →
              (1 : ℝ) ≤ (N_ε : ℝ) * γ →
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
                            (Φ_step (Enc (((weightedLift S π)^[m]) A)) -
                              Enc (((weightedLift S π)^[m + 1]) A)) / 2 ≤
                          δ_step) →
                      δ_step ≤ (2 : ℝ) ^ B_M * (1 / (2 : ℝ) ^ (k + 2)) →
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
                            |compiledStepCoupling S hn_r checked a b x y - S.coupling a b x y|) ≤
                          (1 / 2 : ℝ) ^ (K + 1)) ∧
                      (t : ℝ) * δ_step ≤ (1 / 2 : ℝ) ^ (K + 1) ∧
                      Matrix.traceNorm (((weightedLift S π)^[t]) A - sourceTarget π) / 2 ≤
                        (1 / 2 : ℝ) ^ (K + 1) ∧
                      Matrix.traceNorm (((weightedLift S π)^[t]) A - sourceTarget π) / 2 +
                          (t : ℝ) * δ_step ≤
                        (1 / 2 : ℝ) ^ K ∧
                      Matrix.traceNorm ((Φ_step^[t]) (Enc A) - Enc (sourceTarget π)) / 2 ≤
                        (1 / 2 : ℝ) ^ K)

/-- Concrete regression test for `trajectoryCompilationPrecision`,
`multiStepTrajectoryCompilationPrecision`, `nat_cast_le_two_pow_size`,
`trajectoryCompilationPrecision_step_error_budget`,
`trajectoryCompilationPrecision_zero_step_error_budget`, and `two_part_precision_budget_le`. -/
theorem trajectory_precision_schedule_and_budget_example :
    trajectoryCompilationPrecision 12 1 3 = 8 ∧
    multiStepTrajectoryCompilationPrecision 2 1 1 1 3 = 9 ∧
    (12 : ℝ) ≤ (2 : ℝ) ^ Nat.size 12 ∧
    (12 : ℝ) * ((2 : ℝ) ^ 1 * (1 / (2 : ℝ) ^ (8 + 2))) ≤ (1 / 2 : ℝ) ^ (3 + 1) ∧
    (12 : ℝ) * (1 / (2 : ℝ) ^ (7 + 2)) ≤ (1 / 2 : ℝ) ^ (3 + 1) ∧
    (1 / 2 : ℝ) ^ (3 + 1) + (12 : ℝ) * ((2 : ℝ) ^ 1 * (1 / (2 : ℝ) ^ (8 + 2))) ≤
      (1 / 2 : ℝ) ^ 3 := by
  have hbud := trajectoryCompilationPrecision_step_error_budget 12 1 3 8 (by decide)
  refine ⟨rfl, rfl, nat_cast_le_two_pow_size 12, hbud,
    trajectoryCompilationPrecision_zero_step_error_budget 12 3 7 (by decide),
    two_part_precision_budget_le 3 le_rfl hbud⟩

#print axioms trajectoryCompilationPrecision
#print axioms multiStepTrajectoryCompilationPrecision
#print axioms nat_cast_le_two_pow_size
#print axioms trajectoryCompilationPrecision_step_error_budget
#print axioms trajectoryCompilationPrecision_zero_step_error_budget
#print axioms two_part_precision_budget_le
#print axioms sharedRationalMultiStepTrajectoryPrecision_synthesis
#print axioms sharedRationalTrajectoryPrecision_synthesis
#print axioms trajectory_precision_schedule_and_budget_example

end QuantumAlgorithmResearchTests.CouplingCPTrajectoryPrecisionSynthesisRegression
