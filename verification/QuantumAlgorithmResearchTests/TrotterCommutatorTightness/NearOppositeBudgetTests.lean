import QuantumAlgorithmResearch.TrotterCommutatorTightness.NearOppositeBudgetEnvelope
open Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError

/-! Literal matrix, same-budget and same-execution consumers for P12. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
noncomputable section
namespace TrotterNearOppositeBudgetTests
open Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Matrix TrotterIntegralResearch Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization
open TrotterNearOppositeResearch
open scoped Classical BigOperators Matrix.Norms.L2Operator

private def A (ε : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1/2 : ℝ) • (!![Complex.I,0;0,-Complex.I]+ε • !![0,Complex.I;Complex.I,0])

private def B (ε : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1/2 : ℝ) • (-!![Complex.I,0;0,-Complex.I]+ε • !![0,Complex.I;Complex.I,0])

private theorem nearA_literal (ε : ℝ) : nearA ε=A ε := by rw [nearA_eq]; rfl
private theorem nearB_literal (ε : ℝ) : nearB ε=B ε := by rw [nearB_eq]; rfl

theorem literal_local_budget (k : ℕ) (ε : ℝ) (hε : |ε| ≤ 1) :
    orderedPrefixBudget (recursiveSuzukiGenerators [A ε,B ε] k) (2*k+2) ≤
      |ε| * (2 : ℝ)^(2*k+1) * (2*(7/3 : ℝ)^k)^(2*k+3) := by
  have h := near_local_budget_envelope k ε hε
  rw [nearA_literal,nearB_literal,show 2*(k+1)=2*k+2 by omega] at h
  simpa only [budgetEnvelopeConstant,coefficientMassBound,mul_assoc] using! h

theorem literal_register_budget (N k : ℕ) (ε : ℝ) (hε : |ε| ≤ 1) :
    orderedPrefixBudget (recursiveSuzukiGenerators (interleaved N (A ε) (B ε)) k) (2*k+2) ≤
      (N : ℝ)*|ε| * (2 : ℝ)^(2*k+1) * (2*(7/3 : ℝ)^k)^(2*k+3) := by
  have h := nearBudget_envelope N k ε hε
  simpa only [nearBudget,nearInput,nearA_literal,nearB_literal,
    show 2*(k+1)=2*k+2 by omega,budgetEnvelopeConstant,coefficientMassBound,mul_assoc] using! h

theorem literal_zero_epsilon (N k : ℕ) :
    orderedPrefixBudget (recursiveSuzukiGenerators (interleaved N (A 0) (B 0)) k) (2*k+2)=0 := by
  simpa only [nearBudget,nearInput,nearA_literal,nearB_literal,
    show 2*(k+1)=2*k+2 by omega] using! nearBudget_zero_epsilon N k

theorem both_unit_endpoints (N k : ℕ) :
    nearBudget N k 1 ≤ (N : ℝ)*budgetEnvelopeConstant k ∧
      nearBudget N k (-1) ≤ (N : ℝ)*budgetEnvelopeConstant k := by
  constructor
  · simpa using! nearBudget_envelope N k 1 (by norm_num)
  · simpa using! nearBudget_envelope N k (-1) (by norm_num)

theorem lowest_order_envelope : budgetEnvelopeConstant 0=16 := budgetEnvelopeConstant_zero

theorem empty_register_budget (k : ℕ) (ε : ℝ) : nearBudget 0 k ε=0 := by
  rw [nearBudget_tensor]
  simp

theorem zero_epsilon_input_not_zero : ‖nearA 0‖=(1/2 : ℝ) := by
  have h := (near_norm_sq 0).1
  norm_num only [zero_pow (by decide : (2 : ℕ) ≠ 0),add_zero] at h
  nlinarith only [h,norm_nonneg (nearA 0)]

theorem literal_original_execution (N k r : ℕ) (ε t : ℝ)
    (hr : 0 < r) (hε : |ε| ≤ 1) :
    let w := recursiveSuzukiWord (interleaved N (A ε) (B ε)) k t r
    w.prod ∈ Matrix.unitaryGroup (Fin N → Fin 2) ℂ ∧ w.length=r*(4*N*5^k) ∧
      ‖w.prod-NormedSpace.exp (t • (interleaved N (A ε) (B ε)).sum)‖ ≤
        ((N : ℝ)*|ε| * budgetEnvelopeConstant k)*|t|^(2*k+3) /
          ((2*k+3 : ℝ)*(r : ℝ)^(2*(k+1))) := by
  simpa only [nearInput,nearA_literal,nearB_literal] using!
    near_budget_envelope_execution N k r ε t hr hε

#print axioms literal_local_budget
#print axioms literal_register_budget
#print axioms literal_zero_epsilon
#print axioms both_unit_endpoints
#print axioms lowest_order_envelope
#print axioms empty_register_budget
#print axioms zero_epsilon_input_not_zero
#print axioms literal_original_execution
end TrotterNearOppositeBudgetTests
