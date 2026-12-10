import QuantumAlgorithmResearch.TrotterCommutatorTightness.NonquadraticTupleBudget
import QuantumAlgorithmResearch.TrotterCommutatorTightness.NearOppositeBudgetEnvelope
open Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.LieStrang Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError

/-! The actual coupled-chain ordered prefix budget is linear in N and
vanishes with epsilon. Its original uncompressed execution consumes the
proved envelope, retaining the source integration factor and every visit. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
noncomputable section
namespace TrotterNonquadraticResearch
open Matrix TrotterIntegralResearch Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization
open scoped Classical BigOperators Matrix.Norms.L2Operator

def nonquadraticBudgetConstant (k : ℕ) : ℝ :=
  10*(7/3 : ℝ)^(2*k)*extensionConstant k 0 (2*k+1)

theorem nonquadraticBudgetConstant_nonneg (k : ℕ) :
    0 ≤ nonquadraticBudgetConstant k := by
  unfold nonquadraticBudgetConstant
  exact mul_nonneg (mul_nonneg (by norm_num) (by positivity))
    (extensionConstant_nonneg k 0 (2*k+1))

theorem nonquadraticBudgetConstant_zero : nonquadraticBudgetConstant 0 = 210 := by
  norm_num [nonquadraticBudgetConstant, extensionConstant, rho_zero]

/-- The ordered-to-raw bridge is an inequality; no inverse factorial is
removed from an asserted equality or applied twice. -/
theorem nonquadratic_budget_envelope (N k : ℕ) (ε g : ℝ)
    (hε : |ε| ≤ 1) (hg : |g| ≤ 1) :
    budget N k ε g ≤ (N : ℝ)*|ε| *nonquadraticBudgetConstant k := by
  unfold budget
  have hp : 2*(k+1)+1=(2*k+1)+2 := by omega
  calc
    _ ≤ pfCommAlphaSelf (recursiveSuzukiGenerators (input N ε g) k) ((2*k+1)+2) := by
      simpa only [hp] using TrotterNearOppositeResearch.budget_ordered_prefix_le_raw
        (recursiveSuzukiGenerators (input N ε g) k) (2*(k+1))
    _ ≤ |ε| *((10*(N : ℝ)*(7/3 : ℝ)^(2*k))*extensionConstant k 0 (2*k+1)) :=
      raw_original_nested_budget N k (2*k+1) ε g hε hg
    _ = _ := by unfold nonquadraticBudgetConstant; ring

theorem nonquadratic_budget_zero_epsilon (N k : ℕ) (g : ℝ) (hg : |g| ≤ 1) :
    budget N k 0 g = 0 := by
  apply le_antisymm
  · simpa only [abs_zero, mul_zero, zero_mul] using
      nonquadratic_budget_envelope N k 0 g (by norm_num) hg
  · exact orderedPrefixBudget_nonneg _ _

theorem nonquadratic_budget_empty_register (k : ℕ) (ε g : ℝ)
    (hε : |ε| ≤ 1) (hg : |g| ≤ 1) : budget 0 k ε g = 0 := by
  apply le_antisymm
  · simpa only [Nat.cast_zero, zero_mul] using nonquadratic_budget_envelope 0 k ε g hε hg
  · exact orderedPrefixBudget_nonneg _ _

/-- The same actual word, same Hamiltonian and same uncompressed cost as
original_execution, now with the proved parameter-dependent budget. -/
theorem nonquadratic_budget_envelope_execution (N k r : ℕ) (ε g t : ℝ)
    (hr : 0 < r) (hε : |ε| ≤ 1) (hg : |g| ≤ 1) :
    let w := recursiveSuzukiWord (input N ε g) k t r
    w.prod ∈ Matrix.unitaryGroup (Fin N → Fin 2) ℂ ∧
      w.length = r*(2*(3*N-1)*5^k) ∧
      ‖w.prod-NormedSpace.exp (t • hamiltonian N ε g)‖ ≤
        ((N : ℝ)*|ε| *nonquadraticBudgetConstant k)*|t|^(2*k+3) /
          ((2*k+3 : ℝ)*(r : ℝ)^(2*(k+1))) := by
  obtain ⟨hu,hl,he⟩ := original_execution N k r ε g t hr
  refine ⟨hu,hl,he.trans ?_⟩
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (nonquadratic_budget_envelope N k ε g hε hg)
      (by positivity)) (by positivity)

#print axioms nonquadraticBudgetConstant_nonneg
#print axioms nonquadraticBudgetConstant_zero
#print axioms nonquadratic_budget_envelope
#print axioms nonquadratic_budget_zero_epsilon
#print axioms nonquadratic_budget_empty_register
#print axioms nonquadratic_budget_envelope_execution
end TrotterNonquadraticResearch
