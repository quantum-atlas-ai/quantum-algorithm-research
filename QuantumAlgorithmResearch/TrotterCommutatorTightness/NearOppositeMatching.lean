import QuantumAlgorithmResearch.TrotterCommutatorTightness.NearOppositeTensor
import QuantumAlgorithmResearch.TrotterCommutatorTightness.NearOppositeBudgetEnvelope
open Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError

/-! P13: combine the independently delivered P12 budget with P11 on the
identical original input, ordered budget, norm, step count and time window. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
noncomputable section
namespace TrotterNearOppositeResearch
open Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Matrix TrotterIntegralResearch
open scoped Classical BigOperators Matrix.Norms.L2Operator

def sameBudgetScale (N k r : ℕ) (ε t : ℝ) : ℝ :=
  nearBudget N k ε*|t|^(2*k+3)/((2*k+3 : ℝ)*(r : ℝ)^(2*(k+1)))

def budgetMatchingConstant (k : ℕ) : ℝ :=
  (2*k+3 : ℝ)*leadingConstant k/(2*Real.pi*budgetEnvelopeConstant k)

theorem budgetMatchingConstant_pos (k : ℕ) : 0 < budgetMatchingConstant k := by
  have hc := leadingConstant_pos k
  have hK := budgetEnvelopeConstant_pos k
  have hp := Real.pi_pos
  unfold budgetMatchingConstant
  positivity

theorem sameBudgetScale_nonneg (N k r : ℕ) (ε t : ℝ) :
    0 ≤ sameBudgetScale N k r ε t := by
  have hb : 0 ≤ nearBudget N k ε := orderedPrefixBudget_nonneg _ _
  unfold sameBudgetScale
  positivity

theorem sameBudgetScale_envelope (N k r : ℕ) (ε t : ℝ) (hε : |ε| ≤ 1) :
    sameBudgetScale N k r ε t ≤
      ((N : ℝ)*|ε| * budgetEnvelopeConstant k)*|t|^(2*k+3)/
        ((2*k+3 : ℝ)*(r : ℝ)^(2*(k+1))) := by
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (nearBudget_envelope N k ε hε) (by positivity)) (by positivity)

theorem scaled_budget_le_saturation (N k r : ℕ) (ε t : ℝ) (hr : 0 < r)
    (hε : |ε| ≤ 1) :
    budgetMatchingConstant k*sameBudgetScale N k r ε t ≤ saturationScale N k r ε t := by
  have hκ := (budgetMatchingConstant_pos k).le
  have h := mul_le_mul_of_nonneg_left (sameBudgetScale_envelope N k r ε t hε) hκ
  have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hr)
  have hd : (2*k+3 : ℝ) ≠ 0 := by positivity
  have hK := ne_of_gt (budgetEnvelopeConstant_pos k)
  have hp := ne_of_gt Real.pi_pos
  apply h.trans_eq
  unfold budgetMatchingConstant saturationScale stepScale
  rw [show 2*(k+1)=2*k+2 by omega]
  field_simp
  <;> ring

/-- The original ordered budget remains the actual upper quantity; it is not
replaced by its envelope inside the lower bound. -/
theorem near_same_budget_two_sided (N k r : ℕ) (ε t : ℝ) (hr : 0 < r)
    (hε : |ε| ≤ perturbationWindow k) (ht : |t| ≤ totalTimeWindow k) :
    min (budgetMatchingConstant k*sameBudgetScale N k r ε t) 1 ≤
      nearExecutionError N k r ε t ∧
    nearExecutionError N k r ε t ≤ min (sameBudgetScale N k r ε t) 2 := by
  obtain ⟨_,_,hu⟩ := near_actual_ordered_upper_cost N k r ε t hr
  refine ⟨?_,le_min hu (nearExecutionError_le_two N k r ε t)⟩
  exact (min_le_min_right 1 (scaled_budget_le_saturation N k r ε t hr
    (hε.trans (perturbationWindow_le_one k)))).trans
      (near_tensor_saturated_lower N k r ε t hr hε ht)

theorem near_same_budget_execution (N k r : ℕ) (ε t : ℝ) (hr : 0 < r)
    (hε : |ε| ≤ perturbationWindow k) (ht : |t| ≤ totalTimeWindow k) :
    let w := recursiveSuzukiWord (nearInput N ε) k t r
    w.prod ∈ Matrix.unitaryGroup (Fin N → Fin 2) ℂ ∧ w.length=r*(4*N*5^k) ∧
      min (budgetMatchingConstant k*sameBudgetScale N k r ε t) 1 ≤
        ‖w.prod-NormedSpace.exp (t • (nearInput N ε).sum)‖ ∧
      ‖w.prod-NormedSpace.exp (t • (nearInput N ε).sum)‖ ≤
        min (sameBudgetScale N k r ε t) 2 := by
  obtain ⟨hu,hl,_⟩ := near_actual_ordered_upper_cost N k r ε t hr
  exact ⟨hu,hl,near_same_budget_two_sided N k r ε t hr hε ht⟩

theorem near_same_budget_necessary (N k r : ℕ) (ε t δ : ℝ) (hr : 0 < r)
    (hε : |ε| ≤ perturbationWindow k) (ht : |t| ≤ totalTimeWindow k)
    (hδ : δ < 1) (herr : nearExecutionError N k r ε t ≤ δ) :
    budgetMatchingConstant k*sameBudgetScale N k r ε t ≤ δ := by
  have h := (near_same_budget_two_sided N k r ε t hr hε ht).1.trans herr
  rcases min_le_iff.mp h with h | h
  · exact h
  · exact (not_le_of_gt hδ h).elim

theorem budgetMatchingConstant_zero : budgetMatchingConstant 0=1/(256*Real.pi) := by
  rw [budgetMatchingConstant,budgetEnvelopeConstant_zero,leadingConstant_zero]
  norm_num
  ring

#print axioms budgetMatchingConstant_pos
#print axioms sameBudgetScale_nonneg
#print axioms sameBudgetScale_envelope
#print axioms scaled_budget_le_saturation
#print axioms near_same_budget_two_sided
#print axioms near_same_budget_execution
#print axioms near_same_budget_necessary
#print axioms budgetMatchingConstant_zero
end TrotterNearOppositeResearch
