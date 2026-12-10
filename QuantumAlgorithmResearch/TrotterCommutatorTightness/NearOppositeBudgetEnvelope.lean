import QuantumAlgorithmResearch.Concepts.TrotterCircuitAlgebra.OrderedPrefixRaw
import QuantumAlgorithmResearch.TrotterCommutatorTightness.NearOppositeBudgetNested
import Qatlib.Concepts.TrotterFormula.GeneralOrder.TrotterPrefixCounting
open Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.LieStrang Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError

/-! P12 for the unchanged original ordered prefix budget, at every even
order and register size. No factorial is dropped from an asserted equality. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
noncomputable section
namespace TrotterNearOppositeResearch
open Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Matrix TrotterIntegralResearch
open scoped Classical BigOperators Matrix.Norms.L2Operator
open Qatlib.Concepts.TrotterFormula.LieStrang

theorem budget_ordered_prefix_bound (ps : List (Polynomial LocalMatrix))
    (hp : ∀ p ∈ ps,IsBudgetLetter p) (m : ℕ) (ε : ℝ) (hε : |ε| ≤ 1) :
    orderedPrefixBudget (ps.map (polynomialEval ε)) (m+1) ≤
      |ε| * (2 : ℝ)^m * polynomialListMass ps^(m+2) := by
  calc
    _ ≤ pfCommAlphaSelf (ps.map (polynomialEval ε)) ((m+1)+1) :=
      budget_ordered_prefix_le_raw _ (m+1)
    _ ≤ _ := by
      simpa only [Nat.add_assoc] using budget_raw_tuple_bound ps hp m ε hε

/-- K=2^(p-1) M^(p+1), where p=2k+2, exactly as in the research proof. -/
def budgetEnvelopeConstant (k : ℕ) : ℝ :=
  (2 : ℝ)^(2*k+1) * coefficientMassBound k^(2*k+3)

theorem budgetEnvelopeConstant_pos (k : ℕ) : 0 < budgetEnvelopeConstant k := by
  have hM : 0 < coefficientMassBound k :=
    lt_of_lt_of_le (by norm_num) (coefficientMassBound_ge_two k)
  unfold budgetEnvelopeConstant
  positivity

theorem near_local_budget_envelope (k : ℕ) (ε : ℝ) (hε : |ε| ≤ 1) :
    orderedPrefixBudget (recursiveSuzukiGenerators [nearA ε,nearB ε] k) (2*(k+1)) ≤
      |ε| * budgetEnvelopeConstant k := by
  have he := polynomialSuzuki_eval [polynomialA,polynomialB] k ε
  simp only [List.map_cons,List.map_nil,polynomialA_eval,polynomialB_eval] at he
  rw [← he]
  have hb := budget_ordered_prefix_bound (polynomialSuzuki [polynomialA,polynomialB] k)
    (polynomialSuzuki_budgetLetters k) (2*k+1) ε hε
  have hmass := polynomial_source_mass k
  have hpow : polynomialListMass (polynomialSuzuki [polynomialA,polynomialB] k)^(2*k+3) ≤
      coefficientMassBound k^(2*k+3) := by
    exact pow_le_pow_left₀ (polynomialListMass_nonneg _) hmass _
  have hn : (2*k+1)+1=2*(k+1) := by omega
  have hn' : (2*k+1)+2=2*k+3 := by omega
  rw [hn,hn'] at hb
  exact hb.trans ((mul_le_mul_of_nonneg_left hpow (by positivity)).trans_eq
    (by unfold budgetEnvelopeConstant; ring))

/-- Original interleaved input and original ordered budget. The register
factor is exact tensor additivity, including the empty register. -/
theorem nearBudget_envelope (N k : ℕ) (ε : ℝ) (hε : |ε| ≤ 1) :
    nearBudget N k ε ≤ (N : ℝ)*|ε| * budgetEnvelopeConstant k := by
  rw [nearBudget_tensor]
  exact (mul_le_mul_of_nonneg_left (near_local_budget_envelope k ε hε)
    (Nat.cast_nonneg N)).trans_eq (by ring)

theorem nearBudget_zero_epsilon (N k : ℕ) : nearBudget N k 0=0 := by
  have hu := nearBudget_envelope N k 0 (by norm_num)
  have hl : 0 ≤ nearBudget N k 0 := orderedPrefixBudget_nonneg _ _
  simp only [abs_zero,mul_zero,zero_mul] at hu
  exact le_antisymm hu hl

theorem budgetEnvelopeConstant_zero : budgetEnvelopeConstant 0=16 := by
  norm_num [budgetEnvelopeConstant,coefficientMassBound]

/-- The same returned word has its original visits and an all-real-time
epsilon-sensitive error envelope; this does not assert a matching lower. -/
theorem near_budget_envelope_execution (N k r : ℕ) (ε t : ℝ) (hr : 0 < r)
    (hε : |ε| ≤ 1) :
    let w := recursiveSuzukiWord (nearInput N ε) k t r
    w.prod ∈ Matrix.unitaryGroup (Fin N → Fin 2) ℂ ∧
      w.length=r*(4*N*5^k) ∧
      ‖w.prod-NormedSpace.exp (t • (nearInput N ε).sum)‖ ≤
        ((N : ℝ)*|ε| * budgetEnvelopeConstant k)*|t|^(2*k+3) /
          ((2*k+3 : ℝ)*(r : ℝ)^(2*(k+1))) := by
  obtain ⟨hu,hl,he⟩ := near_actual_ordered_upper_cost N k r ε t hr
  refine ⟨hu,hl,he.trans ?_⟩
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (nearBudget_envelope N k ε hε) (by positivity)) (by positivity)

#print axioms budget_ordered_prefix_bound
#print axioms budgetEnvelopeConstant_pos
#print axioms near_local_budget_envelope
#print axioms nearBudget_envelope
#print axioms nearBudget_zero_epsilon
#print axioms budgetEnvelopeConstant_zero
#print axioms near_budget_envelope_execution
end TrotterNearOppositeResearch
