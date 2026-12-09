import QuantumAlgorithmResearch.TrotterCommutatorTightness.NearOppositeMatching
import QuantumAlgorithmResearchTests.TrotterCommutatorTightness.NearOppositeSegmentedTests
open Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError

/-! Independent literal consumers for P11/P13 and their degeneracies.
Raw visits count all original positions, even when an exponential is identity. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
noncomputable section
namespace TrotterNearOppositeMatchingTests
open Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Matrix TrotterIntegralResearch Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization
open TrotterNearOppositeResearch
open scoped Classical BigOperators Matrix.Norms.L2Operator

private def A (ε : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1/2 : ℝ) • (!![Complex.I,0;0,-Complex.I]+ε • !![0,Complex.I;Complex.I,0])
private def B (ε : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1/2 : ℝ) • (-!![Complex.I,0;0,-Complex.I]+ε • !![0,Complex.I;Complex.I,0])
private theorem nearA_literal (ε : ℝ) : nearA ε=A ε := by rw [nearA_eq]; rfl
private theorem nearB_literal (ε : ℝ) : nearB ε=B ε := by rw [nearB_eq]; rfl

theorem literal_all_N_saturated (N k r : ℕ) (ε t : ℝ) (hr : 0 < r)
    (he : |ε| ≤ perturbationWindow k) (ht : |t| ≤ totalTimeWindow k) :
    let w := recursiveSuzukiWord (interleaved N (A ε) (B ε)) k t r
    min ((N : ℝ)*|ε| * leadingConstant k/(2*Real.pi) *
      (|t|^(2*k+3)/(r : ℝ)^(2*k+2))) 1 ≤
        ‖w.prod-NormedSpace.exp (t • (interleaved N (A ε) (B ε)).sum)‖ ∧
      ‖w.prod-NormedSpace.exp (t • (interleaved N (A ε) (B ε)).sum)‖ ≤
      min ((N : ℝ)*|ε| * simulationMassBound k*(|t|^(2*k+3)/(r : ℝ)^(2*k+2))) 2 := by
  simpa only [nearExecutionError,nearInput,nearA_literal,nearB_literal,saturationScale,stepScale] using! near_tensor_two_sided N k r ε t hr he ht

theorem literal_same_budget_execution (N k r : ℕ) (ε t : ℝ) (hr : 0 < r)
    (he : |ε| ≤ perturbationWindow k) (ht : |t| ≤ totalTimeWindow k) :
    let hs := interleaved N (A ε) (B ε)
    let w := recursiveSuzukiWord hs k t r
    let Z := orderedPrefixBudget (recursiveSuzukiGenerators hs k) (2*(k+1)) *
      |t|^(2*k+3)/((2*k+3 : ℝ)*(r : ℝ)^(2*(k+1)))
    w.prod ∈ Matrix.unitaryGroup (Fin N → Fin 2) ℂ ∧
      w.length=r*(4*N*5^k) ∧
      min (budgetMatchingConstant k*Z) 1 ≤ ‖w.prod-NormedSpace.exp (t • hs.sum)‖ ∧
      ‖w.prod-NormedSpace.exp (t • hs.sum)‖ ≤ min Z 2 := by
  simpa only [nearInput,nearA_literal,nearB_literal,sameBudgetScale,nearBudget] using!
    near_same_budget_execution N k r ε t hr he ht

theorem literal_steps_necessary (N k r : ℕ) (ε t δ : ℝ) (hr : 0 < r)
    (he : |ε| ≤ perturbationWindow k) (ht : |t| ≤ totalTimeWindow k) (hδ : δ < 1)
    (hs : ‖(recursiveSuzukiWord (interleaved N (A ε) (B ε)) k t r).prod -
      NormedSpace.exp (t • (interleaved N (A ε) (B ε)).sum)‖ ≤ δ) :
    (N : ℝ)*|ε| * leadingConstant k/(2*Real.pi)*|t|^(2*k+3) ≤ δ*(r : ℝ)^(2*k+2) := by
  apply near_tensor_steps_necessary N k r ε t δ hr he ht hδ
  simpa only [nearExecutionError,nearInput,nearA_literal,nearB_literal] using! hs

theorem lowest_order_constants :
    perturbationWindow 0=1/72 ∧ totalTimeWindow 0=1/420 ∧
      budgetEnvelopeConstant 0=16 ∧ budgetMatchingConstant 0=1/(256*Real.pi) :=
  ⟨perturbationWindow_zero,TrotterNearOppositeSegmentedTests.explicit_lowest_time_window,
    budgetEnvelopeConstant_zero,budgetMatchingConstant_zero⟩

theorem lowest_order_both_signs (N r : ℕ) (t : ℝ) (hr : 0 < r) (ht : |t| ≤ 1/420) :
    min ((N : ℝ)*|t|^3/(3456*Real.pi*(r : ℝ)^2)) 1 ≤
      nearExecutionError N 0 r (1/72) t ∧
    min ((N : ℝ)*|t|^3/(3456*Real.pi*(r : ℝ)^2)) 1 ≤
      nearExecutionError N 0 r (-1/72) t := by
  have hpos := near_tensor_saturated_lower N 0 r (1/72) t hr
    (by rw [perturbationWindow_zero]; norm_num)
    (by rwa [TrotterNearOppositeSegmentedTests.explicit_lowest_time_window])
  have hneg := near_tensor_saturated_lower N 0 r (-1/72) t hr
    (by rw [perturbationWindow_zero]; norm_num)
    (by rwa [TrotterNearOppositeSegmentedTests.explicit_lowest_time_window])
  have hc (ε : ℝ) (he : |ε|=(1/72 : ℝ)) : saturationScale N 0 r ε t =
      (N : ℝ)*|t|^3/(3456*Real.pi*(r : ℝ)^2) := by
    rw [saturationScale,stepScale,leadingConstant_zero,he]
    norm_num
    ring
  constructor
  · rwa [hc (1/72) (by norm_num)] at hpos
  · rwa [hc (-1/72) (by norm_num)] at hneg

theorem empty_register_all_parameters (k r : ℕ) (ε t : ℝ) :
    nearExecutionError 0 k r ε t=0 ∧
      (recursiveSuzukiWord (nearInput 0 ε) k t r).length=0 ∧
      sameBudgetScale 0 k r ε t=0 := by
  refine ⟨nearExecutionError_empty k r ε t,?_,?_⟩
  · simpa only [nearInput,Nat.mul_zero,Nat.zero_mul] using! interleaved_word_length 0 (nearA ε) (nearB ε) k t r
  · simp [sameBudgetScale,nearBudget_tensor]

theorem zero_perturbation_all_time (N k r : ℕ) (t : ℝ) (hr : 0 < r) :
    nearExecutionError N k r 0 t=0 ∧ sameBudgetScale N k r 0 t=0 := by
  have hz : sameBudgetScale N k r 0 t=0 := by
    simp [sameBudgetScale,nearBudget_zero_epsilon]
  obtain ⟨_,_,hu⟩ := near_actual_ordered_upper_cost N k r 0 t hr
  change nearExecutionError N k r 0 t ≤ sameBudgetScale N k r 0 t at hu
  rw [hz] at hu
  exact ⟨le_antisymm hu (norm_nonneg _),hz⟩

theorem zero_time_keeps_visits (N k r : ℕ) (ε : ℝ) :
    nearExecutionError N k r ε 0=0 ∧
      (recursiveSuzukiWord (nearInput N ε) k 0 r).length=r*(4*N*5^k) := by
  constructor
  · simp [nearExecutionError,recursiveSuzukiWord]
  · exact interleaved_word_length N (nearA ε) (nearB ε) k 0 r

theorem zero_steps_are_not_covered (N k : ℕ) (ε t : ℝ) :
    recursiveSuzukiWord (nearInput N ε) k t 0=[] := by simp [recursiveSuzukiWord]

#print axioms literal_all_N_saturated
#print axioms literal_same_budget_execution
#print axioms literal_steps_necessary
#print axioms lowest_order_constants
#print axioms lowest_order_both_signs
#print axioms empty_register_all_parameters
#print axioms zero_perturbation_all_time
#print axioms zero_time_keeps_visits
#print axioms zero_steps_are_not_covered
end TrotterNearOppositeMatchingTests
