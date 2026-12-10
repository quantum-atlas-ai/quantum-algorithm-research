import QuantumAlgorithmResearch.Concepts.TrotterCircuitAlgebra.OrderedBudgetEnvelopes
import QuantumAlgorithmResearch.TrotterCommutatorTightness.OrderedBlockBudget
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic
open Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
noncomputable section
namespace TrotterBudgetConstantsResearch
open Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Matrix
open TrotterIntegralResearch TrotterPauliResearch TrotterOrderedBlockResearch
open Qatlib.Concepts.TrotterFormula.SuzukiFourth
open scoped Classical BigOperators Matrix.Norms.L2Operator
open Qatlib.Concepts.TrotterFormula.LieStrang

variable {I : Type} [Fintype I] [DecidableEq I]

theorem pauli_local_ordered_budget_upper :
    pauliLocalOrderedBudget < 296 := by
  have h := orderedPrefixBudget_four_mass_le (recursiveSuzukiGenerators [iX,iZ] 1)
  rw [actual_pauli_mass] at h
  have ha := suzukiP_window_and_alpha
  have hmass : 0 ≤ 16*suzukiP-2 := by linarith [ha.1]
  have hmass' : 16*suzukiP-2 ≤ (14/3 : ℝ) := by linarith [ha.2.1]
  have hp : (16*suzukiP-2)^5 ≤ (14/3 : ℝ)^5 := by gcongr
  unfold pauliLocalOrderedBudget
  nlinarith

#print axioms comm_norm_le
#print axioms adPower_norm_le
#print axioms orderedAdBudget_mass_le
#print axioms orderedAdBudget_four_mass_le
#print axioms orderedPrefixBudget_four_mass_le
#print axioms pauli_local_ordered_budget_upper

/-- Certified enclosure of the actual ordered 20-position budget. -/
theorem pauli_local_ordered_budget_enclosure :
    (9/200 : ℝ) ≤ pauliLocalOrderedBudget ∧ pauliLocalOrderedBudget < 296 :=
  ⟨pauli_local_ordered_budget_lower, pauli_local_ordered_budget_upper⟩

/-- A rational matching constant, without assuming the Python P2 identity. -/
theorem pauli_ordered_match_lower :
    (1/13200 : ℝ) ≤ pauliOrderedMatch := by
  have hb := pauli_local_ordered_budget_pos
  have hu := pauli_local_ordered_budget_upper
  have hp : Real.pi * pauliLocalOrderedBudget < 4 * 296 := by
    calc
      _ ≤ 4 * pauliLocalOrderedBudget :=
        mul_le_mul_of_nonneg_right Real.pi_lt_four.le hb.le
      _ < _ := by linarith
  unfold pauliOrderedMatch
  apply (le_div_iff₀ (mul_pos (mul_pos (by norm_num) Real.pi_pos) hb)).mpr
  nlinarith

theorem pauli_ordered_majorant_nonneg (N : ℕ) (a t : ℝ) (r : ℕ) :
    0 ≤ pauliOrderedMajorant N a t r := by
  rw [pauli_ordered_majorant_eq]
  have hb := pauli_local_ordered_budget_pos
  positivity

/-- Same actual ordered budget, now with a fully numerical matching factor. -/
theorem actual_pauli_ordered_rational_two_sided
    (N : ℕ) (a t : ℝ) (r : ℕ)
    (hN : 0 < N) (hr : 0 < r) (ht : |a*t| ≤ 1/5000) :
    min (pauliOrderedMajorant N a t r / 13200) 1 ≤
      ‖(recursiveSuzukiWord (Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization.interleaved N
        (a • iX) (a • iZ)) 1 t r).prod -
        NormedSpace.exp (t • (Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization.interleaved N
          (a • iX) (a • iZ)).sum)‖ ∧
    ‖(recursiveSuzukiWord (Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization.interleaved N
        (a • iX) (a • iZ)) 1 t r).prod -
        NormedSpace.exp (t • (Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization.interleaved N
          (a • iX) (a • iZ)).sum)‖ ≤ pauliOrderedMajorant N a t r := by
  have h := actual_pauli_ordered_two_sided N a t r hN hr ht
  refine ⟨?_, h.2⟩
  apply le_trans (min_le_min_right 1 ?_) h.1
  have hm := mul_le_mul_of_nonneg_right pauli_ordered_match_lower
    (pauli_ordered_majorant_nonneg N a t r)
  nlinarith

/-- Explicit norm-mass envelope for the same actual block-scaled budget. -/
theorem pauli_ordered_majorant_upper (N : ℕ) (a t : ℝ) (r : ℕ) :
    pauliOrderedMajorant N a t r ≤
      (296/5 : ℝ) * N * |a|^5 * |t|^5 / (r : ℝ)^4 := by
  rw [pauli_ordered_majorant_eq]
  have h := pauli_local_ordered_budget_upper.le
  have hm := mul_le_mul_of_nonneg_left h
    (show 0 ≤ (N : ℝ) * |a|^5 * |t|^5 / (5 * (r : ℝ)^4) by positivity)
  convert hm using 1 <;> ring

#print axioms pauli_local_ordered_budget_enclosure
#print axioms pauli_ordered_match_lower
#print axioms pauli_ordered_majorant_nonneg
#print axioms actual_pauli_ordered_rational_two_sided
#print axioms pauli_ordered_majorant_upper

end TrotterBudgetConstantsResearch
