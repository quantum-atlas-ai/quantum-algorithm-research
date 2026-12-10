import QuantumAlgorithmResearch.Concepts.TrotterCircuitAlgebra.OrderedTensorBudget
import Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorSource.InterleavedSuzukiFactorization
import QuantumAlgorithmResearch.Concepts.TrotterCircuitAlgebra.SourceIntegralRecursion
import QuantumAlgorithmResearch.TrotterCommutatorTightness.PauliFourthOrderCoefficient
import QuantumAlgorithmResearch.TrotterCommutatorTightness.ActualPauliTensorLowerBound
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Tactic
open Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Foundations.OperatorErrors.OperatorError
/-!
# Exact ordered budgets for independent blocks

The original interleaved Suzuki generator list retains every position.
Isometric slots and the existing exact head recurrence give prefix filtering,
full-list block additivity and degree-(p+1) real homogeneity for all N, k, p.
The fourth-order Pauli consumer connects the same actual ordered budget to
both the all-real-time upper bound and the small-window saturated lower bound.

-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
noncomputable section
namespace TrotterOrderedBlockResearch
open Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Matrix Qatlib.Concepts.TensorRegisters.RegisterModel
open Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization TrotterIntegralResearch TrotterPauliResearch
open Qatlib.Concepts.TrotterFormula.LieStrang
open scoped Classical BigOperators Matrix.Norms.L2Operator

#print axioms slot_injective
#print axioms slot_norm

#print axioms adPower_slot
#print axioms adPower_other_slot

#print axioms orderedAdBudget_pick_action
#print axioms orderedAdBudget_pick

#print axioms orderedPrefixBudget_snoc
#print axioms orderedPrefixBudget_liftTags
#print axioms orderedPrefixBudget_interleaved

theorem pauli_ordered_budget (N : ℕ) (a : ℝ) :
    orderedPrefixBudget (recursiveSuzukiGenerators (interleaved N (a • iX) (a • iZ)) 1) 4 =
      (N : ℝ) * |a|^5 * orderedPrefixBudget (recursiveSuzukiGenerators [iX,iZ] 1) 4 :=
  orderedPrefixBudget_interleaved_smul N 1 4 iX iZ a

#print axioms orderedAdBudget_smul
#print axioms orderedPrefixBudget_smul
#print axioms orderedPrefixBudget_interleaved_smul
#print axioms pauli_ordered_budget

set_option maxHeartbeats 300000

/-- Anti-Hermitian local data for the fixed Pauli family. -/
theorem pauli_antiHermitian : ∀ X ∈ [iX,iZ], Xᴴ = -X := by
  intro X h
  simp at h
  rcases h with rfl | rfl
  · ext i j : 2
    fin_cases i <;> fin_cases j <;> norm_num [iX, Matrix.conjTranspose_apply]
  · ext i j : 2
    fin_cases i <;> fin_cases j <;> norm_num [iZ, Matrix.conjTranspose_apply]

noncomputable def pauliLocalOrderedBudget : ℝ :=
  orderedPrefixBudget (recursiveSuzukiGenerators [iX,iZ] 1) 4

/-- The actual ordered majorant, retaining the original interleaved list. -/
noncomputable def pauliOrderedMajorant (N : ℕ) (a t : ℝ) (r : ℕ) : ℝ :=
  orderedPrefixBudget (recursiveSuzukiGenerators (interleaved N (a • iX) (a • iZ)) 1) 4 *
    |t|^5 / (5 * (r : ℝ)^4)

theorem pauli_ordered_majorant_eq (N : ℕ) (a t : ℝ) (r : ℕ) :
    pauliOrderedMajorant N a t r =
      (N : ℝ) * |a|^5 * pauliLocalOrderedBudget * |t|^5 / (5 * (r : ℝ)^4) := by
  rw [pauliOrderedMajorant, pauli_ordered_budget]
  rfl

/-- This ordered upper bound holds for every real time and common strength. -/
theorem actual_pauli_ordered_upper (N : ℕ) (a t : ℝ) (r : ℕ) (hr : 0 < r) :
    ‖(recursiveSuzukiWord (interleaved N (a • iX) (a • iZ)) 1 t r).prod -
      NormedSpace.exp (t • (interleaved N (a • iX) (a • iZ)).sum)‖ ≤
      pauliOrderedMajorant N a t r := by
  have hX : iXᴴ = -iX := pauli_antiHermitian iX (by simp)
  have hZ : iZᴴ = -iZ := pauli_antiHermitian iZ (by simp)
  have hhs := interleaved_antiHermitian N (a • iX) (a • iZ)
    (by simp [Matrix.conjTranspose_smul, hX])
    (by simp [Matrix.conjTranspose_smul, hZ])
  unfold pauliOrderedMajorant
  have hu := fourth_order_ordered_upper (I := Fin N → Fin 2)
    (interleaved N (a • iX) (a • iZ)) t r hhs hr
  exact hu


/-- Positivity is certified from an actual nonzero error and the ordered upper bound. -/
theorem pauli_local_ordered_budget_lower : (9/200 : ℝ) ≤ pauliLocalOrderedBudget := by
  have hu := fourth_order_ordered_upper
    [iX,iZ] (1/5000) 1 pauli_antiHermitian (by omega)
  have hl := actual_pauli_segmented_word_lower (1/5000) 1 (by omega) (by norm_num)
  have hsum : ([iX,iZ] : List LocalMatrix).sum = iX+iZ := by simp
  rw [hsum] at hu
  have h := hl.trans hu
  norm_num at h
  unfold pauliLocalOrderedBudget
  linarith

theorem pauli_local_ordered_budget_pos : 0 < pauliLocalOrderedBudget :=
  lt_of_lt_of_le (by norm_num) pauli_local_ordered_budget_lower

noncomputable def pauliOrderedMatch : ℝ := 9 / (100 * Real.pi * pauliLocalOrderedBudget)

theorem pauli_ordered_match_pos : 0 < pauliOrderedMatch := by
  unfold pauliOrderedMatch
  exact div_pos (by norm_num) (mul_pos (mul_pos (by norm_num) Real.pi_pos)
    pauli_local_ordered_budget_pos)

theorem pauli_ordered_match_majorant (N : ℕ) (a t : ℝ) (r : ℕ) (hr : 0 < r) :
    pauliOrderedMatch * pauliOrderedMajorant N a t r =
      2 * (N : ℝ) * ((9/1000 : ℝ) * |a|^5 * |t|^5 / (r : ℝ)^4) / Real.pi := by
  rw [pauli_ordered_majorant_eq, pauliOrderedMatch]
  have hb : pauliLocalOrderedBudget ≠ 0 := ne_of_gt pauli_local_ordered_budget_pos
  have hp : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hrr : (r : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hr
  field_simp [hb, hp, hrr]
  ring

/-- Same actual word and same ordered budget, with the tensor saturation retained. -/
theorem actual_pauli_ordered_two_sided (N : ℕ) (a t : ℝ) (r : ℕ)
    (hN : 0 < N) (hr : 0 < r) (ht : |a*t| ≤ 1/5000) :
    min (pauliOrderedMatch * pauliOrderedMajorant N a t r) 1 ≤
      ‖(recursiveSuzukiWord (interleaved N (a • iX) (a • iZ)) 1 t r).prod -
        NormedSpace.exp (t • (interleaved N (a • iX) (a • iZ)).sum)‖ ∧
      ‖(recursiveSuzukiWord (interleaved N (a • iX) (a • iZ)) 1 t r).prod -
        NormedSpace.exp (t • (interleaved N (a • iX) (a • iZ)).sum)‖ ≤
          pauliOrderedMajorant N a t r := by
  constructor
  · rw [pauli_ordered_match_majorant N a t r hr]
    exact TrotterPauliTensorResearch.actual_pauli_interleaved_saturation N a t r hN hr ht
  · exact actual_pauli_ordered_upper N a t r hr

#print axioms actual_pauli_ordered_upper
#print axioms pauli_local_ordered_budget_lower
#print axioms pauli_local_ordered_budget_pos
#print axioms pauli_ordered_match_pos
#print axioms pauli_ordered_match_majorant
#print axioms actual_pauli_ordered_two_sided


#print axioms fourth_order_ordered_upper
end TrotterOrderedBlockResearch
