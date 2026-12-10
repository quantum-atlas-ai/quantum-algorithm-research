import QuantumAlgorithmResearch.TrotterCommutatorTightness.ConnectedIsingOrderedBudget
open Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.WalkSearch.RankOneSpectralSearch.RankOneSpectralSearch Qatlib.Foundations.OperatorErrors.OperatorError
/-! Literal original-list consumers of the same-budget bridge. These keep
negative/zero time, empty/full spin spaces, and the positive-r boundary. -/
set_option autoImplicit false
noncomputable section
namespace TrotterConnectedIsingResearch.OrderedBudgetTests
open Matrix Qatlib TrotterIntegralResearch
open scoped BigOperators Matrix.Norms.L2Operator

theorem actual_physical_budget (n : ℕ) :
    let hs : List (Register n) :=
      List.ofFn (fun j : Fin n => slot j (Complex.I • X)) ++
      List.ofFn (fun e : Fin (n-1) => Complex.I •
        (slot (edgeLeft e) Z * slot (edgeRight e) Z))
    orderedPrefixBudget (recursiveSuzukiGenerators hs 1) 4 ≤ 600000*(n : ℝ) :=
  isingOrderedBudget_linear_le n

theorem literal_same_budget (n : ℕ) (hn : 2 ≤ n) (t : ℝ) (r : ℕ)
    (hr : 0 < r) (ht : |t| ≤ 1/60000) :
    let B := orderedPrefixBudget (recursiveSuzukiGenerators (isingGenerators n) 1) 4
    let Z := B * |t|^5/(5*(r : ℝ)^4)
    min (Z/(4800000*Real.pi)) 1 ≤
      ‖(recursiveSuzukiWord (isingGenerators n) 1 t r).prod -
        NormedSpace.exp (t • (isingGenerators n).sum)‖ ∧
    ‖(recursiveSuzukiWord (isingGenerators n) 1 t r).prod -
        NormedSpace.exp (t • (isingGenerators n).sum)‖ ≤ min Z 2 :=
  original_ising_ordered_two_sided n hn t r hr ht

theorem source_all_time (n : ℕ) (t : ℝ) (r : ℕ) (hr : 0 < r) :
    ‖(recursiveSuzukiWord (isingGenerators n) 1 t r).prod -
      NormedSpace.exp (t • (isingGenerators n).sum)‖ ≤
      isingOrderedBudget n * |t|^5/(5*(r : ℝ)^4) :=
  (original_ising_ordered_upper n t r hr).trans (min_le_left _ _)

theorem negative_time (n : ℕ) (hn : 2 ≤ n) (s : ℝ) (r : ℕ)
    (hr : 0 < r) (hs : |s| ≤ 1/60000) :
    min ((isingOrderedBudget n * |s|^5/(5*(r : ℝ)^4))/(4800000*Real.pi)) 1 ≤
      ‖(recursiveSuzukiWord (isingGenerators n) 1 (-s) r).prod -
        NormedSpace.exp ((-s) • (isingGenerators n).sum)‖ := by
  simpa only [abs_neg] using!
    (original_ising_ordered_two_sided n hn (-s) r hr (by simpa using! hs)).1

theorem empty_budget : isingOrderedBudget 0 = 0 := by
  exact le_antisymm (by simpa using! isingOrderedBudget_linear_le 0)
    (isingOrderedBudget_nonneg 0)

theorem empty_selected (t ε : ℝ) :
    orderedSegmentCount (isingOrderedBudget 0) t ε 4 = 1 := by
  rw [empty_budget]
  exact orderedSegmentCount_of_zero 0 t ε 4 (by decide) (by simp)

theorem zero_time_selected (n : ℕ) (ε : ℝ) :
    orderedSegmentCount (isingOrderedBudget n) 0 ε 4 = 1 :=
  orderedSegmentCount_of_zero _ 0 ε 4 (by decide) (by simp)

theorem actual_selected_visits (n : ℕ) (t ε : ℝ) (hε : 0 < ε) :
    let r := max 1 (Nat.ceil ((isingOrderedBudget n * |t|^5/(5*ε))^((1 : ℝ)/4)))
    let w := recursiveSuzukiWord (isingGenerators n) 1 t r
    0 < r ∧ w.prod ∈ Matrix.unitaryGroup (Fin n → Fin 2) ℂ ∧
      w.length = 10*(2*n-1)*r ∧
      ‖w.prod - NormedSpace.exp (t • (isingGenerators n).sum)‖ ≤ ε :=
  original_ising_ordered_selected n t ε hε

theorem zero_segments_only_cap (n : ℕ) (t : ℝ) :
    ‖(recursiveSuzukiWord (isingGenerators n) 1 t 0).prod -
      NormedSpace.exp (t • (isingGenerators n).sum)‖ ≤ 2 :=
  original_ising_error_le_two n 1 t 0

#print axioms actual_physical_budget
#print axioms literal_same_budget
#print axioms source_all_time
#print axioms negative_time
#print axioms empty_budget
#print axioms empty_selected
#print axioms zero_time_selected
#print axioms actual_selected_visits
#print axioms zero_segments_only_cap
end TrotterConnectedIsingResearch.OrderedBudgetTests
