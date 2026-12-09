import QuantumAlgorithmResearch.TrotterCommutatorTightness.NonquadraticBudgetEnvelope
import QuantumAlgorithmResearchTests.TrotterCommutatorTightness.NonquadraticInputTests
import QuantumAlgorithmResearchTests.TrotterCommutatorTightness.NearOppositeBudgetTests
open Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError

/-! Literal physical consumers of the coupled-chain envelope, including
the unit parameter corners and the original charged exponential list. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
noncomputable section
namespace TrotterNonquadraticBudgetTests
open Matrix Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization TrotterIntegralResearch
open TrotterNonquadraticResearch
open TrotterConnectedIsingResearch (edgeLeft edgeRight)
open scoped Classical BigOperators Matrix.Norms.L2Operator

private abbrev Qubit := Matrix (Fin 2) (Fin 2) ℂ
private abbrev Spin (N : ℕ) := Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ
private def IZ : Qubit := !![Complex.I,0;0,-Complex.I]
private def IX : Qubit := !![0,Complex.I;Complex.I,0]
private def Z : Qubit := !![1,0;0,-1]

private def A (ε g : ℝ) : Qubit := (1/2 : ℝ) • ((1+g) • IZ + ε • IX)
private def B (ε g : ℝ) : Qubit := (1/2 : ℝ) • ((g-1) • IZ + ε • IX)

private def physicalSource (N : ℕ) (ε g : ℝ) : List (Spin N) :=
  interleaved N (A ε g) (B ε g) ++ List.ofFn (fun e : Fin (N-1) =>
    g • (Complex.I • (slot (edgeLeft e) Z * slot (edgeRight e) Z)))

private def physicalHamiltonian (N : ℕ) (ε g : ℝ) : Spin N :=
  ε • (∑ j : Fin N, slot j IX) + g • (∑ j : Fin N, slot j IZ) +
    g • (∑ e : Fin (N-1), Complex.I • (slot (edgeLeft e) Z * slot (edgeRight e) Z))

private theorem A_literal (ε g : ℝ) : localA ε g = A ε g := by
  rw [localA_formula]
  rfl

private theorem B_literal (ε g : ℝ) : localB ε g = B ε g := by
  rw [localB_formula]
  rfl

private theorem source_literal (N : ℕ) (ε g : ℝ) :
    input N ε g = physicalSource N ε g := by
  simp only [input, physicalSource, A_literal, B_literal]
  rfl

private theorem hamiltonian_literal (N : ℕ) (ε g : ℝ) :
    hamiltonian N ε g = physicalHamiltonian N ε g := by
  rw [← input_sum]
  exact TrotterNonquadraticInputTests.literal_source_sum N ε g

/-- The unchanged ordered prefix budget is tested on literal physical matrices. -/
theorem literal_ordered_budget (N k : ℕ) (ε g : ℝ)
    (hε : |ε| ≤ 1) (hg : |g| ≤ 1) :
    orderedPrefixBudget (recursiveSuzukiGenerators (physicalSource N ε g) k) (2*k+2) ≤
      (N : ℝ)*|ε| *10*(7/3 : ℝ)^(2*k)*extensionConstant k 0 (2*k+1) := by
  have h := nonquadratic_budget_envelope N k ε g hε hg
  simpa only [budget, source_literal, show 2*(k+1)=2*k+2 by omega,
    nonquadraticBudgetConstant, mul_assoc] using! h

/-- Product, Hamiltonian, unitary statement and visits concern the same literal word. -/
theorem literal_actual_execution (N k r : ℕ) (ε g t : ℝ)
    (hr : 0 < r) (hε : |ε| ≤ 1) (hg : |g| ≤ 1) :
    let w := recursiveSuzukiWord (physicalSource N ε g) k t r
    w.prod ∈ Matrix.unitaryGroup (Fin N → Fin 2) ℂ ∧
      w.length = r*(2*(3*N-1)*5^k) ∧
      ‖w.prod-NormedSpace.exp (t • physicalHamiltonian N ε g)‖ ≤
        ((N : ℝ)*|ε| *10*(7/3 : ℝ)^(2*k)*extensionConstant k 0 (2*k+1))*
          |t|^(2*k+3) / ((2*k+3 : ℝ)*(r : ℝ)^(2*k+2)) := by
  have h := nonquadratic_budget_envelope_execution N k r ε g t hr hε hg
  simpa only [source_literal, hamiltonian_literal, nonquadraticBudgetConstant,
    show 2*(k+1)=2*k+2 by omega, mul_assoc] using! h

/-- The outer extension depth is one at k=0, giving 10 times 21. -/
theorem lowest_order_constant_and_budget (N : ℕ) (ε g : ℝ)
    (hε : |ε| ≤ 1) (hg : |g| ≤ 1) :
    nonquadraticBudgetConstant 0 = 210 ∧
      orderedPrefixBudget (recursiveSuzukiGenerators (physicalSource N ε g) 0) 2 ≤
        210*(N : ℝ)*|ε| := by
  have hc : nonquadraticBudgetConstant 0 = 210 := by
    norm_num [nonquadraticBudgetConstant, extensionConstant, rho_zero]
  refine ⟨hc, ?_⟩
  have h := nonquadratic_budget_envelope N 0 ε g hε hg
  have he : budget N 0 ε g ≤ 210*(N : ℝ)*|ε| := by
    calc
      _ ≤ (N : ℝ)*|ε| *nonquadraticBudgetConstant 0 := h
      _ = _ := by rw [hc]; ring
  simpa [budget, source_literal] using! he

/-- A zero transverse budget does not replace the actual source by zero. -/
theorem zero_epsilon_budget_and_nonzero_source (N k : ℕ) (g : ℝ) (hg : |g| ≤ 1) :
    orderedPrefixBudget (recursiveSuzukiGenerators (physicalSource N 0 g) k) (2*k+2) = 0 ∧
      ∃ X ∈ input 1 0 0, ‖X‖ = (1/2 : ℝ) := by
  refine ⟨?_, slot (0 : Fin 1) (localA 0 0), ?_, ?_⟩
  · simpa only [budget, source_literal, show 2*(k+1)=2*k+2 by omega] using!
      nonquadratic_budget_zero_epsilon N k g hg
  · simp [input, interleaved, interleavedTags, liftTags, List.finRange, List.ofFn_succ]
  · rw [TrotterOrderedBlockResearch.slot_norm]
    simpa only [localA, zero_div, zero_smul, add_zero] using!
      TrotterNearOppositeBudgetTests.zero_epsilon_input_not_zero

/-- The zero-spin chain has neither source positions nor charged visits. -/
theorem empty_chain_boundary (k r : ℕ) (ε g t : ℝ)
    (hr : 0 < r) (hε : |ε| ≤ 1) (hg : |g| ≤ 1) :
    physicalSource 0 ε g = [] ∧
      recursiveSuzukiWord (physicalSource 0 ε g) k t r = [] ∧
      physicalHamiltonian 0 ε g = 0 ∧
      orderedPrefixBudget (recursiveSuzukiGenerators (physicalSource 0 ε g) k) (2*k+2) = 0 := by
  have hi : input 0 ε g = [] := List.length_eq_zero_iff.mp (by simpa using! input_length 0 ε g)
  obtain ⟨_, hl, _⟩ := original_execution 0 k r ε g t hr
  have hw : recursiveSuzukiWord (physicalSource 0 ε g) k t r = [] := by
    apply List.length_eq_zero_iff.mp
    simpa [source_literal] using! hl
  refine ⟨?_, hw, ?_, ?_⟩
  · simpa only [source_literal] using! hi
  · simp [physicalHamiltonian]
  · simpa only [budget, source_literal, show 2*(k+1)=2*k+2 by omega] using!
      nonquadratic_budget_empty_register k ε g hε hg

/-- Unit corners are covered even though some actual onsite norms exceed one. -/
theorem signed_unit_corners_without_unit_letter_norms (N k : ℕ) :
    (1 < ‖localA 1 1‖ ∧ 1 < ‖localB 1 (-1)‖) ∧
      ∀ ε ∈ ([1,-1] : List ℝ), ∀ g ∈ ([1,-1] : List ℝ),
        orderedPrefixBudget (recursiveSuzukiGenerators (physicalSource N ε g) k) (2*k+2) ≤
          (N : ℝ)*nonquadraticBudgetConstant k := by
  have hA : localA 1 1 = (2 : ℝ) • TrotterNearOppositeResearch.nearA (1/2) := by
    rw [localA_formula, TrotterNearOppositeResearch.nearA_eq]
    module
  have hB : localB 1 (-1) = (2 : ℝ) • TrotterNearOppositeResearch.nearB (1/2) := by
    rw [localB_formula, TrotterNearOppositeResearch.nearB_eq]
    module
  have hn := TrotterNearOppositeResearch.near_norm_sq (1/2)
  have ha : 1 < ‖localA 1 1‖ := by
    rw [hA, norm_smul, Real.norm_eq_abs]
    norm_num only [abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith [hn.1, norm_nonneg (TrotterNearOppositeResearch.nearA (1/2))]
  have hb : 1 < ‖localB 1 (-1)‖ := by
    rw [hB, norm_smul, Real.norm_eq_abs]
    norm_num only [abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith [hn.2, norm_nonneg (TrotterNearOppositeResearch.nearB (1/2))]
  refine ⟨⟨ha,hb⟩, ?_⟩
  have hc (ε g : ℝ) (he : |ε| = 1) (hgg : |g| = 1) :
      orderedPrefixBudget (recursiveSuzukiGenerators (physicalSource N ε g) k) (2*k+2) ≤
        (N : ℝ)*nonquadraticBudgetConstant k := by
    have h := nonquadratic_budget_envelope N k ε g (le_of_eq he) (le_of_eq hgg)
    simpa only [budget, source_literal, show 2*(k+1)=2*k+2 by omega, he, mul_one] using! h
  intro ε hε g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hε hg
  rcases hε with rfl | rfl <;> rcases hg with rfl | rfl <;> apply hc <;> norm_num

/-- Identity exponentials at zero time retain all original charged visits,
including the zero bond positions. -/
theorem zero_time_keeps_original_charges (N k r : ℕ) (hr : 0 < r) :
    let w := recursiveSuzukiWord (physicalSource N 0 0) k 0 r
    w.prod = 1 ∧ w.length = r*(2*(3*N-1)*5^k) := by
  obtain ⟨_,hl,_⟩ := original_execution N k r 0 0 0 hr
  refine ⟨?_, ?_⟩
  · simp [recursiveSuzukiWord]
  · simpa only [source_literal] using! hl

#print axioms literal_ordered_budget
#print axioms literal_actual_execution
#print axioms lowest_order_constant_and_budget
#print axioms zero_epsilon_budget_and_nonzero_source
#print axioms empty_chain_boundary
#print axioms signed_unit_corners_without_unit_letter_norms
#print axioms zero_time_keeps_original_charges
end TrotterNonquadraticBudgetTests
