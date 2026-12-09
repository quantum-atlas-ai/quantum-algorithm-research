import QuantumAlgorithmResearch.TrotterCommutatorTightness.ConnectedIsingGroupedAction
import QuantumAlgorithmResearch.TrotterCommutatorTightness.ConnectedIsingGroupedNorms
open Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.WalkSearch.RankOneSpectralSearch.RankOneSpectralSearch
/-! Strict consumers keep the original program, all recursion levels and
zero/negative parameter cases. Product equality does not equate visit counts. -/
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
noncomputable section
namespace TrotterConnectedIsingResearch.RegroupingTests
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

theorem all_levels_original_real_word (n k : ℕ) (t : ℝ) (r : ℕ) :
    (singleParticleSuzukiWord n k t r).prod =
      realExpProduct (realSuzukiGenerators [fieldMatrix n,bondMatrix n] k) (t/r)^r :=
  singleParticleSuzukiWord_grouped n k t r

theorem all_parameters_original_relative_action (n k : ℕ) (t : ℝ) (r : ℕ) :
    MajoranaAction (relativeSpinWord n k t r) (groupedRelativeRealProduct n k t r) :=
  ising_relative_grouped_action n k t r

theorem zero_repetitions_keeps_ideal (n k : ℕ) (t : ℝ) :
    relativeRealWord n k t 0 = NormedSpace.exp ((-t) • (fieldMatrix n + bondMatrix n)) := by
  rw [relativeRealWord_eq_grouped]
  simp [groupedRelativeRealProduct]

theorem empty_real_action (k : ℕ) (t : ℝ) (r : ℕ) :
    relativeRealWord 0 k t r = groupedRelativeRealProduct 0 k t r :=
  relativeRealWord_eq_grouped 0 k t r

theorem visits_are_not_regrouped (t : ℝ) :
    (singleParticleSuzukiWord 2 1 t 3).length = 90 ∧
    (realSuzukiGenerators [fieldMatrix 2,bondMatrix 2] 1).length = 20 ∧
    (singleParticleSuzukiWord 2 1 t 3).prod =
      realExpProduct (realSuzukiGenerators [fieldMatrix 2,bondMatrix 2] 1) (t/3)^3 := by
  refine ⟨?_, ?_, singleParticleSuzukiWord_grouped 2 1 t 3⟩
  · simp [singleParticleSuzukiWord, realSuzukiGenerators, singleParticleGenerators]
  · simp [realSuzukiGenerators]

theorem original_error_consumer (n k : ℕ) (t : ℝ) (r : ℕ)
    (hsmall : ‖groupedRelativeRealProduct n k t r - 1‖ ≤ 1/3) :
    min (((∑ j, |(groupedRelativeRealProduct n k t r - 1) (j,false) (j,true)|) -
      (n : ℝ) * (‖groupedRelativeRealProduct n k t r - 1‖^2 *
        (1-‖groupedRelativeRealProduct n k t r - 1‖)⁻¹ / 2)) / Real.pi) 1 ≤
      ‖(Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.recursiveSuzukiWord (isingGenerators n) k t r).prod -
        NormedSpace.exp (t • (isingGenerators n).sum)‖ :=
  actual_ising_grouped_action_lower n k t r hsmall

theorem actual_group_norm_bounds (n : ℕ) :
    ‖fieldMatrix n‖ ≤ 2 ∧ ‖bondMatrix n‖ ≤ 2 ∧ ‖fieldMatrix n + bondMatrix n‖ ≤ 4 :=
  ⟨fieldMatrix_norm_le_two n, bondMatrix_norm_le_two n, groupedHamiltonian_norm_le_four n⟩

theorem actual_group_cubics (n : ℕ) :
    (fieldMatrix n)^3 = (-4 : ℝ) • fieldMatrix n ∧
      (bondMatrix n)^3 = (-4 : ℝ) • bondMatrix n :=
  ⟨fieldMatrix_cube n, bondMatrix_cube n⟩

/-- Cross-group mixing does not inherit the within-group cubic. -/
theorem combined_generator_not_same_cubic :
    (fieldMatrix 2 + bondMatrix 2)^3 ≠ (-4 : ℝ) • (fieldMatrix 2 + bondMatrix 2) := by
  intro hh
  have h := congrArg (fun K : SingleParticle 2 => K ((0 : Fin 2),false) ((1 : Fin 2),true)) hh
  norm_num [fieldMatrix, bondMatrix, plane, edgeLeft, edgeRight, pow_succ, pow_zero,
    Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_two] at h

theorem fourth_order_dimension_free_mass (n : ℕ) :
    ((realSuzukiGenerators [fieldMatrix n,bondMatrix n] 1).map norm).sum ≤ (28/3 : ℝ) :=
  actual_fourth_group_mass_le n

#print axioms all_levels_original_real_word
#print axioms all_parameters_original_relative_action
#print axioms zero_repetitions_keeps_ideal
#print axioms empty_real_action
#print axioms visits_are_not_regrouped
#print axioms original_error_consumer
#print axioms actual_group_norm_bounds
#print axioms actual_group_cubics
#print axioms combined_generator_not_same_cubic
#print axioms fourth_order_dimension_free_mass
end TrotterConnectedIsingResearch.RegroupingTests
