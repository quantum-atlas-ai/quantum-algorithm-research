import QuantumAlgorithmResearch.TrotterCommutatorTightness.NonquadraticPairs
import QuantumAlgorithmResearch.TrotterCommutatorTightness.NonquadraticSourceCommutators
import QuantumAlgorithmResearch.TrotterCommutatorTightness.NonquadraticSupportCounts
import QuantumAlgorithmResearch.TrotterCommutatorTightness.NonquadraticPairBudget
open Qatlib.Concepts.MpsAdaptation.MpsTransfer Qatlib.Concepts.QueryComplexity.Amplification Qatlib.Concepts.ReferenceError.RefTraceError Qatlib.Concepts.TensorRegisters.RegisterModel Qatlib.Concepts.TrotterFormula.GeneralOrder Qatlib.Concepts.TrotterFormula.LieStrang Qatlib.Concepts.TrotterFormula.RecursiveSuzuki Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.TensorPhaseLowerBound Qatlib.Concepts.TrotterFormula.SuzukiFourth Qatlib.Foundations.OperatorErrors.OperatorError

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

noncomputable section
namespace TrotterNonquadraticLocalityTests
open Matrix Qatlib.Concepts.TrotterFormula.RecursiveSuzuki.InterleavedSuzukiFactorization TrotterNonquadraticResearch
open TrotterConnectedIsingResearch (edgeLeft edgeRight)
open scoped Classical BigOperators Matrix.Norms.L2Operator

theorem empty_chain (k : ℕ) :
    sourceLabels 0 = [] ∧ potentialPairs 0 = ∅ ∧ (taggedStages 0 k).length = 0 := by
  refine ⟨by simp [sourceLabels], ?_, ?_⟩
  · apply Finset.eq_empty_iff_forall_notMem.mpr
    intro z _
    rcases z.1 with ⟨j, b⟩ | e
    · exact Fin.elim0 j
    · exact Fin.elim0 e
  · rw [taggedStages_length]
    simp

theorem one_site_source :
    sourceLabels 1 = [Sum.inl ((0 : Fin 1), false), Sum.inl (0, true)] := by
  simp [sourceLabels, List.finRange, List.ofFn_succ]

theorem one_site_pairs :
    potentialPairs 1 =
      {(Sum.inl ((0 : Fin 1), false), Sum.inl (0, true)),
       (Sum.inl (0, true), Sum.inl (0, false))} ∧
      (potentialPairs 1).card = 2 := by
  have h : potentialPairs 1 =
      {(Sum.inl ((0 : Fin 1), false), Sum.inl (0, true)),
       (Sum.inl (0, true), Sum.inl (0, false))} := by
    apply Finset.ext
    rintro ⟨s, t⟩
    simp only [potentialPairs, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases s with ⟨i, b⟩ | e <;> rcases t with ⟨j, c⟩ | f
    · fin_cases i
      fin_cases j
      cases b <;> cases c <;> simp [potentialPair]
    · exact Fin.elim0 f
    · exact Fin.elim0 e
    · exact Fin.elim0 e
  exact ⟨h, by rw [h]; decide⟩

private abbrev a0 : SourceLabel 2 := Sum.inl (0, false)
private abbrev b0 : SourceLabel 2 := Sum.inl (0, true)
private abbrev a1 : SourceLabel 2 := Sum.inl (1, false)
private abbrev b1 : SourceLabel 2 := Sum.inl (1, true)
private abbrev c0 : SourceLabel 2 := Sum.inr 0

private theorem two_site_pair_set :
    potentialPairs 2 =
      {(a0,b0), (b0,a0), (a1,b1), (b1,a1),
       (a0,c0), (b0,c0), (a1,c0), (b1,c0),
       (c0,a0), (c0,b0), (c0,a1), (c0,b1)} := by
  apply Finset.ext
  rintro ⟨s, t⟩
  simp only [potentialPairs, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases s with ⟨i,b⟩ | e <;> rcases t with ⟨j,c⟩ | f
  · fin_cases i <;> fin_cases j <;> cases b <;> cases c <;>
      simp [potentialPair, a0, b0, a1, b1, c0]
  · fin_cases f
    fin_cases i <;> cases b <;>
      simp [potentialPair, edgeLeft, edgeRight, a0, b0, a1, b1, c0]
  · fin_cases e
    fin_cases j <;> cases c <;>
      simp [potentialPair, edgeLeft, edgeRight, a0, b0, a1, b1, c0]
  · fin_cases e
    fin_cases f
    simp [potentialPair, a0, b0, a1, b1, c0]

theorem two_site_pairs_card : (potentialPairs 2).card = 12 := by
  rw [two_site_pair_set]
  decide

theorem nonendpoint_source_commutes :
    ¬ potentialPair (Sum.inl ((2 : Fin 3), false)) (Sum.inr (0 : Fin 2)) ∧
      jointA (2 : Fin 3) * jointC (0 : Fin 2) -
        jointC (0 : Fin 2) * jointA (2 : Fin 3) = 0 := by
  constructor
  · simp [potentialPair, edgeLeft, edgeRight]
  · exact jointAC_source_commutator_disjoint 2 0 (by decide) (by decide)

theorem last_edge_does_not_wrap :
    edgeLeft (1 : Fin 2) = (1 : Fin 3) ∧ edgeRight (1 : Fin 2) = (2 : Fin 3) ∧
      ¬ potentialPair (Sum.inl ((0 : Fin 3), true)) (Sum.inr (1 : Fin 2)) := by
  simp [edgeLeft, edgeRight, potentialPair]

theorem interval_boundaries :
    touchingLabels 3 1 1 = ∅ ∧ (touchingLabels 3 0 1).card = 3 := by
  refine ⟨touchingLabels_self 3 1, ?_⟩
  have h : touchingLabels 3 0 1 =
      {Sum.inl ((0 : Fin 3), false), Sum.inl (0,true), Sum.inr (0 : Fin 2)} := by
    ext l
    rcases l with ⟨i,b⟩ | e
    · fin_cases i <;> cases b <;> simp [touchingLabels, labelTouches]
    · fin_cases e <;> simp [touchingLabels, labelTouches]
  rw [h]
  decide

theorem width_two_bound (N lo : ℕ) : (touchingLabels N lo (lo+2)).card ≤ 7 := by
  exact touchingLabels_card_le_seven_add N lo (lo+2) 0 (by omega) (by omega)

/-- The middle block contains the same two occurrences of each original label,
with strictly negative coefficients. -/
theorem signed_middle_repetitions :
    ((taggedStages 1 1).drop 8).take 4 =
      [((1-4*recursiveSuzukiScale 0)*(1/2), Sum.inl ((0 : Fin 1), false)),
       ((1-4*recursiveSuzukiScale 0)*(1/2), Sum.inl (0, true)),
       ((1-4*recursiveSuzukiScale 0)*(1/2), Sum.inl (0, true)),
       ((1-4*recursiveSuzukiScale 0)*(1/2), Sum.inl (0, false))] ∧
      (1-4*recursiveSuzukiScale 0)*(1/2) < (0 : ℝ) := by
  constructor
  · simp [taggedStages, taggedSource, scaleTagged, one_site_source]
  · have h := (recursiveSuzukiScale_bounds 0).1
    linarith

theorem every_origin_absolute_mass (N k : ℕ) (l : SourceLabel N) :
    ((taggedStages N k).map (fun z => if z.2=l then |z.1| else 0)).sum =
      ∏ j ∈ Finset.range k, (8*recursiveSuzukiScale j-1) :=
  originMass_taggedStages N k l

theorem zero_parameters_retain_origins (k : ℕ) :
    Sum.inr (0 : Fin 1) ∈ sourceLabels 2 ∧
      jointEval 0 0 (labelJoint (N := 2) (Sum.inr (0 : Fin 1))) = 0 ∧
      originMass (taggedStages 2 k) (Sum.inr (0 : Fin 1)) = rho k ∧
      (((taggedStages 2 k).map taggedValue).map (jointEval 0 0)).length = 10*5^k := by
  refine ⟨sourceLabels_mem 2 _, ?_, originMass_taggedStages 2 k _, ?_⟩
  · change jointEval 0 0 (jointC (N := 2) (0 : Fin 1)) = 0
    rw [jointC_eval]
    simp [bond]
  · simp only [List.length_map, taggedStages_length]

theorem actual_two_site_pair_weight (k : ℕ) :
    potentialPairWeight (taggedStages 2 k) = 12 * rho k^2 := by
  rw [potentialPairWeight_taggedStages_eq, two_site_pairs_card]
  norm_num

theorem original_stage_double_commutator_budget (N k : ℕ) (ε g : ℝ)
    (hε : |ε| ≤ 1) (hg : |g| ≤ 1) :
    ((recursiveSuzukiGenerators (input N ε g) k).map (fun X =>
      ((recursiveSuzukiGenerators (input N ε g) k).map
        (fun Y => ‖pfComm X Y‖)).sum)).sum ≤
      |ε| * (10*(N : ℝ)*(7/3 : ℝ)^(2*k)) :=
  original_commutator_sum_linear N k ε g hε hg

theorem empty_chain_actual_norm_sum (k : ℕ) (ε g : ℝ) :
    ((recursiveSuzukiGenerators (input 0 ε g) k).map (fun X =>
      ((recursiveSuzukiGenerators (input 0 ε g) k).map
        (fun Y => ‖pfComm X Y‖)).sum)).sum = (0 : ℝ) := by
  have ht : taggedStages 0 k = [] := by
    simpa only [List.length_eq_zero_iff] using! (empty_chain k).2.2
  have hs : recursiveSuzukiGenerators (input 0 ε g) k = [] := by
    rw [← taggedStages_map_actual 0 k ε g, ht]
    rfl
  simp only [hs, List.map_nil, List.sum_nil]

#print axioms empty_chain
#print axioms one_site_source
#print axioms one_site_pairs
#print axioms two_site_pairs_card
#print axioms nonendpoint_source_commutes
#print axioms last_edge_does_not_wrap
#print axioms interval_boundaries
#print axioms width_two_bound
#print axioms signed_middle_repetitions
#print axioms every_origin_absolute_mass
#print axioms zero_parameters_retain_origins
#print axioms actual_two_site_pair_weight
#print axioms original_stage_double_commutator_budget
#print axioms empty_chain_actual_norm_sum
end TrotterNonquadraticLocalityTests
