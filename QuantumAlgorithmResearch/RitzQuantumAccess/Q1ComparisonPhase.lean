import QuantumAlgorithmResearch.RitzQuantumAccess.Q1ComparisonPhaseData
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Ring
import Qatlib.Foundations.PureStateMath.Qubit
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.RiskEstimation.PolyRotation

/-!
# Uniform comparison phase: layout and actual local resource certificates

This leaf proves wire separation, legality, list lengths, actual gate/query
counts, and unitarity for the same variable-threshold programs in the data
module. The comparison semantics and clean-work execution are proved in
`Q1ComparisonSemantics`; the actual Hadamard mean corner and exact block
encoding are proved in `Q1ComparisonEncoding`.
-/

namespace QuantumAlgorithmResearch.RitzQuantumAccess

open Matrix
open scoped Classical BigOperators

@[simp] theorem q1_comparison_prefix_length (b : ℕ) (i : Fin b) :
    (q1ComparisonPrefix b i).length = i.val := by
  simp [q1ComparisonPrefix]

@[simp] theorem q1_comparison_controls_length (b : ℕ) (i : Fin b) :
    (q1ComparisonControls b i).length = i.val + 2 := by
  simp [q1ComparisonControls]

@[simp] theorem q1_comparison_works_length (b : ℕ) :
    (q1ComparisonWorks b).length = b := by
  simp [q1ComparisonWorks]

private theorem prefix_bounds (b : ℕ) (i : Fin b)
    (w : Fin (Q1ComparisonWires b)) (hw : w ∈ q1ComparisonPrefix b i) :
    2*b ≤ w.val ∧ w.val < 2*b+i.val := by
  unfold q1ComparisonPrefix at hw
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hw
  have := j.isLt
  dsimp [q1ComparisonDiffWire]
  omega

private theorem work_bounds (b : ℕ) (w : Fin (Q1ComparisonWires b))
    (hw : w ∈ q1ComparisonWorks b) : 3*b ≤ w.val ∧ w.val < 4*b := by
  unfold q1ComparisonWorks at hw
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hw
  have := j.isLt
  dsimp [q1ComparisonWorkWire]
  omega

private theorem controls_bound (b : ℕ) (i : Fin b)
    (w : Fin (Q1ComparisonWires b)) (hw : w ∈ q1ComparisonControls b i) :
    w.val < 3*b := by
  simp only [q1ComparisonControls, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false] at hw
  rcases hw with hp | rfl | rfl
  · have := prefix_bounds b i w hp
    have := i.isLt
    omega
  · dsimp [q1ComparisonMWire]
    have := i.isLt
    omega
  · dsimp [q1ComparisonUWire]
    have := i.isLt
    omega

private theorem prefix_nodup (b : ℕ) (i : Fin b) :
    (q1ComparisonPrefix b i).Nodup := by
  unfold q1ComparisonPrefix
  apply (List.nodup_map_iff ?_).2 (List.nodup_finRange _)
  intro x y h
  apply Fin.ext
  have hv := congrArg Fin.val h
  dsimp [q1ComparisonDiffWire] at hv
  omega

private theorem works_nodup (b : ℕ) : (q1ComparisonWorks b).Nodup := by
  unfold q1ComparisonWorks
  apply (List.nodup_map_iff ?_).2 (List.nodup_finRange _)
  intro x y h
  apply Fin.ext
  have hv := congrArg Fin.val h
  dsimp [q1ComparisonWorkWire] at hv
  omega

private theorem controls_nodup (b : ℕ) (i : Fin b) :
    (q1ComparisonControls b i).Nodup := by
  unfold q1ComparisonControls
  apply List.nodup_append'.2
  refine ⟨prefix_nodup b i, ?_, ?_⟩
  · have hmu : q1ComparisonMWire b i ≠ q1ComparisonUWire b i := by
      intro h
      have hv := congrArg Fin.val h
      dsimp [q1ComparisonMWire, q1ComparisonUWire] at hv
      have := i.isLt
      omega
    simp [hmu]
  · intro w hp hw
    have hb := prefix_bounds b i w hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · dsimp [q1ComparisonMWire] at hb
      have := i.isLt
      omega
    · dsimp [q1ComparisonUWire] at hb
      have := i.isLt
      omega

/-- Every static first-difference control list satisfies the existing clean-AND
allocation contract, on the actual `4b+1` physical wires. -/
theorem q1_comparison_subset_frame (b : ℕ) (i : Fin b) :
    subsetRotationFrameCorrected (q1ComparisonControls b i)
      (q1ComparisonDummyWire b) (q1ComparisonWorks b) := by
  refine ⟨controls_nodup b i, works_nodup b, ?_, ?_, ?_, ?_⟩
  · rw [q1_comparison_controls_length, q1_comparison_works_length]
    have := i.isLt
    omega
  · intro w hw h
    have hb := controls_bound b i w hw
    have hv := congrArg Fin.val h
    dsimp [q1ComparisonDummyWire] at hv
    omega
  · intro w hw h
    have hb := work_bounds b w hw
    have hv := congrArg Fin.val h
    dsimp [q1ComparisonDummyWire] at hv
    omega
  · intro w hw u hu h
    have hw' := controls_bound b i w hw
    have hu' := work_bounds b u hu
    have hv := congrArg Fin.val h
    omega

private theorem compute_legal (b : ℕ) : reflectionLegal (q1ComparisonComputeSteps b) := by
  intro g hg
  unfold q1ComparisonComputeSteps at hg
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl
  · change q1ComparisonMWire b i ≠ q1ComparisonDiffWire b i
    intro h
    have hv := congrArg Fin.val h
    dsimp [q1ComparisonMWire, q1ComparisonDiffWire] at hv
    have := i.isLt
    omega
  · change q1ComparisonUWire b i ≠ q1ComparisonDiffWire b i
    intro h
    have hv := congrArg Fin.val h
    dsimp [q1ComparisonUWire, q1ComparisonDiffWire] at hv
    have := i.isLt
    omega

private theorem mask_legal (b : ℕ) (i : Fin b) : reflectionLegal (q1ComparisonMask b i) := by
  intro g hg
  unfold q1ComparisonMask at hg
  obtain ⟨w, _, rfl⟩ := List.mem_map.mp hg
  exact pauliX_unitary

private theorem hadamard_legal (b : ℕ) : reflectionLegal (q1ComparisonHadamardSteps b) := by
  intro g hg
  unfold q1ComparisonHadamardSteps at hg
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg
  exact hadamard_unitary

private theorem term_legal (b : ℕ) (i : Fin b) : reflectionLegal (q1ComparisonTermSteps b i) := by
  have hm := mask_legal b i
  have hs := (subsetRotationStepsCorrected_legal_cost (q1ComparisonControls b i)
    (q1ComparisonWorks b) (q1ComparisonDummyWire b) (2*Real.pi)
    (q1_comparison_subset_frame b i)).1
  simpa only [q1ComparisonTermSteps, reflectionLegal_append, and_assoc] using
    (show reflectionLegal (q1ComparisonMask b i) ∧
      reflectionLegal (subsetRotationStepsCorrected (q1ComparisonControls b i)
        (q1ComparisonDummyWire b) (q1ComparisonWorks b) (2*Real.pi)) ∧
      reflectionLegal (reflectionAdjoint (q1ComparisonMask b i)) from
      ⟨hm, hs, reflectionAdjoint_legal _ hm⟩)

private theorem phase_legal (b : ℕ) : reflectionLegal (q1ComparisonPhaseSteps b) := by
  have hc := compute_legal b
  have ht : reflectionLegal ((List.finRange b).flatMap (q1ComparisonTermSteps b)) := by
    intro g hg
    obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hg
    exact term_legal b i g hi
  have hz : reflectionLegal
      [.inl (q1ComparisonDummyWire b, qubitEulerRotation (2*Real.pi))] := by
    intro g hg
    have he := List.mem_singleton.mp hg
    subst g
    exact qubitEulerRotation_unitary _
  simpa only [q1ComparisonPhaseSteps, reflectionLegal_append, and_assoc] using
    (show reflectionLegal (q1ComparisonComputeSteps b) ∧
      reflectionLegal ((List.finRange b).flatMap (q1ComparisonTermSteps b)) ∧
      reflectionLegal [.inl (q1ComparisonDummyWire b, qubitEulerRotation (2*Real.pi))] ∧
      reflectionLegal (reflectionAdjoint (q1ComparisonComputeSteps b)) from
      ⟨hc, ht, hz, reflectionAdjoint_legal _ hc⟩)

private theorem mean_legal (b : ℕ) : reflectionLegal (q1ComparisonMeanSteps b) := by
  have hh := hadamard_legal b
  simpa only [q1ComparisonMeanSteps, reflectionLegal_append, and_assoc] using
    (show reflectionLegal (q1ComparisonHadamardSteps b) ∧
      reflectionLegal (q1ComparisonPhaseSteps b) ∧
      reflectionLegal (reflectionAdjoint (q1ComparisonHadamardSteps b)) from
      ⟨hh, phase_legal b, reflectionAdjoint_legal _ hh⟩)

private theorem flatMap_length_sum {α β : Type*} (xs : List α) (f : α → List β) :
    (xs.flatMap f).length = (xs.map fun x => (f x).length).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons, ih]

private theorem compute_length (b : ℕ) : (q1ComparisonComputeSteps b).length = 2*b := by
  rw [q1ComparisonComputeSteps, flatMap_length_sum]
  simp [Nat.mul_comm]

private theorem mask_length (b : ℕ) (i : Fin b) : (q1ComparisonMask b i).length = i.val+1 := by
  simp [q1ComparisonMask]

private theorem hadamard_length (b : ℕ) : (q1ComparisonHadamardSteps b).length = b := by
  simp [q1ComparisonHadamardSteps]

/-- Both masks, the complete corrected conjunction macro, and its uncomputation
are charged in the actual first-difference table. -/
theorem q1_comparison_term_length (b : ℕ) (i : Fin b) :
    (q1ComparisonTermSteps b i).length = 32*i.val+38 := by
  have hs := (subsetRotationStepsCorrected_legal_cost (q1ComparisonControls b i)
    (q1ComparisonWorks b) (q1ComparisonDummyWire b) (2*Real.pi)
    (q1_comparison_subset_frame b i)).2
  have hne : i.val + 2 ≠ 0 := by omega
  simp only [q1ComparisonTermSteps, List.length_append, reflectionAdjoint_length,
    mask_length, hs, q1_comparison_controls_length, multiKnownCost, if_neg hne]
  omega

private theorem term_sum (b : ℕ) : (∑ i : Fin b, (32*i.val+38)) = 16*b^2+22*b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    ring

private theorem all_terms_length (b : ℕ) :
    ((List.finRange b).flatMap (q1ComparisonTermSteps b)).length = 16*b^2+22*b := by
  rw [flatMap_length_sum]
  simp_rw [q1_comparison_term_length]
  rw [← List.ofFn_eq_map, List.sum_ofFn]
  exact term_sum b

private theorem phase_length (b : ℕ) :
    (q1ComparisonPhaseSteps b).length = 16*b^2+26*b+1 := by
  simp only [q1ComparisonPhaseSteps, List.length_append, reflectionAdjoint_length,
    compute_length, all_terms_length, List.length_cons, List.length_nil]
  ring

private theorem mean_length (b : ℕ) :
    (q1ComparisonMeanSteps b).length = 16*b^2+28*b+1 := by
  simp only [q1ComparisonMeanSteps, List.length_append, reflectionAdjoint_length,
    hadamard_length, phase_length]
  ring

/-- Actual local phase-program resources. This statement does not assert the
basis comparison or clean-work equations, which are proved in `Q1ComparisonSemantics`. -/
theorem q1_comparison_phase_resources (b : ℕ) :
    reflectionLegal (q1ComparisonPhaseSteps b) ∧
    (q1ComparisonPhaseSteps b).length = 16*b^2+26*b+1 ∧
    QueryCount (reflectionCompile (q1ComparisonPhaseSteps b)) = 0 ∧
    GateCount (reflectionCompile (q1ComparisonPhaseSteps b)) = 16*b^2+26*b+1 := by
  refine ⟨phase_legal b, phase_length b, queryCount_reflectionCompile _, ?_⟩
  rw [gateCount_reflectionCompile, phase_length]

/-- Actual local mean-program resources, including both lists of `b` Hadamards.
The threshold-frame corner and exact block encoding remain separate obligations. -/
theorem q1_comparison_mean_resources (b : ℕ) :
    reflectionLegal (q1ComparisonMeanSteps b) ∧
    (q1ComparisonMeanSteps b).length = 16*b^2+28*b+1 ∧
    QueryCount (reflectionCompile (q1ComparisonMeanSteps b)) = 0 ∧
    GateCount (reflectionCompile (q1ComparisonMeanSteps b)) = 16*b^2+28*b+1 := by
  refine ⟨mean_legal b, mean_length b, queryCount_reflectionCompile _, ?_⟩
  rw [gateCount_reflectionCompile, mean_length]

/-- The two same physical lists denote actual unitary matrices on all wires,
independently of any pending assertion about their compressed action. -/
theorem q1_comparison_programs_unitary (b : ℕ) :
    reflectionProgramMatrix (q1ComparisonPhaseSteps b) ∈ Matrix.unitaryGroup (Reg (4*b+1)) ℂ ∧
    reflectionProgramMatrix (q1ComparisonMeanSteps b) ∈ Matrix.unitaryGroup (Reg (4*b+1)) ℂ := by
  exact ⟨reflectionProgramMatrix_unitary _ (phase_legal b),
    reflectionProgramMatrix_unitary _ (mean_legal b)⟩

end QuantumAlgorithmResearch.RitzQuantumAccess
