module

import QuantumAlgorithmResearch.Concepts.Scheduling.M1PartitionBackward

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearchTests.M1PartitionRegression

open QuantumAlgorithmResearch.Concepts.Scheduling.M1Partition

/-- The consumer's literal constraints for the two-machine, two-step chain family. -/
private def FitsDeadline (jobs : List Nat) (B : Nat) (s : Schedule) : Prop :=
  (∀ i, i < jobs.length →
    2 + s.startM i ≤ s.startC i ∧ s.startC i + jobs[i]?.getD 0 ≤ B + 2) ∧
  (∀ i j, i < jobs.length → j < jobs.length → s.machine i = s.machine j → i ≠ j →
    s.startC i + jobs[i]?.getD 0 ≤ s.startC j ∨ s.startC j + jobs[j]?.getD 0 ≤ s.startC i)

/-- The sum of the original durations at the indices assigned to one machine. -/
private def AssignedLoad (jobs : List Nat) (assignment : Nat → Bool) (m : Bool) : Nat :=
  (((List.range jobs.length).filter (fun i => assignment i == m)).map
    (fun i => jobs[i]?.getD 0)).sum

/-- Extraction consumes the complete feasibility contract and preserves both loads. -/
private theorem extractPartition (jobs : List Nat) (B : Nat) (hB : jobs.sum = 2 * B) (s : Schedule)
    (h : FitsDeadline jobs B s) :
    AssignedLoad jobs s.machine false = B ∧ AssignedLoad jobs s.machine true = B :=
  partition_of_feasible jobs B hB s h

/-- The same witness satisfies the literal scheduling constraints and the maximum bound. -/
private theorem constructSchedule (jobs : List Nat) (assignment : Nat → Bool) (B : Nat)
    (h : ∀ m, AssignedLoad jobs assignment m ≤ B) :
    FitsDeadline jobs B (witness jobs assignment) ∧
      (List.range jobs.length).foldr
        (fun i acc => max ((witness jobs assignment).startC i + jobs[i]?.getD 0) acc) 0 ≤ B + 2 :=
  ⟨witness_feasible jobs assignment B h, witness_makespan_le jobs assignment B h⟩

/-- Both directions concern the same list and deadline. -/
private theorem sameInstance (jobs : List Nat) (B : Nat) (hB : jobs.sum = 2 * B) :
    (∃ s, FitsDeadline jobs B s) ↔ ∃ assignment : Nat → Bool,
      AssignedLoad jobs assignment false = B ∧ AssignedLoad jobs assignment true = B :=
  feasible_iff_partition jobs B hB

/-- Interleaved assignments keep repeated durations and zero-length jobs by index. -/
private def alternating (i : Nat) : Bool := i % 2 == 1

/-- Packing and extracting use the original indices on a concrete interleaved assignment. -/
private theorem interleavedRoundTrip :
    let jobs := [2, 3, 0, 2, 3]
    let s := witness jobs alternating
    (List.range jobs.length).map s.startC = [2, 2, 4, 5, 4] ∧
      witnessMakespan jobs alternating = 7 ∧
      AssignedLoad jobs s.machine false = 5 ∧ AssignedLoad jobs s.machine true = 5 := by
  have hload (m : Bool) : machineLoad [2, 3, 0, 2, 3] alternating m ≤ 5 := by
    cases m <;> decide
  exact ⟨rfl, rfl, partition_of_feasible [2, 3, 0, 2, 3] 5 rfl _
    (witness_feasible [2, 3, 0, 2, 3] alternating 5 hload)⟩

/-- The empty witness is feasible with makespan zero. -/
private theorem emptyInstance :
    witnessMakespan [] alternating = 0 ∧ FitsDeadline [] 0 (witness [] alternating) :=
  ⟨rfl, witness_feasible [] alternating 0 (fun _ => Nat.le_refl 0)⟩

/-- The single duration-two job cannot meet deadline three under either assignment. -/
private theorem impossibleDeadline : ¬ ∃ s, FitsDeadline [2] 1 s := by
  intro h
  obtain ⟨assignment, h0, h1⟩ := (feasible_iff_partition [2] 1 rfl).mp h
  cases hm : assignment 0 with
  | false => simp [machineLoad, loadBefore, duration, List.range_succ, hm] at h0
  | true => simp [machineLoad, loadBefore, duration, List.range_succ, hm] at h1

end QuantumAlgorithmResearchTests.M1PartitionRegression
