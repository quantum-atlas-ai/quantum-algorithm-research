module

public import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.SizedBatchExecution
public import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.CandidateWords

/-!

# Charged reference and activity table execution
-/

namespace QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse

@[expose] public section

/-- Read the root reference tape, build terminal tables, then execute the
activity updates and scans. The counts are obtained from the executed
traversals and candidate addresses. -/
def executeOnlineTables {w k : ℕ} {V : Type} (core : List V) (depth : ℕ)
    (refs : List (V × V)) (initial : CandidateWords w k) (cmds : List (CandidateCommand k)) :=
  let root := SizedBatch.inspect refs
  (root.size, executeSizedHierarchy core k depth [root], runCandidateProgram initial cmds)

/-- Counts for the actual terminal and candidate table stages, uniform over
the input tables and the ordered operation sequence. -/
theorem executeOnlineTables_bounds {w k : ℕ} {V : Type} (core : List V) (depth : ℕ)
    (refs : List (V × V)) (initial : CandidateWords w k) (cmds : List (CandidateCommand k))
    (hCore : core.length ≤ 2 * k) (hRefs : k ≤ 2 * refs.length) :
    let run := executeOnlineTables core depth refs initial cmds
    run.1 = refs.length ∧
    k * run.2.1.2.1 ≤ depth * (2 * refs.length) ∧
    run.2.1.2.2.1 ≤ depth * refs.length ∧
    run.2.1.2.2.2 ≤ depth * (6 * refs.length) ∧
    run.2.1.1.flatten.flatten.length = run.2.1.2.2.2 ∧
    (run.2.2.accesses.map candidateWordAccesses).sum ≤
      2 * (cmds.filter (fun c => !candidateIsQuery c)).length +
        7 * k * (cmds.filter candidateIsQuery).length := by
  let root := SizedBatch.inspect refs
  have hBatch : ∀ batch ∈ [root].map SizedBatch.rows, k ≤ 2 * batch.length := by
    intro batch hb
    have he := List.mem_singleton.mp hb
    rw [he]
    exact hRefs
  have hTree := executeSizedHierarchy_bounds core k depth [root] hCore hBatch
  have hStorage := (executeSizedHierarchy_spec core k depth [root]).2.symm
  unfold executeOnlineTables
  refine ⟨root.correctSize.symm, ?_, ?_, ?_, hStorage, runCandidateProgram_accesses initial cmds⟩
  · simpa [root, SizedBatch.inspect] using hTree.1
  · simpa [root, SizedBatch.inspect] using hTree.2.1
  · simpa [root, SizedBatch.inspect] using hTree.2.2

end
end QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse
