module

import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.BatchHierarchy
import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.CandidateWords
import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.GridSearch
import QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse.LayeredEnergy
import Mathlib.Data.BitVec
import Mathlib.Tactic.NormNum

open QuantumAlgorithmResearch.DynamicFixedCoreResistanceReuse

example (n d m : ℕ) (hm : 0 < m) (a : ℤ) (ha : 0 < a)
    (z : Fin n → Fin d → ℤ) (s t : Fin n)
    (hd : 8 * (d : ℝ) ≤ m) (hw : ∑ i, |(z s i : ℝ) - z t i| ≤ (a : ℝ) / 4) :
    ∃ j, (findCommonShift m d z s t a).1 = some j ∧
      (∀ i, shiftedBucket m a (z s i) j = shiftedBucket m a (z t i) j) ∧
      (findCommonShift m d z s t a).2.length ≤ m :=
  findCommonShift_spec m d hm z s t a ha hd hw

example (w : ℕ) (K : List (BitVec w)) (k : ℕ) (hk : 0 < k)
    (requests : List (BitVec w × BitVec w)) (hK : K.length ≤ 2 * k)
    (hN : k ≤ 2 * requests.length) :
    (batchFrontier k (Nat.log 2 requests.length + 1) requests).flatten = requests ∧
      (∀ b ∈ batchFrontier k (Nat.log 2 requests.length + 1) requests, b.length ≤ k) ∧
      ((terminalHierarchy K k requests).flatten.flatten).length ≤
        6 * requests.length * (Nat.log 2 requests.length + 2) := by
  refine ⟨batchFrontier_flatten _ _ _, fun _ hb => frontier_leaf_at_depth hk hb, ?_⟩
  exact terminalHierarchy_storage K k requests hK hN

example (w k : ℕ) (cache : CandidateWords w k) (commands : List (CandidateCommand k)) :
    ((runCandidateProgram cache commands).accesses.map candidateWordAccesses).sum ≤
      2 * (commands.filter (fun command => !candidateIsQuery command)).length +
        7 * k * (commands.filter candidateIsQuery).length :=
  runCandidateProgram_accesses cache commands

example (n : ℕ) (S T : Finset (Fin n)) (hTS : T ⊆ S)
    (q p p' r r' rMid : (Fin n → ℝ) → ℝ)
    (hp : ReducesEnergy S q p) (hr : ReducesEnergy T p r) (hMid : ReducesEnergy T p' rMid)
    (hp' : ∀ x, (1 / 2) * p x ≤ p' x ∧ p' x ≤ 2 * p x)
    (hr' : ∀ x, (1 / 2) * rMid x ≤ r' x ∧ r' x ≤ 2 * rMid x) :
    ReducesEnergy T q r ∧ ∀ x, (1 / 4) * r x ≤ r' x ∧ r' x ≤ 4 * r x := by
  have h := layeredEnergy_step hTS (l := 1 / 2) (u := 2) (a := 1 / 2) (b := 2)
    (by norm_num) (by norm_num) (by norm_num) hp hMid hr hp' hr'
  rw [show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num, show (2 : ℝ) * 2 = 4 by norm_num] at h
  exact h
