import QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaReadoutBasis
import QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaIdealFold
import Qatlib.Concepts.GateVocabulary.LocalReflectionGates
import Qatlib.Foundations.QueryWordCore.Circuit
set_option backward.isDefEq.respectTransparency false
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.ReferenceError.MixturePaths

/-!
Exact tag accounting of the actual original-array producer and physical word.
Even pivots emit the actual five-tag RX and odd pivots the nine-tag ZZ word.
All descriptors, including every zero-tail identity payload, remain charged.
For n>0 the schedule has n even and n-1 odd pivots, hence 14*n-9 tags.
The actual C0/readout wrappers add four/seven, giving 14*n-5/14*n-2.

These are literal list lengths and compiled known-gate/query counts, with
the same costs for literal inverses. They do not assert CPU/bit complexity
or a fixed-alphabet synthesis of the general GaussianRat rotation payloads.
The empty-chain word is treated separately; no Fin 0 address is constructed.
-/

set_option autoImplicit false

namespace QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaTailCost

open TaylorFiniteInstructions FiniteKnownControlWord
open BoundaryMajoranaTailWord BoundaryMajoranaReadoutBasis
open scoped BigOperators

private def prefixSum (k : ℕ) (f : ℕ → ℕ) : ℕ := ((List.range k).map f).sum
private def evenWeight (j : ℕ) : ℕ := if j%2=0 then 1 else 0
private def oddWeight (j : ℕ) : ℕ := if j%2=0 then 0 else 1
private def tagWeight (j : ℕ) : ℕ := if j%2=0 then 5 else 9

private theorem prefixSum_succ (k : ℕ) (f : ℕ → ℕ) :
    prefixSum (k+1) f=prefixSum k f+f k := by
  simp only [prefixSum,List.range_succ,List.map_append,List.map_singleton,
    List.sum_append,List.sum_singleton]

private theorem full_range_ledger (n : ℕ) :
    prefixSum (2*n) evenWeight=n ∧ prefixSum (2*n) oddWeight=n ∧
      prefixSum (2*n) tagWeight=14*n := by
  induction n with
  | zero => simp [prefixSum]
  | succ n ih =>
    have he : (2*n)%2=0 := by omega
    have ho : (2*n+1)%2≠0 := by omega
    have hs : 2*(n+1)=(2*n+1)+1 := by omega
    refine ⟨?_,?_,?_⟩
    · rw [hs,prefixSum_succ,prefixSum_succ,ih.1]
      simp [evenWeight,he]
    · rw [hs,prefixSum_succ,prefixSum_succ,ih.2.1]
      simp [oddWeight,he]
    · rw [hs,prefixSum_succ,prefixSum_succ,ih.2.2]
      simp only [tagWeight,if_pos he,if_neg ho]
      omega

private theorem truncated_ledger (n : ℕ) (hn : 0<n) :
    prefixSum (2*n-1) evenWeight=n ∧ prefixSum (2*n-1) oddWeight=n-1 ∧
      prefixSum (2*n-1) tagWeight=14*n-9 := by
  have hs : 2*n=(2*n-1)+1 := by omega
  have ho : (2*n-1)%2≠0 := by omega
  have hew : evenWeight (2*n-1)=0 := by simp [evenWeight,ho]
  have how : oddWeight (2*n-1)=1 := by simp [oddWeight,ho]
  have htw : tagWeight (2*n-1)=9 := by simp [tagWeight,ho]
  obtain ⟨he,hd,hc⟩ := full_range_ledger n
  rw [hs,prefixSum_succ,hew] at he
  rw [hs,prefixSum_succ,how] at hd
  rw [hs,prefixSum_succ,htw] at hc
  exact ⟨by omega,by omega,by omega⟩

/-- The actual producer's pivots, including their descending order, supply
every scalar count. Reverse does not remove any descriptor. -/
private theorem producer_sum (v : Array ℚ) (b : ℕ) (f : ℕ → ℕ) :
    ((BoundaryMajoranaTailData.produce v b).map (fun p => f p.pivot.val)).sum =
      prefixSum (v.size-1) f := by
  have he := congrArg (fun l : List ℕ => (l.map f).sum)
    (BoundaryMajoranaIdealFold.produce_pivot_values v b)
  simpa only [List.map_map,List.map_reverse,List.sum_reverse,Function.comp_def,prefixSum] using he

/-- Indicator counts on the literal descriptor list, not on nonidentity gates. -/
def evenCount {n : ℕ} (x : Input n) (b : ℕ) : ℕ :=
  ((BoundaryMajoranaTailData.produce x.v b).map
    (fun p => if p.pivot.val%2=0 then 1 else 0)).sum

def oddCount {n : ℕ} (x : Input n) (b : ℕ) : ℕ :=
  ((BoundaryMajoranaTailData.produce x.v b).map
    (fun p => if p.pivot.val%2=0 then 0 else 1)).sum

theorem evenCount_exact {n : ℕ} (x : Input n) (b : ℕ) (hn : 0<n) : evenCount x b=n := by
  change ((BoundaryMajoranaTailData.produce x.v b).map
    (fun p => evenWeight p.pivot.val)).sum=n
  rw [producer_sum,x.size_eq]
  exact (truncated_ledger n hn).1

theorem oddCount_exact {n : ℕ} (x : Input n) (b : ℕ) (hn : 0<n) : oddCount x b=n-1 := by
  change ((BoundaryMajoranaTailData.produce x.v b).map
    (fun p => oddWeight p.pivot.val)).sum=n-1
  rw [producer_sum,x.size_eq]
  exact (truncated_ledger n hn).2.1

/-- The existing paidLength uses the actual 5/9 stepWord lengths. -/
theorem paidLength_exact {n : ℕ} (x : Input n) (b : ℕ) (hn : 0<n) :
    paidLength x b=14*n-9 := by
  change ((BoundaryMajoranaTailData.produce x.v b).map
    (fun p => tagWeight p.pivot.val)).sum=14*n-9
  rw [producer_sum,x.size_eq]
  exact (truncated_ledger n hn).2.2

theorem instructions_length_exact {n : ℕ} (x : Input n) (b : ℕ) (hn : 0<n) :
    (instructions x b).length=14*n-9 := by
  rw [instructions_length,paidLength_exact x b hn]

theorem Uword_length_exact {n : ℕ} (x : Input n) (b : ℕ) (hn : 0<n) :
    (Uword x b hn).length=14*n-5 := by
  rw [Uword_length,paidLength_exact x b hn]
  omega

theorem measurementWord_length_exact {n : ℕ} (x : Input n) (b : ℕ) (hn : 0<n) :
    (measurementWord x b hn).length=14*n-2 := by
  rw [measurementWord_length,paidLength_exact x b hn]
  omega

theorem inverseInstructions_length_exact {n : ℕ} (x : Input n) (b : ℕ) (hn : 0<n) :
    (inverseInstructions x b).length=14*n-9 :=
  (wordAdjoint_length _).trans (instructions_length_exact x b hn)

theorem Uword_inverse_length_exact {n : ℕ} (x : Input n) (b : ℕ) (hn : 0<n) :
    (wordAdjoint (Uword x b hn)).length=14*n-5 :=
  (wordAdjoint_length _).trans (Uword_length_exact x b hn)

theorem measurementWord_inverse_length_exact {n : ℕ} (x : Input n) (b : ℕ) (hn : 0<n) :
    (wordAdjoint (measurementWord x b hn)).length=14*n-2 :=
  (wordAdjoint_length _).trans (measurementWord_length_exact x b hn)

theorem instructions_counts_exact {n : ℕ} (x : Input n) (b : ℕ) (hn : 0<n) :
    QueryCount (reflectionCompile ((instructions x b).map interpret))=0 ∧
      GateCount (reflectionCompile ((instructions x b).map interpret))=14*n-9 ∧
      QueryCount (reflectionCompile ((inverseInstructions x b).map interpret))=0 ∧
      GateCount (reflectionCompile ((inverseInstructions x b).map interpret))=14*n-9 := by
  refine ⟨queryCount_reflectionCompile _,?_,queryCount_reflectionCompile _,?_⟩
  · rw [gateCount_reflectionCompile,List.length_map,instructions_length_exact x b hn]
  · rw [gateCount_reflectionCompile,List.length_map,inverseInstructions_length_exact x b hn]

theorem Uword_counts_exact {n : ℕ} (x : Input n) (b : ℕ) (hn : 0<n) :
    QueryCount (reflectionCompile ((Uword x b hn).map interpret))=0 ∧
      GateCount (reflectionCompile ((Uword x b hn).map interpret))=14*n-5 ∧
      QueryCount (reflectionCompile ((wordAdjoint (Uword x b hn)).map interpret))=0 ∧
      GateCount (reflectionCompile ((wordAdjoint (Uword x b hn)).map interpret))=14*n-5 := by
  refine ⟨queryCount_reflectionCompile _,?_,queryCount_reflectionCompile _,?_⟩
  · rw [gateCount_reflectionCompile,List.length_map,Uword_length_exact x b hn]
  · rw [gateCount_reflectionCompile,List.length_map,Uword_inverse_length_exact x b hn]

theorem measurementWord_counts_exact {n : ℕ} (x : Input n) (b : ℕ) (hn : 0<n) :
    QueryCount (reflectionCompile ((measurementWord x b hn).map interpret))=0 ∧
      GateCount (reflectionCompile ((measurementWord x b hn).map interpret))=14*n-2 ∧
      QueryCount (reflectionCompile ((wordAdjoint (measurementWord x b hn)).map interpret))=0 ∧
      GateCount (reflectionCompile ((wordAdjoint (measurementWord x b hn)).map interpret))=14*n-2 := by
  refine ⟨queryCount_reflectionCompile _,?_,queryCount_reflectionCompile _,?_⟩
  · rw [gateCount_reflectionCompile,List.length_map,measurementWord_length_exact x b hn]
  · rw [gateCount_reflectionCompile,List.length_map,measurementWord_inverse_length_exact x b hn]

/-- Empty-chain bookkeeping uses the actual empty word, not a positive-n formula. -/
theorem paidLength_zero (x : Input 0) (b : ℕ) : paidLength x b=0 := by
  rw [← instructions_length,instructions_zero]
  rfl

theorem instructions_zero_counts (x : Input 0) (b : ℕ) :
    (instructions x b).length=0 ∧ (inverseInstructions x b).length=0 ∧
      QueryCount (reflectionCompile ((instructions x b).map interpret))=0 ∧
      GateCount (reflectionCompile ((instructions x b).map interpret))=0 ∧
      QueryCount (reflectionCompile ((inverseInstructions x b).map interpret))=0 ∧
      GateCount (reflectionCompile ((inverseInstructions x b).map interpret))=0 := by
  have hi : (instructions x b).length=0 := by rw [instructions_zero]; rfl
  have hb : (inverseInstructions x b).length=0 := (wordAdjoint_length _).trans hi
  refine ⟨hi,hb,queryCount_reflectionCompile _,?_,queryCount_reflectionCompile _,?_⟩
  · rw [gateCount_reflectionCompile,List.length_map,hi]
  · rw [gateCount_reflectionCompile,List.length_map,hb]

end QuantumAlgorithmResearch.DenseHistory.BoundaryMajoranaTailCost
