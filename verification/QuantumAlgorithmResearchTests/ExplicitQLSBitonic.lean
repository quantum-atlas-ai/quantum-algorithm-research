module

public import QuantumAlgorithmResearch.ExplicitQLSQueryToGateGap.BitonicWords

/-!
oq_verifies: explicit-qls-query-to-gate-gap

The same emitted schedule sorts padded packet keys and supplies every
request of the paid lookup, including repeated addresses.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

open ExplicitQLS

namespace QuantumAlgorithmResearchTests.ExplicitQLSBitonic

/-- The padded comparator network sorts the actual routed keys and the
scan of those keys yields a clean XOR table lookup. -/
theorem sortedLookupConsumer (m : ℕ) (records : Fin (2 ^ m) → PaidScan.Record)
    (target : Fin (2 ^ m) → Bool) (value : ℕ → Bool)
    (hcover : ∀ i, (records i).table = false →
      ∃ j, (records j).table = true ∧ (records j).key = (records i).key)
    (hvalue : ∀ i, (records i).table = true → (records i).value = value (records i).key) :
    let p := (PaidScan.sortRecord records (BitonicWords.comparators m) (Equiv.refl _)).1
    Monotone (fun i => PaidScan.keyOrder (records (p i))) ∧
      ∀ i, BitonicWords.readBatch m records target i =
        Bool.xor (target i) (if (records i).table then false else value (records i).key) := by
  exact ⟨fun a b hab => BitonicWords.readBatch_sorted m records a b hab,
    BitonicWords.readBatch_table m records target value hcover hvalue⟩

#print axioms BitonicCorrectness.directed
#print axioms BitonicCorrectness.translate
#print axioms BitonicCorrectness.cross
#print axioms BitonicCorrectness.merge
#print axioms BitonicCorrectness.sort
#print axioms BitonicCorrectness.Bounded
#print axioms BitonicCorrectness.merge_bounded
#print axioms BitonicCorrectness.sort_bounded
#print axioms BitonicCorrectness.merge_count
#print axioms BitonicCorrectness.sort_count
#print axioms BitonicCorrectness.compare
#print axioms BitonicCorrectness.execute
#print axioms BitonicCorrectness.execute_append
#print axioms BitonicCorrectness.orderedBit
#print axioms BitonicCorrectness.merge_circular
#print axioms BitonicCorrectness.sort_bits
#print axioms BitonicCorrectness.sort_keys
#print axioms PaidScan.prefixBit_congr
#print axioms PaidScan.prefixBit_matches_table
#print axioms BitonicWords.comparatorBlock
#print axioms BitonicWords.comparators_addresses
#print axioms BitonicWords.readBatch_sorted
#print axioms BitonicWords.readBatch_table
#print axioms sortedLookupConsumer

end QuantumAlgorithmResearchTests.ExplicitQLSBitonic
