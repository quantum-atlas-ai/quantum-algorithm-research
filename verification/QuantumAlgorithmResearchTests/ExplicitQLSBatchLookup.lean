module

public import QuantumAlgorithmResearch.ExplicitQLSQueryToGateGap.BatchLookupRegisters

/-!
oq_verifies: explicit-qls-query-to-gate-gap

The same circuit sorts, scans, and restores the original packet order, with
its gate, query, and register counts taken from that circuit.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

open ExplicitQLS
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit

namespace QuantumAlgorithmResearchTests.ExplicitQLSBatchLookup

/-- Consume the complete finite lookup circuit as a clean table XOR with
the resource bounds of that same circuit. -/
theorem lookupConsumer (m w : ℕ) (s : BatchLookupWords.Wire → Bool) (value : ℕ → Bool)
    (hscratch : ∀ i ≤ w + 1, s (.inl (.scratch i)) = false)
    (hlog : ∀ i, s (.inl (.log i)) = false) (haux : ∀ q, s (.inr q) = false)
    (hcover : ∀ i : Fin (2 ^ m), (BatchLookupWords.recordOf w s i).table = false →
      ∃ j : Fin (2 ^ m), (BatchLookupWords.recordOf w s j).table = true ∧
        (BatchLookupWords.recordOf w s j).key = (BatchLookupWords.recordOf w s i).key)
    (hvalue : ∀ i : Fin (2 ^ m), (BatchLookupWords.recordOf w s i).table = true →
      (BatchLookupWords.recordOf w s i).value = value (BatchLookupWords.recordOf w s i).key) :
    let R := BatchLookupRegisters.Register m w
    let C := BatchLookupRegisters.quantumLookup m w
    IsUnitaryCircuit C ∧
      Size C ≤ m * (m + 1) * 2 ^ (m - 1) * (10 * (w + 1) + 1 + 3 * (w + 3)) +
        2 * 2 ^ m + 3 * 2 ^ m * (14 * w + 8) ∧ QueryCount C = 0 ∧
      Fintype.card R = 2 ^ m * (w + 4) + (BitonicWords.sortNetwork m).length + 2 * w + 5 ∧
      Run (1 : Matrix (R → Bool) (R → Bool) ℂ) C (Ket (s ∘ BatchLookupRegisters.wireName)) =
        Ket (BatchLookupWords.targetUpdate w (2 ^ m) (fun i => if (BatchLookupWords.recordOf w s i).table
          then false else value (BatchLookupWords.recordOf w s i).key) s ∘ BatchLookupRegisters.wireName) := by
  have h := BatchLookupRegisters.quantumLookup_resources m w
  exact ⟨BatchLookupRegisters.quantumLookup_unitary m w, h.1, h.2.1, h.2.2,
    BatchLookupRegisters.quantumLookup_basis m w s value hscratch hlog haux hcover hvalue⟩

#print axioms WordPlacement.rename
#print axioms WordPlacement.rename_run
#print axioms WordPlacement.rename_frame
#print axioms BitonicPrimitive.sortKey
#print axioms BitonicPrimitive.sourceRow
#print axioms BitonicPrimitive.switchFlag
#print axioms BitonicPrimitive.switched
#print axioms BitonicPrimitive.comparatorBlock_eval
#print axioms BitonicPrimitive.prefix_congr
#print axioms BitonicPrimitive.packetWord
#print axioms BitonicPrimitive.packetWord_routes
#print axioms BitonicPrimitive.IsTarget
#print axioms BitonicPrimitive.targetXor
#print axioms BitonicPrimitive.packetWord_mask
#print axioms BatchLookupWords.ScanAux
#print axioms BatchLookupWords.Wire
#print axioms BatchLookupWords.scanPlace
#print axioms BatchLookupWords.scanPlace_key
#print axioms BatchLookupWords.scanPlace_injective
#print axioms BatchLookupWords.tagWord
#print axioms BatchLookupWords.scanMiddle
#print axioms BatchLookupWords.lookupWord
#print axioms BatchLookupWords.lookupWord_count
#print axioms BatchLookupWords.recordOf
#print axioms BatchLookupWords.targetUpdate
#print axioms BatchLookupWords.lookupWord_eval
#print axioms BatchLookupRegisters.Register
#print axioms BatchLookupRegisters.registerStateFintype
#print axioms BatchLookupRegisters.InRegister
#print axioms BatchLookupRegisters.address
#print axioms BatchLookupRegisters.wireName
#print axioms BatchLookupRegisters.wireName_address
#print axioms BatchLookupRegisters.register_count
#print axioms BatchLookupRegisters.lookupWord_inRegister
#print axioms BatchLookupRegisters.allocateGate
#print axioms BatchLookupRegisters.allocateWord
#print axioms BatchLookupRegisters.allocateWord_eval
#print axioms BatchLookupRegisters.finiteLookup
#print axioms BatchLookupRegisters.quantumLookup
#print axioms BatchLookupRegisters.quantumLookup_unitary
#print axioms BatchLookupRegisters.quantumLookup_basis
#print axioms BatchLookupRegisters.quantumLookup_resources
#print axioms lookupConsumer

end QuantumAlgorithmResearchTests.ExplicitQLSBatchLookup
