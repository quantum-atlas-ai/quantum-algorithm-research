module

public import QuantumAlgorithmResearch.ExplicitQLSQueryToGateGap.ScanWords

/-!
oq_verifies: explicit-qls-query-to-gate-gap

The quantum scan's clean target behavior and resource accounting refer to
the same explicitly generated primitive word.
-/

@[expose] public section

open ExplicitQLS
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearchTests.ExplicitQLSScanWords

/-- Consume the finite quantum circuit as an oracle-free scan that reads
the prefix table bit while preserving every non-target register. -/
theorem scanConsumer (w n : ℕ) (s : ScanWords.Wire → Bool)
    (hEq : ∀ i, s (.equal i) = false) (hDiff : s .difference = false)
    (hCtrl : s .control = false) (hcarry : ∀ i, s (.carry i) = false) :
    let C := ScanWords.quantumScan w n
    IsUnitaryCircuit C ∧ Size C ≤ 3 * n * (14 * w + 8) ∧ QueryCount C = 0 ∧
      Fintype.card (ScanWords.Register w n) = n * (w + 4) + (w + 3) ∧
      Run (1 : Matrix (ScanWords.Register w n → Bool) (ScanWords.Register w n → Bool) ℂ) C
        (Ket (s ∘ ScanWords.wireName)) =
      Ket fun q => match ScanWords.wireName q with
        | .carry _ => false
        | .target i => Bool.xor (s (.target i))
          (if i < n ∧ s (.table i) = false then PaidScan.prefixBit (ScanWords.records w s) i else false)
        | wire => s wire := by
  have h := ScanWords.quantumScan_resources w n
  exact ⟨ScanWords.quantumScan_unitary w n, h.1, h.2.1, h.2.2,
    ScanWords.quantumScan_basis w n s ⟨hEq, hDiff, hCtrl⟩ hcarry⟩

#print axioms ScanWords.Wire
#print axioms ScanWords.equalityCell
#print axioms ScanWords.equalityCell_eval
#print axioms ScanWords.keysEqual
#print axioms ScanWords.equalityWord
#print axioms ScanWords.equalityWord_count
#print axioms ScanWords.equalityWord_eval
#print axioms ScanWords.uses
#print axioms ScanWords.Clean
#print axioms ScanWords.predecessorWord
#print axioms ScanWords.predecessorWord_eval
#print axioms ScanWords.tableWord
#print axioms ScanWords.carryWord
#print axioms ScanWords.readWord
#print axioms ScanWords.readWord_eval
#print axioms ScanWords.carryWord_eval
#print axioms ScanWords.keysEqual_eq_address
#print axioms ScanWords.records
#print axioms ScanWords.readIO
#print axioms ScanWords.writeIO
#print axioms ScanWords.lowerOp
#print axioms ScanWords.lowerOp_eval
#print axioms ScanWords.lowerWord_eval
#print axioms ScanWords.compileScan
#print axioms ScanWords.compileScan_eval
#print axioms ScanWords.lowerOp_count
#print axioms ScanWords.compileScan_count
#print axioms ScanWords.InRegister
#print axioms ScanWords.Register
#print axioms ScanWords.address
#print axioms ScanWords.wireName
#print axioms ScanWords.wireName_address
#print axioms ScanWords.register_count
#print axioms ScanWords.compileScan_inRegister
#print axioms ScanWords.allocateGate
#print axioms ScanWords.allocateGate_eval
#print axioms ScanWords.allocateWord
#print axioms ScanWords.allocateWord_eval_count
#print axioms ScanWords.finiteScan
#print axioms ScanWords.permGate
#print axioms ScanWords.permWord_basis
#print axioms ScanWords.quantumScan
#print axioms ScanWords.quantumScan_unitary
#print axioms ScanWords.quantumScan_basis
#print axioms ScanWords.quantumScan_resources
#print axioms scanConsumer

end QuantumAlgorithmResearchTests.ExplicitQLSScanWords
