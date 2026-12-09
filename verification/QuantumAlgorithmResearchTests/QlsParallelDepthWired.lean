module

import QuantumAlgorithmResearch.QlsParallelDepth.BellJoinTape
import QuantumAlgorithmResearch.QlsParallelDepth.DyadicValue
import QuantumAlgorithmResearch.QlsParallelDepth.PointSlotTape
import QuantumAlgorithmResearch.QlsParallelDepth.RegisterSwap
meta import QuantumAlgorithmResearch.QlsParallelDepth.BellJoinTape
meta import QuantumAlgorithmResearch.QlsParallelDepth.DyadicValue
meta import QuantumAlgorithmResearch.QlsParallelDepth.PointSlotTape
meta import QuantumAlgorithmResearch.QlsParallelDepth.PhysicalTape

/-!
oq_verifies: qls-high-precision-parallel-depth

Check original point reads and an ordinary gate in the same wired
Bell join, plus the literal binary threshold decoder.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearchTests.QlsParallelDepthWired

open QuantumAlgorithmResearch.QlsParallelDepth
open Qatlib.Foundations.PureStateMath

private def bit (i : Fin 4) : PhysicalTape.Register 4 1 :=
  ⟨fun _ => i, fun a b _ => Subsingleton.elim a b⟩

private def scans : PhysicalTape.Tape 4 1 1 1 :=
  PointSlotTape.scan false (bit 0) (bit 1) [(0, bit 2), (1, bit 3)]

private def following : PhysicalTape.Tape 4 1 1 1 :=
  PhysicalTape.serial [.h 0]

#guard PhysicalTape.resources scans == (2, 2, 4)
#guard PhysicalTape.resources (BellJoinTape.tape scans following) == (243, 2, 244)
#guard PhysicalTape.queryShape (BellJoinTape.tape scans following) == (2, 1)

-- High component -3/4, low component +1/4, in a single byte.
#guard (DyadicValue.threshold (β := 2) 177 0).val == 1
#guard (DyadicValue.threshold (β := 2) 177 1).val == 0
#guard (DyadicValue.threshold (β := 2) 177 2).val == 0
#guard (DyadicValue.threshold (β := 2) 177 3).val == 3

/-- The actual emitted original point calls and the local gate contract
in execution order, with one Bell attenuation for the complete bridge. -/
theorem wired_product (D : PointRouting.Access 1 (2 ^ 1) (2 ^ 2) 1) :
    BellJoinTape.corner D scans following =
      ((Fintype.card (Reg 4) : ℂ)⁻¹) •
        (PhysicalTape.matrix D following * PhysicalTape.matrix D scans) := by
  rw [BellJoinTape.corner_eq, normalized_bellClose]

#print axioms wired_product
#print axioms DyadicValue.decoded_eq
#print axioms VariableThreshold.word_correct
#print axioms PointSlotTape.scan_correct
#print axioms RegisterSwap.inPlace_correct
#print axioms RegisterTape.matrix_lift
#print axioms BellRegister.bank_amplitude
#print axioms LaneOverlay.weave_legal
#print axioms BellJoinTape.corner_eq
#print axioms BellJoinTape.tape_resources

end QuantumAlgorithmResearchTests.QlsParallelDepthWired
