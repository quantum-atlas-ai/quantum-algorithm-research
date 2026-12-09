module

import QuantumAlgorithmResearch.QlsParallelDepth.PhysicalRefinement
import QuantumAlgorithmResearch.QlsParallelDepth.SignedSelect
meta import QuantumAlgorithmResearch.QlsParallelDepth.PhysicalTape
meta import QuantumAlgorithmResearch.QlsParallelDepth.SignedSelect

/-!
oq_verifies: qls-high-precision-parallel-depth

Execute the accounting interpreter on a mixed signed SELECT word and
check the physical-corner output theorem in a strict module.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumAlgorithmResearchTests.QlsParallelDepthTape

open QuantumAlgorithmResearch.QlsParallelDepth
open PhysicalTape

private def bit (i : Fin 10) : Register 10 1 :=
  ⟨fun _ => i, fun a b _ => Subsingleton.elim a b⟩

private def forward : SignedSelect.ControlPort 10 1 1 :=
  ⟨3, 7, bit 4, bit 4⟩

private def backward : SignedSelect.ControlPort 10 1 1 :=
  ⟨5, 7, bit 4, bit 4⟩

private def mixed : List (Op 10 1 1 1) :=
  [.query (.row (bit 0) (bit 1) (bit 2)), .gate (.t 2)]

private def guarded : Tape 10 1 1 1 :=
  SignedSelect.surround [.x 3] 3 [(8, 9)] (SignedSelect.both forward backward mixed)

-- Each direction pays two queries, a fifteen-gate copy and a
-- thirty-one-gate controlled phase. The matching guard and bridge
-- calls are paid in both directions.
#guard PhysicalTape.resources guarded == (154, 4, 158)
#guard PhysicalTape.queryShape guarded == (4, 1)
#guard PhysicalTape.resources (PhysicalTape.adjoint guarded) == PhysicalTape.resources guarded

-- Each original instruction occupies one layer on three disjoint
-- lanes. The query remains an original point-table call on every lane.
#guard PhysicalTape.resources (parallel 3 mixed) == (3, 3, 2)
#guard PhysicalTape.queryShape (parallel 3 mixed) == (1, 3)

#print axioms QuantumAlgorithmResearch.QlsParallelDepth.PhysicalTape.matrix_adjoint
#print axioms QuantumAlgorithmResearch.QlsParallelDepth.PhysicalTape.parallel_resources
#print axioms QuantumAlgorithmResearch.QlsParallelDepth.ControlledRead.location_correct
#print axioms QuantumAlgorithmResearch.QlsParallelDepth.ControlledRead.value_correct
#print axioms QuantumAlgorithmResearch.QlsParallelDepth.ControlWord.gate_correct
#print axioms QuantumAlgorithmResearch.QlsParallelDepth.BellBank.run_word
#print axioms QuantumAlgorithmResearch.QlsParallelDepth.SignedSelect.surround_resources
#print axioms QuantumAlgorithmResearch.QlsParallelDepth.PhysicalRefinement.trace_of_corners

end QuantumAlgorithmResearchTests.QlsParallelDepthTape
