module

import QuantumAlgorithmResearch.QlsParallelDepth.CanonicalTag
import QuantumAlgorithmResearch.QlsParallelDepth.VariableSelectTape
import QuantumAlgorithmResearch.QlsParallelDepth.QuadratureTape
import QuantumAlgorithmResearch.QlsParallelDepth.RelocatedCorner
meta import QuantumAlgorithmResearch.QlsParallelDepth.PointFirstSlot
meta import QuantumAlgorithmResearch.QlsParallelDepth.VariableSelectTape
meta import QuantumAlgorithmResearch.QlsParallelDepth.PhysicalTape

/-!
oq_verifies: qls-high-precision-parallel-depth

The first-slot candidate and the variable-length lane exercise actual
charged tapes. The terminal exchange preserves both physical success
corners under the same output embedding change.
-/

open Qatlib.Foundations.PureStateMath
open QuantumAlgorithmResearch.QlsParallelDepth

set_option autoImplicit false
set_option warningAsError true

private def wires (base width : ℕ) (h : base + width ≤ 15) : PhysicalTape.Register 15 width where
  toFun i := ⟨base + i.val, by omega⟩
  inj' := by
    intro i j hij
    apply Fin.ext
    have he := congrArg Fin.val hij
    change base + i.val = base + j.val at he
    omega

private def ports : PointFirstSlot.Ports 15 1 1 where
  source := wires 0 1 (by decide)
  slot := wires 1 1 (by decide)
  compare :=
    { target := wires 2 1 (by decide)
      seen := fun i => wires (3 + i.val) 1 (by omega)
      diff := wires 5 1 (by decide)
      carry := wires 6 2 (by decide)
      hits := wires 8 2 (by decide) }
  carry := wires 10 3 (by decide)
  result := wires 13 2 (by decide)

#guard PhysicalTape.resources (PointFirstSlot.tape (vw := 2) ports false) == (268, 4, 272)
#guard PhysicalTape.resources (PointFirstSlot.tape (vw := 2) ports true) == (268, 4, 272)

private def lane : VariableSelectTape.Ports 15 1 2 2 where
  prefixBank := wires 6 2 (by decide)
  phase := 8
  location := wires 9 1 (by decide)
  value := wires 10 2 (by decide)

private def walkExample : List (PhysicalTape.Op 15 1 1 2) :=
  [.query (.row (wires 0 1 (by decide)) (wires 1 1 (by decide)) (wires 2 1 (by decide)))]

#guard PhysicalTape.resources (VariableSelectTape.tape lane walkExample) == (30, 4, 34)

#print axioms PointFirstSlot.tape_correct
#print axioms PointFirstSlot.tape_legal
#print axioms PointFirstSlot.tape_resources
#print axioms SlotTag.word_correct
#print axioms CanonicalTag.tape_correct
#print axioms CanonicalTag.phaseTape_correct
#print axioms CanonicalTag.phaseTape_resources
#print axioms QuadratureTape.tagged_correct
#print axioms VariableSelectTape.tape_correct
#print axioms VariableSelectTape.tape_resources
#print axioms RelocatedCorner.trace_of_relocated
