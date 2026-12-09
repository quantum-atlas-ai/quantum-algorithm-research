import QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFourFieldPairRouting
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec
open Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks
set_option autoImplicit false
open Turing
open QuantumAlgorithmResearch.QuantumMaxCutConstructive.PaidFourFieldPairRouting

example (a b c d : ℕ) :
  Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.Execution program
    ⟨some (.emit 0 .count), default,
      state (operands a.bits b.bits c.bits d.bits) [] []⟩
    ⟨none, none,
      state (operands [] [] [] []) (output a b c d).1 (output a b c d).2⟩
    (100000 * (1 + (a.bits ++ b.bits ++ c.bits ++ d.bits).length) ^ 2) :=
  source_exec a b c d

example :
  output 1 2 3 4 =
    ((natBits 1 ++ natBits 3).reverse, (natBits 2 ++ natBits 4).reverse) := by
  rfl

example :
  (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program 19
      ⟨some (.emit 0 .count), default,
        state (operands (0 : ℕ).bits (0 : ℕ).bits (0 : ℕ).bits (0 : ℕ).bits) [] []⟩).map
      (fun c => ((c.stk (Slot.arg 0), c.stk (Slot.arg 1)),
        (c.stk (Slot.arg 2), c.stk (Slot.arg 3)),
        (c.stk Slot.left, c.stk Slot.right))) =
    some (([], []), ([], []), ((natBits 0 ++ natBits 0).reverse,
      (natBits 0 ++ natBits 0).reverse)) := by decide +kernel

example :
  (Qatlib.Concepts.BitWordCompiler.CanonicalCodec.TM.Stacks.stackRun program 54
      ⟨some (.emit 0 .count), default,
        state (operands (1 : ℕ).bits (2 : ℕ).bits (3 : ℕ).bits (4 : ℕ).bits) [] []⟩).map
      (fun c => ((c.stk (Slot.arg 0), c.stk (Slot.arg 1)),
        (c.stk (Slot.arg 2), c.stk (Slot.arg 3)),
        (c.stk Slot.left, c.stk Slot.right))) =
    some (([], []), ([], []), ((natBits 1 ++ natBits 3).reverse,
      (natBits 2 ++ natBits 4).reverse)) := by decide +kernel
